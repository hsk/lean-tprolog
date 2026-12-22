#!/usr/bin/env python3
"""ブラウザで動く版（WebAssembly）を作る。

  python3 web/build.py          web/dist/ に、置くだけで動くページを作る

要るもの: Lean（elan）、Emscripten（`emcc` が PATH にあること）、git。
各フォルダは先に `lake build` しておく（足りなければここでビルドする）。

しくみ: Lean は C を出力する。
  1. 標準ライブラリ（Init と Std のうち使う分）を、同じ版の Lean で C にする
  2. Lean のランタイム（C++）のソースを、同じ版のタグから取ってくる
  3. 各フォルダの C（`.lake/build/ir`）と一緒に、emcc で 1 つの wasm にまとめる
途中の結果は web/.build/ に置き、変わっていないものは作り直さない。
"""
import concurrent.futures, hashlib, json, os, re, shutil, subprocess, sys
from pathlib import Path

WEB = Path(__file__).resolve().parent
ROOT = WEB.parent
OUT = WEB / ".build"
DIST = WEB / "dist"
# コマンドの名前 → フォルダ
TOOLS = {"lprolog": "lean-prolog-fast-mercury", "lunion": "lean-union", "lpoly": "lean-union-poly",
         "ldep": "lean-union-poly-prover", "ludep": "lean-union-dependent"}
LABELS = {"lprolog": "型なし", "lunion": "union 型", "lpoly": "多相", "ldep": "定理の証明", "ludep": "union と依存型"}
# `#import` で読めるファイルのあるフォルダ
IMPORTS = {"lean-union-dependent/examples", "lean-union-dependent/examples/copl", "lean-union-dependent/examples/copl/infix"}
PACKAGES = ["lean-mixfix", "lean-mixfix-schema", "lean-prolog", "lean-prolog-fast", "lean-prolog-fast-mercury",
            "lean-union", "lean-union-poly", "lean-union-poly-prover", "lean-union-dependent"]
JOBS = int(os.environ.get("JOBS", "0")) or max(1, (os.cpu_count() or 4) // 2)
COMMON = ["-O2", "-fwasm-exceptions", "-DNDEBUG", "-DLEAN_EMSCRIPTEN", "-w"]


def run(cmd, **kw):
    r = subprocess.run([str(c) for c in cmd], capture_output=True, text=True, **kw)
    if r.returncode:
        sys.exit(f"失敗: {' '.join(map(str, cmd))}\n{r.stdout}{r.stderr}")
    return r.stdout


def pmap(f, xs):
    with concurrent.futures.ThreadPoolExecutor(JOBS) as ex:
        return list(ex.map(f, xs))


def imports(path):
    """`.lean` の先頭にある import の列。"""
    text = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S)
    found = []
    for line in text.split("\n"):
        line = line.split("--")[0].strip()
        m = re.match(r"(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»]+)", line)
        if m:
            found.append(m.group(1))
        elif line and line not in ("module", "prelude"):
            break
    return found


def closure(starts, find):
    seen, todo = {}, list(starts)
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen[m] = p = find(m)
        if p:
            todo += imports(p)
            if "prelude" not in p.read_text()[:3000]:
                todo.append("Init")
    return seen


def cc(emcc, src, obj, flags, deps=""):
    """変わっていれば翻訳する。"""
    key = hashlib.sha256(src.read_bytes() + repr(flags).encode() + deps.encode()).hexdigest()
    stamp = obj.with_suffix(".key")
    if obj.exists() and stamp.exists() and stamp.read_text() == key:
        return
    obj.parent.mkdir(parents=True, exist_ok=True)
    run([emcc, *flags, "-c", src, "-o", obj])
    stamp.write_text(key)


def main():
    emcc, emxx = shutil.which("emcc"), shutil.which("em++")
    if not emcc:
        sys.exit("emcc が見つかりません。https://emscripten.org/docs/getting_started/downloads.html")
    toolchain = (ROOT / "lean-mixfix/lean-toolchain").read_text().strip()
    version = toolchain.split(":")[1]
    prefix = Path(run(["lean", "--print-prefix"], cwd=ROOT / "lean-mixfix").strip())
    out = OUT / version
    out.mkdir(parents=True, exist_ok=True)
    emver = run([emcc, "--version"]).split("\n")[0] + (WEB / "include/uv.h").read_text()

    print("== 各フォルダのビルド", flush=True)
    for tool, d in TOOLS.items():
        run(["lake", "build", tool], cwd=ROOT / d)

    print("== ランタイムのソース", flush=True)
    lean4 = out / "lean4"
    if not (lean4 / "src/runtime").exists():
        shutil.rmtree(lean4, ignore_errors=True)
        run(["git", "clone", "-q", "--depth", "1", "--branch", version, "--filter=blob:none", "--sparse",
             "https://github.com/leanprover/lean4.git", lean4])
        run(["git", "-C", lean4, "sparse-checkout", "set", "src/runtime", "src/include", "src/util"])
    inc = out / "include"
    (inc / "lean").mkdir(parents=True, exist_ok=True)
    # 配られている設定のうち、mimalloc を使わないようにする
    (inc / "lean/config.h").write_text("#pragma once\n#include <lean/version.h>\n#define LEAN_IS_STAGE0 0\n")
    shutil.copy(prefix / "include/lean/version.h", inc / "lean/version.h")
    (inc / "githash.h").write_text('#define LEAN_GITHASH ""\n')
    # libuv の代わり（include/uv.h）が使う、エラーの番号
    codes = sorted(set(re.findall(r"\bUV_(E\w+)", (lean4 / "src/runtime/io.cpp").read_text())))
    (inc / "uv-errors.h").write_text("#pragma once\n#include <errno.h>\n" + "".join(
        f"#ifdef {c}\n#define UV_{c} (-{c})\n#else\n#define UV_{c} (-{4000 + i})\n#endif\n" for i, c in enumerate(codes)))
    incs = [f"-I{inc}", f"-I{WEB / 'include'}", f"-I{lean4 / 'src/include'}", f"-I{lean4 / 'src'}"]

    print("== 使うモジュール", flush=True)
    std = prefix / "src/lean"
    dirs = [ROOT / p for p in PACKAGES]

    def find(m):
        rel = m.replace(".", "/") + ".lean"
        for d in dirs:
            if (d / rel).exists():
                return d / rel
        return std / rel
    mods = {}
    for d in TOOLS.values():
        for m, p in closure(imports(ROOT / d / "Main.lean") + ["Init"], find).items():
            mods[m] = p
    ours = {m: p for m, p in mods.items() if not p.is_relative_to(std)}
    lib = {m: p for m, p in mods.items() if p.is_relative_to(std)}
    print(f"   標準ライブラリ {len(lib)} 個、このリポジトリ {len(ours)} 個", flush=True)

    print("== 標準ライブラリを C にする", flush=True)

    def gen(item):
        m, p = item
        c = out / "std" / (m + ".c")
        if not c.exists():
            c.parent.mkdir(parents=True, exist_ok=True)
            tmp = c.with_suffix(".tmp")
            run([prefix / "bin/lean", "-c", tmp, p.relative_to(std)], cwd=std,
                env={**os.environ, "LEAN_NUM_THREADS": "1"})
            tmp.rename(c)
        return c
    std_c = pmap(gen, lib.items())

    print("== C と C++ を翻訳する", flush=True)
    objs = []
    work = []
    for c in std_c:
        work.append((emcc, c, out / "obj/std" / (c.stem + ".o"), COMMON + incs))
    for m, p in ours.items():
        pkg = next(d for d in dirs if p.is_relative_to(d))
        c = pkg / ".lake/build/ir" / (m.replace(".", "/") + ".c")
        # main.c のものに差し替える
        own = ["-Dltp_run_wasm=ltp_run_wasm_unused"] if m == "PrologMercury.WasmHost" else []
        work.append((emcc, c, out / f"obj/{pkg.name}" / (m + ".o"), COMMON + incs + own))
    # `main` は 5 つあるので、コマンドの名前を付けて分ける
    for tool, d in TOOLS.items():
        names = [f"-D{x}={x}_{tool}" for x in ("main", "_lean_main", "run_main")]
        work.append((emcc, ROOT / d / ".lake/build/ir/Main.c", out / f"obj/main/{tool}.o", COMMON + incs + names))
    work.append((emcc, WEB / "main.c", out / "obj/main/main.o", COMMON + incs))
    # uv/ は使うモジュールがない。ヘッダの抜け（<mutex> など）は `-include` で補う
    for c in sorted((lean4 / "src/runtime").glob("*.cpp")):
        if c.name == "mimalloc.cpp":
            continue
        work.append((emxx, c, out / "obj/runtime" / (c.parent.name + "_" + c.stem + ".o"), COMMON + incs + ["-std=c++20", "-Dlean_io_app_path=lean_io_app_path_unused", "-include", "mutex", "-include", "atomic"]))
    pmap(lambda w: cc(*w, deps=emver if "/runtime/" in str(w[2]) else emver.split("#pragma")[0]), work)
    objs = [w[2] for w in work]

    print("== まとめる", flush=True)
    DIST.mkdir(exist_ok=True)
    rsp = out / "objs.rsp"
    rsp.write_text("\n".join(f'"{o}"' for o in objs))
    embeds = []
    for d in PACKAGES:
        if (ROOT / d / "lib").exists():
            embeds += ["--embed-file", f"{ROOT / d / 'lib'}@/{d}/lib"]
    for d in sorted(IMPORTS):
        for f in sorted((ROOT / d).glob("*.mf")):
            embeds += ["--embed-file", f"{f}@/{d}/{f.name}"]
    run([emxx, f"@{rsp}", "-O2", "-fwasm-exceptions", "-o", DIST / "tprolog.mjs", *embeds,
         "-sMODULARIZE", "-sEXPORT_ES6", "-sALLOW_MEMORY_GROWTH", "-sMAXIMUM_MEMORY=2GB", "-sSTACK_SIZE=64MB", "-sINITIAL_MEMORY=128MB",
         "-sINVOKE_RUN=0", "-sEXIT_RUNTIME=1", "-sENVIRONMENT=web,worker,node",
         "-sEXPORTED_FUNCTIONS=_main,_malloc", "-sEXPORTED_RUNTIME_METHODS=callMain,FS"])
    for f in sorted((WEB / "src").iterdir()):
        shutil.copy(f, DIST / f.name)
    examples = json.loads((WEB / "examples.json").read_text())
    for e in examples:
        f = Path(e.pop("file"))
        e["code"] = (ROOT / f).read_text()
        e["dir"] = str(f.parent) if str(f.parent) in IMPORTS else ""
    tools = {t: {"label": LABELS[t], "home": d, "dir": "lean-union-dependent/examples/copl" if t == "ludep" else ""}
             for t, d in TOOLS.items()}
    (DIST / "examples.json").write_text(json.dumps({"tools": tools, "examples": examples}, ensure_ascii=False))
    for f in sorted(DIST.iterdir()):
        print(f"   {f.name} {f.stat().st_size / 1e6:.1f} MB")


main()
