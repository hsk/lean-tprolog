#!/usr/bin/env python3
"""ほかの Prolog と比べる。使い方: lake build vsbench の後に、python3 bench/run.py

1 回分は、問い合わせのすべての答えを探し尽くすまで。起動と翻訳の時間は含めない。処理系を交互に 5 周測り、中央値を出す。
入っていない処理系（swipl、tpl、mmc）は飛ばす。
"""
import os, shutil, statistics, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
ROUNDS = 5
# 名前: （速い処理系の回数、SWI の回数、解釈系の回数）
BENCH = {
    "nrev": (100000, 10000, 100), "queens": (3000, 60, 1), "zebra": (2000, 60, 2),
    "tak": (10000, 150, 1), "deriv": (300000, 20000, 200), "crypt": (15000, 400, 4),
}

def out(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if r.returncode != 0:
        sys.exit(f"失敗: {cmd}\n{r.stdout}{r.stderr}")
    return r.stdout

def swi(name, n, occurs=False):
    flag = "set_prolog_flag(occurs_check,true)," if occurs else ""
    g = f"consult('{name}.pl'),consult('run.pl'),{flag}bench({n}),halt"
    return float(out(["swipl", "-O", "-q", "-g", g], cwd=f"{HERE}/prolog"))

def tpl(name, n):
    def wall(goal):
        t = time.perf_counter()
        out(["tpl", "-q", "-g", f"consult('{name}.pl'),consult('run.pl'),{goal}({n}),halt"], cwd=f"{HERE}/prolog")
        return time.perf_counter() - t
    return (wall("go") - wall("idle")) * 1e9 / n

def native(path, n):
    _, t, answers = out([path, "bench", str(n)]).split()
    return float(t)

def main():
    tmp = tempfile.mkdtemp(prefix="vsbench-")
    mer = None
    if shutil.which("mmc"):
        shutil.copy(f"{HERE}/mercury/vs.m", tmp)
        out(["mmc", "--make", "--no-strip", "-O5", "--intermodule-optimization", "vs"], cwd=tmp)
        mer = f"{tmp}/vs"
    bins, noocc = {}, None
    for name, (_, _, slow) in BENCH.items():
        for line in out([f"{PKG}/.lake/build/bin/vsbench", f"{HERE}/{name}.mf", "1"], cwd=f"{PKG}/../lean-prolog").splitlines():
            if line.startswith("binary"):
                bins[name] = line.split(maxsplit=2)[2]
    noocc = f"{tmp}/zebra-noocc"
    out(["cc", "-O2", "-w", "-DNO_OCC", "-o", noocc, bins["zebra"] + ".c", "-lpthread"])
    res = {}
    def add(name, col, t): res.setdefault((name, col), []).append(t)
    for _ in range(ROUNDS):
        for name, (fast, mid, slow) in BENCH.items():
            for line in out([f"{PKG}/.lake/build/bin/vsbench", f"{HERE}/{name}.mf", str(slow)], cwd=f"{PKG}/../lean-prolog").splitlines():
                k = line.split()
                if k[0] in ("fast", "lean"): add(name, k[0], float(k[1]))
            add(name, "C", native(bins[name], fast))
            if name == "zebra": add(name, "C 出現検査なし", native(noocc, fast))
            if shutil.which("swipl"):
                add(name, "SWI", swi(name, mid))
                if name == "zebra": add(name, "SWI 出現検査あり", swi(name, mid, True))
            if shutil.which("tpl"): add(name, "Trealla", tpl(name, max(mid // 4, 20)))
        if mer:
            for line in out([mer]).splitlines():
                k = line.split()
                add(k[0], "Mercury", float(k[1]))
    cols = ["fast", "lean", "C", "SWI", "Trealla", "Mercury"]
    head = ["高速化前（解釈系）", "Lean の Mercury 方式", "高速化後（C）", "SWI -O", "Trealla", "Mercury"]
    med = lambda n, c: statistics.median(res[(n, c)]) / 1000 if (n, c) in res else None
    f = lambda x: "—" if x is None else f"{x:.2f}" if x < 10 else f"{x:.1f}" if x < 100 else f"{x:.0f}"
    print("| μs | " + " | ".join(head) + " | 前 ÷ 後 | SWI ÷ 後 |\n| --- |" + " ---: |" * (len(head) + 2))
    for name in BENCH:
        c = med(name, "C")
        r = lambda x: "—" if x is None else f"{x / c:.0f} 倍" if x / c >= 10 else f"{x / c:.1f} 倍"
        print(f"| `{name}` | " + " | ".join(f(med(name, k)) for k in cols) + f" | {r(med(name, 'fast'))} | {r(med(name, 'SWI'))} |")
    for k in ("C 出現検査なし", "SWI 出現検査あり"):
        print(f"zebra {k}: {f(med('zebra', k))} μs")
    for (n, c), v in res.items():
        if max(v) > 1.3 * min(v): print(f"ぶれ {n} {c}: {f(min(v)/1000)}〜{f(max(v)/1000)} μs", file=sys.stderr)
    shutil.rmtree(tmp)

main()
