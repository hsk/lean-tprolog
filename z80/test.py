#!/usr/bin/env python3
"""z80 の試験。先に ./build.sh。使い方: python3 test.py
z88dk-z80asm と z80asm は、あれば答え合わせに使う（なければ飛ばし、そう表示する）。"""
import concurrent.futures as cf, os, random, re, shutil, subprocess, sys, tempfile
os.chdir(os.path.dirname(os.path.abspath(__file__)))
Z = "build/z80"
T = tempfile.mkdtemp()

def run(*a):
    return subprocess.run(a, capture_output=True, text=True, timeout=100)
def write(name, data):
    p = f"{T}/{name}"
    open(p, "wb").write(data if isinstance(data, bytes) else data.encode())
    return p
def asm(name, text, ok=True):
    src = write(name + ".asm", text)
    r = run(Z, "asm", src, "-o", src + ".bin")
    if not ok: return r
    assert r.returncode == 0, r.stderr[:500]
    return open(src + ".bin", "rb").read()
def dis(name, data, org="0", *opt):
    r = run(Z, "dis", write(name + ".in", data), "--org", org, *opt)
    assert r.returncode == 0, r.stderr[:500]
    return r.stdout
def same(a, b, what):
    if a != b:
        i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise AssertionError(f"{what}: {i} バイト目 {a[i:i+6].hex()} と {b[i:i+6].hex()}（長さ {len(a)}、{len(b)}）")

ROWS = [l.rstrip("\n").split("\t") for l in open("tests/instructions.tsv")]
def norm(s):
    s = re.sub(r"0x[0-9a-f]+|\b\d+\b", lambda m: str(int(m[0], 0)), s.lower())
    return s.replace(" ", "")

def table():
    """hlang-lean の命令の表と、組み立ても逆アセンブルも合う"""
    # 相対ジャンプの表は距離で書いてあるので、行き先の番地に直す（命令は 0x100 番地に置く）
    rows = []
    for h, t in ROWS:
        b = bytes.fromhex(h)
        if re.match(r"(jr|djnz) ", t):
            t = re.sub(r"[^ ,]+$", str(0x102 + int.from_bytes(b[1:], "little", signed=True)), t)
        rows.append((b, t))
    def one(x):
        i, (b, t) = x
        same(asm(f"t{i}", f" org 0x100\n {t}\n"), b, t)
        lines = [l for l in dis(f"u{i}", b, "0x100", "--plain").splitlines()[1:]]
        assert len(lines) == 1 and norm(lines[0]) == norm(t), (b.hex(), t, lines)
    with cf.ThreadPoolExecutor(4) as ex: list(ex.map(one, enumerate(rows)))
    return f"{len(rows)} 命令"

def opcodes():
    """前置ごとの全オペコード。後ろに 0x05 0x85 0x12 を置く"""
    out = []
    for pre in (b"", b"\xcb", b"\xed", b"\xdd", b"\xfd"):
        for op in range(256): out.append(pre + bytes([op]) + b"\x05\x85\x12")
    for pre in (b"\xdd\xcb", b"\xfd\xcb"):
        for d in (0, 5, 127, 128, 255):
            for op in range(256): out.append(pre + bytes([d, op]))
    return b"".join(out)

def exhaustive():
    """全オペコードを逆アセンブルして組み立て直すと元に戻る"""
    b = opcodes(); same(asm("op", dis("op", b, "0", "--plain")), b, "往復"); return f"{len(b)} バイト"

def other(tool, args):
    def f():
        if not shutil.which(tool): return f"{tool} がないので飛ばした"
        b = opcodes(); src = write(tool + ".asm", dis(tool, b, "0", "--plain"))
        r = run(tool, *[a.replace("IN", src).replace("OUT", T + "/" + tool + ".o") for a in args])
        assert r.returncode == 0, (r.stdout + r.stderr)[:600]
        same(open(T + "/" + tool + ".o", "rb").read(), b, tool); return f"{len(b)} バイトが一致"
    f.__doc__ = f"逆アセンブルした全オペコードを {tool} で組み立てても元に戻る"; return f

def rand():
    """乱数のバイト列の往復"""
    r = random.Random(1); n = 0
    for i in range(40):
        b = bytes(r.choice((r.randrange(256), 0xdd, 0xfd, 0xed, 0xcb)) if i % 2 else r.randrange(256) for _ in range(r.randrange(1, 30000)))
        org = r.randrange(0, 30000)
        same(asm(f"r{i}", dis(f"r{i}", b, str(org), "--plain")), b, f"乱数 {i}"); n += len(b)
    return f"40 本、{n} バイト"

def source():
    """ラベル、式、指示"""
    same(asm("s1", 'a1 equ 5\nx: db a1+1,-1,"AB",$-x\n dw y-x,-2,x+$\n ds a1-3\ny: jr y\n ld (ix-a1),x-y\n ld a,(iy+a1-6)\n jp c,y+1\n ld c,c\n ld hl,(y)\n ld a,0ffh\n ld a,%101\n ld a,\'z\'\n rst 38h\n'),
         bytes.fromhex("06ff414200" "0d00feff0500" "0000" "18fe" "dd36fbf3" "fd7eff" "da0e00" "49" "2a0d00" "3eff" "3e05" "3e7a" "ff"), "式")
    same(asm("s2", " org 0x8000\n db 1\n org 0x8004\n db 2\n"), bytes([1, 0, 0, 0, 2]), "org")
    same(asm("s3", " jr p1\n ds 127\np1: nop\n"), b"\x18\x7f" + bytes(128), "遠いジャンプ")
    same(asm("s4", "p1: ds 126\n jr p1\n"), bytes(126) + b"\x18\x80", "遠いジャンプ（後ろ）")
    return "4 本"

def errors():
    """組み立てられない行を、行番号で示す"""
    bad = [(" nop\n ld (hl),(hl)\n", 2), (" ld a,256\n", 1), (" nop\n\n jr x\n ds 128\nx:\n", 3), (" ld a,x\nx equ 300\n", 1), ("a: nop\n", 1), (" jp q\n", 1),
           ("a1:\n nop\na1:\n", 3), (" bit 8,a\n", 1), (" ld a,(ix+128)\n", 1), (" ld a,b,c\n", 1), (" push sp\n", 1), (" ld ix,hl\n", 1), (" im 3\n", 1),
           (" rst 1\n", 1), (" org x\nx:\n", 1), (" add a,70000\n", 1), (" ex af,af\n", 1), (" jr po,0\n", 1), (" ld a,(ix-129)\n", 1), (" org 0xffff\n jp 0\n", 2)]
    for i, (s, n) in enumerate(bad):
        r = asm(f"e{i}", s, False)
        assert r.returncode == 1 and f".asm:{n}: " in r.stderr, (s, r.returncode, r.stderr)
    return f"{len(bad)} 本"

def proof():
    """proof.mf の定理を核が確かめる"""
    r = run(".lake/build/bin/z80gen", "--check", "proof.mf"); assert r.returncode == 0, r.stderr[:500]
    return f"{r.stdout.count('証明できた')} 個"

tests = [table, exhaustive, rand, source, errors,
  other("z88dk-z80asm", ["-b", "-oOUT", "IN"]), other("z80asm", ["IN", "-o", "OUT"]), proof]
bad = 0
with cf.ThreadPoolExecutor(4) as ex:
    for t, f in [(t, ex.submit(t)) for t in tests]:
        try: print(f"✓ {t.__doc__}: {f.result()}", flush=True)
        except Exception as e: bad += 1; print(f"✗ {t.__doc__}: {str(e)[:700]}", flush=True)
shutil.rmtree(T)
sys.exit(bad > 0)
