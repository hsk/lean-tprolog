#!/usr/bin/env python3
"""examples/copl/*.mf を、判断と式を中置・mixfix の演算子で書いた版 examples/copl/infix/*.mf に直す。

`名前[引数, ..]` のうち、表 NOTATION にある名前と引数の数の組を、演算子の形にする。
引数が 1 つ多い判断（問い合わせで導出に名前を付ける形 `eval[C, E, V, D]`）は `D : 判断` にする。
使った演算子だけを、ファイルの `#use udep` の後に `#op` で宣言する。

  python3 examples/copl/gen/infix.py
"""
import os
import re
import sys

# (名前, 引数の数) -> (演算子の形, 優先順位, 結合)
NOTATION = {
    # 判断
    ("plus", 3): ("_plus_is_", 20, "none"),
    ("times", 3): ("_times_is_", 20, "none"),
    ("minus", 3): ("_minus_is_", 20, "none"),
    ("lessThan", 3): ("_less_is_", 20, "none"),
    ("eq", 2): ("_==_", 20, "none"),
    ("eqv", 2): ("_==_", 20, "none"),
    ("eqe", 2): ("_===_", 20, "none"),
    ("lt1", 2): ("_lt1_", 20, "none"),
    ("lt2", 2): ("_lt2_", 20, "none"),
    ("lt3", 2): ("_lt3_", 20, "none"),
    ("evalTo", 2): ("_evalto_", 20, "none"),
    ("eval", 2): ("_evalto_", 20, "none"),
    ("eval", 3): ("_|-_evalto_", 20, "none"),
    ("red", 2): ("_~>_", 20, "none"),
    ("mred", 2): ("_~*>_", 20, "none"),
    ("dred", 2): ("_~>>_", 20, "none"),
    ("evalK", 3): ("_>>_gives_", 20, "none"),
    ("applyK", 3): ("_=>_gives_", 20, "none"),
    ("typing", 3): ("_||-_has_", 20, "none"),
    ("vtyping", 2): ("_isof_", 20, "none"),
    ("etyping", 2): ("_envof_", 20, "none"),
    ("force", 2): ("_forces_", 20, "none"),
    ("matches", 4): ("_matches_in_gives_", 20, "none"),
    ("notMatch", 2): ("_nomatch_", 20, "none"),
    # 式
    ("add", 2): ("_+_", 65, "left"),
    ("sub", 2): ("_-_", 65, "left"),
    ("mul", 2): ("_*_", 70, "left"),
    ("less", 2): ("_<_", 50, "none"),
    ("app", 2): ("_@_", 80, "left"),
    ("econs", 2): ("_:::_", 60, "right"),
    ("ife", 3): ("if_then_else_", 30, "none"),
    ("let", 2): ("let_in_", 30, "none"),
    ("letrec", 2): ("letrec_in_", 30, "none"),
    ("fun", 1): ("fun_", 30, "none"),
    ("match", 3): ("match_with_or_", 30, "none"),
}
JUDG = {n for (n, _), (_, p, _) in NOTATION.items() if p == 20}
ATOM = 1025


def words(pat):
    return [w for w in pat.split("_") if w]


def holes(pat):
    """穴ごとの (左端が開いているか, 右端か)。"""
    ws = words(pat)
    left = pat.startswith("_")
    right = pat.endswith("_")
    n = len(ws) - 1 + left + right
    return n, left, right


def render(pat, prec, assoc, args):
    """args は (文字列, 優先順位) の列。"""
    ws = words(pat)
    n, left, right = holes(pat)
    assert n == len(args)
    out = []
    ai = 0

    def arg(i, need):
        s, p = args[i]
        return f"({s})" if p < need else s

    if left:
        need = prec if assoc == "left" else prec + 1
        out.append(arg(0, need))
        ai = 1
    for k, w in enumerate(ws):
        out.append(w)
        last = k == len(ws) - 1
        if not last:
            out.append(arg(ai, 0))
            ai += 1
        elif right:
            need = prec if assoc == "right" else prec + 1
            out.append(arg(ai, need))
            ai += 1
    level = prec if (left or right) else ATOM
    return " ".join(out), level


IDENT = re.compile(r"[A-Za-z][A-Za-z0-9_']*")


def with_imports(text, src_dir, seen=None):
    """`#import` で取り込むファイルの中身も合わせた文字列（判断の宣言を探すため）。"""
    seen = set() if seen is None else seen
    out = text
    for m in re.finditer(r"^#import (\S+)", text, re.M):
        n = m.group(1)
        if n in seen:
            continue
        seen.add(n)
        out += "\n" + with_imports(open(os.path.join(src_dir, n + ".mf")).read(), src_dir, seen)
    return out


class Conv:
    def __init__(self, text, src_dir="."):
        self.t = text
        self.used = {}
        # 宣言した判断の引数の数（取り込むファイルの宣言も）
        self.arity = {}
        for m in re.finditer(r"^type ([A-Za-z][A-Za-z0-9_']*)\[([^\]]*)\]", with_imports(text, src_dir), re.M):
            self.arity[m.group(1)] = len(m.group(2).split(","))

    def split_args(self, s):
        """トップの `,` で分ける。"""
        out, depth, cur = [], 0, ""
        for ch in s:
            if ch in "[(":
                depth += 1
            elif ch in "])":
                depth -= 1
            if ch == "," and depth == 0:
                out.append(cur)
                cur = ""
            else:
                cur += ch
        out.append(cur)
        return [a.strip() for a in out]

    def conv(self, s):
        """文字列の中の `名前[..]` を直す。全体が 1 つの項なら、その優先順位も返す。"""
        res = ""
        i = 0
        whole_level = ATOM
        pieces = 0
        while i < len(s):
            m = IDENT.match(s, i)
            if m and (i == 0 or not (s[i - 1].isalnum() or s[i - 1] in "_'")):
                name = m.group(0)
                j = m.end()
                if j < len(s) and s[j] == "[":
                    # 対応する ] を探す
                    depth, k = 0, j
                    while k < len(s):
                        if s[k] == "[":
                            depth += 1
                        elif s[k] == "]":
                            depth -= 1
                            if depth == 0:
                                break
                        k += 1
                    inner = s[j + 1:k]
                    args = [self.conv(a) for a in self.split_args(inner)] if inner.strip() else []
                    text, lvl = self.term(name, args)
                    res += text
                    whole_level = lvl
                    pieces += 1
                    i = k + 1
                    continue
                res += name
                pieces += 1
                whole_level = ATOM
                i = m.end()
                continue
            res += s[i]
            if not s[i].isspace():
                pieces += 1
            i += 1
        return res, (whole_level if pieces == 1 else ATOM)

    def term(self, name, args):
        key = (name, len(args))
        declared = self.arity.get(name)
        if declared is not None and declared + 1 == len(args) and (name, declared) in NOTATION:
            pat, prec, assoc = NOTATION[(name, declared)]
            self.used[pat] = (prec, assoc)
            body, _ = render(pat, prec, assoc, args[:-1])
            return f"{args[-1][0]} : {body}", 5
        if declared is not None and declared != len(args):
            return f"{name}[{', '.join(a for a, _ in args)}]", ATOM
        if key in NOTATION:
            pat, prec, assoc = NOTATION[key]
            self.used[pat] = (prec, assoc)
            return render(pat, prec, assoc, args)
        if name in JUDG and (name, len(args) - 1) in NOTATION:
            pat, prec, assoc = NOTATION[(name, len(args) - 1)]
            self.used[pat] = (prec, assoc)
            body, _ = render(pat, prec, assoc, args[:-1])
            return f"{args[-1][0]} : {body}", 5
        return f"{name}[{', '.join(a for a, _ in args)}]", ATOM


def convert(text, src_dir="."):
    out_lines = []
    c = Conv(text, src_dir)
    for line in text.split("\n"):
        # コメントだけの行と指示はそのまま
        if line.startswith("#") or line.lstrip().startswith("--"):
            out_lines.append(line)
            continue
        code, sep, comment = line.partition(" -- ")
        new, _ = c.conv(code)
        out_lines.append(new + (sep + comment if sep else ""))
    ops = [f"#op {p} {a} {pat}" for pat, (p, a) in c.used.items()]
    res = []
    for line in out_lines:
        res.append(line)
        if line.strip() == "#use udep":
            res.extend(ops)
    return "\n".join(res)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    src = os.path.dirname(here)
    dst = os.path.join(src, "infix")
    os.makedirs(dst, exist_ok=True)
    for f in sorted(os.listdir(src)):
        if not f.endswith(".mf"):
            continue
        text = open(os.path.join(src, f)).read()
        out = convert(text, src)
        out = out.replace("#use udep", "-- 中置・mixfix の演算子で書いた版（gen/infix.py が ../" + f + " から作る）\n#use udep", 1)
        open(os.path.join(dst, f), "w").write(out)
        print(f)


if __name__ == "__main__":
    sys.exit(main())
