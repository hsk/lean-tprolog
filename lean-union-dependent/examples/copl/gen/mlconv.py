# CoPL の ML の具体構文を、lean-union-dependent の項（de Bruijn の番号）に直す
import re

def tokenize(s):
    toks = []
    i = 0
    while i < len(s):
        c = s[i]
        if c.isspace():
            i += 1
        elif s.startswith("::", i):
            toks.append("::"); i += 2
        elif s.startswith("->", i):
            toks.append("->"); i += 2
        elif s.startswith("[]", i):
            toks.append("[]"); i += 2
        elif c in "+-*<()|=_":
            toks.append(c); i += 1
        elif c.isdigit():
            j = i
            while j < len(s) and s[j].isdigit(): j += 1
            toks.append(int(s[i:j])); i = j
        elif c.isalpha():
            j = i
            while j < len(s) and (s[j].isalnum() or s[j] == "_"): j += 1
            toks.append(s[i:j]); i = j
        else:
            raise ValueError(c)
    return toks

KW = {"let", "rec", "in", "fun", "if", "then", "else", "true", "false", "match", "with"}

def num(k):
    t = "z"
    for _ in range(k): t = f"s[{t}]"
    return t

class P:
    def __init__(self, s):
        self.t = tokenize(s); self.i = 0
    def peek(self): return self.t[self.i] if self.i < len(self.t) else None
    def next(self):
        x = self.peek(); self.i += 1; return x
    def eat(self, x):
        y = self.next()
        assert y == x, (x, y, self.t)

    # 式（AST はタプル）
    def expr(self):
        p = self.peek()
        if p == "let":
            self.next()
            if self.peek() == "rec":
                self.next(); f = self.next(); self.eat("="); self.eat("fun"); x = self.next(); self.eat("->")
                e1 = self.expr(); self.eat("in"); e2 = self.expr()
                return ("letrec", f, x, e1, e2)
            x = self.next(); self.eat("="); e1 = self.expr(); self.eat("in"); e2 = self.expr()
            return ("let", x, e1, e2)
        if p == "fun":
            self.next(); x = self.next(); self.eat("->"); e = self.expr()
            return ("fun", x, e)
        if p == "if":
            self.next(); c = self.expr(); self.eat("then"); a = self.expr(); self.eat("else"); b = self.expr()
            return ("if", c, a, b)
        if p == "match":
            self.next(); e0 = self.expr(); self.eat("with")
            cls = []
            if self.peek() == "|": self.next()
            while True:
                pat = self.pat(); self.eat("->"); e = self.expr_nomatch()
                cls.append((pat, e))
                if self.peek() == "|": self.next(); continue
                break
            return ("match", e0, cls)
        return self.lt()
    def expr_nomatch(self):
        return self.expr()
    def lt(self):
        a = self.cons()
        while self.peek() == "<":
            self.next(); b = self.cons(); a = ("<", a, b)
        return a
    def cons(self):
        a = self.add()
        if self.peek() == "::":
            self.next(); b = self.cons(); return ("::", a, b)
        return a
    def add(self):
        a = self.mul()
        while self.peek() in ("+", "-"):
            op = self.next(); b = self.mul(); a = (op, a, b)
        return a
    def mul(self):
        a = self.app()
        while self.peek() == "*":
            self.next(); b = self.app(); a = ("*", a, b)
        return a
    def app(self):
        a = self.atom()
        while self.startsatom():
            b = self.atom(); a = ("app", a, b)
        return a
    def startsatom(self):
        p = self.peek()
        return p is not None and (isinstance(p, int) or p in ("(", "[]", "true", "false") or (isinstance(p, str) and p[0].isalpha() and p not in KW))
    def atom(self):
        p = self.next()
        if isinstance(p, int): return ("int", p)
        if p == "true": return ("bool", True)
        if p == "false": return ("bool", False)
        if p == "[]": return ("nil",)
        if p == "(":
            e = self.expr(); self.eat(")"); return e
        if p in ("let", "fun", "if", "match"):
            self.i -= 1; return self.expr()
        return ("var", p)
    def pat(self):
        a = self.patatom()
        if self.peek() == "::":
            self.next(); b = self.pat(); return ("pcons", a, b)
        return a
    def patatom(self):
        p = self.next()
        if p == "[]": return ("pnil",)
        if p == "_": return ("pwild",)
        if p == "(":
            a = self.pat(); self.eat(")"); return a
        return ("pvar", p)

def parse(s):
    p = P(s); e = p.expr(); assert p.peek() is None, p.t[p.i:]; return e

def patvars(p):
    if p[0] == "pvar": return [p[1]]
    if p[0] == "pcons": return patvars(p[1]) + patvars(p[2])
    return []

def tm(e, env, ml5=False):
    k = e[0]
    r = lambda x, en=env: tm(x, en, ml5)
    if k == "int": return f"int[{num(e[1])}]"
    if k == "bool": return "bol[tru]" if e[1] else "bol[fls]"
    if k == "var": return f"var[{num(env.index(e[1]))}]"
    if k == "nil": return "enil"
    ops = {"+": "add", "-": "sub", "*": "mul", "<": "less", "::": "econs", "app": "app"}
    if k in ops: return f"{ops[k]}[{r(e[1])}, {r(e[2])}]"
    if k == "if": return f"ife[{r(e[1])}, {r(e[2])}, {r(e[3])}]"
    if k == "let": return f"let[{r(e[2])}, {r(e[3], [e[1]] + env)}]"
    if k == "fun": return f"fun[{r(e[2], [e[1]] + env)}]"
    if k == "letrec":
        _, f, x, e1, e2 = e
        return f"letrec[{r(e1, [x, f] + env)}, {r(e2, [f] + env)}]"
    if k == "match":
        e0, cls = e[1], e[2]
        if not ml5:
            # ML4: match e with [] -> e2 | x :: y -> e3
            (p1, a), (p2, b) = cls
            assert p1 == ("pnil",) and p2[0] == "pcons" and p2[1][0] == "pvar" and p2[2][0] == "pvar"
            return f"match[{r(e0)}, {r(a)}, {r(b, [p2[2][1], p2[1][1]] + env)}]"
        def cl(cs):
            (p, a) = cs[0]
            pv = patvars(p)
            body = r(a, list(reversed(pv)) + env)
            if len(cs) == 1: return f"clause1[{pt(p)}, {body}]"
            return f"clauses[{pt(p)}, {body}, {cl(cs[1:])}]"
        return f"match[{r(e0)}, {cl(cls)}]"
    raise ValueError(k)

def pt(p):
    k = p[0]
    if k == "pvar": return "pvar"
    if k == "pnil": return "pnil"
    if k == "pwild": return "pwild"
    if k == "pcons": return f"pcons[{pt(p[1])}, {pt(p[2])}]"

def conv(s, ml5=False):
    return tm(parse(s), [], ml5)

def val(v):
    if v is True: return "tru"
    if v is False: return "fls"
    if isinstance(v, int): return num(v)
    if isinstance(v, list):
        t = "vnil"
        for x in reversed(v): t = f"vcons[{val(x)}, {t}]"
        return t
    raise ValueError(v)

def ty(s):
    # int、bool、a => b、list(a)
    s = s.strip()
    depth = 0
    for i in range(len(s) - 1):
        c = s[i]
        if c == "(": depth += 1
        elif c == ")": depth -= 1
        elif depth == 0 and s[i:i+2] == "=>":
            return f"tarr[{ty(s[:i])}, {ty(s[i+2:])}]"
    if s.startswith("(") and s.endswith(")"): return ty(s[1:-1])
    if s == "int": return "tint"
    if s == "bool": return "tbool"
    if s.startswith("list("): return f"tlist[{ty(s[5:-1])}]"
    raise ValueError(s)
