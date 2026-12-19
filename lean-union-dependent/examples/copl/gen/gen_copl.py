# CoPL の ML の例（ml1.mf など）を作る。tprolog の元のファイルからテストの式を読み、de Bruijn の項に直す
# 使い方: python3 examples/copl/gen/gen_copl.py
import re, sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mlconv import conv, val, ty, num

SRC = os.path.expanduser("~/Documents/prolog/row_poly/tprolog/examples_io/copl/")
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..") + "/"

def tests(fname):
    out = []
    for line in open(SRC + fname, encoding="utf-8"):
        m = re.match(r'\s*test\((\w+)\)\s*:-\s*test\("(.*)",\s*(.*)\)\.\s*$', line)
        if m: out.append((m.group(2), m.group(3).strip()))
    return out

def pyval(s):
    s = s.strip()
    if s == "true": return True
    if s == "false": return False
    if s.startswith("["): return [pyval(x) for x in s[1:-1].split(",") if x.strip()]
    return int(s)

ARITH = """nat ::= z | s[nat]
bool ::= tru | fls

-- 自然数の演算（元は Prolog の整数と `I1 plus I2 is I3`。ここでは Peano の自然数の判断）
type plus[nat, nat, nat]

---------------- pZero
plus[z, N, N]

plus[N1, N2, N]
---------------- pSucc
plus[s[N1], N2, s[N]]

type times[nat, nat, nat]

---------------- tZero
times[z, N, z]

times[N1, N2, N3]   plus[N2, N3, N4]
---------------- tSucc
times[s[N1], N2, N4]

-- 引き算は、引く数の方が大きくない時だけ（負の数はない）
type minus[nat, nat, nat]

---------------- mZero
minus[N, z, N]

minus[N1, N2, N]
---------------- mSucc
minus[s[N1], s[N2], N]

type lessThan[nat, nat, bool]

---------------- ltZero
lessThan[z, s[N], tru]

---------------- ltNot
lessThan[N, z, fls]

lessThan[N1, N2, B]
---------------- ltSucc
lessThan[s[N1], s[N2], B]

"""

def binop_rules(J, pre, post, envC=True):
    # J は判断の名前、pre は環境の引数（"C, " か ""）
    out = ""
    for op, jn, rn in [("add", "plus", "ePlus"), ("sub", "minus", "eMinus"), ("mul", "times", "eTimes"), ("less", "lessThan", "eLt")]:
        out += f"""{J}[{pre}E1, I1]   {J}[{pre}E2, I2]   {jn}[I1, I2, I3]
---------------- {rn}
{J}[{pre}{op}[E1, E2], I3]

"""
    return out

def if_rules(J, pre):
    return f"""{J}[{pre}E1, tru]   {J}[{pre}E2, V]
---------------- eIfT
{J}[{pre}ife[E1, E2, E3], V]

{J}[{pre}E1, fls]   {J}[{pre}E3, V]
---------------- eIfF
{J}[{pre}ife[E1, E2, E3], V]

"""

def queries(fname, J, pre, ml5=False, force=False):
    out = "-- 元のテスト（tprolog の同じ名前のファイル）。期待する値を入れた問い合わせ\n"
    for s, exp in tests(fname):
        if fname == "EvalLazyML3.pl" and "fact 5" in s:
            out += "-- 元は fact 5 ⇒ 120。名前呼びで遅いので fact 3 にした\n"
            s, exp = s.replace("fact 5", "fact 3"), "6"
        if fname == "EvalLazyML3.pl" and "fib 10" in s:
            out += "-- 元は fib 10 ⇒ 55。名前呼びで遅いので fib 3 にした\n"
            s, exp = s.replace("fib 10", "fib 3"), "2"
        if "fib 10" in s:
            # 実行系（素直な解釈系）が遅く、fib 10 は 1 分を超えるので縮めた
            out += "-- 元は fib 10 ⇒ 55。実行系が遅いので fib 6 にした\n"
            s, exp = s.replace("fib 10", "fib 6"), "8"
        e = conv(s, ml5)
        out += f"-- {s}  ⇒ {exp}\n"
        if J == "evalK":
            out += f"?- evalK[{e}, ret, {val(pyval(exp))}]\n"
        elif force:
            out += f"?- {J}[{pre}{e}, S], force[S, {val(pyval(exp))}]\n"
        else:
            out += f"?- {J}[{pre}{e}, {val(pyval(exp))}]\n"
    return out

def header(title, src):
    return f"""-- CoPL の {title}（tprolog の examples_io/copl/{src} に型を付けたもの）
-- 元の中置の記法は [ ] の項にした。整数は Peano の自然数、変数は de Bruijn の番号（0 がいちばん内側）。
-- 構文解析器は移していない（テストの式は変換して書いた）
#use udep

"""

# ---- EvalML1
def ml1():
    s = header("EvalML1", "EvalML1.pl") + ARITH + """-- 値はタグのない union
v ::= nat | bool
e ::= int[nat] | bol[bool] | add[e, e] | sub[e, e] | mul[e, e] | less[e, e] | ife[e, e, e]

type eval[e, v]

---------------- eInt
eval[int[N], N]

---------------- eBool
eval[bol[B], B]

""" + if_rules("eval", "") + binop_rules("eval", "", "") + queries("EvalML1.pl", "eval", "")
    open(OUT + "ml1.mf", "w").write(s)

ENV_RULES = """---------------- eInt
eval[C, int[N], N]

---------------- eBool
eval[C, bol[B], B]

---------------- eVar1
eval[bind[C, V], var[z], V]

eval[C, var[N], V]
---------------- eVar2
eval[bind[C, W], var[s[N]], V]

eval[C, E1, V1]   eval[bind[C, V1], E2, V]
---------------- eLet
eval[C, let[E1, E2], V]

"""

FUN_RULES = """---------------- eFun
eval[C, fun[E], cls[C, E]]

eval[C, E1, cls[C2, E0]]   eval[C, E2, V2]   eval[bind[C2, V2], E0, V]
---------------- eApp
eval[C, app[E1, E2], V]

eval[bind[C, rcls[C, E1]], E2, V]
---------------- eLetRec
eval[C, letrec[E1, E2], V]

eval[C, E1, rcls[C2, E0]]   eval[C, E2, V2]   eval[bind[bind[C2, rcls[C2, E0]], V2], E0, V]
---------------- eAppRec
eval[C, app[E1, E2], V]

"""

E_BASE = "int[nat] | bol[bool] | add[e, e] | sub[e, e] | mul[e, e] | less[e, e] | ife[e, e, e] | var[nat] | let[e, e]"

def ml2():
    s = header("EvalML2", "EvalML2.pl") + ARITH + f"""v ::= nat | bool
-- 環境: 右端（bind の外側）が番号 0
env ::= empty | bind[env, v]
e ::= {E_BASE}

type eval[env, e, v]

""" + ENV_RULES + if_rules("eval", "C, ") + binop_rules("eval", "C, ", "") + queries("EvalML2.pl", "eval", "empty, ")
    open(OUT + "ml2.mf", "w").write(s)

def ml3():
    s = header("EvalML3", "EvalML3.pl") + ARITH + f"""-- 関数閉包 cls[環境, 本体]。再帰の閉包 rcls[環境, 本体]（本体の番号 0 が引数、1 が自分）
v ::= nat | bool | cls[env, e] | rcls[env, e]
env ::= empty | bind[env, v]
e ::= {E_BASE} | fun[e] | app[e, e] | letrec[e, e]

type eval[env, e, v]

""" + ENV_RULES + FUN_RULES + if_rules("eval", "C, ") + binop_rules("eval", "C, ", "") + queries("EvalML3.pl", "eval", "empty, ")
    open(OUT + "ml3.mf", "w").write(s)

LIST_RULES = """---------------- eNil
eval[C, enil, vnil]

eval[C, E1, V1]   eval[C, E2, V2]
---------------- eCons
eval[C, econs[E1, E2], vcons[V1, V2]]

"""

def ml4():
    s = header("EvalML4", "EvalML4.pl") + ARITH + f"""v ::= nat | bool | cls[env, e] | rcls[env, e] | vnil | vcons[v, v]
env ::= empty | bind[env, v]
-- match[e0, e2, e3] は match e0 with [] -> e2 | x :: y -> e3（e3 の番号 0 が y、1 が x）
e ::= {E_BASE} | fun[e] | app[e, e] | letrec[e, e] | enil | econs[e, e] | match[e, e, e]

type eval[env, e, v]

""" + ENV_RULES + FUN_RULES + LIST_RULES + """eval[C, E1, vnil]   eval[C, E2, V]
---------------- eMatchNil
eval[C, match[E1, E2, E3], V]

eval[C, E1, vcons[V1, V2]]   eval[bind[bind[C, V1], V2], E3, V]
---------------- eMatchCons
eval[C, match[E1, E2, E3], V]

""" + if_rules("eval", "C, ") + binop_rules("eval", "C, ", "") + queries("EvalML4.pl", "eval", "empty, ")
    open(OUT + "ml4.mf", "w").write(s)

def ml5():
    s = header("EvalML5", "EvalML5.pl") + ARITH + f"""v ::= nat | bool | cls[env, e] | rcls[env, e] | vnil | vcons[v, v]
env ::= empty | bind[env, v]
-- パターン。変数は左から順に環境に足す（最後の変数が番号 0）
pat ::= pvar | pnil | pwild | pcons[pat, pat]
clauses ::= clause1[pat, e] | clauses[pat, e, clauses]
e ::= {E_BASE} | fun[e] | app[e, e] | letrec[e, e] | enil | econs[e, e] | match[e, clauses]

type eval[env, e, v]

""" + ENV_RULES + FUN_RULES + LIST_RULES + """-- パターンが値に合い、環境を広げる
type matches[pat, v, env, env]

---------------- mVar
matches[pvar, V, C, bind[C, V]]

---------------- mNil
matches[pnil, vnil, C, C]

---------------- mWild
matches[pwild, V, C, C]

matches[P1, V1, C, C1]   matches[P2, V2, C1, C2]
---------------- mCons
matches[pcons[P1, P2], vcons[V1, V2], C, C2]

-- パターンが値に合わない
type notMatch[pat, v]

---------------- nmNilCons
notMatch[pnil, vcons[V1, V2]]

---------------- nmConsNil
notMatch[pcons[P1, P2], vnil]

notMatch[P1, V1]
---------------- nmConsL
notMatch[pcons[P1, P2], vcons[V1, V2]]

notMatch[P2, V2]
---------------- nmConsR
notMatch[pcons[P1, P2], vcons[V1, V2]]

eval[C, E0, V]   matches[P, V, C, C2]   eval[C2, E, V1]
---------------- eMatchM1
eval[C, match[E0, clause1[P, E]], V1]

eval[C, E0, V]   matches[P, V, C, C2]   eval[C2, E, V1]
---------------- eMatchM2
eval[C, match[E0, clauses[P, E, Cs]], V1]

eval[C, E0, V]   notMatch[P, V]   eval[C, match[E0, Cs], V1]
---------------- eMatchN
eval[C, match[E0, clauses[P, E, Cs]], V1]

""" + if_rules("eval", "C, ") + binop_rules("eval", "C, ", "") + queries("EvalML5.pl", "eval", "empty, ", ml5=True)
    open(OUT + "ml5.mf", "w").write(s)

def contml1():
    s = header("EvalContML1", "EvalContML1.pl") + ARITH + """v ::= nat | bool
e ::= int[nat] | bol[bool] | add[e, e] | sub[e, e] | mul[e, e] | less[e, e] | ife[e, e, e]
-- 継続の枠: fAddL[e] は {_ + e}、fAddR[v] は {v + _}
frame ::= fAddL[e] | fAddR[v] | fSubL[e] | fSubR[v] | fMulL[e] | fMulR[v] | fLtL[e] | fLtR[v] | fIf[e, e]
cont ::= ret | push[frame, cont]

-- e >> k evalto v
type evalK[e, cont, v]
-- v => k evalto v
type applyK[v, cont, v]

applyK[N, K, V]
---------------- kInt
evalK[int[N], K, V]

applyK[B, K, V]
---------------- kBool
evalK[bol[B], K, V]

---------------- kRet
applyK[V, ret, V]

evalK[E1, push[fIf[E2, E3], K], V]
---------------- kIf
evalK[ife[E1, E2, E3], K, V]

evalK[E2, K, V]
---------------- kIfT
applyK[tru, push[fIf[E2, E3], K], V]

evalK[E3, K, V]
---------------- kIfF
applyK[fls, push[fIf[E2, E3], K], V]

"""
    for op, jn, L, R, nm in [("add", "plus", "fAddL", "fAddR", "Plus"), ("sub", "minus", "fSubL", "fSubR", "Minus"), ("mul", "times", "fMulL", "fMulR", "Times"), ("less", "lessThan", "fLtL", "fLtR", "Lt")]:
        s += f"""evalK[E1, push[{L}[E2], K], V]
---------------- k{nm}
evalK[{op}[E1, E2], K, V]

evalK[E, push[{R}[V1], K], V2]
---------------- k{nm}L
applyK[V1, push[{L}[E], K], V2]

{jn}[I1, I2, I3]   applyK[I3, K, V]
---------------- k{nm}R
applyK[I2, push[{R}[I1], K], V]

"""
    s += queries("EvalContML1.pl", "evalK", "")
    open(OUT + "contml1.mf", "w").write(s)

def lazyml3():
    s = header("EvalLazyML3（EvalML3-Lazy と同じ）", "EvalLazyML3.pl") + ARITH + f"""v ::= nat | bool | cls[env, e] | rcls[env, e]
-- 環境に置けるのは、値か、まだ評価していない式（thunk）。タグのない union
storable ::= v | thunk[env, e]
env ::= empty | bind[env, storable]
e ::= {E_BASE} | fun[e] | app[e, e] | letrec[e, e]

type eval[env, e, storable]
-- 値になるまで評価する
type force[storable, v]

V : v
---------------- fVal
force[V, V]

eval[C, E, S]   force[S, V]
---------------- fThunk
force[thunk[C, E], V]

""" + ENV_RULES + """---------------- eFun
eval[C, fun[E], cls[C, E]]

eval[C, E1, S1]   force[S1, cls[C2, E0]]   eval[bind[C2, thunk[C, E2]], E0, V]
---------------- eApp
eval[C, app[E1, E2], V]

eval[bind[C, rcls[C, E1]], E2, V]
---------------- eLetRec
eval[C, letrec[E1, E2], V]

eval[C, E1, S1]   force[S1, rcls[C2, E0]]   eval[bind[bind[C2, rcls[C2, E0]], thunk[C, E2]], E0, V]
---------------- eAppRec
eval[C, app[E1, E2], V]

eval[C, E1, S1]   force[S1, tru]   eval[C, E2, V]
---------------- eIfT
eval[C, ife[E1, E2, E3], V]

eval[C, E1, S1]   force[S1, fls]   eval[C, E3, V]
---------------- eIfF
eval[C, ife[E1, E2, E3], V]

"""
    for op, jn, rn in [("add", "plus", "ePlus"), ("sub", "minus", "eMinus"), ("mul", "times", "eTimes"), ("less", "lessThan", "eLt")]:
        s += f"""eval[C, E1, S1]   force[S1, I1]   eval[C, E2, S2]   force[S2, I2]   {jn}[I1, I2, I3]
---------------- {rn}
eval[C, {op}[E1, E2], I3]

"""
    q = queries("EvalLazyML3.pl", "eval", "empty, ", force=True)
    s += q
    open(OUT + "lazyml3.mf", "w").write(s)

TY_COMMON = """ty ::= tint | tbool | tarr[ty, ty] | tlist[ty]
"""

def typing_rules(G="G", lookup=True):
    return f"""---------------- tInt
typing[G, int[N], tint]

---------------- tBool
typing[G, bol[B], tbool]

typing[G, E1, tbool]   typing[G, E2, T]   typing[G, E3, T]
---------------- tIf
typing[G, ife[E1, E2, E3], T]

typing[G, E1, tint]   typing[G, E2, tint]
---------------- tPlus
typing[G, add[E1, E2], tint]

typing[G, E1, tint]   typing[G, E2, tint]
---------------- tMinus
typing[G, sub[E1, E2], tint]

typing[G, E1, tint]   typing[G, E2, tint]
---------------- tTimes
typing[G, mul[E1, E2], tint]

typing[G, E1, tint]   typing[G, E2, tint]
---------------- tLt
typing[G, less[E1, E2], tbool]

typing[tbind[G, T1], E, T2]
---------------- tFun
typing[G, fun[E], tarr[T1, T2]]

typing[G, E1, tarr[T1, T2]]   typing[G, E2, T1]
---------------- tApp
typing[G, app[E1, E2], T2]

---------------- tNil
typing[G, enil, tlist[T]]

typing[G, E1, T]   typing[G, E2, tlist[T]]
---------------- tCons
typing[G, econs[E1, E2], tlist[T]]

typing[G, E1, tlist[T1]]   typing[G, E2, T]   typing[tbind[tbind[G, T1], tlist[T1]], E3, T]
---------------- tMatch
typing[G, match[E1, E2, E3], T]

"""

def typing_queries(fname):
    out = "-- 元のテスト。期待する型を入れた問い合わせ\n"
    for s, exp in tests(fname):
        out += f"-- {s}  : {exp}\n?- typing[tempty, {conv(s)}, {ty(exp)}]\n"
    return out

def typingml4():
    s = header("TypingML4", "TypingML4.pl") + "nat ::= z | s[nat]\nbool ::= tru | fls\n" + f"""e ::= {E_BASE} | fun[e] | app[e, e] | letrec[e, e] | enil | econs[e, e] | match[e, e, e]
""" + TY_COMMON + """tenv ::= tempty | tbind[tenv, ty]

type typing[tenv, e, ty]

---------------- tVar1
typing[tbind[G, T], var[z], T]

typing[G, var[N], T]
---------------- tVar2
typing[tbind[G, U], var[s[N]], T]

typing[G, E1, T1]   typing[tbind[G, T1], E2, T2]
---------------- tLet
typing[G, let[E1, E2], T2]

typing[tbind[tbind[G, tarr[T1, T2]], T1], E1, T2]   typing[tbind[G, tarr[T1, T2]], E2, T]
---------------- tLetRec
typing[G, letrec[E1, E2], T]

""" + typing_rules() + typing_queries("TypingML4.pl")
    open(OUT + "typingml4.mf", "w").write(s)

def polytypingml4():
    s = header("PolyTypingML4", "PolyTypingML4.pl") + "nat ::= z | s[nat]\nbool ::= tru | fls\n" + f"""e ::= {E_BASE} | fun[e] | app[e, e] | letrec[e, e] | enil | econs[e, e] | match[e, e, e] | fix[e]
""" + TY_COMMON + """tenv ::= tempty | tbind[tenv, ty]

-- let 多相は、元は copy_term（論理的でない）で一般化していた。ここでは、
-- let x = e1 in e2 を、e1 に型が付くことを確かめてから e2[e1/x] で型付けする（置換による let 多相）。
-- let rec f = fun x -> e1 in e2 は、e2[fix[e1]/f]。fix[e1] は内部の式で、再帰の関数そのもの（番号 0 が引数、1 が自分）

-- de Bruijn の番号の比較
type below[nat, nat]

---------------- bZero
below[z, s[N]]

below[N, M]
---------------- bSucc
below[s[N], s[M]]

type atLeast[nat, nat]

---------------- aZero
atLeast[N, z]

atLeast[N, M]
---------------- aSucc
atLeast[s[N], s[M]]

-- shift[c, e, e2]: 番号 c 以上の変数を 1 つずらす
type shift[nat, e, e]

below[N, K]
---------------- shVarLo
shift[K, var[N], var[N]]

atLeast[N, K]
---------------- shVarHi
shift[K, var[N], var[s[N]]]

---------------- shInt
shift[K, int[N], int[N]]

---------------- shBool
shift[K, bol[B], bol[B]]

---------------- shNil
shift[K, enil, enil]

"""
    two = [("add", "shAdd"), ("sub", "shSub"), ("mul", "shMul"), ("less", "shLess"), ("app", "shApp"), ("econs", "shCons")]
    for op, rn in two:
        s += f"""shift[K, A, A2]   shift[K, B, B2]
---------------- {rn}
shift[K, {op}[A, B], {op}[A2, B2]]

"""
    s += """shift[K, A, A2]   shift[K, B, B2]   shift[K, C, C2]
---------------- shIf
shift[K, ife[A, B, C], ife[A2, B2, C2]]

shift[K, A, A2]   shift[s[K], B, B2]
---------------- shLet
shift[K, let[A, B], let[A2, B2]]

shift[s[K], A, A2]
---------------- shFun
shift[K, fun[A], fun[A2]]

shift[s[s[K]], A, A2]
---------------- shFix
shift[K, fix[A], fix[A2]]

shift[s[s[K]], A, A2]   shift[s[K], B, B2]
---------------- shLetRec
shift[K, letrec[A, B], letrec[A2, B2]]

shift[K, A, A2]   shift[K, B, B2]   shift[s[s[K]], C, C2]
---------------- shMatch
shift[K, match[A, B, C], match[A2, B2, C2]]

-- subst[k, d, e, e2]: e の番号 k の変数を d にし、k より大きい番号を 1 つ減らす
type subst[nat, e, e, e]

below[N, K]
---------------- suVarLo
subst[K, D, var[N], var[N]]

---------------- suVarEq
subst[K, D, var[K], D]

atLeast[N, K]
---------------- suVarHi
subst[K, D, var[s[N]], var[N]]

---------------- suInt
subst[K, D, int[N], int[N]]

---------------- suBool
subst[K, D, bol[B], bol[B]]

---------------- suNil
subst[K, D, enil, enil]

"""
    for op, rn in [(o, "su" + r[2:]) for o, r in two]:
        s += f"""subst[K, D, A, A2]   subst[K, D, B, B2]
---------------- {rn}
subst[K, D, {op}[A, B], {op}[A2, B2]]

"""
    s += """subst[K, D, A, A2]   subst[K, D, B, B2]   subst[K, D, C, C2]
---------------- suIf
subst[K, D, ife[A, B, C], ife[A2, B2, C2]]

subst[K, D, A, A2]   shift[z, D, D1]   subst[s[K], D1, B, B2]
---------------- suLet
subst[K, D, let[A, B], let[A2, B2]]

shift[z, D, D1]   subst[s[K], D1, A, A2]
---------------- suFun
subst[K, D, fun[A], fun[A2]]

shift[z, D, D1]   shift[z, D1, D2]   subst[s[s[K]], D2, A, A2]
---------------- suFix
subst[K, D, fix[A], fix[A2]]

shift[z, D, D1]   shift[z, D1, D2]   subst[s[s[K]], D2, A, A2]   subst[s[K], D1, B, B2]
---------------- suLetRec
subst[K, D, letrec[A, B], letrec[A2, B2]]

subst[K, D, A, A2]   subst[K, D, B, B2]   shift[z, D, D1]   shift[z, D1, D2]   subst[s[s[K]], D2, C, C2]
---------------- suMatch
subst[K, D, match[A, B, C], match[A2, B2, C2]]

type typing[tenv, e, ty]

---------------- tVar1
typing[tbind[G, T], var[z], T]

typing[G, var[N], T]
---------------- tVar2
typing[tbind[G, U], var[s[N]], T]

typing[G, E1, T1]   subst[z, E1, E2, E3]   typing[G, E3, T]
---------------- tLet
typing[G, let[E1, E2], T]

typing[tbind[tbind[G, tarr[T1, T2]], T1], E1, T2]   subst[z, fix[E1], E2, E3]   typing[G, E3, T]
---------------- tLetRec
typing[G, letrec[E1, E2], T]

typing[tbind[tbind[G, tarr[T1, T2]], T1], E1, T2]
---------------- tFix
typing[G, fix[E1], tarr[T1, T2]]

""" + typing_rules() + typing_queries("PolyTypingML4.pl")
    open(OUT + "polytypingml4.mf", "w").write(s)

def ml4safety():
    ev = open(OUT + "ml4.mf").read()
    ev = ev[ev.index("nat ::= z"):ev.index("-- 元のテスト")]
    tyf = open(OUT + "typingml4.mf").read()
    tyf = tyf[tyf.index("ty ::= tint"):tyf.index("-- 元のテスト")]
    s = """-- CoPL の EvalML4 と TypingML4 の型の安全性: 型が付いて評価できれば、値はその型を持つ
-- 定義は ml4.mf と typingml4.mf と同じ（定義を共有する仕組みがないので写した）
#use udep

""" + ev + tyf + """-- 値と環境の型付け
type vtyping[v, ty]
type etyping[env, tenv]

N : nat
---------------- vInt
vtyping[N, tint]

B : bool
---------------- vBool
vtyping[B, tbool]

etyping[C, G]   typing[tbind[G, T1], E, T2]
---------------- vCls
vtyping[cls[C, E], tarr[T1, T2]]

etyping[C, G]   typing[tbind[tbind[G, tarr[T1, T2]], T1], E, T2]
---------------- vRcls
vtyping[rcls[C, E], tarr[T1, T2]]

---------------- vNil
vtyping[vnil, tlist[T]]

vtyping[V1, T]   vtyping[V2, tlist[T]]
---------------- vCons
vtyping[vcons[V1, V2], tlist[T]]

---------------- etEmpty
etyping[empty, tempty]

etyping[C, G]   vtyping[V, T]
---------------- etBind
etyping[bind[C, V], tbind[G, T]]

-- 値の型付けの逆転（本体の出力は変数にするので、補題にする）
invCls :: R : vtyping[cls[C, E], tarr[T1, T2]] -> G : tenv, etyping[C, G], typing[tbind[G, T1], E, T2]
invCls[vCls[Et, Ty], G, Et, Ty]

invRcls :: R : vtyping[rcls[C, E], tarr[T1, T2]] -> G : tenv, etyping[C, G], typing[tbind[tbind[G, tarr[T1, T2]], T1], E, T2]
invRcls[vRcls[Et, Ty], G, Et, Ty]

invCons :: R : vtyping[vcons[V1, V2], tlist[T]] -> vtyping[V1, T], vtyping[V2, tlist[T]]
invCons[vCons[A, B], A, B]

-- 型の安全性（評価の導出についての帰納法）
sound :: Ev : eval[C, E, V], Ty : typing[G, E, T], Et : etyping[C, G] -> vtyping[V, T]
sound[eInt, tInt, Et, vInt]
sound[eBool, tBool, Et, vBool]
sound[eVar1, tVar1, etBind[Et, VT], VT]
sound[eVar2[D], tVar2[Ty], etBind[Et, VT], R] :- sound[D, Ty, Et, R]
sound[eLet[D1, D2], tLet[T1, T2], Et, R] :- sound[D1, T1, Et, R1], sound[D2, T2, etBind[Et, R1], R]
sound[eLetRec[D], tLetRec[T1, T2], Et, R] :- sound[D, T2, etBind[Et, vRcls[Et, T1]], R]
sound[eFun, tFun[Ty], Et, vCls[Et, Ty]]
sound[eApp[D1, D2, D3], tApp[T1, T2], Et, R] :- sound[D1, T1, Et, R1], invCls[R1, G2, Et2, TyB], sound[D2, T2, Et, R2], sound[D3, TyB, etBind[Et2, R2], R]
sound[eAppRec[D1, D2, D3], tApp[T1, T2], Et, R] :- sound[D1, T1, Et, R1], invRcls[R1, G2, Et2, TyB], sound[D2, T2, Et, R2], sound[D3, TyB, etBind[etBind[Et2, R1], R2], R]
sound[eNil, tNil, Et, vNil]
sound[eCons[D1, D2], tCons[T1, T2], Et, vCons[R1, R2]] :- sound[D1, T1, Et, R1], sound[D2, T2, Et, R2]
sound[eMatchNil[D1, D2], tMatch[T1, T2, T3], Et, R] :- sound[D2, T2, Et, R]
sound[eMatchCons[D1, D3], tMatch[T1, T2, T3], Et, R] :- sound[D1, T1, Et, R1], invCons[R1, RA, RB], sound[D3, T3, etBind[etBind[Et, RA], RB], R]
sound[eIfT[D1, D2], tIf[T1, T2, T3], Et, R] :- sound[D2, T2, Et, R]
sound[eIfF[D1, D3], tIf[T1, T2, T3], Et, R] :- sound[D3, T3, Et, R]
sound[ePlus[D1, D2, P], tPlus[T1, T2], Et, vInt]
sound[eMinus[D1, D2, P], tMinus[T1, T2], Et, vInt]
sound[eTimes[D1, D2, P], tTimes[T1, T2], Et, vInt]
sound[eLt[D1, D2, P], tLt[T1, T2], Et, vBool]

-- 例: let double = fun x -> x + x in double 1
-- 判断の導出は、最後の引数に書けば名前で受け取れる
?- eval[empty, let[fun[add[var[z], var[z]]], app[var[z], int[s[z]]]], V, Ev], typing[tempty, let[fun[add[var[z], var[z]]], app[var[z], int[s[z]]]], T, Ty], sound[Ev, Ty, etEmpty, R]
"""
    open(OUT + "ml4safety.mf", "w").write(s)

def contequiv():
    ev = open(OUT + "ml1.mf").read()
    ev = ev[ev.index("nat ::= z"):ev.index("-- 元のテスト")]
    k = open(OUT + "contml1.mf").read()
    k = k[k.index("-- 継続の枠"):k.index("-- 元のテスト")]
    s = """-- CoPL の EvalML1 と EvalContML1 の関係: 直接の評価から、継続を使う評価が出る
-- 定義は ml1.mf と contml1.mf と同じ（写した）
#use udep

""" + ev + k + """-- eval[E, V] で、V を継続 K に渡すと W になるなら、E を継続 K で評価すると W になる
toK :: D : eval[E, V], A : applyK[V, K, W] -> evalK[E, K, W]
toK[eInt, A, kInt[A]]
toK[eBool, A, kBool[A]]
toK[ePlus[D1, D2, P], A, kPlus[X]] :- toK[D2, kPlusR[P, A], Y], toK[D1, kPlusL[Y], X]
toK[eMinus[D1, D2, P], A, kMinus[X]] :- toK[D2, kMinusR[P, A], Y], toK[D1, kMinusL[Y], X]
toK[eTimes[D1, D2, P], A, kTimes[X]] :- toK[D2, kTimesR[P, A], Y], toK[D1, kTimesL[Y], X]
toK[eLt[D1, D2, P], A, kLt[X]] :- toK[D2, kLtR[P, A], Y], toK[D1, kLtL[Y], X]
toK[(eIfT[D1, D2] : eval[ife[E1, E2, E3], V]), A, kIf[X]] :- toK[D2, A, Y], toK[D1, (kIfT[Y] : applyK[tru, push[fIf[E2, E3], K], W]), X]
toK[(eIfF[D1, D3] : eval[ife[E1, E2, E3], V]), A, kIf[X]] :- toK[D3, A, Y], toK[D1, (kIfF[Y] : applyK[fls, push[fIf[E2, E3], K], W]), X]

-- 継続が空なら、直接の評価と同じ値
toRet :: D : eval[E, V] -> evalK[E, ret, V]
toRet[D, X] :- toK[D, kRet, X]

-- 例: if 1 < 2 then 3 else 4
?- eval[ife[less[int[s[z]], int[s[s[z]]]], int[s[s[s[z]]]], int[s[s[s[s[z]]]]]], V, D], toRet[D, X]
"""
    open(OUT + "contequiv.mf", "w").write(s)

for f in [ml1, ml2, ml3, ml4, ml5, contml1, lazyml3, typingml4, polytypingml4, ml4safety, contequiv]:
    f()
print("ok")
