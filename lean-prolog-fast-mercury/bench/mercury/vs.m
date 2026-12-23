% nrev、queens、tak、deriv、crypt の Mercury 版（型とモードを付け、同じ手順で書いたもの）。
% zebra は、決まっていない変数の残る項を埋めていくので、Mercury ではそのままは書けない。
:- module vs.
:- interface.
:- import_module io.
:- pred main(io::di, io::uo) is cc_multi.
:- implementation.
:- import_module benchmarking, int, list, string.

:- pred app(list(T)::in, list(T)::in, list(T)::out) is det.
app([], L, L).
app([H | T], L, [H | R]) :- app(T, L, R).

:- pred nrev(list(T)::in, list(T)::out) is det.
nrev([], []).
nrev([H | T], R) :- nrev(T, S), app(S, [H], R).

:- pred range(int::in, int::in, list(int)::out) is semidet.
range(I, N, L) :- ( if I = N then L = [N] else I < N, range(I + 1, N, T), L = [I | T] ).

:- pred sel(T::out, list(T)::in, list(T)::out) is nondet.
sel(X, [X | T], T).
sel(X, [H | T], [H | R]) :- sel(X, T, R).

:- pred attack(int::in, int::in, list(int)::in) is semidet.
attack(Q, D, [Q1 | Qs]) :- ( Q = Q1 + D ; Q = Q1 - D ; attack(Q, D + 1, Qs) ).

:- pred place(list(int)::in, list(int)::in, list(int)::out) is nondet.
place([], Qs, Qs).
place(U, Safe, Qs) :- U = [_ | _], sel(Q, U, Rest), not attack(Q, 1, Safe), place(Rest, [Q | Safe], Qs).

:- pred queens(int::in, list(int)::out) is nondet.
queens(N, Qs) :- range(1, N, Ns), place(Ns, [], Qs).

:- pred tak(int::in, int::in, int::in, int::out) is det.
tak(X, Y, Z, A) :-
    ( if X =< Y then A = Z
    else tak(X - 1, Y, Z, A1), tak(Y - 1, Z, X, A2), tak(Z - 1, X, Y, A3), tak(A1, A2, A3, A) ).

:- type e ---> x ; n(int) ; e + e ; e - e ; e * e ; e / e ; pw(e, e) ; -(e) ; exp(e) ; log(e).
:- pred d(e::in, e::in, e::out) is semidet.
d(E, X, D) :-
    ( if E = U + V then d(U, X, DU), d(V, X, DV), D = DU + DV
    else if E = U - V then d(U, X, DU), d(V, X, DV), D = DU - DV
    else if E = U * V then d(U, X, DU), d(V, X, DV), D = DU * V + U * DV
    else if E = U / V then d(U, X, DU), d(V, X, DV), D = (DU * V - U * DV) / pw(V, n(2))
    else if E = pw(U, N) then N = n(I), d(U, X, DU), D = DU * N * pw(U, n(I - 1))
    else if E = -(U) then d(U, X, DU), D = -(DU)
    else if E = exp(U) then d(U, X, DU), D = exp(U) * DU
    else if E = log(U) then d(U, X, DU), D = DU / U
    else if E = X then D = n(1)
    else D = n(0) ).

:- type four ---> four(e, e, e, e).
:- pred deriv(e::in, four::out) is semidet.
deriv(X, four(A, B, C, D)) :-
    d((X + n(1)) * ((pw(X, n(2)) + n(2)) * (pw(X, n(3)) + n(3))), X, A),
    d(((((((((X / X) / X) / X) / X) / X) / X) / X) / X) / X, X, B),
    d(log(log(log(log(log(log(log(log(log(log(X)))))))))), X, C),
    d(((((((((X * X) * X) * X) * X) * X) * X) * X) * X) * X, X, D).

:- pred od(int). :- mode od(in) is semidet. :- mode od(out) is multi.
od(1). od(3). od(5). od(7). od(9).
:- pred ev(int). :- mode ev(in) is semidet. :- mode ev(out) is multi.
ev(0). ev(2). ev(4). ev(6). ev(8).
:- pred lev(int). :- mode lev(in) is semidet. :- mode lev(out) is multi.
lev(2). lev(4). lev(6). lev(8).
:- pred zero(list(int)::in) is semidet.
zero([]).
zero([0 | L]) :- zero(L).

:- pred mult(list(int)::in, int::in, int::in, list(int)::out) is det.
mult([A | As], D, Carry, [B | Bs]) :- X = A * D + Carry, B = X mod 10, mult(As, D, X // 10, Bs).
mult([], _, Carry, [Carry mod 10, Carry // 10]).

:- pred sum(list(int)::in, list(int)::in, int::in, list(int)::out) is det.
sum([A | As], [B | Bs], Carry, [X mod 10 | Cs]) :- X = A + B + Carry, sum(As, Bs, X // 10, Cs).
sum([], [], Carry, L) :- ( if Carry = 0 then L = [] else L = [Carry] ).
sum([], Bs @ [B | Bt], Carry, L) :-
    ( if Carry = 0 then L = Bs else X = B + Carry, sum([], Bt, X // 10, Cs), L = [X mod 10 | Cs] ).
sum(As @ [A | At], [], Carry, L) :-
    ( if Carry = 0 then L = As else X = A + Carry, sum([], At, X // 10, Cs), L = [X mod 10 | Cs] ).

:- type cr ---> cr(list(int), list(int), list(int), list(int), list(int)).
:- pred crypt(int::in, cr::out) is nondet.
crypt(_, cr([A, B, C], [D, E], [F, G, H, I], [J, K, L], [M, N, O, P])) :-
    od(A), ev(B), ev(C), ev(E),
    mult([C, B, A], E, 0, [I, H, G, F | X]),
    lev(F), od(G), ev(H), ev(I), zero(X),
    lev(D),
    mult([C, B, A], D, 0, [L, K, J | Y]),
    lev(J), od(K), ev(L), zero(Y),
    sum([I, H, G, F], [0, L, K, J], 0, [P, O, N, M | Z]),
    od(M), od(N), ev(O), ev(P), zero(Z).

:- pred qnrev(int::in, list(int)::out) is det.
qnrev(N, R) :- ( if range(1, N, L) then nrev(L, R) else R = [] ).
:- pred qtak(int::in, int::out) is det.
qtak(X, A) :- tak(X, 11, 6, A).
:- pred qderiv(e::in, list(four)::out) is det.
qderiv(X, R) :- ( if deriv(X, D) then R = [D] else R = [] ).

:- pred report(string::in, int::in, int::in, string::in, io::di, io::uo) is det.
report(Name, Ms, Reps, S, !IO) :-
    io.format("%s %d %s\n", [s(Name), i(Ms * 1000000 / Reps), s(S)], !IO).

main(!IO) :-
    benchmark_det(qnrev, 30, L, 200000, T1), report("nrev", T1, 200000, string.string(L), !IO),
    benchmark_nondet(queens, 8, C2, 300, T2), report("queens", T2, 300, string.string(C2), !IO),
    benchmark_det(qtak, 17, A3, 4000, T3), report("tak", T3, 4000, string.string(A3), !IO),
    benchmark_det(qderiv, x, D4, 200000, T4), report("deriv", T4, 200000, string.string(list.length(D4) : int), !IO),
    benchmark_nondet(crypt, 0, C5, 4000, T5), report("crypt", T5, 4000, string.string(C5), !IO).
