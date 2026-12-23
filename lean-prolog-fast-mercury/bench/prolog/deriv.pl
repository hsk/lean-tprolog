% Mosa Prolog の bench/deriv.pl（https://github.com/SilentMalachite/mosa-prolog 、Apache-2.0）から、述語だけを取り出したもの
% 変更: initialization、loop、bench、check、main を除き、測る問い合わせ q を足した
d(U + V, X, DU + DV) :- !, d(U, X, DU), d(V, X, DV).
d(U - V, X, DU - DV) :- !, d(U, X, DU), d(V, X, DV).
d(U * V, X, DU * V + U * DV) :- !, d(U, X, DU), d(V, X, DV).
d(U / V, X, (DU * V - U * DV) / V ^ 2) :- !, d(U, X, DU), d(V, X, DV).
d(U ^ N, X, DU * N * U ^ N1) :- !, integer(N), N1 is N - 1, d(U, X, DU).
d(-U, X, -DU) :- !, d(U, X, DU).
d(exp(U), X, exp(U) * DU) :- !, d(U, X, DU).
d(log(U), X, DU / U) :- !, d(U, X, DU).
d(X, X, 1) :- !.
d(_, _, 0).

ops8(D) :- d((x + 1) * ((x ^ 2 + 2) * (x ^ 3 + 3)), x, D).
divide10(D) :- d(((((((((x / x) / x) / x) / x) / x) / x) / x) / x) / x, x, D).
log10(D) :- d(log(log(log(log(log(log(log(log(log(log(x)))))))))), x, D).
times10(D) :- d(((((((((x * x) * x) * x) * x) * x) * x) * x) * x) * x, x, D).
q :- ops8(_), divide10(_), log10(_), times10(_).
