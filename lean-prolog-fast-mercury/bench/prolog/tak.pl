% Mosa Prolog の bench/tak.pl（https://github.com/SilentMalachite/mosa-prolog 、Apache-2.0）から、述語だけを取り出したもの
% 変更: initialization、loop、bench、check、main を除き、測る問い合わせ q を足した
tak(X, Y, Z, A) :- X =< Y, !, Z = A.
tak(X, Y, Z, A) :-
    X1 is X - 1,
    Y1 is Y - 1,
    Z1 is Z - 1,
    tak(X1, Y, Z, A1),
    tak(Y1, Z, X, A2),
    tak(Z1, X, Y, A3),
    tak(A1, A2, A3, A).
q :- tak(17, 11, 6, _).
