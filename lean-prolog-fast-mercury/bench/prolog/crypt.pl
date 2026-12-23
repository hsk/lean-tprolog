% Mosa Prolog の bench/crypt.pl（https://github.com/SilentMalachite/mosa-prolog 、Apache-2.0）から、述語だけを取り出したもの
% 変更: initialization、loop、bench、check、main を除き、測る問い合わせ q を足した
odd(1). odd(3). odd(5). odd(7). odd(9).
even(0). even(2). even(4). even(6). even(8).
lefteven(2). lefteven(4). lefteven(6). lefteven(8).

zero([]).
zero([0|L]) :- zero(L).

mult(Ds, D, Ps) :- mult(Ds, D, 0, Ps).
mult([A|As], D, Carry, [B|Bs]) :-
    X is A * D + Carry,
    B is X mod 10,
    NewCarry is X // 10,
    mult(As, D, NewCarry, Bs).
mult([], _, Carry, [C, Cend]) :-
    C is Carry mod 10,
    Cend is Carry // 10.

sum(As, Bs, Cs) :- sum(As, Bs, 0, Cs).
sum([A|As], [B|Bs], Carry, [C|Cs]) :- !,
    X is A + B + Carry,
    C is X mod 10,
    NewCarry is X // 10,
    sum(As, Bs, NewCarry, Cs).
sum([], Bs, 0, Bs) :- !.
sum(As, [], 0, As) :- !.
sum([], [B|Bs], Carry, [C|Cs]) :- !,
    X is B + Carry,
    C is X mod 10,
    NewCarry is X // 10,
    sum([], Bs, NewCarry, Cs).
sum([A|As], [], Carry, [C|Cs]) :- !,
    X is A + Carry,
    C is X mod 10,
    NewCarry is X // 10,
    sum([], As, NewCarry, Cs).
sum([], [], Carry, [Carry]).

crypt([A, B, C], [D, E], [F, G, H, I], [J, K, L], [M, N, O, P]) :-
    odd(A), even(B), even(C),
    even(E),
    mult([C, B, A], E, [I, H, G, F|X]),
    lefteven(F), odd(G), even(H), even(I), zero(X),
    lefteven(D),
    mult([C, B, A], D, [L, K, J|Y]),
    lefteven(J), odd(K), even(L), zero(Y),
    sum([I, H, G, F], [0, L, K, J], [P, O, N, M|Z]),
    odd(M), odd(N), even(O), even(P), zero(Z).
q :- crypt(_, _, _, _, _).
