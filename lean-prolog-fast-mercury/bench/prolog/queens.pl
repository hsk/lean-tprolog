% Mosa Prolog の bench/queens.pl（https://github.com/SilentMalachite/mosa-prolog 、Apache-2.0）から、述語だけを取り出したもの
% 変更: initialization、loop、bench、check、main を除き、測る問い合わせ q を足した
range(N, N, [N]) :- !.
range(I, N, [I|T]) :- I < N, I1 is I + 1, range(I1, N, T).

sel(X, [X|T], T).
sel(X, [H|T], [H|R]) :- sel(X, T, R).

attack(Q, Safe) :- attack(Q, 1, Safe).
attack(Q, D, [Q1|_]) :- Q =:= Q1 + D.
attack(Q, D, [Q1|_]) :- Q =:= Q1 - D.
attack(Q, D, [_|Qs]) :- D1 is D + 1, attack(Q, D1, Qs).

place([], Qs, Qs).
place(Unplaced, Safe, Qs) :-
    sel(Q, Unplaced, Rest),
    \+ attack(Q, Safe),
    place(Rest, [Q|Safe], Qs).

queens(N, Qs) :- range(1, N, Ns), place(Ns, [], Qs).
q :- queens(8, _).
