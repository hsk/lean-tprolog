% Mosa Prolog の bench/nrev.pl（https://github.com/SilentMalachite/mosa-prolog 、Apache-2.0）から、述語だけを取り出したもの
% 変更: initialization、loop、bench、check、main を除き、測る問い合わせ q を足した
app([], L, L).
app([H|T], L, [H|R]) :- app(T, L, R).

nrev([], []).
nrev([H|T], R) :- nrev(T, S), app(S, [H], R).

range(N, N, [N]) :- !.
range(I, N, [I|T]) :- I < N, I1 is I + 1, range(I1, N, T).
q :- range(1, 30, L), nrev(L, _).
