% 測る所。1 回分は、q のすべての答えを探し尽くすまで。CPU 時間で、1 回あたりの ns を出す。
% Trealla 3.10 の時計は 1 秒刻みなので、run.py が外から go と idle の壁時計の差を測る
% swipl -O run.pl の後に consult する（run.py が呼ぶ）
rep(_).
rep(N) :- N > 1, N1 is N - 1, rep(N1).
go(N) :- rep(N), q, fail.
go(_).
idle(N) :- rep(N), fail.
idle(_).
now(T) :- statistics(cputime, T).
bench(N) :-
    now(A), go(N), now(B), idle(N), now(C),
    Ns is ((B - A) - (C - B)) * 1.0e9 / N,
    write(Ns), nl.
