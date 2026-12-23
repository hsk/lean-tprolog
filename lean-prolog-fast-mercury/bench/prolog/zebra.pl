% Mosa Prolog の bench/zebra.pl（https://github.com/SilentMalachite/mosa-prolog 、Apache-2.0）から、述語だけを取り出したもの
% 変更: initialization、loop、bench、check、main を除き、測る問い合わせ q を足した
houses([
    house(_, norwegian, _, _, _),
    house(_, _, _, _, _),
    house(_, _, _, milk, _),
    house(_, _, _, _, _),
    house(_, _, _, _, _)
]).

mem(X, [X|_]).
mem(X, [_|T]) :- mem(X, T).

right_of(A, B, [B, A|_]).
right_of(A, B, [_|Hs]) :- right_of(A, B, Hs).

next_to(A, B, [A, B|_]).
next_to(A, B, [B, A|_]).
next_to(A, B, [_|Hs]) :- next_to(A, B, Hs).

zebra(Hs) :-
    houses(Hs),
    mem(house(red, english, _, _, _), Hs),
    mem(house(green, _, _, coffee, _), Hs),
    mem(house(_, spanish, dog, _, _), Hs),
    mem(house(yellow, _, _, _, kools), Hs),
    mem(house(_, ukrainian, _, tea, _), Hs),
    right_of(house(green, _, _, _, _), house(ivory, _, _, _, _), Hs),
    mem(house(_, _, snails, _, winstons), Hs),
    next_to(house(_, _, _, _, chesterfield), house(_, _, fox, _, _), Hs),
    next_to(house(_, _, _, _, kools), house(_, _, horse, _, _), Hs),
    mem(house(_, _, _, orange_juice, lucky_strike), Hs),
    mem(house(_, japanese, _, _, parliament), Hs),
    next_to(house(_, norwegian, _, _, _), house(blue, _, _, _, _), Hs),
    mem(house(_, _, zebra, _, _), Hs),
    mem(house(_, _, _, water, _), Hs).
q :- zebra(_).
