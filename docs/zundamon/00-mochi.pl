mochi(zunda).
mochi(anko).
mochi(kinako).

kotae(Zundamon, Metan, Tsumugi) :-
    mochi(Zundamon), mochi(Metan), mochi(Tsumugi),
    Zundamon \= Metan, Metan \= Tsumugi, Zundamon \= Tsumugi,
    Zundamon \= anko,
    Metan \= zunda,
    Metan \= anko.
