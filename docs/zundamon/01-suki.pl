suki(zundamon, zunda).
suki(metan, anko).
suki(tsumugi, kinako).
suki(tsumugi, zunda).

nakama(A, B) :- suki(A, M), suki(B, M).

nakama2(A, B) :- suki(A, M), suki(B, M), A \= B.
