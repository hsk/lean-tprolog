app([], L, L).
app([X|A], B, [X|C]) :- app(A, B, C).
