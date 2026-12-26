// 手書きの C。examples/game.mf と同じ計算（状態はその場で書き換える。敵はリストのまま）
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
typedef struct Foe { long x, y; struct Foe *next; } Foe;
typedef struct { long x, y, hp, score, seed; Foe *foes; } St;
static inline long toward(long x, long p) { return x < p ? x + 1 : x > p ? x - 1 : x; }
__attribute__((noinline)) static void play(long n, St *s) {
  for (; n > 0; n--) {
    s->seed = (s->seed * 75 + 74) % 65537;
    s->x += s->seed % 3 - 1;
    long hit = 0;
    for (Foe *f = s->foes; f; f = f->next) {
      f->x = toward(f->x, s->x); f->y = toward(f->y, s->y);
      hit += f->x == s->x && f->y == s->y;
    }
    s->hp -= hit; s->score++;
  }
}
int main(int argc, char **argv) {
  long n = atol(argv[1]); volatile long k = 1000; St s;
  struct timespec p, q; clock_gettime(CLOCK_MONOTONIC, &p);
  for (long i = 0; i < n; i++) {
    Foe f[4] = {{9, 9, f + 1}, {90, 5, f + 2}, {7, 80, f + 3}, {99, 99, 0}};
    s = (St){50, 50, 100, 0, 1, f}; play(k, &s);
  }
  clock_gettime(CLOCK_MONOTONIC, &q);
  printf("%.1f ns  %ld %ld %ld %ld %ld\n", ((q.tv_sec - p.tv_sec) * 1e9 + (q.tv_nsec - p.tv_nsec)) / n, s.x, s.y, s.hp, s.score, s.seed);
}
