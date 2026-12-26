// 手書きの C。examples/cpu.mf と同じ計算
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
typedef struct { long a, b, c, d, e, h, l, x, y, f, pc, t; } Cpu;
__attribute__((noinline)) static void run(long n, Cpu *s) {
  for (; n > 0; n--) switch (s->pc) {
    case 0: s->a = s->f = (s->a + 1) & 255; s->pc++; s->t += 4; break;
    case 1: s->b = s->f = (s->a + s->b) & 255; s->pc++; s->t += 4; break;
    case 2: s->c = s->f = (s->c + 255) & 255; s->pc++; s->t += 4; break;
    case 3: s->pc = 0; s->t += 12; break;
  }
}
int main(int argc, char **argv) {
  long n = atol(argv[1]); volatile long k = 1000; Cpu s;
  struct timespec p, q; clock_gettime(CLOCK_MONOTONIC, &p);
  for (long i = 0; i < n; i++) { s = (Cpu){0}; run(k, &s); }
  clock_gettime(CLOCK_MONOTONIC, &q);
  printf("%.1f ns  %ld %ld %ld %ld %ld %ld\n", ((q.tv_sec - p.tv_sec) * 1e9 + (q.tv_nsec - p.tv_nsec)) / n, s.a, s.b, s.c, s.f, s.pc, s.t);
}
