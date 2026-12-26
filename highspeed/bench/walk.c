// 手書きの C。examples/walk.mf と同じ計算（X = P の時は、元の 1 つ目の答えと同じく X - 1）
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
__attribute__((noinline)) static long walk(long n, long x, long p) {
  for (; n > 0; n--) if (x < p) x++; else x--;
  return x;
}
int main(int argc, char **argv) {
  long n = atol(argv[1]), s = 0; volatile long a = 1000, b = 0, c = 500;
  struct timespec p, q; clock_gettime(CLOCK_MONOTONIC, &p);
  for (long i = 0; i < n; i++) s += walk(a, b, c);
  clock_gettime(CLOCK_MONOTONIC, &q);
  printf("%.1f ns  %ld\n", ((q.tv_sec - p.tv_sec) * 1e9 + (q.tv_nsec - p.tv_nsec)) / n, s / n);
}
