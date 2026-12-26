// 手書きの C。examples/gcd.mf と同じ計算
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
__attribute__((noinline)) static long gcd(long x, long y) {
  while (x != y) if (x < y) y -= x; else x -= y;
  return x;
}
int main(int argc, char **argv) {
  long n = atol(argv[1]), s = 0; volatile long a = 1000, b = 7;
  struct timespec p, q; clock_gettime(CLOCK_MONOTONIC, &p);
  for (long i = 0; i < n; i++) s += gcd(a, b);
  clock_gettime(CLOCK_MONOTONIC, &q);
  printf("%.1f ns  %ld\n", ((q.tv_sec - p.tv_sec) * 1e9 + (q.tv_nsec - p.tv_nsec)) / n, s / n);
}
