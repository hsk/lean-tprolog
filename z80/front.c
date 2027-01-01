/* z80: 入出力だけ。組み立てと逆アセンブルは、z80.mf と enc.mf から作った C（gen.c）がする。
   ここでするのは、文字を字句に分けること、字句を文字にすること、ファイルの読み書き、エラーの行を示すこと。 */
#include "gen.c"
#include <ctype.h>

static W id(const char *s, int ar) {            /* 名前の番号 */
  for (size_t i = 0; i < sizeof ARITY / sizeof *ARITY; i++)
    if (ARITY[i] == ar && !strcmp(NAMES[i], s)) return i;
  fprintf(stderr, "z80: 名前 %s/%d がありません\n", s, ar); exit(3);
}
static void *grow(void *p, size_t n, size_t *cap, size_t sz) {
  if (n < *cap) return p;
  *cap = *cap ? *cap * 2 : 1024;
  p = realloc(p, *cap * sz);
  if (!p) { fprintf(stderr, "z80: メモリが足りません\n"); exit(3); }
  return p;
}
static void die(const char *m) { fprintf(stderr, "z80: %s\n", m); exit(2); }

/* ■ 値を作る */
static W NIL, CONS, BYTE, WORD, K, OP, NUM, SYM, I0, I1, IDE, OPEN, SHUT, COMMA, COLON, PLUS, MINUS, DOLLAR, LEAF, DB;
static W byteT[256];
static W cell1(W f, W a) { W *p = ALLOC(1 + HDR); p[HDR] = a; return MKP(p, f); }
static W cell2(W f, W a, W b) { W *p = ALLOC(2 + HDR); p[HDR] = a; p[1 + HDR] = b; return MKP(p, f); }
static W wordW(unsigned v) { return cell2(WORD, byteT[v >> 8 & 255], byteT[v & 255]); }
static W symW(unsigned n) { return n ? cell1(n & 1 ? I1 : I0, symW(n >> 1)) : IDE; }
static W atom(const char *s) { return CON(id(s, 0)); }
static int digit(W x) { return (int)((I)x >> 2); }   /* 桁は機械の整数になる */
static int byteV(W b) { return digit(ARG(b, 0)) << 6 | digit(ARG(b, 1)) << 3 | digit(ARG(b, 2)); }
static unsigned wordV(W w) { return byteV(ARG(w, 0)) << 8 | byteV(ARG(w, 1)); }

/* 命令、レジスタ、指示の名前 */
static const char *KEYS[] = { "b","c","d","e","h","l","a","hl","ix","iy","bc","de","sp","nz","z","nc","po","pe","p","m","af","i","r",   /* ここまで 23 個がレジスタと条件 */
  "add","adc","sub","sbc","and","xor","or","cp","rlc","rrc","rl","rr","sla","sra","srl","bit","res","set",
  "nop","rlca","rrca","rla","rra","daa","cpl","scf","ccf","halt","ret","exx","di","ei","neg","retn","reti","rrd","rld",
  "ldi","cpi","ini","outi","ldd","cpd","ind","outd","ldir","cpir","inir","otir","lddr","cpdr","indr","otdr",
  "inc","dec","push","pop","jp","jr","djnz","call","rst","im","ld","ex","in","out","equ","org","db","dw","ds" };   /* 終わりの 5 個が指示 */
#define NKEYS (sizeof KEYS / sizeof *KEYS)
static W keyW[NKEYS], AFX;
static const char *ALIAS[][2] = { {"defb","db"}, {"byte","db"}, {"defm","db"}, {"defw","dw"}, {"word","dw"}, {"defs","ds"} };

static void setup(void) {
  init();
  NIL = atom("nil"); CONS = id("_·_", 2); BYTE = id("o", 3); WORD = id("w", 2); K = id("k", 1); OP = id("op", 1); NUM = id("num", 1);
  SYM = id("sym", 1); I0 = id("i0", 1); I1 = id("i1", 1); IDE = atom("e"); LEAF = atom("leaf"); DB = atom("db");
  OPEN = atom("open"); SHUT = atom("shut"); COMMA = atom("comma"); COLON = atom("colon");
  PLUS = atom("plus"); MINUS = atom("minus"); DOLLAR = atom("dollar");
  for (int v = 0; v < 256; v++) {
    W *p = ALLOC(3 + HDR); p[HDR] = INT(v >> 6); p[1 + HDR] = INT(v >> 3 & 7); p[2 + HDR] = INT(v & 7);
    byteT[v] = MKP(p, BYTE);
  }
  for (size_t i = 0; i < NKEYS; i++) keyW[i] = i < 23 ? cell1(K, atom(KEYS[i])) : i >= NKEYS - 5 ? atom(KEYS[i]) : cell1(OP, atom(KEYS[i]));
  AFX = cell1(K, atom("afx"));
}

/* ■ 字句 */
typedef struct { char *name; int def, use; W w; } Sy;
static Sy *sy; static size_t nsy, csy;
static unsigned *sh_; static size_t csh;
static unsigned hashS(const char *s) { unsigned h = 2166136261u; while (*s) h = (h ^ (unsigned char)*s++) * 16777619u; return h; }
static unsigned intern(const char *s) {
  if (2 * (nsy + 1) > csh) {
    csh = csh ? csh * 2 : 1024; free(sh_); sh_ = calloc(csh, sizeof *sh_);
    for (size_t i = 0; i < nsy; i++) { size_t h = hashS(sy[i].name) & (csh - 1); while (sh_[h]) h = (h + 1) & (csh - 1); sh_[h] = i + 1; }
  }
  size_t h = hashS(s) & (csh - 1);
  for (; sh_[h]; h = (h + 1) & (csh - 1)) if (!strcmp(sy[sh_[h] - 1].name, s)) return sh_[h] - 1;
  sy = grow(sy, nsy, &csy, sizeof *sy);
  sy[nsy] = (Sy){ strdup(s), 0, 0, cell1(SYM, symW(nsy)) };
  sh_[h] = ++nsy;
  return nsy - 1;
}
static const char *path;
static int errors;
static void err(int line, const char *m, const char *a) { fprintf(stderr, "%s:%d: %s%s\n", path, line, m, a); errors++; }

static W *tk; static size_t ntk, ctk;            /* 今の行の字句 */
static void push(W t) { tk = grow(tk, ntk, &ctk, sizeof *tk); tk[ntk++] = t; }
typedef struct { W t; int line; } Ln;            /* 字句の行と、元の行番号 */
static Ln *ln; static size_t nln, cln;
static void flush_line(int line) {
  if (!ntk) return;
  W l = NIL;
  while (ntk) l = cell2(CONS, tk[--ntk], l);
  ln = grow(ln, nln, &cln, sizeof *ln);
  ln[nln++] = (Ln){ l, line };
}
static int isid(int c) { return isalnum(c) || c == '_' || c == '.' || c == '@' || c == '?' || c >= 128; }
static int keyOf(const char *s) {
  char b[16]; size_t n = strlen(s);
  if (*s == '.') s++, n--;
  if (n >= sizeof b) return -1;
  for (size_t i = 0; i <= n; i++) b[i] = tolower((unsigned char)s[i]);
  for (size_t i = 0; i < sizeof ALIAS / sizeof *ALIAS; i++) if (!strcmp(b, ALIAS[i][0])) strcpy(b, ALIAS[i][1]);
  for (size_t i = 0; i < NKEYS; i++) if (!strcmp(b, KEYS[i])) return i;
  return -1;
}
/* 数: 10、0x1F、$1F、#1F、1Fh、0b101、%101。読めなければ -1 */
static long number(const char *s) {
  size_t n = strlen(s); int base = 10; char b[64];
  if (n >= sizeof b) return -1;
  strcpy(b, s); char *p = b;
  if (*p == '$' || *p == '#') base = 16, p++;
  else if (*p == '%') base = 2, p++;
  else if (p[0] == '0' && (p[1] | 32) == 'x') base = 16, p += 2;
  else if ((b[n - 1] | 32) == 'h') base = 16, b[n - 1] = 0;
  else if (p[0] == '0' && (p[1] | 32) == 'b') base = 2, p += 2;
  if (!*p) return -1;
  char *e; long v = strtol(p, &e, base);
  return *e || v > 65535 ? -1 : v;
}
static void lex(char *s, int line) {
  char *s0 = s, *word = NULL; char b[256];
  int colon_ok = 1;
  while (*s && *s != ';') {
    int c = (unsigned char)*s;
    if (isspace(c)) { s++; continue; }
    if (isid(c) && !isdigit(c)) {
      char *w = s; size_t n = 0;
      while (isid((unsigned char)*s)) { if (n < sizeof b - 1) b[n++] = *s; s++; }
      b[n] = 0;
      if (!strcasecmp(b, "af") && *s == '\'') { s++; push(AFX); continue; }
      int k = keyOf(b);
      if (k >= 0) {
        if (*s == ':') { err(line, "命令やレジスタの名前はラベルにできません: ", b); ntk = 0; return; }
        push(keyW[k]); colon_ok = 0; continue;
      }
      unsigned i = intern(b);
      if (colon_ok && ntk == 0) {                /* 行の先頭の名前: ラベルか equ */
        char *q = s; while (isspace((unsigned char)*q)) q++;
        int col = *q == ':'; if (col) { q++; while (isspace((unsigned char)*q)) q++; }
        int eq = (!strncasecmp(q, "equ", 3) && !isid((unsigned char)q[3])) || (!strncasecmp(q, ".equ", 4) && !isid((unsigned char)q[4]));
        if (col || eq || w == s0) {
          if (sy[i].def) { err(line, "同じ名前を 2 度定義しています: ", b); return; }
          sy[i].def = line; push(sy[i].w);
          if (!eq) { push(COLON); flush_line(line); }
          s = q; continue;
        }
      }
      colon_ok = 0;
      if (!sy[i].use) sy[i].use = line;
      push(sy[i].w); continue;
    }
    colon_ok = 0;
    if (isdigit(c) || ((c == '$' || c == '#') && isxdigit((unsigned char)s[1])) || (c == '%' && (s[1] == '0' || s[1] == '1'))) {
      size_t n = 0; b[n++] = *s++;
      while (isalnum((unsigned char)*s)) { if (n < sizeof b - 1) b[n++] = *s; s++; }
      b[n] = 0;
      long v = number(b);
      if (v < 0) { err(line, "数が読めません（0〜65535）: ", b); ntk = 0; return; }
      push(cell1(NUM, wordW(v))); continue;
    }
    if (c == '"' || c == '\'') {
      char *q = strchr(s + 1, c);
      if (!q || q == s + 1) { err(line, "文字列が読めません", ""); ntk = 0; return; }
      for (s++; s < q; s++) { push(cell1(NUM, wordW((unsigned char)*s))); if (s + 1 < q) push(COMMA); }
      s++; continue;
    }
    W t = c == '(' ? OPEN : c == ')' ? SHUT : c == ',' ? COMMA : c == '+' ? PLUS : c == '-' ? MINUS : c == '$' ? DOLLAR : 0;
    if (!t) { err(line, "読めない文字があります: ", (char[]){ c, 0 }); ntk = 0; return; }
    push(t); s++;
  }
  flush_line(line);
}

/* ■ 規則を呼ぶ。戻り値は、答えがあったか */
static int call(int (*q)(W *), W *res) {
  if (setjmp(jb)) { fprintf(stderr, "z80: 大きすぎます（%s）\n", why); exit(3); }
  q(res);
  return nans > 0;
}

static char *slurp(const char *p, size_t *n) {
  FILE *f = strcmp(p, "-") ? fopen(p, "rb") : stdin;
  if (!f) { perror(p); exit(2); }
  char *b = NULL; size_t cap = 0; *n = 0;
  for (;;) {
    b = grow(b, *n + 65536, &cap, 1);
    if (cap < *n + 65537) continue;
    size_t k = fread(b + *n, 1, 65536, f);
    if (!k) break;
    *n += k;
  }
  b[*n] = 0;
  if (f != stdin) fclose(f);
  return b;
}

/* 失敗した行を探す */
static void diagnose(void) {
  W P = wordW(0), M = LEAF; W res[4];
  W *ps = malloc(nln * sizeof(W)), *bs = malloc(nln * sizeof(W));
  for (size_t i = 0; i < nln; i++) {
    INPUT[0] = P; INPUT[1] = M; INPUT[2] = ln[i].t;
    if (!call(q2, res)) { err(ln[i].line, "この行は組み立てられません（書き方、範囲、equ と org と ds の前方参照）", ""); return; }
    ps[i] = P; bs[i] = res[2]; P = res[0]; M = res[1];
  }
  for (size_t i = 0; i < nln; i++) {
    INPUT[0] = M; INPUT[1] = ps[i]; INPUT[2] = bs[i];
    if (!call(q3, res)) err(ln[i].line, "式の値が入りません（1 バイトの値、相対ジャンプの距離）", "");
  }
  if (!errors) { fprintf(stderr, "%s: 組み立てられません（行は分かりません）\n", path); errors++; }
}

static int assemble(const char *in, const char *out, int list) {
  size_t n; char *b = slurp(path = in, &n);
  int line = 0;
  for (char *p = b; *p; ) {
    char *e = strchr(p, '\n'); char *next = e ? e + 1 : p + strlen(p);
    if (e) *e = 0;
    lex(p, ++line); p = next;
  }
  for (size_t i = 0; i < nsy; i++) if (!sy[i].def) err(sy[i].use, "名前が定義されていません: ", sy[i].name);
  if (errors) return 1;
  W l = NIL, res[4];
  for (size_t i = nln; i-- > 0; ) l = cell2(CONS, ln[i].t, l);
  INPUT[0] = l;
  if (!call(q0, res)) { diagnose(); return 1; }
  static unsigned char mem[65536];
  unsigned lo = 65536, hi = 0; size_t i = 0;
  for (W o = res[0]; o != NIL; o = ARG(o, 1), i++) {
    W s = ARG(o, 0), c = ARG(s, 1); unsigned a = wordV(ARG(s, 0));
    if (c == NIL) continue;
    if (list) printf("%04X ", a);
    if (a < lo) lo = a;
    for (int k = 0; c != NIL; c = ARG(c, 1), k++) {
      if (a > 65535) { err(ln[i].line, "番地が 65535 を超えました", ""); return 1; }
      mem[a++] = byteV(ARG(c, 0));
      if (list) printf(" %02X", mem[a - 1]);
    }
    if (a > hi) hi = a;
    if (list) printf("\t; %d 行目\n", ln[i].line);
  }
  if (out) {
    FILE *f = strcmp(out, "-") ? fopen(out, "wb") : stdout;
    if (!f) { perror(out); return 2; }
    if (hi > lo && fwrite(mem + lo, 1, hi - lo, f) != hi - lo) { perror(out); return 2; }
    if (f != stdout && fclose(f)) { perror(out); return 2; }
  }
  return 0;
}

/* ■ 字句を文字にする */
static void hex(char **p, unsigned v) { *p += sprintf(*p, v < 10 ? "%u" : v < 256 ? "0x%02X" : "0x%04X", v); }
static int disassemble(const char *in, unsigned org, int plain) {
  size_t n; unsigned char *b = (unsigned char *)slurp(path = in, &n);
  if (org + n > 65536) die("番地が 65535 を超えます");
  W l = NIL, res[4];
  for (size_t i = n; i-- > 0; ) l = cell2(CONS, byteT[b[i]], l);
  INPUT[0] = wordW(org); INPUT[1] = l;
  if (!call(q1, res)) die("逆アセンブルできません");
  /* 一覧のバイト列をつなぐと入力に戻ることは、定理にしていないので、ここで毎回確かめる */
  size_t at = 0;
  for (W o = res[0]; o != NIL; o = ARG(o, 1))
    for (W c = ARG(ARG(o, 0), 1); c != NIL; c = ARG(c, 1), at++)
      if (at >= n || byteV(ARG(c, 0)) != b[at]) die("内部の誤り: 一覧のバイト列が入力と違います");
  if (at != n) die("内部の誤り: 一覧のバイト列が入力と違います");
  printf("    org 0x%04X\n", org);
  for (W o = res[0]; o != NIL; o = ARG(o, 1)) {
    W d = ARG(o, 0); char s[128], *p = s; int first = 1;
    for (W t = ARG(d, 2); t != NIL; t = ARG(t, 1), first = 0) {
      W x = ARG(t, 0);
      if (x == DB) p += sprintf(p, "db");
      else if (!ISPTR(x)) *p++ = x == OPEN ? '(' : x == SHUT ? ')' : x == COMMA ? ',' : x == PLUS ? '+' : x == MINUS ? '-' : '$';
      else if (TAG(x) == NUM) hex(&p, wordV(ARG(x, 0)));
      else { const char *k = NAMES[ARG(x, 0) >> 2]; p += sprintf(p, "%s", strcmp(k, "afx") ? k : "af'"); }
      if (first && ARG(t, 1) != NIL) *p++ = ' ';
    }
    *p = 0;
    if (plain) { printf("    %s\n", s); continue; }
    printf("    %-20s; %04X ", s, wordV(ARG(d, 0)));
    for (W c = ARG(d, 1); c != NIL; c = ARG(c, 1)) printf(" %02X", byteV(ARG(c, 0)));
    printf("\n");
  }
  return 0;
}

static int ac; static char **av; static int status;
static int usage(void) {
  fprintf(stderr, "使い方: z80 asm 入力.asm [-o 出力.bin] [-l]\n        z80 dis 入力.bin [--org 番地] [--plain]\n");
  return 2;
}
static int cli(void) {
  const char *in = NULL, *out = NULL; int list = 0, plain = 0; long org = 0;
  if (ac < 3) return usage();
  int a = !strcmp(av[1], "asm");
  if (!a && strcmp(av[1], "dis")) return usage();
  for (int i = 2; i < ac; i++) {
    if (a && !strcmp(av[i], "-o") && i + 1 < ac) out = av[++i];
    else if (a && !strcmp(av[i], "-l")) list = 1;
    else if (!a && !strcmp(av[i], "--plain")) plain = 1;
    else if (!a && !strcmp(av[i], "--org") && i + 1 < ac) { if ((org = number(av[++i])) < 0) die("番地が読めません"); }
    else if (!in && (av[i][0] != '-' || !av[i][1])) in = av[i];
    else return usage();
  }
  if (!in) return usage();
  return a ? assemble(in, out, list || !out) : disassemble(in, org, plain);
}
static size_t stack_size = (size_t)1 << 30;
static void *run(void *arg) {
  (void)arg;
  W *base = malloc((size_t)1 << 32);
  if (!base) die("メモリが足りません");
  hp = base; hend = base + ((size_t)1 << 29);
  stack_lo = stack_lo0 = (char *)__builtin_frame_address(0) - stack_size + ((size_t)1 << 20);
  setup();
  status = cli();
  return NULL;
}
int main(int argc, char **argv) {
  ac = argc; av = argv;
  pthread_attr_t a; pthread_t t;
  pthread_attr_init(&a);
  pthread_attr_setstacksize(&a, stack_size);
  if (pthread_create(&t, &a, run, NULL)) die("スレッドを作れません");
  pthread_join(t, NULL);
  if (fflush(stdout)) { perror("z80"); return 2; }
  return status;
}
