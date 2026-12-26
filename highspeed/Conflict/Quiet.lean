/-!
# テストで動かす C を、静かに終わらせる
-/
namespace Conflict

/-- 誤った版は、循環した木をたどってスタックを使い切る。異常終了にせず、静かに終わらせる。
macOS では、落ちた時の届け先を親から引き継ぐので、VS Code の中で動かすと、VS Code の crashpad が大きな記録を作り続けて、
計算機ごと重くなった（2026-12-26）。届け先を外し、別のスタックでシグナルを受けて終わる。 -/
def quiet : String := "typedef uintptr_t W;
#ifdef __APPLE__
#include <mach/mach.h>
static void quiet_ports(void) { task_set_exception_ports(mach_task_self(), EXC_MASK_ALL & ~EXC_MASK_RESOURCE & ~EXC_MASK_GUARD, MACH_PORT_NULL, EXCEPTION_DEFAULT, THREAD_STATE_NONE); }
#else
static void quiet_ports(void) {}
#endif
static void on_fault(int s) { (void)s; _exit(3); }
static void quiet_stack(void) {
  static char alt[1 << 16];
  stack_t st = {0}; st.ss_sp = alt; st.ss_size = sizeof alt;
  sigaltstack(&st, 0);
  struct sigaction sa = {0}; sa.sa_handler = on_fault; sa.sa_flags = SA_ONSTACK;
  sigaction(SIGSEGV, &sa, 0); sigaction(SIGBUS, &sa, 0); sigaction(SIGTRAP, &sa, 0); sigaction(SIGILL, &sa, 0); sigaction(SIGABRT, &sa, 0);
}
"

/-- テスト用に、領域とスタックを 64 MB にし、落ちる時は静かに終わらせる。 -/
def small (c : String) : String := c.replace "malloc((size_t)1 << 32)" "malloc((size_t)1 << 26)" |>.replace "base + ((size_t)1 << 29)" "base + ((size_t)1 << 23)"
  |>.replace "stack_size = (size_t)1 << 30" "stack_size = (size_t)1 << 26"
  |>.replace "typedef uintptr_t W;" quiet |>.replace "static void *run(void *arg) {" "static void *run(void *arg) {\n  quiet_stack();"
  |>.replace "int main(int argc, char **argv) {" "int main(int argc, char **argv) {\n  quiet_ports();"

end Conflict
