// libuv の代わり。ブラウザでは非同期 I/O を使わないので、Lean のランタイム（io.cpp）が
// 使う分だけを、emscripten のファイルの関数で書く。エラーの番号（UV_E…）は build.py が作る。
#pragma once
#include <cstring>
#include <sys/stat.h>
#include "uv-errors.h"

struct uv_timespec_t { long tv_sec; long tv_nsec; };
struct uv_stat_t {
    unsigned long long st_mode, st_nlink, st_size;
    uv_timespec_t st_atim, st_mtim;
};
struct uv_fs_t { uv_stat_t statbuf; int result; const char * path; };

static inline const char * uv_strerror(int e) { return strerror(e < 0 ? -e : e); }
static inline void uv_fs_req_cleanup(uv_fs_t *) {}

static inline int uv_stub_stat(int ret, struct stat const & s, uv_fs_t * req) {
    if (ret != 0) return -errno;
    req->statbuf = { s.st_mode, s.st_nlink, (unsigned long long)s.st_size,
        { (long)s.st_atim.tv_sec, s.st_atim.tv_nsec }, { (long)s.st_mtim.tv_sec, s.st_mtim.tv_nsec } };
    return 0;
}
static inline int uv_fs_stat(void *, uv_fs_t * req, const char * p, void *) {
    struct stat s; int r = stat(p, &s); return uv_stub_stat(r, s, req);
}
static inline int uv_fs_lstat(void *, uv_fs_t * req, const char * p, void *) {
    struct stat s; int r = lstat(p, &s); return uv_stub_stat(r, s, req);
}

// ここから下は使っていない
static inline int uv_os_tmpdir(char *, size_t *) { return -ENOSYS; }
static inline int uv_fs_link(void *, uv_fs_t *, const char *, const char *, void *) { return -ENOSYS; }
static inline int uv_fs_unlink(void *, uv_fs_t *, const char *, void *) { return -ENOSYS; }
static inline int uv_fs_mkstemp(void *, uv_fs_t *, const char *, void *) { return -ENOSYS; }
static inline int uv_fs_mkdtemp(void *, uv_fs_t *, const char *, void *) { return -ENOSYS; }
