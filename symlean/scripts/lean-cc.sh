#!/usr/bin/env bash
set -euo pipefail
TC436="${LEAN_SYSROOT_436:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}"
TC433="${LEAN_LLVM_433:-$HOME/.elan/toolchains/leanprover--lean4---v4.33.1}"

is_compile_only=0
for arg in "$@"; do
  if [[ "$arg" == "-c" || "$arg" == "-E" || "$arg" == "-S" ]]; then
    is_compile_only=1
    break
  fi
done

if [[ "$is_compile_only" -eq 1 ]]; then
  exec "$TC433/bin/clang" \
    --sysroot "$TC436" \
    -nostdinc \
    -isystem "$TC436/include" \
    -isystem "$TC436/include/clang" \
    -B "$TC433/bin" \
    -Wno-unused-command-line-argument \
    "$@"
else
  exec "$TC433/bin/clang" \
    --sysroot "$TC436" \
    -nostdinc \
    -isystem "$TC436/include" \
    -isystem "$TC436/include/clang" \
    -B "$TC433/bin" \
    -fuse-ld=lld \
    -L "$TC436/lib" \
    -L "$TC436/lib/glibc" \
    -Wno-unused-command-line-argument \
    "$@" \
    -lc -lc_nonshared \
    -Wl,--as-needed -l:ld.so -Wl,--no-as-needed \
    -lpthread_nonshared \
    -Wl,--as-needed -Wl,-Bstatic -lgmp -lunwind -luv -lssl -lcrypto -Wl,-Bdynamic -Wl,--no-as-needed
fi
