#!/bin/bash
# Build the checker and the benchmark of tests/proto/exp64.c: tests/proto/build_exp64.sh OUTDIR
# CC (default clang), ARCH (default -march=x86-64-v3 on x86), CORE_MATH (default ../core-math), JOBS (2).
set -euo pipefail
R=$(cd "$(dirname "$0")/../.." && pwd); OUT=${1:?usage: build_exp64.sh OUTDIR}; mkdir -p "$OUT/o"; OUT=$(cd "$OUT" && pwd)
CC=${CC:-clang}; CM=${CORE_MATH:-$R/../core-math}
if [[ $(uname -m) == x86_64 ]]; then ARCH=${ARCH--march=x86-64-v3}; else ARCH=${ARCH-}; fi
MF="-std=gnu11 -ffp-contract=off -fno-math-errno -Wno-psabi"
F="exp exp2 exp10 expm1 sinh cosh tanh"
{
  for f in $F; do
    for v in cr in; do echo "$R/c/impl/${f}_$v.c $OUT/o/m_${f}_$v.o -DMATHRI_IMPLS=1 $MF"; done
    echo "$CM/src/binary64/$f/$f.c $OUT/o/cm_$f.o -frounding-math"
  done
  for s in "$R"/c/shared/*.c; do echo "$s $OUT/o/s_$(basename "$s" .c).o $MF"; done
  for s in "$R"/c/table/*.c; do echo "$s $OUT/o/t_$(basename "$s" .c).o $MF"; done
} | while read -r src obj flags; do [[ $obj -nt $src ]] || echo "$src $obj $flags"; done |
  xargs -r -P "${JOBS:-2}" -L 1 bash -c 'src=$0; obj=$1; shift; '"$CC -O3 $ARCH"' "$@" -c "$src" -o "$obj"'
rm -f "$OUT/libx.a"; ar rcs "$OUT/libx.a" "$OUT"/o/*.o
for t in "check -DPROTO_STATS" "bench"; do
  read -r name def <<<"$t"
  $CC -O3 $ARCH $MF -DMATHRI_IMPLS=1 $def -I"$R/c" "$R/tests/proto/${name}_exp64.c" "$OUT/libx.a" -lmpfr -lgmp -lm -lpthread -o "$OUT/${name}_exp64"
done
