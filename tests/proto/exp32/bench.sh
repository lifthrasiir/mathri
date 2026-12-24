#!/bin/sh
# Build and run bench.c: CC (default clang), MARCH (default x86-64-v3), CORE_MATH. Arguments: repetitions.
set -e
cd "$(dirname "$0")"
cm=${CORE_MATH:-../../../../core-math}; out=$(realpath -m "${OUT:-../../../build/proto/exp32-bench}"); C=../../../c
cc=${CC:-clang}; fl="-O3 -march=${MARCH:-x86-64-v3} -std=gnu99 -ffp-contract=off -fno-math-errno"
mkdir -p "$out"
make -s -C $C -j4 CC="$cc" BUILD="$out/lib" CFLAGS="-O3 -march=${MARCH:-x86-64-v3}" >"$out/make.log" 2>&1
objs=
for f in expf exp2f exp10f expm1f exp2m1f exp10m1f sinhf coshf tanhf; do
  $cc -O3 -march=${MARCH:-x86-64-v3} -frounding-math -w -c "$cm/src/binary32/${f%f}/$f.c" -o "$out/cm_$f.o" &
  objs="$objs $out/cm_$f.o"
done
wait
$cc $fl -I$C -c proto.c -o "$out/proto.o"
$cc $fl -I$C bench.c "$out/proto.o" $objs "$out/lib/libmathri.a" -lm -o "$out/bench"
taskset -c 2 "$out/bench" "$@"
