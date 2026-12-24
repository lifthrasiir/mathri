#!/bin/bash
# Builds the prototypes' accuracy test: OUTDIR/check_proto (atrig64.c, counting the second stage) and
# OUTDIR/check_lib (the library's _cr functions, same inputs), against CORE-MATH and MPFR; and
# OUTDIR/bench_atrig64, the timings of the three.
#   tests/proto/build.sh OUTDIR LIBMATHRI.a [CORE_MATH]     (CC, default clang)
set -e
R=$(cd "$(dirname "$0")/../.." && pwd); O=${1:?OUTDIR}; L=${2:?libmathri.a}; CM=${3:-$R/../core-math}; CC=${CC:-clang}
mkdir -p "$O/cm"
for f in asin acos asinpi acospi atan atanpi atan2 atan2pi; do
  [ -f "$O/cm/$f.o" ] || $CC -O3 -march=native -frounding-math -w -c "$CM/src/binary64/$f/$f.c" -o "$O/cm/$f.o" &
done; wait
F="-O3 -march=native -std=gnu99 -ffp-contract=off -fno-math-errno -Wno-psabi -Wno-invalid-feature-combination -I$R/c -I$R/tests"
$CC $F -DPROTO_COUNT "$R/tests/proto/atrig64.c" "$R/tests/proto/check_atrig64.c" "$O"/cm/*.o "$L" -lmpfr -lgmp -lm -lpthread -o "$O/check_proto" &
p1=$!
$CC $F -DLIB "$R/tests/proto/check_atrig64.c" "$O"/cm/*.o "$L" -lmpfr -lgmp -lm -lpthread -o "$O/check_lib"
$CC $F "$R/tests/proto/atrig64.c" "$R/tests/proto/bench_atrig64.c" "$O"/cm/*.o "$L" -lm -o "$O/bench_atrig64"
wait $p1
