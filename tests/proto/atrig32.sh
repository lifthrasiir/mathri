#!/bin/sh
# Builds tests/proto/atrig32_test into build/proto and runs it: atrig32.sh [FUNC [N SEED]]...
# (no argument: every function). CORE_MATH names a CORE-MATH checkout (default ../core-math).
set -e
cd "$(dirname "$0")/../.."
CM=${CORE_MATH:-../core-math}/src/binary32
B=build/proto
mkdir -p $B
CC=${CC:-cc}
FL="-O2 -march=${MARCH:-x86-64-v3} -ffp-contract=off -fno-math-errno -frounding-math"
src="$CM/asin/asinf.c $CM/acos/acosf.c $CM/asinpi/asinpif.c $CM/acospi/acospif.c $CM/atan/atanf.c $CM/atanpi/atanpif.c $CM/atan2/atan2f.c $CM/atan2pi/atan2pif.c"
# the present functions, for the slow paths: built once
if [ ! -f $B/libmathri.a ] || [ -n "$(find c -newer $B/libmathri.a -print -quit)" ]; then
  rm -rf "${B:?}/o" "${B:?}/libmathri.a"; mkdir -p $B/o
  find c -name '*.c' | xargs -P "${NTHREADS:-4}" -I{} sh -c \
    'o=$(echo "$1" | tr / _); '"$CC $FL"' -DMATHRI_IMPLS -w -Wno-psabi -c -o '"$B"'/o/$o.o "$1"' _ {}
  ar rcs $B/libmathri.a $B/o/*.o
fi
$CC $FL -DCOUNT_SLOW -w -o $B/atrig32_test tests/proto/atrig32_test.c tests/proto/atrig32.c $src \
  $B/libmathri.a -lm -lpthread
if [ $# -gt 0 ]; then exec $B/atrig32_test "$@"; fi
for f in atanf atanpif asinf acosf asinpif acospif; do $B/atrig32_test $f || true; done
for f in atan2f atan2pif; do $B/atrig32_test $f 200000000 1 || true; done
