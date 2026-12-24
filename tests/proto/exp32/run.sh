#!/bin/sh
# Check every prototype of exp32.h (or those named) against CORE-MATH: all inputs of the fast
# ranges, four rounding modes. CORE_MATH names a CORE-MATH checkout.
set -e
cd "$(dirname "$0")"
cm=${CORE_MATH:-../../../../core-math}; out=${OUT:-../../../build/proto/exp32}
mkdir -p "$out"
fs=${*:-expf exp2f exp10f expm1f exp2m1f exp10m1f sinhf coshf tanhf}
for f in $fs; do
  ${CC:-gcc} -O3 -march=native -ffp-contract=off -frounding-math -w -DF=$f check.c "$cm/src/binary32/${f%f}/$f.c" \
    -o "$out/check_$f" -lquadmath -lm -lpthread &
done
wait
for f in $fs; do "$out/check_$f" ${NTHREADS:-4} || true; done
