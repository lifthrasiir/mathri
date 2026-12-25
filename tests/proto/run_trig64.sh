#!/bin/bash
# Checks and times the prototypes of this directory (trig64.h) against the present `_cr` programs
# and CORE-MATH, on a machine with FMA.
#
#   tests/proto/run_trig64.sh OUTDIR check|bench [FUNCTION...]
#
# N (default 4000000) and NERR (200000): inputs per class, and those with MPFR's error.
# CORE_MATH (default ../core-math), CC (default cc), CPU (default -march=x86-64-v3 on x86).
set -e
R=$(cd "$(dirname "$0")/../.." && pwd); OUT=${1:?OUTDIR}; WHAT=${2:?check or bench}; shift 2
FNS=${*:-sin cos sinpi cospi tan tanpi}
CM=${CORE_MATH:-$R/../core-math}; CC=${CC:-cc}; J=${JOBS:-$(nproc)}
[ "$(uname -m)" = x86_64 ] && CPU=${CPU--march=x86-64-v3}
W="-std=c99 -ffp-contract=off -fno-math-errno -Wno-psabi"
mkdir -p "$OUT/o"
cd "$R/c"
{ for f in sin cos tan sinpi cospi tanpi; do echo impl/${f}_cr.c impl/${f}_in.c impl/${f}_p0.c; done
  echo shared/c64_*.c shared/fail.c table/*.c impl/{sin,cos,tan}_cr_acc.c; } | tr ' ' '\n' |
  xargs -P "$J" -I{} sh -c 'o="$1/o/$(echo {} | tr / _).o"; [ "$o" -nt {} ] || '"$CC -O3 $CPU $W -DMATHRI_IMPLS=1"' -c {} -o "$o"' _ "$OUT"
for f in sin cos tan sinpi cospi tanpi; do
  o=$OUT/o/cm_$f.o; [ -f "$o" ] || $CC -O3 $CPU -frounding-math -w -c "$CM/src/binary64/$f/$f.c" -o "$o"
done
cd "$R"
$CC -O3 $CPU -D_GNU_SOURCE ${W/c99/gnu99} -Wall -Wextra tests/proto/trig64_$WHAT.c "$OUT"/o/*.o -lmpfr -lgmp -lm -lpthread -o "$OUT/trig64_$WHAT"
if [ "$WHAT" = check ]; then
  s=0; for f in $FNS; do "$OUT/trig64_check" $f "${N:-4000000}" "${NERR:-200000}" "$J" || s=1; done; exit $s
fi
exec "$OUT/trig64_$WHAT" $FNS
