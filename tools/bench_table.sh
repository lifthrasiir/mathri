#!/bin/zsh
# The timings of README.md and docs/: tests/bench_table.c in every build, as published.
#
#   tools/bench_table.sh OUTDIR [FILTER [CONFIG...]]
#
# CONFIG is fma-RN, fma-RD, fma-RU, fma-RZ, nofma-RN, nofma-RD, nofma-RU or nofma-RZ (default: all
# eight). Builds the library from c/ (MATHRI_C=DIR: from DIR) with -O3 -DMATHRI_IMPLS=1, once with
# FMA and once with -DMATHRI_NO_FMA, and bench_table for each config (-DMATHRI_BENCH_RM=FE_* and
# -frounding-math in the directed modes), then runs every config once, all of them again in the same
# order (RUNS=2 times in all), and writes OUTDIR/merged.tsv: `name config latency throughput`, core
# cycles, the minimum over the runs. FILTER (bench_table's argument) times only the programs whose
# names contain it; "" for all. OUTDIR/progress.log tells which run is going; the raw runs are kept
# as OUTDIR/<config>.run<i>.txt (ns latency, ns throughput, cycles latency, cycles throughput); the libraries
# and binaries are deleted at the end unless KEEP=1. CC (default cc) is the compiler of both,
# XCFLAGS more flags of both (e.g. -mcpu=apple-m1 on Linux, the tuning of macOS' Clang); JOBS limits
# make -j (e.g. JOBS=3 in a VM whose memory an unlimited -j exhausts).
# CORE_MATH=DIR (a CORE-MATH checkout; none by default) adds the rows cr_<f> of its binary32 and binary64
# functions that the bench has inputs for, built as CORE-MATH's perf.sh does (-O3 -frounding-math, with CC
# and XCFLAGS) into OUTDIR/lib-cm.
set -e
R=${0:A:h:h}
C=${MATHRI_C:-$R/c}; C=${C:A}
OUT=${1:?usage: tools/bench_table.sh OUTDIR [FILTER [CONFIG...]]}; OUT=${OUT:A}
FILT=${2:-}
CONFIGS=(${@:3}); (( ${#CONFIGS} )) || CONFIGS=(fma-RN fma-RD fma-RU fma-RZ nofma-RN nofma-RD nofma-RU nofma-RZ)
RUNS=${RUNS:-2}
CC=${CC:-cc}
mkdir -p $OUT
typeset -A RM; RM=(RN "" RD FE_DOWNWARD RU FE_UPWARD RZ FE_TOWARDZERO)
for f in fma nofma; do
  if [[ " ${CONFIGS[*]} " == *" $f-"* ]]; then
    extra=(); [[ $f == nofma ]] && extra=(-DMATHRI_NO_FMA)
    make -s -C $C -j${JOBS:-} CC=$CC BUILD=$OUT/lib-$f CFLAGS="-O3 -DMATHRI_IMPLS=1 $extra ${=XCFLAGS:-}" >$OUT/make-$f.log 2>&1
  fi
done
cm=()
if [[ -n ${CORE_MATH:-} ]]; then
  CM=${CORE_MATH:A}; [[ -d $CM/src/binary64 ]] || { echo "CORE_MATH=$CORE_MATH is not a CORE-MATH checkout" >&2; exit 1; }
  mkdir -p $OUT/lib-cm; rm -f $OUT/lib-cm/libcm.a
  for d in $CM/src/binary{32,64}/*/Makefile; do
    f=$(sed -n 's/^FUNCTION_UNDER_TEST *:= *//p' $d)
    [[ -z $f || $f == sincos* || $f == compoundf ]] && continue  # other signatures than the bench's
    $CC -O3 -frounding-math ${=XCFLAGS:-} -c ${d:h}/$f.c -o $OUT/lib-cm/$f.o
  done
  ar rcs $OUT/lib-cm/libcm.a $OUT/lib-cm/*.o
  cm=(-DMATHRI_BENCH_CORE_MATH $OUT/lib-cm/libcm.a)
fi
for c in $CONFIGS; do
  f=${c%-*}; m=${c#*-}; extra=(); [[ $f == nofma ]] && extra=(-DMATHRI_NO_FMA)
  rmf=(); [[ -n ${RM[$m]} ]] && rmf=(-DMATHRI_BENCH_RM=${RM[$m]} -frounding-math)
  $CC -O3 ${=XCFLAGS:-} -std=c99 -ffp-contract=off -fno-math-errno $extra $rmf -I$C $R/tests/bench_table.c $OUT/lib-$f/libmathri.a $cm -lm -o $OUT/bt-$c
done
for run in {1..$RUNS}; do for c in $CONFIGS; do
  echo "$(date +%T) run $run $c" >> $OUT/progress.log
  $OUT/bt-$c $FILT > $OUT/$c.run$run.txt
done; done
python3 - $OUT <<'EOF'
import glob, os, sys
d = sys.argv[1]; best = {}
for f in sorted(glob.glob(os.path.join(d, '*.run*.txt'))):
    cfg = os.path.basename(f).split('.run')[0]
    for line in open(f):
        p = line.split()
        if len(p) < 5 or p[-1] == '-': continue
        k = (' '.join(p[:-4]), cfg); v = (float(p[-2]), float(p[-1]))
        best[k] = (min(best[k][0], v[0]), min(best[k][1], v[1])) if k in best else v
with open(os.path.join(d, 'merged.tsv'), 'w') as o:
    for (n, c), (l, t) in best.items(): o.write(f"{n}\t{c}\t{l:.2f}\t{t:.2f}\n")
EOF
[[ ${KEEP:-0} == 1 ]] || rm -rf $OUT/lib-fma $OUT/lib-nofma $OUT/lib-cm $OUT/bt-*(N)
echo "$(date +%T) done" >> $OUT/progress.log
