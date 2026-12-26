#!/bin/zsh
# The timings of README.md and docs/: tests/bench_table.c in every build, as published.
#
#   tools/bench_table.sh OUTDIR [FILTER [CONFIG...]]
#
# CONFIG is <build>-<mode>, the build fma, nofma (Mathri with and without FMA) or libs (the libraries that
# Mathri is compared with), the mode RN, RD, RU or RZ (default: all twelve). Builds the library from c/
# (MATHRI_C=DIR: from DIR) with -O3 -DMATHRI_IMPLS=1, once with FMA and once with -DMATHRI_NO_FMA, and
# bench_table for each config (-DMATHRI_BENCH_RM=FE_* and -frounding-math in the directed modes), then runs
# every config once, all of them again in the same order (RUNS=2 times in all), and writes
#   OUTDIR/merged.tsv    `library family function config domain latency throughput`, core cycles, the
#                        minimum over the runs, for tools/doc_tables.py;
#   OUTDIR/domains.tsv   `family domain set`.
# FILTER (bench_table's argument) times only the functions whose names contain it; "" for all.
# OUTDIR/progress.log tells which run is going; the raw runs are kept as OUTDIR/<config>.run<i>.txt (with the
# times in ns too); the libraries and binaries are deleted at the end unless KEEP=1. CC (default cc) is the
# compiler, XCFLAGS more flags (e.g. -mcpu=apple-m1 on Linux, the tuning of macOS' Clang); JOBS limits make -j
# (e.g. JOBS=3 in a VM whose memory an unlimited -j exhausts).
#
# The libs builds time the system's libm and those of the libraries of tools/bench_libs.sh that are in
# LIBS=DIR (default build/bench-libs; none is needed).
set -e
R=${0:A:h:h}
C=${MATHRI_C:-$R/c}; C=${C:A}
OUT=${1:?usage: tools/bench_table.sh OUTDIR [FILTER [CONFIG...]]}
FILT=${2:-}
CONFIGS=(${@:3}); (( ${#CONFIGS} )) || CONFIGS=({fma,nofma,libs}-{RN,RD,RU,RZ})
RUNS=${RUNS:-2}
CC=${CC:-cc}
LIBS=${LIBS:-$R/build/bench-libs}
mkdir -p $OUT; OUT=${OUT:A}
typeset -A RM; RM=(RN "" RD FE_DOWNWARD RU FE_UPWARD RZ FE_TOWARDZERO)
for f in fma nofma; do
  if [[ " ${CONFIGS[*]} " == *" $f-"* ]]; then
    extra=(); [[ $f == nofma ]] && extra=(-DMATHRI_NO_FMA)
    make -s -C $C -j${JOBS:-} CC=$CC BUILD=$OUT/lib-$f CFLAGS="-O3 -DMATHRI_IMPLS=1 $extra ${=XCFLAGS:-}" >$OUT/make-$f.log 2>&1
  fi
done
# the complex functions, which have no table: the first, most accurate name of each
sed -nE 's/^MATHRI_CGRID(32|64)_(p[en][0-9]+k?)\(MATHRI_CDECL[0-9]+(_2|_n)?, ([a-z0-9]+)\)$/X(\1, \4, \2, 1\3)/p' $C/mathri_complex.h |
  sed -e 's/1_2)/2)/' -e 's/1_n)/3)/' > $OUT/complex_impls.h
libs=()
for l d in cm CORE_MATH llvm LLVM musl MUSL gsl GSL; do
  [[ -f $LIBS/lib$l.a ]] && libs+=(-DMATHRI_BENCH_$d $LIBS/lib$l.a)
done
for c in $CONFIGS; do
  f=${c%-*}; m=${c#*-}
  case $f in
    fma) extra=($OUT/lib-fma/libmathri.a);;
    nofma) extra=(-DMATHRI_NO_FMA $OUT/lib-nofma/libmathri.a);;
    libs) extra=(-DMATHRI_BENCH_LIBS $libs);;
  esac
  rmf=(); [[ -n ${RM[$m]} ]] && rmf=(-DMATHRI_BENCH_RM=${RM[$m]} -frounding-math)
  $CC -O3 ${=XCFLAGS:-} -std=gnu99 -ffp-contract=off -fno-math-errno $rmf -I$C -I$OUT $R/tests/bench_table.c $extra -lm -o $OUT/bt-$c
done
for c in $CONFIGS; do $OUT/bt-$c --domains; done | sort -u > $OUT/domains.tsv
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
        lib, func, name, dom, _, _, lat, thr = line.rstrip('\n').split('\t')
        if thr == '-': continue
        k = (lib, func, name, cfg, dom); v = (float(lat), float(thr))
        best[k] = tuple(map(min, best[k], v)) if k in best else v
with open(os.path.join(d, 'merged.tsv'), 'w') as o:
    for k, (l, t) in best.items(): o.write('\t'.join(k) + f'\t{l:.2f}\t{t:.2f}\n')
EOF
[[ ${KEEP:-0} == 1 ]] || rm -rf $OUT/lib-fma $OUT/lib-nofma $OUT/bt-*(N) $OUT/complex_impls.h
echo "$(date +%T) done" >> $OUT/progress.log
