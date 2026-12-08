#!/bin/zsh
# Emit the certified C and check every binary64 function (manifest64.txt) against its promise on
# random and targeted inputs, with MPFR as the reference (its cos for the functions mathri_cos*, its
# tan for mathri_tan*; its sinpi, cospi and tanpi for mathri_{sin,cos,tan}pi_*, by
# tests/random_pi64.c; its exp2 and exp for mathri_exp2_* and mathri_exp_*, by
# tests/random_exp2_64.c; its log2 for mathri_log2_*, by tests/random_log2_64.c), its SPMD versions
# against it, the rounding-mode guard, and the differential test of the printer.
# Usage: tools/check_c64.sh [OUTDIR [N]]   (default build/c, 200000 inputs per class and thread)
# With SIN_WC naming CORE-MATH's src/binary64/sin/sin.wc (COS_WC its cos/cos.wc, TAN_WC tan/tan.wc), the correctly
# rounded functions are also run on its hard-to-round inputs (SINPI_WC, COSPI_WC and TANPI_WC:
# sinpi/sinpi.wc, cospi/cospi.wc and tanpi/tanpi.wc, for mathri_{sin,cos,tan}pi_cr; EXP2_WC:
# exp2/exp2.wc, for mathri_exp2_cr; EXP_WC: exp/exp.wc, for mathri_exp_cr; LOG2_WC: log2/log2.wc,
# for mathri_log2_cr).
# With NOFMA=1 (default OUTDIR build/c-nofma), as for a target without FMA: see tools/check_c.sh.
# A function whose C, test sources, inputs and compiler have not changed since it passed is not
# checked again (tools/check_lib.sh; CHECK_ALL=1 checks every function).
# Run under tools/leanw.py: it builds and runs Lean.
set -eu
cd "${0:A:h}/.."
nofma=${NOFMA:-0}
out=${1:-$([[ $nofma == 1 ]] && print build/c-nofma || print build/c)}
n=${2:-200000}
CC=${CC:-cc}
CFLAGS=(-std=c99 -O2 -ffp-contract=off -Wall -Wextra -Werror)
[[ $nofma == 1 ]] && CFLAGS+=(-DMATHRI_NO_FMA)
ncpu=$(sysctl -n hw.ncpu 2>/dev/null || nproc)
mpfr=${MPFR_PREFIX:-$(brew --prefix 2>/dev/null || print /usr/local)}
source tools/check_lib.sh
emit
objects mathri "" mathri_ref -DMATHRI_VEC_REFERENCE mathri_nb -DMATHRI_VEC_NO_BUILTINS \
  mathri_fb -DMATHRI_VEC_FALLBACK
undef=$(nm -u "$out/mathri.o")
if [[ -n $undef ]]; then
  print -u2 "nm -u is not empty:"; print -u2 -- "$undef"; exit 1
fi
print "nm -u: empty"
if [[ $nofma == 1 ]]; then
  if objdump -d "$out/mathri.o" | grep -Eiq '[[:space:]](v?fn?m(add|sub)|fml[as])'; then
    print -u2 "an FMA instruction in the object built without FMA"; exit 1
  fi
  print "no FMA instruction"
fi
# wc NAME: the file of hard-to-round inputs given for the function, if any.
wc_of() {
  case $1 in
    mathri_sinpi_*) print -r -- ${SINPI_WC:-} ;;
    mathri_cospi_*) print -r -- ${COSPI_WC:-} ;;
    mathri_tanpi_*) print -r -- ${TANPI_WC:-} ;;
    mathri_exp2_*) print -r -- ${EXP2_WC:-} ;;
    mathri_exp_*) print -r -- ${EXP_WC:-} ;;
    mathri_log2_*) print -r -- ${LOG2_WC:-} ;;
    mathri_cos*) print -r -- ${COS_WC:-} ;;
    mathri_tan*) print -r -- ${TAN_WC:-} ;;
    *) print -r -- ${SIN_WC:-} ;;
  esac
}
common_c=$(common tools/check_c64.sh tools/check_lib.sh tests/hard_sin64.c tests/vec_sin64.c tests/rmode.c)
common_d=$(common tools/check_c64.sh tools/check_lib.sh tests/diff_sin64.c tests/DiffEval64.lean)
# The key of a function's checks covers its random test and its file of hard cases.
key64() {
  local wc=$(wc_of $1) r=random_sin64.c
  [[ $1 == mathri_(sin|cos|tan)pi_* ]] && r=random_pi64.c
  [[ $1 == mathri_exp2_* || $1 == mathri_exp_* ]] && r=random_exp2_64.c
  [[ $1 == mathri_log2_* ]] && r=random_log2_64.c
  key $common_c $1 "$1 $2 $3 $n $(hash < tests/$r) $([[ $2 == cr && -n $wc ]] && hash < $wc)"
}
todo=() diffs=()
while read -r name p req; do
  [[ $nofma == 1 && $req == fma ]] && continue
  cached $name diff $(key $common_d $name "$name $p $req") || diffs+=($name)
  if cached $name c64 $(key64 $name $p $req); then print "$name: passed before"; else todo+=($name); fi
done < "$out/manifest64.txt"

while read -r name p req; do
  (( ${todo[(Ie)$name]} )) || continue
  print "$name (p = $p):"
  if [[ $name == mathri_(sin|cos|tan)pi_* ]]; then
    kind=0
    [[ $name == mathri_cospi_* ]] && kind=1
    [[ $name == mathri_tanpi_* ]] && kind=2
    $CC $CFLAGS -D_POSIX_C_SOURCE=200809L -DFN=$name -DKIND=$kind -I"$out" -I"$mpfr/include" \
      tests/random_pi64.c "$out/mathri.o" -L"$mpfr/lib" -lmpfr -lgmp -lpthread -o "$out/random_$name"
    "$out/random_$name" $p $n $ncpu
    wc=${SINPI_WC:-} fdef=(-DMATHRI_TEST_SINPI)
    [[ $kind == 1 ]] && wc=${COSPI_WC:-} fdef=(-DMATHRI_TEST_COSPI)
    [[ $kind == 2 ]] && wc=${TANPI_WC:-} fdef=(-DMATHRI_TEST_TANPI)
    if [[ $p == cr && -n $wc ]]; then
      $CC $CFLAGS -DFN=$name $fdef -I"$out" -I"$mpfr/include" tests/hard_sin64.c "$out/mathri.o" \
        -L"$mpfr/lib" -lmpfr -lgmp -o "$out/hard_$name"
      "$out/hard_$name" < "$wc"
    fi
    continue
  fi
  if [[ $name == mathri_exp2_* || $name == mathri_exp_* ]]; then
    edef=() hdef=(-DMATHRI_TEST_EXP2) wc=${EXP2_WC:-}
    [[ $name == mathri_exp_* ]] && edef=(-DMATHRI_TEST_EXP) hdef=(-DMATHRI_TEST_EXP) wc=${EXP_WC:-}
    $CC $CFLAGS -D_POSIX_C_SOURCE=200809L -DFN=$name $edef -I"$out" -I"$mpfr/include" \
      tests/random_exp2_64.c "$out/mathri.o" -L"$mpfr/lib" -lmpfr -lgmp -lpthread -o "$out/random_$name"
    "$out/random_$name" $p $n $ncpu
    if [[ $p == cr && -n $wc ]]; then
      $CC $CFLAGS -DFN=$name $hdef -I"$out" -I"$mpfr/include" tests/hard_sin64.c \
        "$out/mathri.o" -L"$mpfr/lib" -lmpfr -lgmp -o "$out/hard_$name"
      "$out/hard_$name" < "$wc"
    fi
    continue
  fi
  if [[ $name == mathri_log2_* ]]; then
    $CC $CFLAGS -D_POSIX_C_SOURCE=200809L -DFN=$name -I"$out" -I"$mpfr/include"       tests/random_log2_64.c "$out/mathri.o" -L"$mpfr/lib" -lmpfr -lgmp -lpthread -o "$out/random_$name"
    "$out/random_$name" $p $n $ncpu
    if [[ $p == cr && -n ${LOG2_WC:-} ]]; then
      $CC $CFLAGS -DFN=$name -DMATHRI_TEST_LOG2 -I"$out" -I"$mpfr/include" tests/hard_sin64.c         "$out/mathri.o" -L"$mpfr/lib" -lmpfr -lgmp -o "$out/hard_$name"
      "$out/hard_$name" < "$LOG2_WC"
    fi
    continue
  fi
  fdef=()
  wc=${SIN_WC:-}
  [[ $name == mathri_cos* ]] && fdef=(-DMATHRI_TEST_COS) wc=${COS_WC:-}
  [[ $name == mathri_tan* ]] && fdef=(-DMATHRI_TEST_TAN) wc=${TAN_WC:-}
  $CC $CFLAGS -D_POSIX_C_SOURCE=200809L -DFN=$name $fdef -I"$out" -I"$mpfr/include" \
    tests/random_sin64.c "$out/mathri.o" -L"$mpfr/lib" -lmpfr -lgmp -lpthread -o "$out/random_$name"
  "$out/random_$name" $p $n $ncpu
  if [[ $p == cr && -n $wc ]]; then
    $CC $CFLAGS -DFN=$name $fdef -I"$out" -I"$mpfr/include" tests/hard_sin64.c "$out/mathri.o" \
      -L"$mpfr/lib" -lmpfr -lgmp -o "$out/hard_$name"
    "$out/hard_$name" < "$wc"
  fi
done < "$out/manifest64.txt"

# SPMD: every NAME_xL (L = 2, 4, 8) against NAME, bit for bit, on random words and (with SIN_WC,
# COS_WC, TAN_WC, SINPI_WC, COSPI_WC, TANPI_WC, EXP2_WC, EXP_WC or LOG2_WC) the hard cases;
# with the target's layer, the reference layer (MATHRI_VEC_REFERENCE), the reference layer without
# clang's vector builtins (MATHRI_VEC_NO_BUILTINS) and per-lane code only (MATHRI_VEC_FALLBACK).
while read -r name p req; do
  (( ${todo[(Ie)$name]} )) || continue
  for o in mathri mathri_ref mathri_nb mathri_fb; do
    for L in 2 4 8; do
      $CC $CFLAGS -D_POSIX_C_SOURCE=200809L -DFN=$name -DLANES=$L -I"$out" tests/vec_sin64.c "$out/$o.o" \
        -lpthread -o "$out/vec64_$name"
      wc=$(wc_of $name)
      if [[ $p == cr && -n $wc ]]; then "$out/vec64_$name" $n $ncpu < "$wc"
      else "$out/vec64_$name" $n $ncpu < /dev/null; fi
    done
  done
done < "$out/manifest64.txt"

# Rounding modes: in RU, RD and RZ every function and its SPMD versions give the RN bits (the guard),
# and the guard compiles away with -DMATHRI_RM_GUARD=0.
$CC $CFLAGS -DMATHRI_RM_GUARD=0 -c "$out/mathri.c" -o "$out/mathri_norm.o"
while read -r name p req; do
  (( ${todo[(Ie)$name]} )) || continue
  $CC $CFLAGS -frounding-math -DMATHRI_TEST_F64 -DFN=$name -I"$out" tests/rmode.c "$out/mathri.o" \
    -o "$out/rmode_$name"
  "$out/rmode_$name" $([[ $name == *cr_acc ]] && print 16384 || print 262144)
  passed $name c64 $(key64 $name $p $req)
done < "$out/manifest64.txt"

# Differential: the C against FloatLib's semantics, bit for bit.
# The correctly rounded functions get fewer words: the interpreter is slow on their accurate path.
if (( $#diffs )); then
  nd=20000 ndcr=1000
  : > "$out/diff64_c.txt"
  while read -r name p req; do
    (( ${diffs[(Ie)$name]} )) || continue
    $CC $CFLAGS -DFN=$name -I"$out" tests/diff_sin64.c "$out/mathri.o" -o "$out/diff64_$name"
    "$out/diff64_$name" $([[ $p == cr ]] && print $ndcr || print $nd) >> "$out/diff64_c.txt"
  done < "$out/manifest64.txt"
  lake env lean --run tests/DiffEval64.lean $nd $ndcr $([[ $nofma == 1 ]] && print nofma || print all) \
    $diffs > "$out/diff64_lean.txt"
  cmp "$out/diff64_c.txt" "$out/diff64_lean.txt"
  print "differential test: $(wc -l < "$out/diff64_c.txt" | tr -d ' ') results identical"
  while read -r name p req; do
    if (( ${diffs[(Ie)$name]} )); then passed $name diff $(key $common_d $name "$name $p $req"); fi
  done < "$out/manifest64.txt"
else
  print "differential test: passed before"
fi
