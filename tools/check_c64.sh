#!/bin/zsh
# Emit the certified C and check every binary64 function (manifest64.txt) against its promise on
# random and targeted inputs, with MPFR as the reference.
# Usage: tools/check_c64.sh [OUTDIR [N]]   (default build/c, 200000 inputs per class and thread)
# With SIN_WC naming CORE-MATH's src/binary64/sin/sin.wc, the correctly rounded functions are also
# run on its hard-to-round inputs.
# With NOFMA=1 (default OUTDIR build/c-nofma), as for a target without FMA: see tools/check_c.sh.
# Run under tools/leanw: it builds and runs Lean.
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
lake build
lake env lean --run MathriEmit.lean "$out"
$CC $CFLAGS -c "$out/mathri.c" -o "$out/mathri.o"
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
while read -r name p req; do
  [[ $nofma == 1 && $req == fma ]] && continue
  print "$name (p = $p):"
  $CC $CFLAGS -D_POSIX_C_SOURCE=200809L -DFN=$name -I"$out" -I"$mpfr/include" \
    tests/random_sin64.c "$out/mathri.o" -L"$mpfr/lib" -lmpfr -lgmp -lpthread -o "$out/random_$name"
  "$out/random_$name" $p $n $ncpu
  if [[ $p == cr && -n ${SIN_WC:-} ]]; then
    $CC $CFLAGS -DFN=$name -I"$out" -I"$mpfr/include" tests/hard_sin64.c "$out/mathri.o" \
      -L"$mpfr/lib" -lmpfr -lgmp -o "$out/hard_$name"
    "$out/hard_$name" < "$SIN_WC"
  fi
done < "$out/manifest64.txt"

# SPMD: every NAME_xL (L = 2, 4, 8) against NAME, bit for bit, on random words and (with SIN_WC) the hard cases;
# with the target's layer, the reference layer (MATHRI_VEC_REFERENCE), the reference layer without
# clang's vector builtins (MATHRI_VEC_NO_BUILTINS) and per-lane code only (MATHRI_VEC_FALLBACK).
$CC $CFLAGS -DMATHRI_VEC_REFERENCE -c "$out/mathri.c" -o "$out/mathri_ref.o"
$CC $CFLAGS -DMATHRI_VEC_NO_BUILTINS -c "$out/mathri.c" -o "$out/mathri_nb.o"
$CC $CFLAGS -DMATHRI_VEC_FALLBACK -c "$out/mathri.c" -o "$out/mathri_fb.o"
while read -r name p req; do
  [[ $nofma == 1 && $req == fma ]] && continue
  for o in mathri mathri_ref mathri_nb mathri_fb; do
    for L in 2 4 8; do
      $CC $CFLAGS -D_POSIX_C_SOURCE=200809L -DFN=$name -DLANES=$L -I"$out" tests/vec_sin64.c "$out/$o.o" \
        -lpthread -o "$out/vec64_$name"
      if [[ $p == cr && -n ${SIN_WC:-} ]]; then "$out/vec64_$name" $n $ncpu < "$SIN_WC"
      else "$out/vec64_$name" $n $ncpu < /dev/null; fi
    done
  done
done < "$out/manifest64.txt"

# Differential: the C against FloatLib's semantics, bit for bit.
# The correctly rounded functions get fewer words: the interpreter is slow on their accurate path.
# Without FMA every function runs the accurate path for now (`Mathri.NoFma.Sin`), so all do.
nd=$([[ $nofma == 1 ]] && print 1000 || print 20000) ndcr=1000
: > "$out/diff64_c.txt"
while read -r name p req; do
  [[ $nofma == 1 && $req == fma ]] && continue
  $CC $CFLAGS -DFN=$name -I"$out" tests/diff_sin64.c "$out/mathri.o" -o "$out/diff64_$name"
  "$out/diff64_$name" $([[ $p == cr ]] && print $ndcr || print $nd) >> "$out/diff64_c.txt"
done < "$out/manifest64.txt"
lake env lean --run tests/DiffEval64.lean $nd $ndcr $([[ $nofma == 1 ]] && print nofma) > "$out/diff64_lean.txt"
cmp "$out/diff64_c.txt" "$out/diff64_lean.txt"
print "differential test: $(wc -l < "$out/diff64_c.txt" | tr -d ' ') results identical"
