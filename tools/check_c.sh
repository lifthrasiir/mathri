#!/bin/zsh
# Emit the certified C, check the build contract, run the exhaustive test of every function on its
# whole domain, the test of its SPMD version against it, the test of the rounding-mode guard, and the
# differential test of the printer.
# Usage: tools/check_c.sh [OUTDIR]   (default build/c)
# With NOFMA=1 (default OUTDIR build/c-nofma) the C is compiled with -DMATHRI_NO_FMA, as for a target
# without FMA: the functions that exist only with FMA (manifest field `fma`) are skipped, the object
# is checked to have no FMA instruction, and the differential test runs the FMA-free variants.
set -eu
cd "${0:A:h}/.."
nofma=${NOFMA:-0}
out=${1:-$([[ $nofma == 1 ]] && print build/c-nofma || print build/c)}
CC=${CC:-cc}
CFLAGS=(-std=c99 -O2 -ffp-contract=off -Wall -Wextra -Werror)
[[ $nofma == 1 ]] && CFLAGS+=(-DMATHRI_NO_FMA)
ncpu=$(sysctl -n hw.ncpu 2>/dev/null || nproc)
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

# Exhaustive: every finite float with |x| <= M, against libm's double sin (cos for mathri_cosf*, tan
# for mathri_tanf*, exp2 for mathri_exp2f*, exp for mathri_expf*); for a correctly rounded function (p = cr), every word against MPFR, bit for bit;
# sinpif, cospif and tanpif on every word against MPFR (tests/exhaustive_pif.c).
mpfr=${MPFR_PREFIX:-$(brew --prefix 2>/dev/null || print /usr/local)}
while read -r name M p req; do
  [[ $nofma == 1 && $req == fma ]] && continue
  print -n "$name: "
  if [[ $name == mathri_(sin|cos|tan)pif_* ]]; then
    # sinpi, cospi, tanpi: every word against MPFR, the zeros and poles against IEEE 754
    kind=0; [[ $name == mathri_cospif* ]] && kind=1; [[ $name == mathri_tanpif* ]] && kind=2
    $CC $CFLAGS -D_POSIX_C_SOURCE=200809L -DFN=$name -DKIND=$kind -I"$out" -I"$mpfr/include" \
      tests/exhaustive_pif.c "$out/mathri.o" -L"$mpfr/lib" -lmpfr -lgmp -lm -lpthread \
      -o "$out/exhaustive_$name"
    "$out/exhaustive_$name" $p $ncpu
    continue
  fi
  fdef=()
  [[ $name == mathri_cosf* ]] && fdef=(-DMATHRI_TEST_COS)
  [[ $name == mathri_tanf* ]] && fdef=(-DMATHRI_TEST_TAN)
  [[ $name == mathri_exp2f* ]] && fdef=(-DMATHRI_TEST_EXP2)
  [[ $name == mathri_expf* ]] && fdef=(-DMATHRI_TEST_EXP)
  if [[ $p == cr ]]; then
    $CC $CFLAGS -D_POSIX_C_SOURCE=200809L -DFN=$name $fdef -I"$out" -I"$mpfr/include" \
      tests/exhaustive_sinf_cr.c "$out/mathri.o" -L"$mpfr/lib" -lmpfr -lgmp -lpthread \
      -o "$out/exhaustive_$name"
    "$out/exhaustive_$name" $ncpu
  else
    $CC $CFLAGS -D_POSIX_C_SOURCE=200809L -DFN=$name $fdef -I"$out" tests/exhaustive_sinf.c "$out/mathri.o" \
      -lm -lpthread -o "$out/exhaustive_$name"
    "$out/exhaustive_$name" $M $p $ncpu
  fi
done < "$out/manifest.txt"

# SPMD: every NAME_xL (L = 4, 8, 16) against NAME on every word, bit for bit: with the target's
# layer (NEON on AArch64), the reference layer (MATHRI_VEC_REFERENCE), the reference layer without
# clang's vector builtins (MATHRI_VEC_NO_BUILTINS, as with GCC) and per-lane code only
# (MATHRI_VEC_FALLBACK).
$CC $CFLAGS -DMATHRI_VEC_REFERENCE -c "$out/mathri.c" -o "$out/mathri_ref.o"
$CC $CFLAGS -DMATHRI_VEC_NO_BUILTINS -c "$out/mathri.c" -o "$out/mathri_nb.o"
$CC $CFLAGS -DMATHRI_VEC_FALLBACK -c "$out/mathri.c" -o "$out/mathri_fb.o"
while read -r name M p req; do
  [[ $nofma == 1 && $req == fma ]] && continue
  for o in mathri mathri_ref mathri_nb mathri_fb; do
    for L in 4 8 16; do
      $CC $CFLAGS -D_POSIX_C_SOURCE=200809L -DFN=$name -DLANES=$L -I"$out" tests/vec_sinf.c "$out/$o.o" \
        -lpthread -o "$out/vec_$name"
      "$out/vec_$name" $ncpu
    done
  done
done < "$out/manifest.txt"

# Rounding modes: in RU, RD and RZ every function and its SPMD versions give the RN bits (the guard),
# and the guard compiles away with -DMATHRI_RM_GUARD=0.
$CC $CFLAGS -DMATHRI_RM_GUARD=0 -c "$out/mathri.c" -o "$out/mathri_norm.o"
while read -r name M p req; do
  [[ $nofma == 1 && $req == fma ]] && continue
  $CC $CFLAGS -frounding-math -DFN=$name -I"$out" tests/rmode.c "$out/mathri.o" -o "$out/rmode_$name"
  "$out/rmode_$name" 1048576
done < "$out/manifest.txt"

# Differential: the C against FloatLib's semantics, bit for bit (NaN payloads included, which match
# on AArch64; x86 produces a different default NaN for out-of-domain inputs).
n=20000
: > "$out/diff_c.txt"
while read -r name M p req; do
  [[ $nofma == 1 && $req == fma ]] && continue
  $CC $CFLAGS -DFN=$name -I"$out" tests/diff_sinf.c "$out/mathri.o" -o "$out/diff_$name"
  "$out/diff_$name" $n >> "$out/diff_c.txt"
done < "$out/manifest.txt"
lake env lean --run tests/DiffEval.lean $n $([[ $nofma == 1 ]] && print nofma) > "$out/diff_lean.txt"
cmp "$out/diff_c.txt" "$out/diff_lean.txt"
print "differential test: $(wc -l < "$out/diff_c.txt" | tr -d ' ') results identical"
