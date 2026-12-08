#!/bin/zsh
# Emit the certified C, check the build contract, and check every binary32 function (manifest.txt):
# - exhaustive: its widest SPMD version (x16, or the widest the target has) on every word of its
#   domain against the reference (MPFR or libm's double function);
# - SPMD: the scalar function and every NAME_xL (L = 4, 8, 16), with the target's layer, the reference
#   layer (MATHRI_VEC_REFERENCE), the reference layer without clang's vector builtins
#   (MATHRI_VEC_NO_BUILTINS) and per-lane code only (MATHRI_VEC_FALLBACK), against each other on a
#   sample: every 32-bit constant of the function's C plus and minus 1 (its exception words and
#   thresholds), the special words and random words, each among neighbouring and among random words;
# - the rounding-mode guard, and the differential test of the printer.
# All versions are printed from one program, so the exhaustive run of one stands for all of them.
# A function whose C, test sources and compiler have not changed since it passed is not checked again
# (tools/check_lib.sh; CHECK_ALL=1 checks every function).
# Usage: tools/check_c.sh [OUTDIR]   (default build/c)
# With NOFMA=1 (default OUTDIR build/c-nofma) the C is compiled with -DMATHRI_NO_FMA, as for a target
# without FMA: the functions that exist only with FMA (manifest field `fma`) are skipped, the object
# is checked to have no FMA instruction, and the differential test runs the FMA-free variants.
# Run under tools/leanw.py: it builds and runs Lean.
set -eu
cd "${0:A:h}/.."
nofma=${NOFMA:-0}
out=${1:-$([[ $nofma == 1 ]] && print build/c-nofma || print build/c)}
CC=${CC:-cc}
CFLAGS=(-std=c99 -O2 -ffp-contract=off -Wall -Wextra -Werror)
[[ $nofma == 1 ]] && CFLAGS+=(-DMATHRI_NO_FMA)
ncpu=$(sysctl -n hw.ncpu 2>/dev/null || nproc)
mpfr=${MPFR_PREFIX:-$(brew --prefix 2>/dev/null || print /usr/local)}
nrandom=${NRANDOM:-4194304}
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

# The lane counts the target has, the widest last.
lanes=(4)
macros=$($CC $CFLAGS -E -dM "$out/mathri.c")
[[ $macros == *'define MATHRI_VEC256 '* ]] && lanes+=(8)
[[ $macros == *'define MATHRI_VEC512 '* ]] && lanes+=(16)
wide=${lanes[-1]}
common_c=$(common tools/check_c.sh tools/check_lib.sh tests/lanes32.h tests/vec_sinf.c tests/rmode.c)
common_d=$(common tools/check_c.sh tools/check_lib.sh tests/diff_sinf.c tests/DiffEval.lean)
diffs=()
while read -r name M p req; do
  [[ $nofma == 1 && $req == fma ]] && continue
  line="$name $M $p $req"
  cached $name diff $(key $common_d $name $line) || diffs+=($name)
  # the key covers the one exhaustive test the function runs
  harness=exhaustive_sinf.c
  [[ $p == cr ]] && harness=exhaustive_sinf_cr.c
  [[ $name == mathri_(sin|cos|tan)pif_* ]] && harness=exhaustive_pif.c
  k=$(key $common_c $name "$line $(hash < tests/$harness)")
  if cached $name c $k; then print "$name: passed before"; continue; fi

  # Exhaustive: NAME_x$wide on every finite float with |x| <= M, against libm's double sin (cos for
  # mathri_cosf*, tan for mathri_tanf*, exp2 for mathri_exp2f*, exp for mathri_expf*, log2 for
  # mathri_log2f*); for a
  # correctly rounded function (p = cr), every word against MPFR, bit for bit; sinpif, cospif and
  # tanpif on every word against MPFR (tests/exhaustive_pif.c).
  print -n "$name (x$wide): "
  if [[ $name == mathri_(sin|cos|tan)pif_* ]]; then
    # sinpi, cospi, tanpi: every word against MPFR, the zeros and poles against IEEE 754
    kind=0; [[ $name == mathri_cospif* ]] && kind=1; [[ $name == mathri_tanpif* ]] && kind=2
    $CC $CFLAGS -D_POSIX_C_SOURCE=200809L -DFN=$name -DKIND=$kind -DLANES=$wide -I"$out" -Itests \
      -I"$mpfr/include" tests/exhaustive_pif.c "$out/mathri.o" -L"$mpfr/lib" -lmpfr -lgmp -lm \
      -lpthread -o "$out/exhaustive_$name"
    "$out/exhaustive_$name" $p $ncpu
  else
    fdef=()
    [[ $name == mathri_cosf* ]] && fdef=(-DMATHRI_TEST_COS)
    [[ $name == mathri_tanf* ]] && fdef=(-DMATHRI_TEST_TAN)
    [[ $name == mathri_exp2f* ]] && fdef=(-DMATHRI_TEST_EXP2)
    [[ $name == mathri_expf* ]] && fdef=(-DMATHRI_TEST_EXP)
    [[ $name == mathri_log2f* ]] && fdef=(-DMATHRI_TEST_LOG2)
    if [[ $p == cr ]]; then
      $CC $CFLAGS -D_POSIX_C_SOURCE=200809L -DFN=$name $fdef -DLANES=$wide -I"$out" -Itests \
        -I"$mpfr/include" tests/exhaustive_sinf_cr.c "$out/mathri.o" -L"$mpfr/lib" -lmpfr -lgmp -lm \
        -lpthread -o "$out/exhaustive_$name"
      "$out/exhaustive_$name" $ncpu
    else
      $CC $CFLAGS -D_POSIX_C_SOURCE=200809L -DFN=$name $fdef -DLANES=$wide -I"$out" -Itests \
        tests/exhaustive_sinf.c "$out/mathri.o" -lm -lpthread -o "$out/exhaustive_$name"
      "$out/exhaustive_$name" $M $p $ncpu
    fi
  fi

  # SPMD: the scalar function and every version against each other on the sample.
  words $name > "$out/words_$name.txt"
  for o in mathri mathri_ref mathri_nb mathri_fb; do
    for L in $lanes; do
      $CC $CFLAGS -D_POSIX_C_SOURCE=200809L -DFN=$name -DLANES=$L -I"$out" tests/vec_sinf.c "$out/$o.o" \
        -lpthread -o "$out/vec_$name"
      print -n "$o: "
      "$out/vec_$name" $ncpu "$out/words_$name.txt" $nrandom
    done
  done

  # Rounding modes: in RU, RD and RZ the function and its SPMD versions give the RN bits (the guard).
  $CC $CFLAGS -frounding-math -DFN=$name -I"$out" tests/rmode.c "$out/mathri.o" -o "$out/rmode_$name"
  "$out/rmode_$name" 1048576
  passed $name c $k
done < "$out/manifest.txt"

# The guard compiles away with -DMATHRI_RM_GUARD=0.
$CC $CFLAGS -DMATHRI_RM_GUARD=0 -c "$out/mathri.c" -o "$out/mathri_norm.o"

# Differential: the C against FloatLib's semantics, bit for bit (NaN payloads included, which match
# on AArch64; x86 produces a different default NaN for out-of-domain inputs).
if (( $#diffs )); then
  n=20000
  : > "$out/diff_c.txt"
  for name in $diffs; do
    $CC $CFLAGS -DFN=$name -I"$out" tests/diff_sinf.c "$out/mathri.o" -o "$out/diff_$name"
    "$out/diff_$name" $n >> "$out/diff_c.txt"
  done
  lake env lean --run tests/DiffEval.lean $n $([[ $nofma == 1 ]] && print nofma || print all) $diffs \
    > "$out/diff_lean.txt"
  cmp "$out/diff_c.txt" "$out/diff_lean.txt"
  print "differential test: $(wc -l < "$out/diff_c.txt" | tr -d ' ') results identical"
  while read -r name M p req; do
    if (( ${diffs[(Ie)$name]} )); then passed $name diff $(key $common_d $name "$name $M $p $req"); fi
  done < "$out/manifest.txt"
else
  print "differential test: passed before"
fi
