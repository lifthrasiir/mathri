#!/bin/zsh
# Emit the certified C and check every binary64 function (manifest64.txt) against its promise on
# random and targeted inputs, with MPFR as the reference.
# Usage: tools/check_c64.sh [OUTDIR [N]]   (default build/c, 200000 inputs per class and thread)
# Run under tools/leanw: it builds and runs Lean.
set -eu
cd "${0:A:h}/.."
out=${1:-build/c}
n=${2:-200000}
CC=${CC:-cc}
CFLAGS=(-std=c99 -O2 -ffp-contract=off -Wall -Wextra -Werror)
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
while read -r name p; do
  print "$name (p = $p):"
  $CC $CFLAGS -D_POSIX_C_SOURCE=200809L -DFN=$name -I"$out" -I"$mpfr/include" \
    tests/random_sin64.c "$out/mathri.o" -L"$mpfr/lib" -lmpfr -lgmp -lpthread -o "$out/random_$name"
  "$out/random_$name" $p $n $ncpu
done < "$out/manifest64.txt"

# Differential: the C against FloatLib's semantics, bit for bit.
nd=20000
: > "$out/diff64_c.txt"
while read -r name p; do
  $CC $CFLAGS -DFN=$name -I"$out" tests/diff_sin64.c "$out/mathri.o" -o "$out/diff64_$name"
  "$out/diff64_$name" $nd >> "$out/diff64_c.txt"
done < "$out/manifest64.txt"
lake env lean --run tests/DiffEval64.lean $nd > "$out/diff64_lean.txt"
cmp "$out/diff64_c.txt" "$out/diff64_lean.txt"
print "differential test: $(wc -l < "$out/diff64_c.txt" | tr -d ' ') results identical"
