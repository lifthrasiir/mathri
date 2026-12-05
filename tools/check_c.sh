#!/bin/zsh
# Emit the certified C, check the build contract, run the exhaustive test of every function on its
# whole domain and the differential test of the printer.
# Usage: tools/check_c.sh [OUTDIR]   (default build/c)
set -eu
cd "${0:A:h}/.."
out=${1:-build/c}
CC=${CC:-cc}
CFLAGS=(-std=c99 -O2 -ffp-contract=off -Wall -Wextra -Werror)
ncpu=$(sysctl -n hw.ncpu 2>/dev/null || nproc)
lake build
lake env lean --run MathriEmit.lean "$out"
$CC $CFLAGS -c "$out/mathri.c" -o "$out/mathri.o"
undef=$(nm -u "$out/mathri.o")
if [[ -n $undef ]]; then
  print -u2 "nm -u is not empty:"; print -u2 -- "$undef"; exit 1
fi
print "nm -u: empty"

# Exhaustive: every finite float with |x| <= M, against libm's double sin.
while read -r name M p; do
  $CC $CFLAGS -D_POSIX_C_SOURCE=200809L -DFN=$name -I"$out" tests/exhaustive_sinf.c "$out/mathri.o" \
    -lm -lpthread -o "$out/exhaustive_$name"
  print -n "$name: "
  "$out/exhaustive_$name" $M $p $ncpu
done < "$out/manifest.txt"

# Differential: the C against FloatLib's semantics, bit for bit (NaN payloads included, which match
# on AArch64; x86 produces a different default NaN for out-of-domain inputs).
n=20000
: > "$out/diff_c.txt"
while read -r name M p; do
  $CC $CFLAGS -DFN=$name -I"$out" tests/diff_sinf.c "$out/mathri.o" -o "$out/diff_$name"
  "$out/diff_$name" $n >> "$out/diff_c.txt"
done < "$out/manifest.txt"
lake env lean --run tests/DiffEval.lean $n > "$out/diff_lean.txt"
cmp "$out/diff_c.txt" "$out/diff_lean.txt"
print "differential test: $(wc -l < "$out/diff_c.txt" | tr -d ' ') results identical"
