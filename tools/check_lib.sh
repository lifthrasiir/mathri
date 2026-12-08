# Shared by tools/check_c.sh and tools/check_c64.sh (sourced, with `out` set).

# Emit the certified C into $out, unless it is newer than every .olean it comes from and the
# emitter: the emitter takes minutes.  FORCE_EMIT=1 emits anyway.
emit() {
  lake build
  if [[ ${FORCE_EMIT:-0} == 1 || ! -f $out/mathri.c || ! -f $out/parts/_prelude.c ||
        -n $(find .lake/build/lib/lean .lake/packages/floatlib/.lake/build/lib/lean MathriEmit.lean \
               -newer "$out/mathri.c" \( -name '*.olean' -o -name MathriEmit.lean \) -print -quit) ]]; then
    lake env lean --run MathriEmit.lean "$out"
  else
    print "mathri.c: up to date"
  fi
}

# objects NAME FLAG [NAME FLAG]...: compile $out/mathri.c to $out/NAME.o with FLAG (empty for none), in
# parallel.
objects() {
  local pids=() p
  while (( $# )); do
    $CC $CFLAGS ${2:+$2} -c "$out/mathri.c" -o "$out/$1.o" &
    pids+=($!)
    shift 2
  done
  for p in $pids; do wait $p; done
}

# The cache of passed tests: $out/cache/NAME.STAGE holds the key the stage passed with.  A function's
# key covers its whole C ($out/parts/NAME.c), the shared C, the given test sources and scripts, the
# compiler and the flags; CHECK_ALL=1 ignores the cache.
hash() { shasum -a 256 | cut -c1-64 }
# common FILE...: the part of the keys shared by every function.
common() {
  { cat "$out/parts/_prelude.c" "$@"; print -r -- "$CC $CFLAGS"; $CC --version } | hash
}
# key COMMON NAME MANIFEST-LINE
key() { { print -r -- "$1 $3"; cat "$out/parts/$2.c" } | hash }
# cached NAME STAGE KEY: whether the stage passed with this key.
cached() {
  [[ ${CHECK_ALL:-0} != 1 && -f $out/cache/$1.$2 && $(<"$out/cache/$1.$2") == $3 ]]
}
# passed NAME STAGE KEY
passed() { mkdir -p "$out/cache"; print -r -- "$3" > "$out/cache/$1.$2" }

# words NAME: the 32-bit constants of the function's C (words and float literals), one a line; the
# SPMD samples take each of them, plus and minus 1.
words() {
  grep -Eo '\b0x[0-9a-fA-F]{8}u\b|\b0x[0-9a-fA-F]\.[0-9a-fA-F]+p[-+]?[0-9]+f\b' "$out/parts/$1.c" | sort -u
}
