#!/bin/sh
# Builds and runs mathri-cellpoly: tools/cellpoly/run.sh FUNC --deg D ...
# On Windows the crate builds for x86_64-pc-windows-gnu with MSYS2's MinGW-w64 toolchain (soplex-sys
# expects GCC's library names and libclang for bindgen; the MSVC target does not link).
# MSYS2 is found from MSYS2_ROOT, by default where its gcc is.
# CELLPOLY_FEATURES (e.g. `log` or `log,exp`) builds only those families (cargo features); by
# default, all of them.
set -e
cd "$(dirname "$0")"
: "${MATHRI_REFTAB:=../../build/reftab}"
export MATHRI_REFTAB
case "$(uname -s)" in
MINGW*|MSYS*|CYGWIN*)
  mingw="${MSYS2_ROOT:-$(dirname "$(dirname "$(command -v gcc)")")}"
  export PATH="$mingw/bin:$PATH" LIBCLANG_PATH="$(cygpath -w "$mingw/bin")" CMAKE_GENERATOR=Ninja
  set -- --target x86_64-pc-windows-gnu -- "$@"
  ;;
*)
  set -- -- "$@"
  ;;
esac
if [ -n "${CELLPOLY_FEATURES:-}" ]; then
  set -- --no-default-features --features "$CELLPOLY_FEATURES" "$@"
fi
exec cargo run -q --release "$@"
