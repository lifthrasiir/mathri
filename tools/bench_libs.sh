#!/bin/zsh
# The libraries that tests/bench_table.c compares Mathri with, beside the system's libm: static
# libraries built from source with the compiler of the bench (docs/timings.md says why).
#
#   tools/bench_libs.sh [DIR]        # default: build/bench-libs
#
# Downloads the sources below into DIR/dl (about 200 MB; what is there already is kept) and writes
# DIR/lib{musl,llvm,gsl}.a, and with CORE_MATH=DIR (a CORE-MATH checkout; default ../core-math when
# it exists) DIR/libcm.a. A library that is already there is not built again: delete it to rebuild.
#
# So that several libms link into one program, the functions of musl are renamed musl_<f>, and those
# of LLVM-libc, which are C++ templates and inline functions in headers, get wrappers llvm_<f>.
# CC, CXX (default cc, c++) and XCFLAGS as in tools/bench_table.sh.
set -e
setopt extendedglob
R=${0:A:h:h}
D=${1:-$R/build/bench-libs}; mkdir -p $D/dl; D=${D:A}
CC=${CC:-cc}; CXX=${CXX:-c++}
XF=(${=XCFLAGS:-})
MUSL=1.2.6;   MUSL_COMMIT=9fa28ece75d8a2191de7c5bb53bed224c5947417
LLVM=23.1.8;  LLVM_COMMIT=14f30cd491b3e5a60328599532a421dd486af82f
GSL=2.9;      GSL_SHA256=9af74cd9f2dde82f36eb9bab12b6c56e408f2f635f56e0b117cb29ba6dd1b31e
CORE_MATH=${CORE_MATH-$R/../core-math}

# checkout DIR URL TAG COMMIT [SPARSE...]: a shallow clone, at the commit it should be at
checkout() {
  if [[ ! -d $1/.git ]]; then
    git -c advice.detachedHead=false clone -q --depth 1 ${5:+--filter=blob:none} ${5:+--sparse} -b $3 $2 $1
    [[ -z ${5:-} ]] || git -C $1 sparse-checkout set ${@:5}
  fi
  # the tag may be annotated: compare the commits
  [[ $(git -C $1 rev-parse HEAD) == $(git -C $1 rev-parse $4'^{commit}') ]] || { echo "$1 is not at $4" >&2; exit 1; }
}

if [[ ! -f $D/libmusl.a ]]; then
  # a mirror of git.musl-libc.org
  checkout $D/dl/musl-$MUSL https://github.com/kraj/musl v$MUSL $MUSL_COMMIT
  M=$D/dl/musl-$MUSL; B=$D/obj-musl; rm -rf $B; mkdir -p $B/include/bits
  ARCH=$(uname -m); [[ $ARCH == arm64 ]] && ARCH=aarch64
  sed -f $M/tools/mkalltypes.sed $M/arch/$ARCH/bits/alltypes.h.in $M/include/alltypes.h.in > $B/include/bits/alltypes.h
  cp $M/arch/$ARCH/bits/syscall.h.in $B/include/bits/syscall.h
  # Mach-O has no aliases, and the renamed functions need none
  sed 's/^#define weak_alias.*/#define weak_alias(old, new) struct weak_alias_unused\n#define weak_alias_elf(old, new) \\/' \
    $M/src/include/features.h > $B/include/features.h
  srcs=()
  for f in $M/src/math/*.c $M/src/complex/*.c; do
    b=${${f:t}:r}
    [[ $b == *l && $b != ceil ]] && continue  # long double
    [[ $b == (cimagf#|crealf) ]] && continue  # <complex.h> has them as macros
    [[ -f $M/src/math/$ARCH/$b.c ]] && f=$M/src/math/$ARCH/$b.c
    srcs+=($f)
    [[ $b == __* || $b == *_data ]] || echo "#define $b musl_$b"
  done > $B/rename.h
  # defined in the files of other functions
  for b in erfc y0 y1 yn; do echo "#define $b musl_$b\n#define ${b}f musl_${b}f"; done >> $B/rename.h
  flags=(-std=c99 -ffreestanding -nostdinc -frounding-math -fno-strict-aliasing -ffp-contract=off -w -O3 $XF
    -D_XOPEN_SOURCE=700 -include $B/rename.h -I$B/include -I$M/arch/$ARCH -I$M/arch/generic -I$M/src/include
    -I$M/src/internal -I$M/include)
  print -l $srcs | xargs -P 16 -I{} sh -c 'f=$1; b=$2; shift 2; exec "$@" -c "$f" -o "$b/$(basename "$f" .c).o"' _ {} $B $CC $flags
  ar rcs $D/libmusl.a $B/*.o
  # a function not renamed would take the place of the system's in the bench
  nm -g $D/libmusl.a 2>/dev/null | grep -E ' [TDSC] _?[a-z]' | grep -vE ' _?musl_' && { echo "$D/libmusl.a: names that are not renamed" >&2; exit 1; }
fi

if [[ ! -f $D/libllvm.a ]]; then
  checkout $D/dl/llvm-$LLVM https://github.com/llvm/llvm-project llvmorg-$LLVM $LLVM_COMMIT \
    libc/shared libc/src/__support libc/src/math libc/src/complex libc/hdr libc/include
  L=$D/dl/llvm-$LLVM/libc; B=$D/obj-llvm; rm -rf $B; mkdir -p $B
  one=(acos acosf acoshf acospif asin asinf asinhf asinpi asinpif atan atanf atanhf cbrt cbrtf cos cosf coshf cospif
    erff exp exp10 exp10f exp10m1f exp2 exp2f exp2m1f expf expm1 expm1f log log10 log10f log1p log1pf log2
    log2f logf rsqrtf sin sinf sinhf sinpif tan tanf tanhf tanpif)
  two=(atan2 atan2f hypot hypotf pow powf)
  for f in $one $two; do
    T=double; [[ $f == *f && $f != erf ]] && T=float
    P="$T x"; A=x; (( ${two[(Ie)$f]} )) && { P="$T x, $T y"; A="x, y"; }
    print "#include \"shared/math/$f.h\"\nextern \"C\" $T llvm_$f($P) { return LIBC_NAMESPACE::shared::$f($A); }" > $B/$f.cpp
  done
  print -l $one $two | xargs -P 8 -I{} $CXX -std=c++17 -O3 -fno-exceptions -fno-rtti -fno-math-errno -frounding-math -w $XF \
    -DLIBC_NAMESPACE=mathri_bench_llvm_libc -I$L -c $B/{}.cpp -o $B/{}.o
  ar rcs $D/libllvm.a $B/*.o
fi

if [[ ! -f $D/libgsl.a ]]; then
  T=$D/dl/gsl-$GSL.tar.gz
  [[ -f $T ]] || curl -sSL -o $T https://ftpmirror.gnu.org/gsl/gsl-$GSL.tar.gz
  [[ $(shasum -a 256 $T) == $GSL_SHA256* ]] || { echo "$T: wrong checksum" >&2; exit 1; }
  rm -rf $D/dl/gsl-$GSL; tar xzf $T -C $D/dl
  cd $D/dl/gsl-$GSL
  { ./configure --disable-shared CC=$CC CFLAGS="-O3 ${XF[*]}" && make -j16 } > $D/gsl.log 2>&1 || { tail $D/gsl.log; exit 1; }
  cp .libs/libgsl.a $D/libgsl.a
  cd $D
fi

if [[ ! -f $D/libcm.a && -d $CORE_MATH/src/binary64 ]]; then
  CM=${CORE_MATH:A}; B=$D/obj-cm; rm -rf $B; mkdir -p $B
  # as CORE-MATH's perf.sh compiles them, but for its -march=native
  for d in $CM/src/binary{32,64}/*/Makefile; do
    f=$(sed -n 's/^FUNCTION_UNDER_TEST *:= *//p' $d)
    [[ -z $f || $f == sincos* || $f == compoundf ]] && continue  # other signatures than the bench's
    echo ${d:h}/$f.c
  done | xargs -P 16 -I{} sh -c 'f=$1; b=$2; shift 2; exec "$@" -c "$f" -o "$b/$(basename "$f" .c).o"' _ {} $B $CC -O3 -frounding-math $XF
  ar rcs $D/libcm.a $B/*.o
  git -C $CM log -1 --format='CORE-MATH %h (%cs)'
fi
rm -rf $D/obj-*(N)
ls -l $D/*.a
