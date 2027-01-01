#!/bin/zsh
# The libraries that tests/bench_table.c compares Mathri with, beside the system's libm: static
# libraries built from source with the compiler of the bench (docs/timings.md says why).
#
#   tools/bench/bench_libs.sh [DIR]        # default: build/bench-libs
#
# Downloads the sources below into DIR/dl (about 200 MB; what is there already is kept) and writes
# DIR/lib{musl,llvm,gsl,cephes,metallic,pxfm}.a, and with CORE_MATH=DIR (a CORE-MATH checkout; default ../core-math when
# it exists) DIR/libcm.a. A library that is already there is not built again: delete it to rebuild.
#
# So that several libms link into one program, the functions of musl are renamed musl_<f>, and those
# of LLVM-libc, which are C++ templates and inline functions in headers, get wrappers llvm_<f>. Every
# external name of Cephes gets the prefix cephes_. Metallic and pxfm, which are Rust crates, get wrappers
# metallic_<f> and pxfm_f_<f>; they are built with the toolchain RUST below (cargo comes from rustup).
# CC, CXX (default cc, c++) and XCFLAGS as in tools/bench/bench_table.py: on x86 everything is compiled for the
# machine it is built on (-march=native, and rustc's target-cpu=native) unless XCFLAGS and RUSTFLAGS say otherwise.
# For macOS and Linux; on Windows bench_table.py times MinGW's libm only.
set -e
setopt extendedglob
R=${0:A:h:h}
D=${1:-$R/build/bench-libs}; mkdir -p $D/dl; D=${D:A}
CC=${CC:-cc}; CXX=${CXX:-c++}
if [[ $(uname -m) == x86_64 ]]; then
  XCFLAGS=${XCFLAGS--march=native}; export RUSTFLAGS=${RUSTFLAGS--C target-cpu=native}
fi
XF=(${=XCFLAGS:-})
MUSL=1.2.6;   MUSL_COMMIT=9fa28ece75d8a2191de7c5bb53bed224c5947417
LLVM=23.1.8;  LLVM_COMMIT=14f30cd491b3e5a60328599532a421dd486af82f
GSL=2.9;      GSL_SHA256=9af74cd9f2dde82f36eb9bab12b6c56e408f2f635f56e0b117cb29ba6dd1b31e
# the archives of netlib have no version; its functions carry those of their last change, up to 2.9
CEPHES=(cmath edd158659ecf529ccc5d5eb22c1ef2792ad9204cd1e6823bf082b3c05b3be421
  single e82d54c877efd4fee5b77acb568cbefd14176e6f115e9d5c199324bab4f8483b
  cprob fae184467171ac96a1d7c6378618dcedeb2c8f04ff1237de8f77c16986c9111c
  ellf 80e5674a2e1fd162de5377710d812d6e99b8678b9de3c8c0c3f63fca71d7b9f3
  bessel b0f9c60164af1a91ac6bcef08b7bcb8b2bb8d4c325f48b7b78702bd515a6e43f
  misc 4afe0c1873283a03de023f2f2348a15d24b177e478ddab7e56372ad24b4e3062
  c9x-complex c5a5a808b394214694cfe3d86f6467547bb2f36bd848bc126a57fd77162b9d29)
METALLIC=0.3.2; METALLIC_COMMIT=9ee1f3496dc44812c264923bbbf2d771192db0f0
PXFM=0.2.4;     PXFM_COMMIT=12b3f63d39f38b342c46034247b69974184bae2b
RUST=1.99.1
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
  # both results through pointers: returned as a struct instead, once inlined
  pair=(sincos sincosf)
  for f in $pair; do
    T=double; [[ $f == *f ]] && T=float
    print "#include \"shared/math/$f.h\"\nstruct pair { $T s, c; };\nextern \"C\" pair llvm_$f($T x) { pair r; LIBC_NAMESPACE::shared::$f(x, &r.s, &r.c); return r; }" > $B/$f.cpp
  done
  print -l $one $two $pair | xargs -P 8 -I{} $CXX -std=c++17 -O3 -fno-exceptions -fno-rtti -fno-math-errno -frounding-math -w $XF \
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

if [[ ! -f $D/libcephes.a ]]; then
  S=$D/dl/cephes; mkdir -p $S
  for d h in $CEPHES; do
    [[ -f $S/$d.tgz ]] || curl -sSfL -o $S/$d.tgz https://www.netlib.org/cephes/$d.tgz
    [[ $(shasum -a 256 $S/$d.tgz) == $h* ]] || { echo "$S/$d.tgz: wrong checksum" >&2; exit 1; }
    rm -rf $S/$d; mkdir $S/$d; tar xzf $S/$d.tgz -C $S/$d
  done
  # an assignment to a cast, which only old GCCs took (in clgamf, which is not timed)
  sed -i.orig 's/cimagf(c) +=/__imag__ c +=/' $S/c9x-complex/c9x-complex/cgammaf.c
  B=$D/obj-cephes; rm -rf $B; mkdir -p $B
  # sqrt is the instruction, for which Cephes' makefile takes assembly; floor, frexp and ldexp are Cephes' own
  srcs=($S/cmath/{acosh,asin,asinh,atan,atanh,cbrt,chbevl,const,cosh,exp,exp2,exp10,fabs,floor,isnan,log,log2,log10,polevl,pow,powi,sin,sindg,sinh,tan,tandg,tanh,unity}.c
    $S/cprob/{expx2,gamma,igam,incbet,ndtr,ndtri}.c $S/ellf/{ellie,ellik,ellpe,ellpk}.c
    $S/misc/{beta,dawsn,expn,fresnl,psi,rgamma,shichi,sici,zeta,zetac}.c $S/bessel/{hyperg,i0,i1,iv,j0,j1,k0,k1,kn}.c
    $S/single/*f.c~*/(clogf|cmplxf|mtstf|sqrtf).c $S/c9x-complex/c9x-complex/{clog,cmplx,cgamma}{,f}.c)
  # Cephes' own prints every error, an overflow for one, to the standard output
  echo 'int merror = 0; int mtherr(char *name, int code) { merror = code; return 0; }' > $B/mtherr.c
  srcs+=($B/mtherr.c)
  # bessel has no mconf.h: it takes that of misc. Compiled twice: the first time to learn the names. ANSIC is from mconf.h, which chbevlf.c does not include:
  # without it chbevlf takes a double where its callers pass a float
  : > $B/rename.h
  for pass in 1 2; do
    rm -f $B/*.o(N)
    print -l $srcs | xargs -P 16 -I{} sh -c 'f=$1; b=$2; shift 2; exec "$@" -c "$f" -o "$b/$(basename "$f" .c).o"' _ {} $B \
      $CC -std=gnu89 -DANSIC=1 -O3 -fno-math-errno -w -include $B/rename.h -I$S/misc $XF
    if [[ $pass == 1 ]]; then
      nm -g $B/*.o | sed -nE 's/^[0-9a-f]+ [TDSBCR] _?([A-Za-z][A-Za-z0-9_]*)$/#define \1 cephes_\1/p' | sort -u > $B/names.h
      mv $B/names.h $B/rename.h
    fi
  done
  ar rcs $D/libcephes.a $B/*.o
  # a function not renamed would take the place of the system's in the bench
  nm -g $D/libcephes.a 2>/dev/null | grep -E ' [TDSBCR] _?[A-Za-z]' | grep -vE ' _?cephes_' && { echo "$D/libcephes.a: names that are not renamed" >&2; exit 1; }
fi

# rust_lib NAME PREFIX DEPENDENCIES ONE TWO ONEF TWOF [THREE THREEF PAIR PAIRF]: libNAME.a of a crate NAME, with a
# wrapper NAME_<f> of each function <f> named in the lists: of binary64 functions of one and of two arguments, then of
# binary32 ones, then those of three arguments, and those of one with two results, which the wrapper returns as a C struct. PREFIX is that of the crate's own names (f_sin). With link-time optimization the function is
# compiled into its wrapper, so that the wrapper costs nothing.
rust_lib() {
  local B=$D/obj-$1 f; rm -rf $B; mkdir -p $B/src
  print -- "[package]\nname = \"bench_$1\"\nversion = \"0.0.0\"\nedition = \"2024\"\n[lib]\ncrate-type = [\"staticlib\"]
[dependencies]\n$3\n[profile.release]\nopt-level = 3\nlto = \"fat\"\ncodegen-units = 1\npanic = \"abort\"\n[workspace]" > $B/Cargo.toml
  {
    for f in ${=4}; do echo "#[unsafe(no_mangle)] extern \"C\" fn $1_$2$f(x: f64) -> f64 { $1::$2$f(x) }"; done
    for f in ${=5}; do echo "#[unsafe(no_mangle)] extern \"C\" fn $1_$2$f(x: f64, y: f64) -> f64 { $1::$2$f(x, y) }"; done
    for f in ${=6}; do echo "#[unsafe(no_mangle)] extern \"C\" fn $1_$2$f(x: f32) -> f32 { $1::$2$f(x) }"; done
    for f in ${=7}; do echo "#[unsafe(no_mangle)] extern \"C\" fn $1_$2$f(x: f32, y: f32) -> f32 { $1::$2$f(x, y) }"; done
    for f in ${=8:-}; do echo "#[unsafe(no_mangle)] extern \"C\" fn $1_$2$f(x: f64, y: f64, z: f64) -> f64 { $1::$2$f(x, y, z) }"; done
    for f in ${=9:-}; do echo "#[unsafe(no_mangle)] extern \"C\" fn $1_$2$f(x: f32, y: f32, z: f32) -> f32 { $1::$2$f(x, y, z) }"; done
    echo "#[repr(C)] pub struct Pair<T>(T, T);"
    for f in ${=10:-}; do echo "#[unsafe(no_mangle)] extern \"C\" fn $1_$2$f(x: f64) -> Pair<f64> { let r = $1::$2$f(x); Pair(r.0, r.1) }"; done
    for f in ${=11:-}; do echo "#[unsafe(no_mangle)] extern \"C\" fn $1_$2$f(x: f32) -> Pair<f32> { let r = $1::$2$f(x); Pair(r.0, r.1) }"; done
  } > $B/src/lib.rs
  (cd $B; cargo +$RUST build -q --release)
  # one object has the crate and what it uses of std; the archive's others are Rust's compiler-rt, whose __muldc3
  # and the like would take the place of the system's in the other libraries. Of that object only the wrappers
  # stay external, as both crates bring the same names of std
  (cd $B; ar x target/release/libbench_$1.a
    if [[ $OSTYPE == darwin* ]]; then ld -r -exported_symbol "_$1_*" bench_$1-*.o -o $1.o
    else ld -r bench_$1-*.o -o $1.o; objcopy -w --keep-global-symbol="$1_*" $1.o; fi)
  rm -f $D/lib$1.a; ar rcs $D/lib$1.a $B/$1.o
}
# the functions of C23 that the bench times of both crates, and of CORE-MATH; tests/bench_table.c has the same list
one=(sin cos tan asin acos atan sinh cosh tanh asinh acosh atanh sinpi cospi tanpi asinpi acospi atanpi exp exp2 exp10
  expm1 exp2m1 exp10m1 log log2 log10 log1p log2p1 log10p1 cbrt rsqrt erf erfc tgamma lgamma)
two=(hypot atan2 atan2pi pow)
onef=(${^one}f); twof=(${^two}f)

if [[ ! -f $D/libmetallic.a ]]; then
  # without tests/, whose cases take 1 GB
  checkout $D/dl/metallic-$METALLIC https://github.com/jdh8/metallic-rs $METALLIC $METALLIC_COMMIT src benches examples
  rust_lib metallic "" "metallic = { path = \"$D/dl/metallic-$METALLIC\" }\nfast_polynomial = \"=0.4.1\"\nnum-traits = \"=0.2.19\"" \
    "$one" "$two" "$onef" "$twof"
fi

if [[ ! -f $D/libpxfm.a ]]; then
  checkout $D/dl/pxfm-$PXFM https://github.com/awxkee/pxfm $PXFM $PXFM_COMMIT
  more=(cosm1 cot csc sec sinc sincpi erfinv erfcinv erfcx logistic logit sqrt1pm1
    cotpi digamma i0 i0e i1 i1e i2 j0 j1 jincpi k0 k0e k1 k1e log1pmx rcbrt rerf sinmx trigamma y0 y1); moref=(${^more}f)
  more2=(beta cathetus gamma_p gamma_q lnbeta powm1); more2f=(${^more2}f)
  rust_lib pxfm f_ "pxfm = { path = \"$D/dl/pxfm-$PXFM\", features = [\"gamma\", \"bessel\", \"erf\"] }" \
    "$one $more" "$two $more2" "$onef $moref k2f" "$twof $more2f" \
    betainc_reg "betainc_regf hypot3f" "sincos sincospi" "sincosf sincospif"
fi

if [[ ! -f $D/libcm.a && -d $CORE_MATH/src/binary64 ]]; then
  CM=${CORE_MATH:A}; B=$D/obj-cm; rm -rf $B; mkdir -p $B
  # as CORE-MATH's perf.sh compiles them, but for its -march=native
  for d in $CM/src/binary{32,64}/*/Makefile; do
    f=$(sed -n 's/^FUNCTION_UNDER_TEST *:= *//p' $d)
    [[ -z $f || $f == compoundf ]] && continue  # another function than compoundn
    echo ${d:h}/$f.c
  done | xargs -P 16 -I{} sh -c 'f=$1; b=$2; shift 2; exec "$@" -c "$f" -o "$b/$(basename "$f" .c).o"' _ {} $B $CC -O3 -frounding-math $XF
  ar rcs $D/libcm.a $B/*.o
  git -C $CM log -1 --format='CORE-MATH %h (%cs)'
fi
rm -rf $D/obj-*(N)
ls -l $D/*.a
