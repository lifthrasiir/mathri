# Timings

The timings behind the graphs of the [README](../README.md#performance), of the pages under `docs/` and of the
[speed page](#the-speed-page) were all taken the same way, those of a machine all on it, so that they compare with
each other. This page says how.

## What a timing means

A timing is a pair, **latency / throughput**, both in core cycles, of an Apple M4 performance core unless
it says otherwise:

- **latency**: cycles per call when each input depends on the previous result, so that the calls cannot
  overlap: `x + (y & 0)`, where `y` is the previous result and the compiler does not know that the mask is
  zero. That adds 5 cycles to every function's latency (an `and` and an addition), and leaves `x` as it is
  whatever `y` is, an infinity or a NaN too;
- **throughput** (reciprocal): cycles per element over independent inputs. For an SPMD version
  (`_x2` … `_x16`) both are per element, the latency of a call.

The files have the timings of programs, not of the public names spelled the same: where `_cr` is
faster than a `_pN` program on a target, the public name runs `_cr` there and the program serves only the
SPMD versions, or a higher `_pN` ([`names.tsv`](timings/names.tsv) tells which). The graphs show the programs that
the public names run.

An interval version (`_in`) stores both ends and is chained through `lo`; `sincos` and `sincospi` store both results
and are chained through the sine. A function of two or three arguments
is chained through its first argument: `y` of `atan2`, `x` of `hypot` and of the powers, `k` of the elliptic integrals. A complex function
is chained through both parts, the real one of its (first) argument through the real part of the result.

## Domains

Every program is timed on two sets of inputs:

- a **typical** domain, which the row states: uniform over a small range where the function does something,
  `[-π/2, π/2]` where nothing speaks against it. A function's slow paths (huge arguments, hard cases of the
  correct rounding) are rare there, as in most uses;
- **All (log-uniform)**: the whole domain of the function, at every magnitude. An input is a floating-point
  number drawn uniformly from those of the domain, so that every binade, and either sign, is as likely as
  any other (the subnormal numbers count as one binade). Many results are then trivial: half the inputs of
  `exp` are so small that it is 1, and most of the others overflow or underflow. What the row shows is how a
  function does on inputs that follow no pattern, where its branches are not predictable.

Both leave out the infinities, NaN and 0. [`timings/domains.tsv`](timings/domains.tsv) lists both sets for
every function; `fams` and `cfams` of `tests/bench_table.c` define them. In them `±[a, b]` is `[a, b]` with
either sign, and each argument is drawn by itself. Of the integers `n`, the typical ones are uniform, the others
`±2^e` rounded towards 0, `e` uniform in `[0, 63)`, or in `[0, 31)` for an `int` (`jn`). A function whose domain has isolated holes (the
poles of `tgamma` at the negative integers) gets them too. Where a pair would be outside the domain, `x < 0`
with a `y` that is not an integer (`pow`) or an even `n` (`rootn`), `|x|` takes the place of `x`; for `cathetus`, `x` and `y` are exchanged where `|y| > |x|`.

The graphs of the README and of the pages give the typical domain. The inputs are pseudo-random from a fixed
seed, the same in every build and for every library.

## Method

`tests/bench_table.c` times every program of `mathri.h`, `mathri_special.h` and `mathri_complex.h`, and the
libraries' functions, on the same inputs, each through a pointer to it:

- 2<sup>18</sup> inputs, in chunks that take a fraction of a millisecond each (longer for slow functions). A chunk is
  timed at least three times, its inputs shuffled among themselves before each, so that no sequence of inputs
  repeats: the branch predictor learns a repeated sequence, and a branchy function then times up to a third
  faster than on fresh inputs;
- the minimum of each chunk over its repetitions, and the sum of these over the chunks. What interrupts one
  repetition of a chunk leaves the others alone, so that the result hardly depends on what else the machine does;
- before and after each chunk a gauge (below) that tells whether the process had a free core of the right kind. A
  chunk without two undisturbed repetitions that agree within 3% is timed again, for a while;
- every build run once, then all of them again in the same order (`tools/bench/bench_table.py`, `RUNS`: 2, on Linux 3), on
  Linux once more with fixed addresses, each run with Mathri's objects linked in another order (the first in that of
  the sources, the others in random ones, the same in every bench), then up to three times more the functions of which the best two runs do not agree within 10%; and the
  minimum of the runs. Now and then a function is slow for all of a launch, up to 4.6 times, on an idle machine and by
  the core's counter too ([below](#slow-launches)).

`tests/bench_cycles.h` does this. The method before it, three repetitions of all 2<sup>18</sup> inputs
and the minimum of the three, agrees with it on an idle M4: over 424 programs the medians
differ by less than 0.5%, and all latencies and 98% of the throughputs are within 5%. With 20 busy processes
on its 10 cores, all latencies and 95% of the throughputs of 232 programs stay within 5% of those of the idle machine;
with the old method, 82% and 76% did.

### The cycles

| System | Cycles |
|---|---|
| macOS | the core's count for the process (`proc_pid_rusage`) |
| Linux | the core's count in user mode (`perf_event_open`), if `/proc/sys/kernel/perf_event_paranoid` is at most 2 |
| Windows, and Linux without a counter (most virtual machines) | the time (on x86 by the TSC), times the clock |

Windows lets no ordinary process read the counters of the core, and what it calls the cycles of a thread
(`QueryThreadCycleTime`) are ticks of the TSC, whose rate is fixed. There the clock is measured right before and
after each chunk, by a chain of dependent instructions of known latency (64-bit multiplications of 3 cycles on
x86, additions of 1 on AArch64); a chunk with clocks that differ by more than 1% is timed again. At the start a
second chain, of another instruction, checks that latency, and the first one checks the counter where there is
one. Where both are possible they agree, with medians within 0.5%: on the M4 the cycles from the clock are within 5%
of the counted ones for 99% of the latencies and 97% of the throughputs, on a Zen 5 (Ryzen 7 9700X, WSL2) for 98%
and 88%, where two runs with the counter agree as well as that. `progress.log` says which it was, `counter` or `clock`.

### Slow launches

On the Zen 5 some functions have two speeds, each launch one of them. `mathri_sinhc_p0` in round-down takes 94
or 314 cycles per element, nothing between, and `mathri_erfcinvf_in` is slow in the same launches. It is the
addresses that the launch gets: of ten launches each, 3 to 7 were slow with the system's random addresses, also with the
process tied to one processor (`taskset`), and none with fixed ones (`setarch -R`). What about the addresses
matters is not known, nor whether the slow launches on the M4 have the same cause.

Two launches can both be slow, and then agree. Fixed addresses alone are no remedy: they are the same in every launch, and with
them 655 of the 55,808 Mathri cells had a throughput more than 25% above their best. Hence several launches with
random addresses, one with fixed ones, and the minimum.

The order in which the objects are linked matters too, and no number of launches shows it: with the same objects,
`mathri_atan_in` in round-down has a latency of 266 cycles in every launch of one program, and 90 in those of four
others that differ only in the order of linking. On the M4 `mathri_cexp2_pe3` without FMA takes 82 cycles an element
instead of 54 where its code is in certain 4 KB of every 16 KB, whatever its alignment. Such functions are few: over six random
orders, the slowest was within 4% of the fastest for 99% of the latencies of 122 programs, and within 8% for 99% of the
throughputs. The place of a function in a program is the matter of whoever links it, so the library cannot choose it.
Hence each run has an order of its own. The timings before 2027-01-01 are of one order, but for those taken again.

### A busy machine

A counter tells how many cycles pass, not why: when another process runs on the other thread of the core (SMT),
or this one on an efficiency core, a function takes more of them. The gauge is the time of a loop with as many
independent instructions as the core can start, divided by that of the chain, so that the clock cancels out. It rises when the core is
shared or narrower. A chunk counts if both of its gauges are within 5% of a free core's. After eight in a row that
are not, the process moves to another core, of those its affinity allows (not on macOS, which has no
affinity). On Windows it also runs at high priority.

This needs a free core now and then. On the Zen 5 (8 cores, Windows), with 8 busy processes 97% of the latencies and 85% of the
throughputs stay within 5% of those of the idle machine, where a second idle run gives 99% and 92%. With 16, both threads of
every core are busy all the time, and the numbers are too high. This is reported: `noisy.tsv` lists the cells of which less than 90%
of the chunks were ever undisturbed, judged by the lowest gauge of all runs, to be timed again. Not detected are other
processes that fill the shared cache or the memory's bandwidth.

In a virtual machine that does not tie its processors to cores, such as WSL2, moving to another processor may not
lead away from a busy core.

On Windows `MATHRI_BENCH_GUARD=1` keeps other processes off the core's other thread, by a sleeping thread of its own. The
timings then hardly change even with 16 busy processes, but they are not those of a free core: the
throughputs are 20% higher at the median, as the core splits some of its resources between two threads even when one
sleeps. Compare guarded timings only with each other, and do not import them.

### The rounding modes

There are timings for four rounding modes: round-to-nearest (RN) and, with `tests/bench_table.c` built with
`-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, round-down (RD),
round-up (RU) and round-toward-zero (RZ). The inputs are made in round-to-nearest, and the mode is set
around the timing only.

### Other machines

`tools/bench/bench_table.py OUTDIR` runs on macOS, Linux and Windows (with MinGW-w64), on AArch64 and x86-64. On x86 it
compiles with `-march=native`, and times only the vector widths that the processor has.
`tools/bench/doc_tables.py --import OUTDIR --arch NAME` keeps the timings of another machine beside those of the M4.

## Mathri

Mathri is built from `c/` with `-O3 -DMATHRI_IMPLS=1` (`c/Makefile` adds `-std=c99 -ffp-contract=off
-fno-math-errno`), once with FMA and once with `-DMATHRI_NO_FMA`, and `tests/bench_table.c` with
`-O3 -std=gnu99 -ffp-contract=off -fno-math-errno`, all with Apple clang 21.0.0 (clang-2100.3.34.2) on
macOS 27.0.1, whose default target is `-mcpu=apple-m1`. The public names run the programs chosen for the M4
(`MATHRI_M4`), not those of other processors. The graphs of the pages give the FMA build
alone, in round-to-nearest. The timings of Cephes, Metallic and pxfm were taken
on 2026-12-27, those of Mathri from 2026-12-27 to 2026-12-29 (the programs changed since), those of the other libraries on 2026-12-26; those of the 95 special functions
added later, from `acosd` to `zetaf`, and of the libraries' functions for them, on 2026-12-29.

`tools/bench/bench_table.py OUTDIR` runs the twelve builds (Mathri with and without FMA and the libraries, in four
modes), and `tools/bench/doc_tables.py --import OUTDIR` puts their timings into the files below, from which
`tools/bench/site_speed.py` makes the speed page and [the graphs](#the-graphs). The Mathri cells are measured
again whenever a program changes; the libraries' cells need not be, and stay comparable as long as the
machine, its system and the method stay the same.

## The files

The timings are kept in `docs/timings/`, as tables of tab-separated columns with a header line. They hold
everything that the graphs show, and only the files are edited by the tools' `--import`:

| File | Columns | |
|---|---|---|
| [`mathri.tsv`](timings/mathri.tsv), [`mathri-special.tsv`](timings/mathri-special.tsv), [`mathri-complex.tsv`](timings/mathri-complex.tsv) | `arch function program lanes fma domain mode latency throughput` | the programs of each header; `lanes` is 1 for the scalar one, else that of `_xL` |
| [`libm.tsv`](timings/libm.tsv) | `arch library function name domain mode latency throughput` | the libraries; `function` is Mathri's name for it, `name` the library's |
| [`names.tsv`](timings/names.tsv) | `arch fma function accuracies lanes program` | the program that the public names `mathri_<function>_<accuracy>` run |
| [`domains.tsv`](timings/domains.tsv) | `function domain set` | the inputs |
| [`claims.tsv`](timings/claims.tsv) | `library arch function name mode part ulp kind source` | what each library says of its accuracy |
| [`accuracy.tsv`](timings/accuracy.tsv) | `arch library function name domain mode part inputs max_ulp misrounded wrong at` | the errors measured |

`arch` is the machine, `apple-m4` or `ryzen-9700x` ([below](#the-ryzen-7-9700x)); `fma` is `yes` or `no`, the build; `domain` is `typical` or
`log-uniform`; `mode` is `RN`, `RD`, `RU` or `RZ`; the timings are in core cycles; `accuracies` is a list
like `cr,p0-p3`.

## The speed page

`site/speed/` is a page that sets the cycles of every public name against its accuracy, beside the libraries, and tells which
programs are off the Pareto frontier: slower than a library's function, or another program of Mathri, that is at
least as accurate. `.github/workflows/pages.yml` publishes `site/` whenever it or the timings change. To open it from a
checkout, write its data first:

    tools/bench/site_speed.py && open site/speed/index.html

* A library stands at the error it claims, or at the largest one measured on these inputs when that is larger or
  it claims nothing; at correct rounding only when it claims that. One with results of the wrong kind is no rival.
* `_in` is compared with two calls of a correctly rounded function, in RD and in RU. Its latency is the sum of theirs,
  less the 5 cycles that the bench adds to each and the pair would have once; changing the mode is not counted.
* A gap of 10% or less is taken for noise.
* It shows one CPU at a time, and of the others the number of functions with a gap. The errors of the libraries were measured
  on the M4 only, and count for the Ryzen too, those of glibc although it is another version there.
* The latency of an SPMD version is compared with those of the same width only, its throughput with the scalar ones too.

## The graphs

`tools/bench/site_speed.py` also draws the graphs of the README and of `docs/` (`tools/bench/speed_svg.py`), into `site/speed/inserts/`. They are
not committed: the pages refer to those that `pages.yml` publishes with the speed page, and need no change when
the timings do. All are of the FMA build and scalar programs, with logarithmic axes:

* `<function>.<arch>.svg`: the programs of a function, in round-to-nearest on the typical domain, in black, and the libraries, in gray and
  without their names. `cr` and the `pN` are joined in this order. A label like `cr p0` stands for one program that
  runs for both, or for two whose dots coincide.
* `overview.<arch>.svg`: the functions of `mathri.h`, relative to the best library ([README](../README.md#performance)).
* `configs.<arch>.svg`: [below](#beyond-the-usual-case).

`tools/bench/doc_tables.py` tells which functions with timings no page has a graph of.

### Beyond the usual case

The README shows round-to-nearest on the typical domain. These graphs have the medians and the quartiles of `_cr` there and in three other
cases, relative to the best library as in the README. The directed modes, which hardly differ, are one case: of each function, the geometric mean over RD, RU and RZ.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/configs.ryzen-9700x.svg" alt="Mathri _cr against the best libm on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/configs.apple-m4.svg" alt="Mathri _cr against the best libm on Apple M4" width="49%"></a>
</p>

`_cr` is faster than the best library for more than half of the functions in the README's case only. In the directed modes many programs set
round-to-nearest and restore the mode, which costs [many cycles](#the-ryzen-7-9700x); but "best" is by speed alone, and a library that is
made for round-to-nearest may give results there that are wrong in many digits.

## The accuracy of the libraries

What a library promises and what a measurement finds are kept apart: a function with no misrounded result in
`accuracy.tsv` need not be correctly rounded (one whose error reaches 0.501 ulp seldom shows it), and only `cr`
in `claims.tsv` says that its authors hold it to be.

**`claims.tsv`** (`tools/bench/libm_claims.py`) has the errors, in ulps, that the documentation or the source of the
library gives, for each mode. `kind` is `cr` (correctly rounded, in this mode), `stated` (a bound or a worst
case), `tested` (the largest error the authors recorded in their tests, which is no bound: glibc's
`libm-test-ulps`, in whole ulps, where 0 stands for a function without an entry; LLVM-libc's "1 ULP"; and the
peak relative errors in the comments of Cephes, as the most ulps they can be) or `none`. Apple says nothing, GSL
only that its elliptic integrals have a relative error of about 2·10<sup>-16</sup>, and musl gives numbers for
14 functions. Cephes' numbers for the complex functions, relative to the modulus, and those that are partly
absolute (`lgam`, `psi`, the Bessel functions J and Y, `Ci` and `Chi`), are left out. Metallic says that all of its functions are correctly rounded, in round-to-nearest. pxfm says
so of some; of others its comments give a "Max ULP" (mostly 0.5), which its README calls the measured maximum error
and which counts as `tested`, and of a few, `pow` among them, nothing. Neither says anything of the other
modes. CORE-MATH has no rows: all of its functions are correctly rounded. So is Mathri: the
names of its functions say it, and the theorems prove it.

**`accuracy.tsv`** (`tests/bench_accuracy.c`, `tools/bench/libm_accuracy.py`) has the errors measured on the
2<sup>18</sup> inputs of each domain above, in the four modes. The error is the distance from the exact value
(enclosed with [Arb](https://flintlib.org/), at the precision each input takes), not from its rounding, in
ulps of the exact value: a correctly rounded result is off by up to 0.5 ulp in round-to-nearest and
up to 1 in the other modes. `max_ulp` is the largest, at the input `at`; `misrounded` counts the results that are
not the correctly rounded one; `wrong`, those that are a NaN, an infinity or a finite number where the
exact value calls for another kind, which `max_ulp` leaves out. `part` is `re` or `im` for the parts of a complex
result, `sin` or `cos` for those of `sincos` and `sincospi`. Inputs at a pole are left out of `inputs`, and so are
the few whose value Arb does not enclose (of the incomplete gamma and beta functions, for large parameters). All of this is a lower bound of the largest error, on random
inputs, not on those that are hardest for the function. CORE-MATH is there as a check of the measurement: none
of its results is misrounded.

The two can disagree. LLVM-libc's `cr` claims all hold on these inputs, but its binary64 `pow` ("1 ULP") is wrong for
very large `|y|`, with a nonzero number, even a negative one, for 0, or `-∞` for `+∞`: 12% of its log-uniform results in
round-to-nearest are of the wrong kind. glibc's recorded errors are exceeded for several functions, most of them complex.
Metallic's and pxfm's `cr` claims all hold on these inputs, in round-to-nearest; in the other modes the errors of some
of their functions reach many digits, as neither is made for them. Two of the functions for which pxfm claims nothing are far
off in round-to-nearest too, both on the log-uniform domain: `f_logistic` is 1 where it should vanish, for `x` below about -745
(an error of `inf` ulps in the file), and `f_betaf` is off by up to 15,000 ulps; and `f_cosm1f` ("0.5") by 0.57.

## The libraries

A library has one timing, of a build for a target with FMA, as every AArch64 is: compare it with
Mathri's with FMA, not with that of the FMA-free variant. The libraries are Apple's, glibc, musl, LLVM-libc, CORE-MATH, GSL,
Cephes, Metallic and pxfm. The graphs compare speed alone: of these only CORE-MATH, LLVM-libc
for most of its functions and, in round-to-nearest, Metallic and pxfm for some of its functions promise correct
rounding, and the errors of GSL and Cephes can be many ulps.

musl, LLVM-libc, GSL, Cephes and CORE-MATH are static libraries that `tools/bench/bench_libs.sh` downloads and builds, with
the same Apple clang, for the same default target and with `-O3`, whatever their own default is, so that they
differ from Mathri in the source only. It builds Metallic and pxfm, which are written in Rust, with rustc.

### Apple

The system libm of macOS 27.0.1 (`libsystem_m`), on the machine below. It has `sinpi`, `cospi`, `tanpi` and
`exp10` (and their binary32 versions) only as `__sinpi`, …, `__exp10f`, `sincos` and `sincospi` as the functions behind
`__sincos` and `__sincospi` of its `<math.h>`, `__sincos_stret`, …, which return a struct, `j0`, `j1`, `y0` and `y1` in
binary64 only, and no `exp2m1`, `exp10m1`, `log2p1`,
`log10p1`, `asinpi`, `acospi`, `atanpi`, `atan2pi` or `rsqrt`; of the complex functions it has those of C99.

### glibc

The libm of glibc 2.39 (Ubuntu 24.04.4 LTS, package `libc6` 2.39-0ubuntu8.14, built by Ubuntu with GCC
for generic AArch64), measured in a Linux virtual machine on the same Mac: Lima 2.2.0 with
Apple's Virtualization.framework (`vmType: vz`, 8 virtual CPUs, 8 GB), kernel 6.8.0-155-generic.
`tests/bench_table.c` was compiled there with Ubuntu's clang 20.1.2 and the same flags, and
calls glibc's shared `libm.so.6`. glibc 2.39 has no `sinpi`,
`cospi`, `tanpi`, `asinpi`, `acospi`, `atanpi`, `atan2pi` or `rsqrt`, and gets `exp2m1`, `exp10m1`,
`log2p1` and `log10p1` only from 2.40. Of the complex functions it has those of C99 and `clog10`. It has
`sincos`, and `j0`, `j1`, `y0` and `y1` in both formats.

`sincos` of glibc, musl and CORE-MATH writes its results through two pointers; the bench calls it through a function that
returns both, whose call, stores and loads count. LLVM-libc's is compiled into such a function.

A guest of Virtualization.framework has no PMU: `perf_event_open` fails, and no cycle counter can be
read, so that the cycles come from the clock. As these timings were made before the present method, the clock was
measured at each reading of the count (by four chains of 2<sup>18</sup> adds, about 60 µs, the fastest of them):
it moves with the host's load (a performance core runs at 4.4 GHz alone and about 4.0 GHz in a long bench), and one
calibration at the start was off by up to 10%.

Checked against the counter: the same Mathri objects (Homebrew clang 22.1.4, `-mcpu=apple-m1` for both
targets, as Apple clang's default), timed in the guest and on macOS, agree within 5% for 97% of the
scalar latencies and 93% of the scalar throughputs, and for 100% and 93% of the SPMD ones, with medians
within 2%. Two runs in the guest agree within 5% for 95% of the programs, against 1% on macOS, so the
glibc cells carry a few percent of noise more than the others: a gap of a few percent between glibc and
another library says nothing. The tuning matters more than the guest: Linux's clang tunes for generic
AArch64 by default, and the same Mathri sources built that way ran up to 2.3 times apart on some programs
from the same sources built for `apple-m1`. glibc's cells are those of the binaries that Linux users run,
tuned for generic AArch64.

### musl

[musl](https://musl.libc.org/) 1.2.6 (commit `9fa28ece`): the binary32 and binary64 functions of `src/math/` and
`src/complex/`, compiled with musl's headers and flags but with `-O3` for its default `-Os`. They are renamed
`musl_<f>`, as a program cannot link two libms.

### LLVM-libc

[LLVM-libc](https://libc.llvm.org/math/) of LLVM 23.1.8 (commit `14f30cd4`): the functions of its header-only
`libc/shared/math/`, in its default configuration, each compiled into a function `llvm_<f>`. It has most binary32
functions, but for binary64 only some (no hyperbolic ones, no `erf`, no Γ), and no complex ones to compare.

### CORE-MATH

The correctly rounded functions of [CORE-MATH](https://core-math.gitlabpages.inria.fr/), commit
[`4499578`](https://gitlab.inria.fr/core-math/core-math/-/commit/4499578fd912c00ea5ccaeca6b793e2c5ee41bc5)
(2026-12-20). Each binary32 and binary64 function of its `src/` (`cr_<f>` in `src/binary32/<f>/<f>f.c` or
`src/binary64/<f>/<f>.c`) is compiled as CORE-MATH's own `perf.sh` does, with `-O3 -frounding-math` (but not its
`-march=native`, which Mathri's builds do not have either). `compoundf` (CORE-MATH's
`(1 + x)^y`, not `compoundn`) is left out. CORE-MATH's functions are correctly rounded in every rounding mode,
as Mathri's `_cr`. These timings come from `tests/bench_table.c`, not from CORE-MATH's `perf.sh` (which repeats
the same inputs and counts differently), so they need not match CORE-MATH's published figures.

### GSL

The [GNU Scientific Library](https://www.gnu.org/software/gsl/) 2.9, with its error handler off. It is here for
the special functions, but also has some functions of ISO C, real and complex: the function `gsl_sf_<f>`
where there is one, else that of `gsl_math.h`. A row gives the name. All are binary64: a
binary32 special function is compared with the binary64 one, its result
rounded to binary32. `pown` is compared with `gsl_pow_int`, whose `n` is an `int`, on the typical domain
only. GSL calls the system's libm (Apple's) for the elementary functions.

`i2` and `k2` are `gsl_sf_bessel_In` and `gsl_sf_bessel_Kn` with `n = 2`. The elliptic integrals get their arguments in
GSL's order, those of the third kind with `n = -ν`, and all with `GSL_PREC_DOUBLE`. GSL has no principal value for `ν > 1`:
`comp_ellint_3` is a NaN there, and `ellint_3` beyond the pole; both are too for `ν` below about `-10^102`. Outside
round-to-nearest `gsl_sf_beta_inc` often misses the end of its iteration, and takes 130,000 to 390,000 cycles on the
log-uniform domain.

### Cephes

The [Cephes](https://www.netlib.org/cephes/) library of Stephen L. Moshier, from the archives `cmath`, `single`, `cprob`,
`ellf`, `bessel`, `misc` and `c9x-complex` of netlib (which carry no version; `tools/bench/bench_libs.sh` has their checksums).
Every external name gets the prefix `cephes_`, so that its functions call each other and not the system's. `sqrt`
is the instruction, as its makefile takes assembly for it; `floor`, `frexp` and `ldexp` are Cephes' own, in C.
Its `mtherr`, which prints a line for every error, is replaced by one that prints nothing. `ANSIC` is defined for
every file: `chbevlf.c` lacks it, and `i0f`, `i1f` and `rgammaf` are wrong without it.

A row gives Cephes' name. Some functions are called through a wrapper: `comp_ellint_1` and `comp_ellint_2` are `ellpk`
and `ellpe` of `1 - k²`, `ellint_1` and `ellint_2` are `ellik` and `ellie` of `φ` and `k²`, `trigamma` is `zeta(2, x)`, `expint_e1` is `expn(1, x)`,
`i2` is `iv(2, x)`, `k2` is `kn(2, x)`, `riemann_zeta` is `1 + zetac(x)`, `hypotf` is `cabsf`, and `shi`, `chi`, `si`, `ci`,
`fresnel_s` and `fresnel_c` are each one of the two results of `shichi`, `sici` and `fresnl`, and so in binary32. Left out are:

- on the log-uniform domain, `pown` (`powi`, whose `n` is an `int`), `tgammaf` and `betainc_regf`: `gammaf` never returns for
  `x ≥ 2^24`, which it reduces by subtracting 1, nor does `incbetf` for some `b` of that size;
- `spence` and `ei`, which are not defined on the whole domain of `dilog` and `expint`;
- its `sincos`, whose argument is in degrees;
- `cacosh`, which is `i·acos(z)`, on half of the plane another branch than C's.

The timings on the log-uniform domain flatter Cephes where it gives up on large arguments: `sin`, `cos` and `tan`
return 0 beyond 2<sup>30</sup> (`sinf` and `cosf` from 2<sup>24</sup>, `tanf` beyond 8192), `sindg`, `cosdg` and `tandg` beyond
10<sup>14</sup> (from 2<sup>24</sup> in binary32). `accuracy.tsv` has these errors.

### Metallic

[Metallic](https://github.com/jdh8/metallic-rs) 0.3.2 (commit `9ee1f349`), a Rust crate of the correctly rounded
functions of C. Its `compound`, `(1 + x)^y` for a real `y`, is left out, as CORE-MATH's is.

Metallic and pxfm are compiled by rustc 1.99.1 (LLVM 23.1.1) for its default target, `apple-m1`, with
`opt-level = 3`, one codegen unit and link-time optimization, each function into a C function `metallic_<f>` or
`pxfm_<f>`, which costs no second call. So here the compiler differs from Mathri's too. Rust has no rounding modes,
and both crates are written for round-to-nearest only: their rows in the other modes tell what a caller gets who
sets one anyway. Metallic's binary64 `tgamma` and `lgamma` panic there (an index out of range) and have a row in
round-to-nearest only.

### pxfm

[pxfm](https://github.com/awxkee/pxfm) 0.2.4 (commit `12b3f63d`), a Rust crate, with its features `gamma`, `bessel` and
`erf`, compiled as Metallic is. A row gives its name, `f_<f>`. `lbeta` is its `f_lnbeta`; `sincos` and `sincospi`, which give a pair, are
returned as a C struct. Its functions that Mathri does not have (`compound`, …) are left out. The binary64
`betainc_reg` has not been compared yet. `f_powm1f` panics outside round-to-nearest, as Metallic's `tgamma`
does, and has a row in round-to-nearest only.

## The machine

A Mac mini with an Apple M4 (4 performance and 6 efficiency cores, 32 GB), macOS 27.0.1. The
performance cores run at up to 4.4 GHz, about 4.4 cycles per ns.

The timings of Mathri were taken on 2026-12-31 at commit `4df027b61` or before, and again on 2027-01-01 at commit `b623d386d` for the
835 programs that were new, of which the scalar code had changed or the SPMD code by more than some 50 instructions, or that checked the others: 40 of
these, whose timings were the same (median 1.000, 90% of the cells within 2%).
The 122 programs that changed after that, or that run code that did, were timed the same day at commit `b01ccfa46`.
So were, at commit `04a04710c`, the 33 programs of the `_pN` of `sin`, `cos` and `tan` and of the functions that run their code.
The functions with a program that was new after that, or whose machine code or that of what it runs had changed (234 with FMA and 133
without, of 390), were timed on 2027-01-02 at commit `e762eca9d`, and those more than 10% slower than before in some cell (54 and 9) in
six more runs, each of its own link order.
`sincos` and `sincosf` were timed again the same day, in three runs, with their new `_cr`; their `_p0` had not changed
(within 4% in every cell). `sincos_cr`, `sincosf_cr`, `sin_in` and `cos_in` were timed once more after that, in three
runs, when their programs of the directed modes changed. So were, in two runs, `pow`, `pown`, `powr`, `betaf`,
`log1pexp` and the binary32 special functions whose interval versions no longer change the rounding mode
([why](../DEVELOPING.md#ends-cut-from-a-kernel-or-nan)).

### The Ryzen 7 9700X

The rows `ryzen-9700x` of the files are of an AMD Ryzen 7 9700X (Zen 5, 8 cores),
in WSL2 (Ubuntu 22.04, kernel 6.18) on Windows 11, by the core's counter: those of Mathri taken on 2026-12-31 at commit
`361c672ac`, and again on 2027-01-01 at commit `e1bd12a34` for the functions with a program that was new or whose machine code had changed
(261 with FMA and 235 without, of 390), the same day at commit `04a04710c` for those that changed after that (67 and 71), and on 2027-01-02 at
commit `e762eca9d` for those that changed since (225 and 95); those of the libraries on 2026-12-30. They differ from those of the M4 in more than the machine:

- everything in C and C++ is compiled by clang 22.1.8 with `-march=native` (`znver5`), Metallic and pxfm by rustc 1.99.1 with
  `target-cpu=native`. The libraries have the versions given above, except glibc: 2.35, as Ubuntu built it;
- of Mathri there are the runs of `tools/bench/bench_table.py`, after which the best two of 160 of the 55,872 cells of the first day, and of
  169 of the 42,080 of the second, still differed by more than 10%. The functions that were suspicious, more than 10% slower than the
  time before or in one directed mode than in another, were also timed in up to four more programs, of the same objects
  [linked in another order](#slow-launches), on the first day after two to three more launches. A cell is the minimum of all of its day;
- from commit `04a04710c` on each run had a link order of its own, and the functions more than 10% slower than before were timed in six more.
  The best two runs of 21 of the 6,016 cells differed by more than 10%, and at `e762eca9d` those of 57 of the 29,968. A program whose machine code was the same as before kept the lower timing;
- the functions timed once more although nothing in them had changed, in one run of five of the eight builds, had a median of 1.00 times
  the latency and throughput of the first day, so that the two days compare;
- of the libraries there are two runs of everything, up to three more of the functions that did not agree, and more launches of
  suspicious ones, all of one program.

Setting round-to-nearest and restoring the mode, which most programs do when called in another mode, costs a median of 22 cycles
of latency and 37 of throughput per call there (at commit `af0a38ecf`), against 88 and 126 on the M4 (programs that do only that, any width).

## Other timings

Some pages also give timings taken otherwise (on an AMD Zen 5 in ns, where "libm" is that of MinGW
or of Windows; or from scratch benches with other flags, before a change). Each says how it was
measured, and none of them is comparable with those in the files.
