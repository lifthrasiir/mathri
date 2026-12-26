# Timings

The timings of the [README](../README.md#functions) and of the pages under `docs/` were all taken the same
way, on one machine, so that every cell of a table compares with every other. This page says how.

## What a cell means

A cell reads **latency / throughput**, both in core cycles of an Apple M4 performance core:

- **latency**: cycles per call when each input depends on the previous result, so that the calls cannot
  overlap: `x + (y & 0)`, where `y` is the previous result and the compiler does not know that the mask is
  zero. That adds 5 cycles to every function's latency (an `and` and an addition), and leaves `x` as it is
  whatever `y` is, an infinity or a NaN too;
- **throughput** (reciprocal): cycles per element over independent inputs. For an SPMD version
  (`_x2` … `_x16`) both are per element, the latency of a call.

A row of a page under `docs/` is of a program, not of the public name spelled the same: where `_cr` is
faster than a `_pN` program on a target, the public name runs `_cr` there and the program serves only the
SPMD versions, or a higher `_pN` ([`names.tsv`](timings/names.tsv) tells which). The cells of the tables of
functions, in the README, [special.md](special.md) and [complex.md](complex.md), are of the public names.

An interval version (`_in`) stores both ends and is chained through `lo`. A function of two arguments
is chained through its first argument: `y` of `atan2`, `x` of `hypot` and of the powers. A complex function
is chained through both parts, the real one of its (first) argument through the real part of the result.

## Domains

Every program has two rows, for two sets of inputs:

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
`±2^e` rounded towards 0, `e` uniform in `[0, 63)`. A function whose domain has isolated holes (the
poles of `tgamma` at the negative integers) gets them too. Where a pair would be outside the domain, `x < 0`
with a `y` that is not an integer (`pow`) or an even `n` (`rootn`), `|x|` takes the place of `x`.

The README and the tables of functions give the typical domain. The inputs are pseudo-random from a fixed
seed, the same in every build and for every library.

## Method

`tests/bench_table.c` times every program of `mathri.h`, `mathri_special.h` and `mathri_complex.h`, and the
libraries' functions, on the same inputs, each through a pointer to it:

- 2<sup>18</sup> inputs per repetition, shuffled again before each repetition, so that no sequence of
  inputs repeats: the branch predictor learns a repeated sequence, and a branchy function then times up to a
  third faster than on fresh inputs;
- three repetitions, and the minimum of them, which leaves out a
  repetition that the system moved to an efficiency core;
- every build run once, then all of them again in the same order (`tools/bench_table.sh`, `RUNS=2`),
  and the minimum of the two runs, which agree within 3% for 99% of the timings; 61 of 98,000 differed by more
  than 15%.

The cycles are the core's own count, read by the process (`proc_pid_rusage` on macOS, `perf_event_open`
on Linux, user mode only); reading it costs about 1,400 cycles, 0.2% of the fastest functions.

Each table gives four rounding modes: round-to-nearest (RN) and, with `tests/bench_table.c` built with
`-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, round-down (RD),
round-up (RU) and round-toward-zero (RZ). The inputs are made in round-to-nearest, and the mode is set
around the timing only.

## Mathri

Mathri is built from `c/` with `-O3 -DMATHRI_IMPLS=1` (`c/Makefile` adds `-std=c99 -ffp-contract=off
-fno-math-errno`), once with FMA and once with `-DMATHRI_NO_FMA`, and `tests/bench_table.c` with
`-O3 -std=gnu99 -ffp-contract=off -fno-math-errno`, all with Apple clang 21.0.0 (clang-2100.3.34.2) on
macOS 27.0.1, whose default target is `-mcpu=apple-m1`. A Mathri cell of `docs/` gives the program with
FMA and, in parentheses, its FMA-free variant (— where that build has no such program); the tables of
functions give the FMA build alone, in round-to-nearest. All timings were taken on 2026-12-26.

`tools/bench_table.sh OUTDIR` runs the twelve builds (Mathri with and without FMA and the libraries, in four
modes), `tools/doc_tables.py --import OUTDIR` puts their timings into the files below, and
`tools/doc_tables.py` writes the cells of the README and of `docs/` from those. The Mathri cells are measured
again whenever a program changes; the libraries' cells need not be, and stay comparable as long as the
machine, its system and the method stay the same.

## The files

The timings are kept in `docs/timings/`, as tables of tab-separated columns with a header line. They hold
everything that the tables of the pages show, and only the files are edited by the tools' `--import`:

| File | Columns | |
|---|---|---|
| [`mathri.tsv`](timings/mathri.tsv), [`mathri-special.tsv`](timings/mathri-special.tsv), [`mathri-complex.tsv`](timings/mathri-complex.tsv) | `arch function program lanes fma domain mode latency throughput` | the programs of each header; `lanes` is 1 for the scalar one, else that of `_xL` |
| [`libm.tsv`](timings/libm.tsv) | `arch library function name domain mode latency throughput` | the libraries; `function` is Mathri's name for it, `name` the library's |
| [`names.tsv`](timings/names.tsv) | `arch fma function accuracies lanes program` | the program that the public names `mathri_<function>_<accuracy>` run |
| [`domains.tsv`](timings/domains.tsv) | `function domain set` | the inputs |
| [`claims.tsv`](timings/claims.tsv) | `library arch function name mode part ulp kind source` | what each library says of its accuracy |
| [`accuracy.tsv`](timings/accuracy.tsv) | `arch library function name domain mode part inputs max_ulp misrounded wrong at` | the errors measured |

`arch` is the machine, `apple-m4` so far; `fma` is `yes` or `no`, the build; `domain` is `typical` or
`log-uniform`; `mode` is `RN`, `RD`, `RU` or `RZ`; the timings are in core cycles; `accuracies` is a list
like `cr,p0-p3`.

## The speed page

`site/speed/` is a page that sets the cycles of every public name against its accuracy, beside the libraries, and tells which
programs are off the Pareto frontier: slower than a library's function, or another program of Mathri, that is at
least as accurate. `.github/workflows/pages.yml` publishes `site/` whenever it or the timings change. To open it from a
checkout, write its data first:

    tools/site_speed.py && open site/speed/index.html

* A library stands at the error it claims, or at the largest one measured on these inputs when that is larger or
  it claims nothing; at correct rounding only when it claims that. One with results of the wrong kind is no rival.
* `_in` is compared with two calls of a correctly rounded function, in RD and in RU. Its latency is the sum of theirs,
  less the 5 cycles that the bench adds to each and the pair would have once; changing the mode is not counted.
* A gap of 10% or less is taken for noise.
* The latency of an SPMD version is compared with those of the same width only, its throughput with the scalar ones too.

## The accuracy of the libraries

What a library promises and what a measurement finds are kept apart: a function with no misrounded result in
`accuracy.tsv` need not be correctly rounded (one whose error reaches 0.501 ulp seldom shows it), and only `cr`
in `claims.tsv` says that its authors hold it to be.

**`claims.tsv`** (`tools/libm_claims.py`) has the errors, in ulps, that the documentation or the source of the
library gives, for each mode. `kind` is `cr` (correctly rounded, in this mode), `stated` (a bound or a worst
case), `tested` (the largest error the authors recorded in their tests, which is no bound: glibc's
`libm-test-ulps`, in whole ulps, where 0 stands for a function without an entry; and LLVM-libc's "1 ULP") or
`none`. Apple says nothing, GSL only that its elliptic integrals have a relative error of about
2·10<sup>-16</sup>, and musl gives numbers for 14 functions. CORE-MATH is left out: all of its functions
are correctly rounded. So is Mathri: the names of its functions say it, and the theorems prove it.

**`accuracy.tsv`** (`tests/bench_accuracy.c`, `tools/libm_accuracy.py`) has the errors measured on the
2<sup>18</sup> inputs of each domain above, in the four modes. The error is the distance from the exact value
(enclosed with [Arb](https://flintlib.org/), at the precision each input takes), not from its rounding, in
ulps of the exact value: a correctly rounded result is off by up to 0.5 ulp in round-to-nearest and
up to 1 in the other modes. `max_ulp` is the largest, at the input `at`; `misrounded` counts the results that are
not the correctly rounded one; `wrong`, those that are a NaN, an infinity or a finite number where the
exact value calls for another kind, which `max_ulp` leaves out. `part` is `re` or `im` for the parts of a complex
result. Inputs at a pole are left out of `inputs`. All of this is a lower bound of the largest error, on random
inputs, not on those that are hardest for the function. CORE-MATH is there as a check of the measurement: none
of its results is misrounded.

The two can disagree. LLVM-libc's `cr` claims all hold on these inputs, but its binary64 `pow` ("1 ULP") is wrong for
very large `|y|`, with a nonzero number, even a negative one, for 0, or `-∞` for `+∞`: 12% of its log-uniform results in
round-to-nearest are of the wrong kind. glibc's recorded errors are exceeded for several functions, most of them complex.

## The libraries

A library's cell is one timing, of a build for a target with FMA, as every AArch64 is: compare it with
Mathri's timing with FMA, not with the one in parentheses. A docs table lists, before the programs
of each function, the rows of the libraries that have it: Apple, glibc, musl, LLVM-libc, CORE-MATH, then
GSL. In a column **Best libm** each is marked: ᵃ Apple, ᶜ CORE-MATH, ᵍ glibc, ᴸ LLVM-libc, ᵐ musl, ˢ GSL. The
column compares speed alone: of these only CORE-MATH (and LLVM-libc for most of its
functions) promises correct rounding, and GSL's errors can be many ulps.

musl, LLVM-libc, GSL and CORE-MATH are static libraries that `tools/bench_libs.sh` downloads and builds, with
the same Apple clang, for the same default target and with `-O3`, whatever their own default is, so that they
differ from Mathri in the source only.

### Apple

The system libm of macOS 27.0.1 (`libsystem_m`), on the machine below. It has `sinpi`, `cospi`, `tanpi` and
`exp10` (and their binary32 versions) only as `__sinpi`, …, `__exp10f`, and no `exp2m1`, `exp10m1`, `log2p1`,
`log10p1`, `asinpi`, `acospi`, `atanpi`, `atan2pi` or `rsqrt`; of the complex functions it has those of C99.

### glibc

The libm of glibc 2.39 (Ubuntu 24.04.4 LTS, package `libc6` 2.39-0ubuntu8.14, built by Ubuntu with GCC
for generic AArch64), measured in a Linux virtual machine on the same Mac: Lima 2.2.0 with
Apple's Virtualization.framework (`vmType: vz`, 8 virtual CPUs, 8 GB), kernel 6.8.0-155-generic.
`tests/bench_table.c` was compiled there with Ubuntu's clang 20.1.2 and the same flags, and
calls glibc's shared `libm.so.6`. glibc 2.39 has no `sinpi`,
`cospi`, `tanpi`, `asinpi`, `acospi`, `atanpi`, `atan2pi` or `rsqrt`, and gets `exp2m1`, `exp10m1`,
`log2p1` and `log10p1` only from 2.40. Of the complex functions it has those of C99 and `clog10`.

A guest of Virtualization.framework has no PMU: `perf_event_open` fails, and no cycle counter can be
read. `tests/bench_table.c` then counts the cycles as the time integrated over the core's clock, which
each reading of the count measures with chains of dependent adds (one cycle each: four chains of
2<sup>18</sup> adds, about 60 µs, the fastest of them) and leaves out of the time it counts: between two
readings, the time times the mean of their two clocks. The clock has to be measured at each reading
because it moves with the host's load (a performance core runs at 4.4 GHz alone and about 4.0 GHz in a
long bench): one calibration at the start was off by up to 10%. As with the counter, a repetition that
ran on an efficiency core reads as more cycles and is left out by the minimum.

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
`-march=native`, which Mathri's builds do not have either). `sincosf`, `sincos` and `compoundf` (CORE-MATH's
`(1 + x)^y`, not `compoundn`) are left out. CORE-MATH's functions are correctly rounded in every rounding mode,
as Mathri's `_cr`. These timings come from `tests/bench_table.c`, not from CORE-MATH's `perf.sh` (which repeats
the same inputs and counts differently), so they need not match CORE-MATH's published figures.

### GSL

The [GNU Scientific Library](https://www.gnu.org/software/gsl/) 2.9, with its error handler off. It is here for
the special functions, but also has some functions of ISO C, real and complex: the function `gsl_sf_<f>`
where there is one, else that of `gsl_math.h`. A row gives the name. All are binary64: a
binary32 special function, which no other library here has, is compared with the binary64 one, its result
rounded to binary32. `pown` is compared with `gsl_pow_int`, whose `n` is an `int`, on the typical domain
only. GSL calls the system's libm (Apple's) for the elementary functions.

## The machine

A Mac mini with an Apple M4 (4 performance and 6 efficiency cores, 32 GB), macOS 27.0.1. The
performance cores run at up to 4.4 GHz, about 4.4 cycles per ns.

## Other timings

Some pages also give timings taken otherwise (on an AMD Zen 5 in ns, where "libm" is that of MinGW
or of Windows; or from scratch benches with other flags, before a change). Each says how it was
measured, and none of them is comparable with the tables above.
