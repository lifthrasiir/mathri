# Timings

The timings of the [README](../README.md#functions) and of the pages under `docs/` were all taken the same
way, on one machine, so that every cell of a table compares with every other. This page says how.

## What a cell means

A cell reads **latency / throughput**, both in core cycles of an Apple M4 performance core:

- **latency**: cycles per call when each input depends on the previous result (`x + y·2^-100` for
  binary32, `x + y·2^-200` for binary64, where `y` is the previous result), so that the calls cannot
  overlap;
- **throughput** (reciprocal): cycles per element over independent inputs. For an SPMD version
  (`_x2` … `_x16`) both are per element.

A row of a page under `docs/` is of a program, not of the public name spelled the same: where `_cr` is
faster than a `_pN` program on a target, the public name runs `_cr` there and the program serves only the
SPMD versions, or a higher `_pN` (`Mathri.Registry`, or the end of each file of `c/impl/`). The README's
cells are of the public names. The `_pN` programs of `logf`, `log2f`, `log10f`, `log2p1f`, `log10p1f` and
`tanhf` with FMA run `_cr` in the directed modes since the last bench: their cells in RD, RU and RZ are
still those of the former fallback, `_p0`.

An interval version (`_in`) stores both ends and is chained through `lo`. A function of two arguments
is chained through its first argument: `y` of `atan2`, `x` of `hypot` and of the powers.

## Inputs

Each table states its inputs; they are those of `tests/bench_table.c`, by family:

| Families | Inputs |
|---|---|
| most (the trigonometric, exponential and hyperbolic functions, `erf`, `cbrt`, the Γ functions, …) | `|x| ≤ π/2` |
| the logarithms, `rsqrt` | `|x|` for the same `x` |
| `asin`, `acos`, `atanh`, `asinpi`, `acospi` | `|x| ≤ 1` |
| `hypot`, `atan2`, `atan2pi` | `|x|, |y| ≤ 1` |
| `acosh` | `1 ≤ x ≤ 1 + π/2` |
| `pow`, `powr`, `pown`, `compoundn`, `rootn` | `0 < x ≤ π/2`; `|y| ≤ 4`, or the integers `|n| ≤ 4` (`rootn`: `n ≠ 0`) |

These are typical inputs: a function's slow paths (huge arguments, hard cases of the correct rounding)
are rare in them, as in most uses. The inputs are pseudo-random from a fixed seed, the same in every
build and every library.

## Method

`tests/bench_table.c` times every program of `mathri.h` (through `mathri_impls`) and the libraries'
functions on the same inputs:

- 2<sup>18</sup> inputs (four shuffled copies of 2<sup>16</sup>) per repetition, shuffled again before
  each repetition, so that no sequence of inputs repeats: the branch predictor learns a repeated
  sequence, and a branchy function then times up to a third faster than on fresh inputs;
- three repetitions, and the minimum of them, which leaves out a
  repetition that the system moved to an efficiency core;
- every build run once, then all of them again in the same order (`tools/bench_table.sh`, `RUNS=2`),
  and the minimum of the two runs. Two runs agree within 3% for 99% of the programs.

The cycles are the core's own count, read by the process (`proc_pid_rusage` on macOS, `perf_event_open`
on Linux, user mode only); reading it costs about 1,400 cycles, 0.2% of the fastest functions.

Each table gives four rounding modes: round-to-nearest (RN) and, with `tests/bench_table.c` built with
`-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, round-down (RD),
round-up (RU) and round-toward-zero (RZ). The inputs are made in round-to-nearest, and the mode is set
around the timing only.

## Mathri

Mathri is built from `c/` with `-O3 -DMATHRI_IMPLS=1` (`c/Makefile` adds `-std=c99 -ffp-contract=off
-fno-math-errno`), once with FMA and once with `-DMATHRI_NO_FMA`, and `tests/bench_table.c` with
`-O3 -std=c99 -ffp-contract=off -fno-math-errno`, all with Apple clang 21.0.0 (clang-2100.3.34.2) on
macOS 27.0.1, whose default target is `-mcpu=apple-m1`. A Mathri cell of `docs/` gives the program with
FMA and, in parentheses, its FMA-free variant (— where that build has no such program); the README
gives the FMA build alone, in round-to-nearest.

`tools/bench_table.sh OUTDIR` runs the eight builds (FMA and FMA-free, four modes) and writes
`OUTDIR/merged.tsv`; `tools/doc_tables.py OUTDIR/merged.tsv` writes the Mathri cells of the README and
of `docs/` from it. The Mathri cells are measured again whenever a program changes; the libraries'
cells below are not, and stay comparable because the machine and its system stay the same.

## The libraries

A library's cell is one timing (the library has no FMA-free build), from the FMA build of
`tests/bench_table.c`. The libraries' timings are kept in [`timings/libm.tsv`](timings/libm.tsv)
(`library function mode latency throughput`), from which `tools/doc_tables.py` writes their rows;
`tools/doc_tables.py --import LIBRARY merged.tsv` replaces one library's rows from a new bench. A docs
table lists, before the programs of each function, the rows of the libraries that have it: Apple, glibc,
then CORE-MATH.

### Apple

The system libm of macOS 27.0.1 (`libsystem_m`), on the machine below, measured with the Mathri tables
from 2026-12-14 on (the cycles method of `b42c2d5c`). It has `sinpi`, `cospi`, `tanpi` and `exp10` (and
their binary32 versions) only as `__sinpi`, …, `__exp10f`, and no `exp2m1`, `exp10m1`, `log2p1`,
`log10p1`, `asinpi`, `acospi`, `atanpi`, `atan2pi` or `rsqrt`. It is called through the dynamic linker's
stubs.

### CORE-MATH

The correctly rounded functions of [CORE-MATH](https://core-math.gitlabpages.inria.fr/), commit
[`4499578`](https://gitlab.inria.fr/core-math/core-math/-/commit/4499578fd912c00ea5ccaeca6b793e2c5ee41bc5)
(2026-12-20), measured on 2026-12-22 on the same machine as Mathri. `CORE_MATH=DIR tools/bench_table.sh`
compiles each binary32 and binary64 function of the checkout's `src/` (`cr_<f>` in
`src/binary32/<f>/<f>f.c` or `src/binary64/<f>/<f>.c`) as CORE-MATH's own `perf.sh` does, with `-O3
-frounding-math` (but not its `-march=native`, which Mathri's builds do not have either), with the
same Apple clang, into a static library linked into `tests/bench_table.c` (`-DMATHRI_BENCH_CORE_MATH`),
whose rows `cr_<f>` they are. `sincosf`, `sincos` and `compoundf` (CORE-MATH's `(1 + x)^y`, not
`compoundn`) are left out. CORE-MATH's functions are correctly rounded in every rounding mode, as Mathri's
`_cr`. These timings come from `tests/bench_table.c`, not from CORE-MATH's `perf.sh` (which repeats the
same inputs and counts differently), so they need not match CORE-MATH's published figures.

### glibc

The libm of glibc 2.39 (Ubuntu 24.04.4 LTS, package `libc6` 2.39-0ubuntu8.13, built by Ubuntu with GCC
for generic AArch64), measured on 2026-12-22 in a Linux virtual machine on the same Mac: Lima 2.2.0 with
Apple's Virtualization.framework (`vmType: vz`, 8 virtual CPUs, 8 GB), kernel 6.8.0-134-generic.
`tests/bench_table.c` (`27a5f4d1`) was compiled there with Ubuntu's clang 20.1.2 and the same flags, and
calls glibc's shared `libm.so.6` through the PLT, as a program on Linux does. glibc 2.39 has no `sinpi`,
`cospi`, `tanpi`, `asinpi`, `acospi`, `atanpi`, `atan2pi` or `rsqrt`, and gets `exp2m1`, `exp10m1`,
`log2p1` and `log10p1` only from 2.40.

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

## The machine

A Mac mini with an Apple M4 (4 performance and 6 efficiency cores, 32 GB), macOS 27.0.1. The
performance cores run at up to 4.4 GHz, about 4.4 cycles per ns.

## Other timings

Some pages also give timings taken otherwise (on an AMD Zen 5 in ns, where "libm" is that of MinGW
or of Windows; or from scratch benches with other flags, before a change). Each says how it was
measured, and none of them is comparable with the tables above.
