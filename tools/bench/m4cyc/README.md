# m4cyc: cycle estimates for single functions on the Apple M4

Compiles a C function for AArch64, runs it in an emulator, and replays the instruction trace through an out-of-order model
of the M4 P-core. No Apple hardware is needed. Extracted from the model behind mathri's OPTIMIZED_DESIGNS.md; on the same
ELF and inputs it gives exactly the numbers of the original `m4/sim.py`.

## Setup

Python 3.10+ and [zig](https://ziglang.org) in `PATH` (used as the cross compiler; it bundles clang and musl).

    python -m venv .venv
    .venv/Scripts/python -m pip install --only-binary :all: -r requirements.txt     # .venv/bin/python on Unix

## Command line

    python m4cyc.py examples/poly.c -f horner -f estrin
    python m4cyc.py examples/poly.c -f "double branchy(double, double)" -r 0:1 -r 2:3
    python m4cyc.py foo.c tables.c helper.o -f "float foo(float)" -r=-1:1 --cflags "-Iinclude -DFAST"

    horner: latency   32.1  throughput    5.0 cycles/call  mispredicts 0.01  instructions 28
    estrin: latency   17.0  throughput    5.0 cycles/call  mispredicts 0.01  instructions 30

- **latency**: cycles per call when each call waits for the previous result (`y = f(a[i] + y*tiny)`; the addition is included).
- **throughput**: cycles per call for independent calls (`o[i] = f(a[i])`).
- **mispredicts**, **instructions**: per call, in the throughput loop, loop overhead included.

The function must have external linkage and take and return `double`, `float` or integers. A bare name means
`double f(double)`. For pointers or structs, write a wrapper. Latency is `n/a` if the result and the chained argument (`--chain`,
the first by default) are not both floating point or both integers.

Inputs (`-r`, one per argument, the last one repeats): `lo:hi` uniform, `log:lo:hi` log-uniform, a constant, or `@file`.
**Choose the range you care about**: it decides which paths run and how predictable the branches are.

`--dump` lists the executed instructions with their count per call, unit and latency. `--set miss=10` changes a core
parameter. `--cc` replaces the compiler; it must produce a static AArch64 Linux ELF. `--help` has the rest.

## Library

```python
from m4cyc import Core, Emulator, estimate, simulate

r = estimate(['foo.c'], 'double foo(double)', ['0:1'], n=250)
r.latency, r.throughput, r.mispredicts, r.instructions, r.outputs, r.warnings

# any function of a static ELF, with integer or pointer arguments: your own loop, a kernel over a buffer, ...
emu = Emulator('prog.elf')
buf = emu.alloc(b'\0' * 4096)
insns, mem = emu.trace('kernel', buf, 512)
simulate(insns, mem, Core(width=10)).cycles
```

`simulate` leaves out the first 20% of the trace as warm-up; pass `warmup=0` for a single run.

## Accuracy

The constants were fitted to 148 measured scalar math functions (mathri `_cr` and CORE-MATH). Over those functions the mean
error is 4% for latency and 11% for throughput; the worst cases are about 25% and a factor of 2. This is the error on the
fitting set itself, so expect more elsewhere, above all for code unlike scalar floating-point math. Use it to compare
variants rather than as a measurement.

Not modelled:

- caches, TLB and memory bandwidth: every load hits L1;
- instruction fusion, and the real branch predictor: it is a 2-bit counter per branch, so patterns that the hardware
  would learn count as mispredicts;
- details of SIMD and integer work: all vector operations other than FP arithmetic, conversions and loads take 2 cycles, and
  pre/post-indexed loads deliver the updated base only with the loaded value;
- code generation: it is zig/clang's for `apple_m1`, which may differ from Apple clang's. By default `-ffp-contract=off
  -fno-math-errno` are set; override them with `--cflags`.

The core parameters are in `Core`, the latencies in `FP_LATENCY` and `classify`.

## Tests

    python -m unittest test_m4cyc
