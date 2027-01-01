# zen5cyc: cycle estimates for single functions on AMD Zen 5

What [m4cyc](../m4cyc/README.md) is for the Apple M4, for a Ryzen 7 9700X: compiles a C function for x86-64, runs it in an
emulator, and replays the instruction trace through an out-of-order model of the core. No AMD hardware is needed. The driver,
the measurements, the options and the setup are those of m4cyc, whose README describes them; `tools/bench/zen5est.py` does it for the
programs of mathri.

    python zen5cyc.py ../m4cyc/examples/poly.c -f horner -f estrin
    python zen5cyc.py foo.c -f "float foo(float)" -r=-1:1 --cflags=-mcpu=x86_64_v3 --dump

`--dump` lists each executed instruction with its class in `CLASSES` and its latency, that of its load included. `--cc`
replaces the compiler; it must produce a static (non-PIE) x86-64 ELF.

- `x86emu.py`, the emulator. Unicorn, which m4cyc uses, knows no AVX. This one knows the instructions, SSE2 to AVX-512, that clang
  makes of the library, and stops with an error at any other. Its results are exact but for the payloads and signs of NaNs. The
  flags of MXCSR stay clear.
- `zen5cyc.py`, the core model: dispatch of 8 macro-ops per cycle, a reorder window, a scheduler for general and one for vector
  instructions with a queue before it, issue ports, store forwarding, fusion of a compare with its branch, and a branch predictor
  with a short global history. An addition, multiplication, division or square root with a subnormal operand or result, or that
  underflows to zero, waits for all before it, takes 40 cycles more and holds up all after it; further ones among the next 104
  instructions cost nothing more. An FMA, a conversion, a comparison and a minimum do not have this cost.

## Where the numbers come from

Public descriptions fix the width, the number of ports of each kind, and the latencies of simple integer, multiply, FMA and
addition instructions. The rest was fitted to timings of an older version of mathri on a 9700X (clang
14; the native target, `x86-64-v3` and the baseline, with and without FMA; round to nearest): the latency of 1,369 builds of
programs, and the throughput of the 1,290 of them that the memory did not bound.
The cost of subnormal numbers is from 1,422 other cells of `docs/timings` with log-uniform inputs; without it the last row would be 19.5% and
30.4%. That multiplications which underflow to zero have the cost, and FMAs and conversions do not, is
plain in these timings; for additions and divisions the evidence is weak.
The fit is of whole functions, so a single number may make up for something else that the model lacks: the latency of a
vector load, of `vinsert` or of a gather is that which works in such code, not a measurement of the instruction.

## Accuracy

Mean error, and that which 90% of the programs stay below:

| programs | latency | throughput |
|---|---|---|
| those of the fit | 4.3% (9.5%) | 9.1% (19%) |
| the fit's, each function family predicted by a fit without it | 4.5–5.5% (10–12%) | 9.0–10.1% (19–25%) |
| 1,099 of the present library, from `docs/timings`: another compiler (clang 22, `znver5`), other loops, the special functions too | 4.7% (9.4%) | 10.8% (24%) |
| of these, scalar | 3.8% (8.0%) | 8.6% (19%) |
| of these, SPMD | 5.0% (9.9%) | 11.6% (26%) |
| 1,108 of the present library with log-uniform inputs (`zen5est.py --log`) | 8.0% (18%) | 12.5% (28%) |
| of these, 546 that meet subnormal numbers or underflow | 8.9% (19%) | 12.9% (26%) |

The last five rows had no part in the fit. Single programs are off by up to a factor of 2, or 2.5 in throughput. Those of
16 lanes come out about 10% too fast in throughput. Compare variants with it, and take differences under 10% for none.

Not modelled:

- caches, TLB and memory bandwidth: every load hits L1;
- the speeds that some functions change between with their addresses ([docs/timings.md](../../docs/timings.md));
- the real branch predictor, and fetch and decoding: only the width and taken branches limit the front end;
- code generation: it is zig's clang's, which may differ from that of the compiler in use.

Directed rounding modes are emulated but were not checked, neither the results nor the cycles.

## Tests

    python -m unittest test_zen5cyc
