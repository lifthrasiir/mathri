# complex: stopped early, on the main session's request (usage limit)

**No program of the library has changed yet, so no gap is closed.** One new program, `csqrt_pe2` for every rounding
mode without a change of mode, is proved, but it is not registered.

## Files

* `Mathri/Complex/Sqrt/F64/PE2/Bias.lean`, `Core.lean`, `Words.lean`: the errors, the parts and the words of the new
  `csqrt`. Built by `lake build`. Nothing imports them yet.
* `CHANGES.d/complex-csqrt.patch`: the program and its theorem (`PE2/Fn.lean`, `fn_spec : m.InC → CsqrtSpec64 (fn.runM m) 2`)
  and the switch to it (`Mathri/Complex/Registry.lean`, `Mathri.lean`, `MathriEmitComplex.lean`, which also takes names
  of functions to print). With the patch `Fn.lean` elaborates with no error and no `sorry`. **`Mathri.Complex.Registry` and
  `MathriEmitComplex.lean` were not built with it**: the build was stopped at 30 of 85 modules.
* `tools/complexest.py`: the estimators of the M4 and the 9700X for complex functions.

To finish: `git apply CHANGES.d/complex-csqrt.patch`; `git rm Mathri/Complex/Sqrt/F64/AnyMode/*.lean
Mathri/Complex/Sqrt/F64/PE2/Fast.lean` (nothing else imports them; `Words.lean` and `Fast.lean` both declare `mid_spec`);
build `Mathri.Complex.Registry`, `Inst` and `InstM`; print; run `tools/check_complex.py --rm csqrt`; update `docs/complex.md`
(the scale of the squares; `csqrt` no longer calls `hypot`) and delete the patch.

## csqrt_pe2, if the switch is made

Estimates by `tools/complexest.py`, latency / throughput. "After" is a C prototype written by hand with the same
operations, not the printed program. Libraries: measured.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| csqrt_pe2:1 | lat | typical | RN | 62.0 | 60.0 | 81.0 | 78.5 | 56.1 / 110.8 |
| csqrt_pe2:1 | thr | typical | RN | 7.0 | 7.1 | 17.7 | 16.8 | 7.28 / 42.2 |
| csqrt_pe2:1 | lat | typical | RU | — | 60.0 | — | 78.5 | 56.1 / 111.5 |
| csqrt_pe2:1 | thr | typical | RU | — | 7.1 | — | 16.8 | 5.91 / 42.6 |
| csqrt_pe2:1 | lat | typical | RD | 156.0 | 60.0 | 169.0 | 78.5 | 123.8 / — |
| csqrt_pe2:1 | thr | typical | RD | 27.2 | 7.1 | 57.0 | 16.8 | — |
| csqrt_pe2:1 | lat | log | RN | 73.4 | 75.1 | 103.1 | 104.8 | 68.2 / 120.4 |
| csqrt_pe2:1 | thr | log | RN | 25.2 | 9.6 | 52.2 | 56.7 | 23.2 / 61.3 |
| csqrt_pe2:1 | lat | log | RD | 157.8 | 75.1 | 180.2 | 104.8 | 67.9 / 120.0 |
| csqrt_pe2:1 | thr | log | RD | 28.2 | 9.6 | 82.3 | 56.7 | — / 61.7 |

Left even then: throughput on typical inputs in RU and RZ on the M4 (about 1.2 times Apple's), and the latency on
log-uniform inputs there, at the limit (about 1.10 times musl's).

Against MPFR the prototype erred by at most 2.63 ulp (400,000 draws for each mode and domain; 4 are promised).
The plain formula without the factor of the squares was not proved in the directed modes: its bound there is just above 4 ulp.

## Gaps left, not started

* `csin`, `ccos`, `csinh`, `ccosh`, `cexp`, `ctan`, `ctanh` and the `f` versions: in the directed modes they call the real
  `sin`, `cos`, `sinh`, `cosh` and `exp` one by one, and on log-uniform inputs the estimates are far above round-to-nearest on the M4
  (`csin_pe3` throughput 241 in RD, 99 in RN). A change of mode in the real functions for large arguments is the
  likely cause; not verified. Programs of the real functions without it would carry over, as they are called by name.
* `casin`, `cacos`, `casinh`, `cacosh`: log-uniform inputs, in every mode; typical latency in the directed modes for all but
  `cacosh`. Not studied.
* `catan`, `catanh`, `clog`, `clog10`: small gaps (at most 1.31). Not studied.

The estimates above are at the branch's C of 73785964.
