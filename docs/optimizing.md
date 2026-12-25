# Making `_in` and the `_pN` tiers fast

How the work on speed is organized, and the designs it uses. The rules of `CLAUDE.md` and `DEVELOPING.md` hold throughout.

## Goals

* Every program of every tier, `cr`, `pN` and `in`, scalar and SPMD, with and without FMA, is as fast as we can make it, and is proved in Lean.
* A `pN` tier is worth having only where it beats every more accurate one, in latency or in throughput. Where none does, design a new program for it, or a tier at another `N`. An accuracy whose program stays dominated leaves the ladder (to `work`) and its public name runs the more accurate program; public names (`abi/exports.txt`) never disappear.
* `in` must beat `cr` run once in RD plus once in RU, in latency and throughput; the target is within about 20% of one `cr` call.
* No tables or code sized for a benchmark: tables of a few KB as in the existing programs, no program's C anywhere near 10,000 lines. Shrink those that are (the gamma family).
* The reference is the Apple M4, whose division and square root are unusually fast against its multiplication: do not trade multiplications for them. On x86-64 no cell may be 10% slower than before, noise excluded.
* A new IR node only if a change of the printer cannot do it, and only after asking the user.

## The neighbour test (`in`)

`cr`'s fast path ends in a kernel value `V` near the exact `Y`, `|V - Y| ≤ ε·|V|`, and a rounding test. The same `V` gives the interval. With `w` a little less than half a unit of `V`'s binade, taken from its exponent:

    lo = t + fma(t, q, -w);  hi = t + fma(t, q, w)        V = t + t·q

If `lo` and `hi` are neighbours in one binade, `Y` lies strictly between them: no axiom, no integer steps from a rounded value, one predictable branch, and a rejection rate of about `1 - 2w/ulp` (1%), which calls the old `_in` program cold. `Mathri/F64/Nbr.lean` proves it, `Mathri/F64/NbrIR.lean` is the program piece, and `Mathri/Exp/F64/IN/Quick.lean` and `Gen.lean` use it for `exp_in` (1.1 times the time of `exp_cr` on x86-64, where the old program took 1.7). It is for positive results. The other forms (programs `nbrTQSIR`, `nbrABIR` in `Mathri/F64/NbrIR.lean` and `nbrF32IR` in `Mathri/F32/NbrIR.lean`, each with its `_eval`):

* either sign (`Mathri/F64/NbrS.lean`): `nbr_tqs` for `t + t·q`; `nbr_ab` for a kernel value `a + b`, `lo = a + (b - w)`, with no FMA; `nbr_ends` for any `lo = a + f`, `hi = a + g` with `f ≈ β - w`, `g ≈ β + w`. The test is `((bits hi - bits lo + 1) & ~2) | ((bits lo ^ bits hi) >> 52) == 0`. In the last two `w` may come from an `s` closer to the result than `a`, when `β` often moves it to the binade below;
* binary32 (`Mathri/F32/Nbr.lean`, `nbr_enclX32`): `w` from the exponent of the binary64 kernel value `y` for half a binary32 unit (`K = 24·2^52 + D`), `lo = (float)(y - w)`, `hi = (float)(y + w)`, of either sign, for `2^-125 ≤ |y| ≤ 3·2^126`. Round-to-nearest only: the old any-mode program takes the other modes (`dualInFn`).

The directed modes of `_cr` take their result from `_in` (`dirs64`), so they gain as well.

## The `pN` tiers

* `p0` in binary64: `cr`'s first-stage kernel without its rounding test, with the old `p0` (no axiom) cold outside its range (`Mathri/Exp/F64/P0/Fn.lean`, `Mathri/F64/TQ.lean`).
* `p1`–`p4`: one pass in plain binary64, no compensation but the last addition; an additive reduction with FMA; a table of at most 128–512 entries.
* Lower tiers (`p9`, `p12`, `p26`, …): a one-step reduction and a polynomial of lower degree, no table where the vectors gather slowly.
* binary32 `pN`: binary32 arithmetic, which doubles the lanes. Scalar code may keep a binary64 kernel (`rungAt` takes a scalar and an SPMD program apart).
* Branch-free on the common range, special cases in one cold branch.

## Working on one family

    tools/setup_linux.sh                                       a fresh machine, once (background)
    LEANW_MAX_GB=13 LEANW_TIMEOUT=7000 tools/leanw.py lake build Mathri.X …      much faster than buildpar.py for a part
    tools/emit1.py -o x.c --lanes 2,4,8 Mathri.X Mathri.X.certified             the C of one program, no Registry
    tools/check_names.py asin acos                             the families' programs in one table of functions, as mathri-emit prints them: no two bodies under one name; lists tables without a name

1. Prototype in C first (`c/prelude.h` has the primitives), against `libmathri.a` built from `c/` with `-DMATHRI_IMPLS=1`: speed on x86-64, errors against MPFR, instruction counts on AArch64 from `clang -target aarch64-linux-gnu -mcpu=apple-m4 -S` or `llvm-mca`. Prove only what wins.
2. Prove it, print it with `emit1.py`, test the printed C (all inputs in binary32, about 10^7 random and special ones in binary64, every rounding mode), and time it against the program it replaces.
3. Update the ladders (`Mathri/Registry.lean`), the `AltMode`, `Alt…` and `Dir…` entries keyed on a replaced program, `Mathri.lean` and the family's page in `docs/`.

## Deferred until the IR and printer rework is in

The IR and the printer (`Mathri/IR*`, `Mathri/Emit/`, `MathriEmit.lean`, `c/prelude.h`) are being reworked separately: the work on speed leaves them alone, and lists here what it would want of them.

* Rows of a table: print `.table T (.iadd r (.word k))` as `(tab + (r & (len-1)))[k]` rather than `tab[(r + k) & (len-1)]`, when `r` is known to be a multiple of `2^s` with `k < 2^s ≤ len` (e.g. `r` let-bound to a `.shl _ s`), and as `(tab + r)[k]` where the sum is known to be below `len`. The values are the same. Clang 18 for AArch64 computes the index of every entry in the first form and loads the row off one address, in pairs, in the second: 97 against 68 instructions on the fast path of `erf_cr`, counted on C edited by hand, not timed. A 32-bit index masked first, `tab[(r & m) + k]`, does not help. x86-64 should not change.
* An interval function with an SPMD program of its own, as `progV` gives `cr`: a field of `InImpl` (`Mathri/Promise.lean`) that `progOfIn` prints for `_x4` and wider. The scalar cells of `tgammaf_in` (`Mathri.Tgamma.F32.IN.Gen.certified`) read a row of 14 coefficients, which is twice as fast in scalar code and up to 4.4 times slower in the lanes (x86-64 with slow gathers), so the registry keeps the program before (`certifiedFull`) for both.
* The key and the flags of a called function (`callKey`, `hasFail`, `hasFma` in `Mathri/Emit/C.lean`) are computed again from its whole body at each call. A program whose cold path is a large program with calls of its own, called from three places in each of its scalar and SPMD forms (`tgamma_cr`), makes `emit1.py`, which interprets the printer, take tens of minutes; keep them by the name of the function.
* An SPMD program of its own for an `in` (`InImpl`, `InFam`), as `Rung.spmd` has for the ladders. The binary64 `asin_in` and `acos_in` have a proved scalar program (`Mathri.Atan.F64.IN.NearInst`) that is much faster than the registered one, 55 against 76 cycles of latency and 26 against 45 of throughput on x86-64, but its eight gathers per lane make the x4 and x8 versions 14% and 33% slower. It stays unregistered until scalar and SPMD code can differ. So do the scalar programs of `tanhf_in` (`Mathri.Sinh.F32.IN.GenTanh`; 13.6 against 26.2 ns of latency) and of `tgammaf_in` (less than half the time of the registered one), slower than the present SPMD versions by 24–33% and by more than twice. `atan2f_in` and `atan2pif_in` without FMA would gain in scalar code on the rows of `atan2f_cr`, about 55 against 80 ticks on x86-64, and lose 22–60% at x4; that program is not proved.
* A program of its own on x86 for an `in`, as `ladderX86` has for the ladders: `InFam` holds one program for every processor, and `MathriEmit.lean` prints it. One is proved and waits for it, unregistered: `exp10f_in` with FMA (`Mathri.Exp10.F32.IN.GenTab`; on x86-64 17.0/6.5 against 20.1/6.4 ns in scalar code and 33/1.5 against 46/2.1 at x16, but an estimated 62/10.1 against 56/7.0 cycles on the M4).
* Gathers with GCC and AVX-512: `MATHRI_GATHER_MIN` (`Mathri/Emit/CVec.lean`) is 0 there, so GCC reads tables lane by lane. With 8, GCC 13.3 on an Intel Xeon took `asinpi_in` x8 from 82/8.4 to 59/6.0 ns (latency/throughput) and `asinpif_in` x16 from 86/4.7 to 45/2.2. With AVX2 only (Clang, the same machine) 4 took the throughput of `asinpi_in` x4 from 7.3 to 6.6 ns and that of `asinpif_in` x8 from 4.3 to 3.0. Every family with tables should gain; measure the others, and an AMD machine, before changing the default.
* A gather of 64-bit words by 64-bit indices. Clang 18 with AVX-512 narrows the index of `exp2_p1` and `exp2_p4` to 32 bits (`vpmovqd`, then `vpgatherdq`), and their latency at x4 and x8 is 10–14% longer than that of the previous program, whose index stayed at 64 bits. Rewriting the index in C did not change it.
* A list of the binary64 programs proved in every rounding mode, as `anyModes32` is for binary32, so that they go without the rounding-mode guard: `cbrt_p40` to `cbrt_p5` are proved so and still carry it. Dropping it by hand from the C of `cbrt_p24` cut its scalar throughput from 1.28 to 1.10 times that of `cbrt_p31` (GCC 13, x86-64).

## Estimates for the M4

`tools/m4est.py exp_in exp_p0:4` estimates the M4 cycles of programs of `c/`, and with `--new FILE.c` of ones `tools/emit1.py` printed, by the core model of `tools/m4cyc`; its header says how far it can be trusted. Compare a new program with the estimate of the old one, take differences under 10% for none, and keep measured cells only in the tables.
