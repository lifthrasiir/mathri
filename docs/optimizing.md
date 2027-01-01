# Making `_in` and the `_pN` tiers fast

How the work on speed is organized, and the designs it uses. The rules of `CLAUDE.md` and `DEVELOPING.md` hold throughout.

## Goals

* Every program of every tier, `cr`, `pN` and `in`, scalar and SPMD, with and without FMA, is as fast as we can make it, and is proved in Lean.
* A `pN` tier is worth having only where it beats every more accurate one, in latency or in throughput. Where none does, design a new program for it, or a tier at another `N`. An accuracy whose program stays dominated leaves the ladder (to `work`) and its public name runs the more accurate program; public names (`abi/exports.txt`) never disappear.
* `in` must beat `cr` run once in RD plus once in RU, in latency and throughput; the target is within about 20% of one `cr` call.
* No tables or code sized for a benchmark: tables of a few KB as in the existing programs, no program's C anywhere near 10,000 lines. Shrink those that are (the gamma family).
* The reference is x86-64, which most processors resemble more than the Apple M4: the M4's division and square root are unusually fast against its multiplication, so do not trade multiplications for them. A program that pays on one of the two alone goes in the ladder of that one (`ladderM4` for the M4); on neither may a cell be 10% slower than before, noise excluded.
* A new IR node only if a change of the printer cannot do it, and only after asking the user.

## The neighbour test (`in`)

`cr`'s fast path ends in a kernel value `V` near the exact `Y`, `|V - Y| ≤ ε·|V|`, and a rounding test. The same `V` gives the interval. With `w` a little less than half a unit of `V`'s binade, taken from its exponent:

    lo = t + fma(t, q, -w);  hi = t + fma(t, q, w)        V = t + t·q

If `lo` and `hi` are neighbours in one binade, `Y` lies strictly between them: no axiom, no integer steps from a rounded value, one predictable branch, and a rejection rate of about `1 - 2w/ulp` (1%), which calls the old `_in` program cold. `Mathri/F64/Nbr.lean` proves it, `Mathri/F64/NbrIR.lean` is the program piece, and `Mathri/Exp/F64/IN/Quick.lean` and `Gen.lean` use it for `exp_in` (1.1 times the time of `exp_cr` on x86-64, where the old program took 1.7). It is for positive results. The other forms (programs `nbrTQSIR`, `nbrABIR` in `Mathri/F64/NbrIR.lean` and `nbrF32IR` in `Mathri/F32/NbrIR.lean`, each with its `_eval`):

* either sign (`Mathri/F64/NbrS.lean`): `nbr_tqs` for `t + t·q`; `nbr_ab` for a kernel value `a + b`, `lo = a + (b - w)`, with no FMA; `nbr_ends` for any `lo = a + f`, `hi = a + g` with `f ≈ β - w`, `g ≈ β + w`. The test is `((bits hi - bits lo + 1) & ~2) | ((bits lo ^ bits hi) >> 52) == 0`. In the last two `w` may come from an `s` closer to the result than `a`, when `β` often moves it to the binade below;
* binary32 (`Mathri/F32/Nbr.lean`, `nbr_enclX32`): `w` from the exponent of the binary64 kernel value `y` for half a binary32 unit (`K = 24·2^52 + D`), `lo = (float)(y - w)`, `hi = (float)(y + w)`, of either sign, for `2^-125 ≤ |y| ≤ 3·2^126`. Round-to-nearest only: the old any-mode program takes the other modes (`dualInFn`);
* binary32, by the word (`Mathri/F32/Cut.lean`, `cutIR`, `cut_enclX`): the word of the binary64 kernel value with its low 29 bits cleared, and that plus `2^29`, both exact in binary32, when the 29 bits are not near `0` or `2^29`. It works on both sides of a power of two, where the test above always fails, in every rounding mode, and with a shorter latency. Prefer it where a range of the arguments has results next to a constant (`atan2pif_in`).
* the same by integers alone (`Mathri/F32/TruncEnds.lean`, `truncIR`, `trunc_enclX`), with a margin `T` chosen by the kernel's error: both ends are the word shifted by 29 and one addition each, so nothing is converted or rounded and one program serves every rounding mode without a test of it, if its kernel's error holds in every mode (`sinhf_in`, `asinhf_in`). It costs less than the test above in round-to-nearest too: a third of the throughput and 3 to 5 cycles of latency on the estimates.

The directed modes of `_cr` take their result from `_in` (`dirs64`), so they gain as well.

## The `pN` tiers

* `p0` in binary64: `cr`'s first-stage kernel without its rounding test, with the old `p0` (no axiom) cold outside its range (`Mathri/Exp/F64/P0/Fn.lean`, `Mathri/F64/TQ.lean`).
* `p1`–`p4`: one pass in plain binary64, no compensation but the last addition; an additive reduction with FMA; a table of at most 128–512 entries.
* Lower tiers (`p9`, `p12`, `p26`, …): a one-step reduction and a polynomial of lower degree, no table where the vectors gather slowly.
* Tables in SPMD code: entries that are used together lie side by side in one row, 2, 4 or 8 of them from a multiple of that. On x86 the printer then loads each lane's row as a vector and transposes the rows (`mv_row8` and its like), which takes about half the instructions of reading the entries lane by lane.
* The program behind a first stage is a cold call in scalar code. In SPMD code a cold call runs lane by lane, which is right for inputs that hardly occur (a failed rounding test) and slow for a range that does, such as tiny or huge arguments. List such a function in `Mathri.Emit.Vec.vecRest`: its SPMD versions then run it once for all the lanes that need it.
* The opposite is a long function whose arms and rows of coefficients differ between lanes, and which reads each coefficient once (the polynomials in two variables of `gamma_p`). As a vector function it runs every arm that some lane takes, and gathers every coefficient: 3.5 times the scalar cost per element at 4 lanes on the M4. List it in `Mathri.Emit.laneCalls`: the SPMD versions then call the scalar function on each lane, at about the scalar throughput. `Mathri.Emit.Vec.lanePrograms` does the same for a whole program (`kvf`, `ivf`, `lambertw0`, `ci`), whose SPMD versions are then a loop around the scalar one, and can keep the vector for some numbers of lanes outside the M4.
* binary32 `pN`: binary32 arithmetic, which doubles the lanes. Scalar code may keep a binary64 kernel (`rungAt` takes a scalar and an SPMD program apart).
* Branch-free on the common range, special cases in one cold branch.

## Inputs of every magnitude

The timings have two domains: a typical one, and every magnitude alike (the exponent uniformly random). In the second most results are trivial (`e^x` is `1 + x`, `+∞` or `0`), but which of them it is, no branch predictor learns, and a misprediction costs more than the whole fast path. So the common path has no test whose outcome is a coin toss there, and what it needs to tell apart is told by selects. Two designs:

* **The range is known from the words of the arguments** (`exp`, `exp2`, `exp10`, `sinh`, `cosh`, `tanh`, `expm1`, `hypot`): a second fast path in front of the slow one (`Exp.quick`, `Mathri/IR/Quick.lean`; `Mathri/F64/Quick.lean`, `Mathri/F32/Quick.lean`). It is one rounded operation, such as `a + b` with `a = 1`, `b = x` for a tiny `x` and the operands of the overflow or underflow for a large one, chosen by selects (`hypot`: `|x| + |y|` where the exponents are far apart, with nothing to choose). The first fast path keeps its work, so a typical input pays nothing; at most it gives up its smallest inputs to the second (`expf`, `sinh`). Where the tiny result is `c·x` with `c` irrational (`exp2m1_cr`, `exp10m1_cr`, `erf_cr`, `atanpi_cr`, `asinpi_cr`), a rounding test takes the place of the single operation (`Mathri/F64/QuickLin.lean`), for `exp2m1_cr` and `exp10m1_cr` behind one branch that takes tiny and large inputs alike, so that the products need not wait for a select on `x` (`Mathri/F64/QuickEnds.lean`: 39 → 26 cycles of latency for `exp10m1_cr` by the M4 estimate); for the interval versions it gives both ends (`Mathri/F64/TinyIn.lean`). Where the ends of an interval version are constants or `x` itself, and their neighbours, they need no floating-point operation: a select takes the word of the lower end, by the size and the sign of `x`, and the other end is the next word (`Mathri/F64/OuterIn.lean`; `OuterSgn.lean` for a result with the sign of `x`; `Mathri/F32/Outer.lean`). On the M4 that brought the scalar binary64 `exp_in` from 18.6 to 6.5 cycles an element on such inputs, and `exp10f_in` from 24.7 to 8.4. Where a program has its typical inputs behind the block, a test of their range comes first (`mid` of `Mathri.F32.outerFn`). With no large inputs to choose for (`asinpi_cr`), the block is a branch on the tiny range in place of the selects: nearly all of the inputs that come there are tiny, so it is predicted, and the result does not wait for the comparison. An SPMD program whose slow path is on vectors already gains nothing from the block and does without.
* **The range is known only at the end of a long computation** (`pow`, `powr`, `pown`: `t = y·log2|x|`): run the exponential on every `t`, and drop its result where `t` is out of range. Either `t` is clamped first, to bounds beyond which the rounding gives the same `±∞` or `0` ([powf.md](powf.md#every-exponent-in-one-pass)), or a select takes `±∞` or `0` at the end ([pow.md](pow.md#every-exponent-in-one-pass)). The second leaves the clamp out of the latency, but raises the flags of whatever the exponential does with a `t` that is not its own: not for a scalar `_cr`.

What is left to a cold call must be rare on both domains, above all in SPMD code, where one lane costs the vector: `n = 0` is one `pown` in nine of the typical inputs. A sign goes into the table word that the exponential is scaled by, not into the result: moving a result to an integer register and back costs about 10 cycles of latency on the M4.

## Working on one family

    tools/setup_linux.sh                                       a fresh machine, once (background)
    RUNCAP_MAX_GB=13 RUNCAP_TIMEOUT=7000 tools/runcap.py lake build Mathri.X …      much faster than buildpar.py for a part
    tools/emit1.py -o x.c --lanes 2,4,8 Mathri.X Mathri.X.certified             the C of one program, no Registry
    tools/check_names.py asin acos                             the families' programs in one table of functions, as mathri-emit prints them: no two bodies under one name; lists tables without a name

1. Prototype in C first (`c/prelude.h` has the primitives), against `libmathri.a` built from `c/` with `-DMATHRI_IMPLS=1`: speed on x86-64, errors against MPFR, instruction counts on AArch64 from `clang -target aarch64-linux-gnu -mcpu=apple-m4 -S` or `llvm-mca`. Prove only what wins.
2. Prove it, print it with `emit1.py`, test the printed C (all inputs in binary32, about 10^7 random and special ones in binary64, every rounding mode), and time it against the program it replaces.
3. Update the ladders (`Mathri/Registry.lean`), the `AltMode`, `Alt…` and `Dir…` entries keyed on a replaced program, `Mathri.lean` and the family's page in `docs/`.

## Deferred until the IR and printer rework is in

The IR and the printer (`Mathri/IR*`, `Mathri/Emit/`, `MathriEmit.lean`, `c/prelude.h`) are being reworked separately: the work on speed leaves them alone, and lists here what it would want of them.

* The key and the flags of a called function (`callKey`, `hasFail`, `hasFma` in `Mathri/Emit/C.lean`) are computed again from its whole body at each call. A program whose cold path is a large program with calls of its own, called from three places in each of its scalar and SPMD forms (`tgamma_cr`), makes `emit1.py`, which interprets the printer, take tens of minutes; keep them by the name of the function.
* Scalar programs for an `in` whose SPMD versions run another (`Mathri.Registry.inSpmd`, as `Rung.spmd` for the ladders). `sinf_in`, `cosf_in`, `tanf_in`, `tgammaf_in`, `asin_in` and `acos_in` have one, whose rows of coefficients would cost the lanes a gather for each. `atan2f_in` and `atan2pif_in` without FMA would gain in scalar code on the rows of `atan2f_cr`, about 55 against 80 ticks on x86-64, and lose 22–60% at x4; that program is not proved.
* A program of its own on the M4 for an `in`, as `ladderM4` has for the ladders: `InFam` holds one program for every processor, and `MathriEmit.lean` prints it. One is proved and waits for it, unregistered, to be the default beside the present one on the M4: `exp10f_in` with FMA (`Mathri.Exp10.F32.IN.GenTab`; on x86-64 17.0/6.5 against 20.1/6.4 ns in scalar code and 33/1.5 against 46/2.1 at x16, but an estimated 62/10.1 against 56/7.0 cycles on the M4).
* Gathers with GCC and AVX-512: `MATHRI_GATHER_MIN` (`Mathri/Emit/CVec.lean`) is 0 there, so GCC reads tables lane by lane. With 8, GCC 13.3 on an Intel Xeon took `asinpi_in` x8 from 82/8.4 to 59/6.0 ns (latency/throughput) and `asinpif_in` x16 from 86/4.7 to 45/2.2. With AVX2 only (Clang, the same machine) 4 took the throughput of `asinpi_in` x4 from 7.3 to 6.6 ns and that of `asinpif_in` x8 from 4.3 to 3.0. Every family with tables should gain; measure the others, and an AMD machine, before changing the default.
* A gather of 64-bit words by 64-bit indices. Clang 18 with AVX-512 narrows the index of `exp2_p1` and `exp2_p4` to 32 bits (`vpmovqd`, then `vpgatherdq`), and their latency at x4 and x8 is 10–14% longer than that of the previous program, whose index stayed at 64 bits. Rewriting the index in C did not change it.
* A list of the binary64 programs proved in every rounding mode, as `anyModes32` is for binary32, so that they go without the rounding-mode guard: `cbrt_p40` to `cbrt_p5` are proved so and still carry it. Dropping it by hand from the C of `cbrt_p24` cut its scalar throughput from 1.28 to 1.10 times that of `cbrt_p31` (GCC 13, x86-64).

## Estimates for the M4 and for Zen 5

`tools/bench/m4est.py exp_in exp_p0:4` estimates the M4 cycles of programs of `c/`, and with `--new FILE.c` of ones `tools/emit1.py` printed, by the core model of `tools/bench/m4cyc`; its header says how far it can be trusted. Compare a new program with the estimate of the old one, take differences under 10% for none, and keep measured cells only in the tables.

`tools/bench/zen5est.py` does the same for a Ryzen 7 9700X (`tools/bench/zen5cyc`), and shows the measured cell of `docs/timings` beside each estimate. Both take `--log`, `--no-fma` and the caller's rounding mode, `--mode RD`.

`tools/bench/complexest.py csqrt_pe2` is both for the complex functions. `tools/bench/speed_gaps.js [--sum] [FUNC…]` lists from `docs/timings` the programs that are behind the fastest library at least as accurate by more than 1.1 times: what the speed page does not show in green.
