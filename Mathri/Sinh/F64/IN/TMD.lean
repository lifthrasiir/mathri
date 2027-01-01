/-
The axioms of `mathri_sinh_in`, `mathri_cosh_in` and `mathri_tanh_in`: the strict table-maker's
dilemma of binary64 `sinh`, `cosh` and `tanh`.

For a finite binary64 `x ≥ 2^-26` below the overflow word `0x408633ce8fb9f87e` (`sinh`, `cosh`), or
below `19` (`tanh`), other than the listed exceptions, no finite binary64 lies within
`2^-118·|f(x)|` of `f(x)`; for each exception, `f(x)` lies strictly between the two stated binary64
numbers, which are consecutive. `sinh` and `tanh` are odd and `cosh` even, so the positive inputs
cover all. The programs need no axiom elsewhere: below `2^-26`, `sinh x` lies strictly between `x`
and the binary64 above it, `tanh x` between `x` and the one below it, `cosh x` between `1` and the
one above it; from `19` on, `tanh x` lies strictly between `1 - 2^-53` and `1`; from the overflow
word on, `sinh x` and `cosh x` exceed the largest finite binary64.

As the axioms `Mathri.TMD.sinh_tmd`, `cosh_tmd` and `tanh_tmd` of the `_cr` versions, they are not
decided here. They rest on the same published searches for hard-to-round cases, whose results
CORE-MATH lists in `src/binary64/{sinh,cosh,tanh}/*.wc` (https://gitlab.inria.fr/core-math/core-math).
These lists hold inputs near binary64 numbers as well as near midpoints (about 1650, 1330 and 1440
within `2^-100` of a binary64 for `sinh`, `cosh` and `tanh`).

The exceptions, with their distances relative to `|f(x)|`:

    sinh  0x1.dfffffffffe3ep-20   2^-126.01      0x1.dfffffffff8f8p-19   2^-120.01
    cosh  0x1.7fffffffffff7p-23   2^-142.23      0x1.7ffffffffffdcp-22   2^-136.23
          0x1.7ffffffffff7p-21    2^-130.23      0x1.1ffffffffff0dp-20   2^-126.72
          0x1.7fffffffffdcp-20    2^-124.23      0x1.dfffffffffb9bp-20   2^-122.30
          0x1.1fffffffffc34p-19   2^-120.72      0x1.7fffffffff7p-19     2^-118.23
    tanh  0x1.e000000000384p-21   2^-126.43      0x1.e000000000e1p-20    2^-120.43

They are the families `1.875·2^-k` (`sinh`, `tanh`) and `1.5·2^-k`, `1.125·2^-k`, ... (`cosh`)
where the first terms of the series are nearly a binary64. Of the others, the closest are at
`2^-114.01` (`sinh`, `0x1.dffffffffe3ep-18`), `2^-116.30` (`cosh`, `0x1.dffffffffee6cp-19`) and
`2^-114.43` (`tanh`, `0x1.e00000000384p-19`).

Audit: `tools/tmd/tmd_hyp64.c in` recomputes every listed input with MPFR, and the `2^20` words on each
side of `2^-26`, `2^-27`, `1/8`, `19`, `26`, below the overflow word and, for `tanh`, around
`atanh(1 - 2^-53) ≈ 18.71`; it checks
the stated ends of the exceptions and that every other input is farther than `2^-118·|f(x)|` from
a binary64:

    cc -O2 -o tmd_hyp64 tools/tmd/tmd_hyp64.c -lmpfr -lgmp
    ./tmd_hyp64 in sinh core-math/src/binary64/sinh/sinh.wc   # prints OK and exits with 0
    ./tmd_hyp64 in cosh core-math/src/binary64/cosh/cosh.wc
    ./tmd_hyp64 in tanh core-math/src/binary64/tanh/tanh.wc
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The exceptions of `sinh`: the words of `x > 0` and of the binary64 numbers just below and
above `sinh x`. -/
def sinhInHard : List (ℕ × ℕ × ℕ) := [
  (0x3ebdfffffffffe3e, 0x3ebe000000000fd1, 0x3ebe000000000fd2),
  (0x3ecdfffffffff8f8, 0x3ece000000003f47, 0x3ece000000003f48)]

/-- The exceptions of `cosh`, as `sinhInHard`. -/
def coshInHard : List (ℕ × ℕ × ℕ) := [
  (0x3e87fffffffffff7, 0x3ff0000000000047, 0x3ff0000000000048),
  (0x3e97ffffffffffdc, 0x3ff000000000011f, 0x3ff0000000000120),
  (0x3ea7ffffffffff70, 0x3ff000000000047f, 0x3ff0000000000480),
  (0x3eb1ffffffffff0d, 0x3ff0000000000a1f, 0x3ff0000000000a20),
  (0x3eb7fffffffffdc0, 0x3ff00000000011ff, 0x3ff0000000001200),
  (0x3ebdfffffffffb9b, 0x3ff0000000001c1f, 0x3ff0000000001c20),
  (0x3ec1fffffffffc34, 0x3ff000000000287f, 0x3ff0000000002880),
  (0x3ec7fffffffff700, 0x3ff00000000047ff, 0x3ff0000000004800)]

/-- The exceptions of `tanh`, as `sinhInHard`. -/
def tanhInHard : List (ℕ × ℕ × ℕ) := [
  (0x3eae000000000384, 0x3eadfffffffffaba, 0x3eadfffffffffabb),
  (0x3ebe000000000e10, 0x3ebdffffffffeae8, 0x3ebdffffffffeae9)]

/-- The statement of a strict axiom for `f` on the finite `x ≥ 2^-26` that `dom` admits, with
the exceptions `hard`. -/
def Hyp64InTMD (f : ℝ → ℝ) (dom : Binary64 → Prop) (hard : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ val x → dom x →
    (∀ h ∈ hard, ExecFloat.Binary.toNatBits x ≠ h.1) →
    ∀ y : Binary64, Fin64 y → |f (val x)| / 2 ^ 118 < |val y - f (val x)|) ∧
  ∀ h ∈ hard,
    val (ExecFloat.Binary.ofNatBits h.2.1 : Binary64) < f (val (ExecFloat.Binary.ofNatBits h.1 : Binary64)) ∧
      f (val (ExecFloat.Binary.ofNatBits h.1 : Binary64)) < val (ExecFloat.Binary.ofNatBits h.2.2 : Binary64)

/-- The statement of the axiom of `sinh_in`. -/
def SinhInTMD : Prop :=
  Hyp64InTMD Real.sinh (fun x => ExecFloat.Binary.toNatBits x < 0x408633ce8fb9f87e) sinhInHard

/-- The statement of the axiom of `cosh_in`. -/
def CoshInTMD : Prop :=
  Hyp64InTMD Real.cosh (fun x => ExecFloat.Binary.toNatBits x < 0x408633ce8fb9f87e) coshInHard

/-- The statement of the axiom of `tanh_in`. -/
def TanhInTMD : Prop :=
  Hyp64InTMD Real.tanh (fun x => val x < 19) tanhInHard

/-- **The axiom of `sinh_in`**, checked against the published hard-to-round cases by
`tools/tmd/tmd_hyp64.c in sinh`. -/
axiom sinh_in_tmd : SinhInTMD

/-- **The axiom of `cosh_in`**, checked by `tools/tmd/tmd_hyp64.c in cosh`. -/
axiom cosh_in_tmd : CoshInTMD

/-- **The axiom of `tanh_in`**, checked by `tools/tmd/tmd_hyp64.c in tanh`. -/
axiom tanh_in_tmd : TanhInTMD

end Mathri.TMD
