/-
The axioms of `mathri_asinh_in`, `mathri_acosh_in` and `mathri_atanh_in`: the strict
table-maker's dilemma of binary64 `asinh`, `acosh` and `atanh`.

For a finite binary64 `x` in the domain of the main paths (`asinh`: `x ≥ 2^-26`; `acosh`: `x > 1`;
`atanh`: `2^-27 ≤ x < 1`) other than the listed exceptions, no finite binary64 lies within
`2^-118·|f(x)|` of `f(x)`; for each exception, `f(x)` lies strictly between the two stated binary64
numbers, which are consecutive. Negative inputs of the odd `asinh` and `atanh` follow by oddness.
Below `2^-26` (`asinh`) and `2^-27` (`atanh`) the programs need no axiom: there `f(x)` lies strictly
between `x` and the binary64 next to it (toward zero for `asinh`, away from it for `atanh`).

These are the axioms `Mathri.TMD.asinh_tmd`, `acosh_tmd` and `atanh_tmd` of `mathri_<f>_cr` with
binary64 numbers in place of the midpoints between them, and the same bound. As those, they are not
decided here. They rest on the same published searches for hard-to-round cases, whose results
CORE-MATH lists in `src/binary64/{asinh,acosh,atanh}/*.wc`
(https://gitlab.inria.fr/core-math/core-math). These searches look for inputs near binary64 numbers
as well as midpoints, for all rounding modes, and the lists hold about as many of each kind. The
accurate paths are within `2^-119·|f(x)|` (`asinh`, `acosh`) and `2^-142` (`atanh`, before its
output), inside the bound.

The exceptions, with their distances relative to `|f(x)|`:

    asinh  0x1.e000000000fd2p-20    2^-126.01      (x - x³/6 nearly a binary64, x near 1.875·2^-k)
           0x1.e000000003f48p-19    2^-120.01
           0x1.62a88613629b6p+677   2^-118.03      (log(2x), the closest case of `log_in`)
    acosh  0x1.62a88613629b6p+677   2^-118.03
    atanh  0x1.dfffffffffabap-21    2^-126.43      (x + x³/3 nearly a binary64)
           0x1.dffffffffeae8p-20    2^-120.43

Audit: `tools/tmd/tmd_hyp64.c in` recomputes every listed input with MPFR, and the `2^20` inputs around
each end of the programs' branches (`asinh`: `2^-26`, `1`, `2^25`; `acosh`: `1`, `2^25`; `atanh`:
`2^-27`, `2^-26`, `1/2`, `1`), and checks the exceptions' ends. Of the others, the closest are
`0x1.c90810d354618p+244` for `asinh` and `acosh`, at `2^-117.03·|f(x)|`, and
`0x1.dffffffffabap-19` for `atanh`, at `2^-114.43·|f(x)|`.

    cc -O2 -o tmd_hyp64 tools/tmd/tmd_hyp64.c -lmpfr -lgmp
    ./tmd_hyp64 in asinh core-math/src/binary64/asinh/asinh.wc   # prints OK and exits with 0
    ./tmd_hyp64 in acosh core-math/src/binary64/acosh/acosh.wc
    ./tmd_hyp64 in atanh core-math/src/binary64/atanh/atanh.wc
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axioms say holds no binary64. -/
noncomputable def arInB (y : ℝ) : ℝ := |y| / 2 ^ 118

/-- The statement of a strict axiom of a function `f` on the inputs `x > 0` with `P x`, but the
exceptions `hard`: the words of `x`, and of the binary64 numbers just below and above `f x`. -/
def ArInTMD (f : ℝ → ℝ) (P : ℝ → Prop) (hard : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ x : Binary64, Fin64 x → P (val x) →
    (∀ h ∈ hard, ExecFloat.Binary.toNatBits x ≠ h.1) →
    ∀ y : Binary64, Fin64 y → arInB (f (val x)) < |val y - f (val x)|) ∧
  ∀ h ∈ hard,
    val (ExecFloat.Binary.ofNatBits h.2.1 : Binary64) <
        f (val (ExecFloat.Binary.ofNatBits h.1 : Binary64)) ∧
      f (val (ExecFloat.Binary.ofNatBits h.1 : Binary64)) <
        val (ExecFloat.Binary.ofNatBits h.2.2 : Binary64)

/-- The exceptions of `asinh_in`. -/
def asinhInHard : List (ℕ × ℕ × ℕ) := [
  (0x3ebe000000000fd2, 0x3ebdfffffffffe3e, 0x3ebdfffffffffe3f),
  (0x3ece000000003f48, 0x3ecdfffffffff8f8, 0x3ecdfffffffff8f9),
  (0x6a462a88613629b6, 0x407d6479eba7c971, 0x407d6479eba7c972)]

/-- The exception of `acosh_in`. -/
def acoshInHard : List (ℕ × ℕ × ℕ) := [
  (0x6a462a88613629b6, 0x407d6479eba7c971, 0x407d6479eba7c972)]

/-- The exceptions of `atanh_in`. -/
def atanhInHard : List (ℕ × ℕ × ℕ) := [
  (0x3eadfffffffffaba, 0x3eae000000000383, 0x3eae000000000384),
  (0x3ebdffffffffeae8, 0x3ebe000000000e0f, 0x3ebe000000000e10)]

/-- **The axiom of `asinh_in`**, checked by `tools/tmd/tmd_hyp64.c in asinh`. -/
axiom asinh_in_tmd : ArInTMD Real.arsinh (1 / 2 ^ 26 ≤ ·) asinhInHard

/-- **The axiom of `acosh_in`**, checked by `tools/tmd/tmd_hyp64.c in acosh`. -/
axiom acosh_in_tmd : ArInTMD Real.arcosh (1 < ·) acoshInHard

/-- **The axiom of `atanh_in`**, checked by `tools/tmd/tmd_hyp64.c in atanh`. -/
axiom atanh_in_tmd : ArInTMD Real.artanh (fun v => 1 / 2 ^ 27 ≤ v ∧ v < 1) atanhInHard

end Mathri.TMD
