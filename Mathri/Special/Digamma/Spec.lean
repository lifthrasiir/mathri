/-
The promise of `digamma`, `ψ(x) = Γ'(x)/Γ(x)` (DLMF 5.2.2), in binary32 and binary64.

`ψ` has a pole at `0` and at every negative integer. `±0` give `∓∞`, the limits of `ψ` from their sides (`ψ` behaves
like `-1/x`); the negative integers, where the two sides differ, give NaN, as `-∞` does; `+∞` gives `+∞`.

`ψ` is increasing between its poles, so it has one zero in each interval, and one on `x > 0`, at `1.4616…`. The
relative accuracy holds on every `x > 0`, next to that zero too. For `x < 0` in binary64, an ulp of the result is too
much to ask next to the infinitely many zeros: the promise is an ulp or `2^-53`, whichever is larger, that is
`F64.AmpClose` (`_pNa`) with the amplitude 1. In binary32 it is an ulp for every `x`.
-/
module

public import Mathri.Special.Digamma.Real
public import Mathri.Tgamma.Spec
public import Mathri.Pow.Spec
public import Mathri.F64.Special
public import Mathri.F64.Result
public import Mathri.IR
public import Mathri.Promise.Amp
import Mathri.Special.CloseCond

@[expose] public section

namespace Mathri.Special.Digamma

open FloatLib.Floats

/-- `-0` in binary64. -/
def nzero64 : Binary64 := ExecFloat.Binary.ofNatBits 0x8000000000000000

/-- `digamma` on `±0`, the negative integers, `±∞` and NaN. -/
def Ends64 (f : Binary64 → Binary64) : Prop :=
  f F64.zero64 = F64.ninf64 ∧ f nzero64 = F64.inf64 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 0 → (∃ n : ℤ, F64.val x = n) → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F64.inf64 = F64.inf64 ∧ ExecFloat.Binary.isNaN (f F64.ninf64) = true ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- The amplitude of `ψ` for the promise: 1 at `x < 0`, and 0, for ulps alone, at `x > 0`. -/
noncomputable def amp (x : ℝ) : ℝ := if x < 0 then 1 else 0

/-- Within `2^p` binary64 ulp of `ψ(x)`, or for `x < 0` within `2^(p - 53)`, at every finite `x` but the poles, `±∞` only where a
value that near lies beyond the largest finite one; and the ends. -/
def Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x ≠ 0 → (F64.val x < 0 → ∀ n : ℤ, F64.val x ≠ n) →
    F64.AmpClose (f x) (psi (F64.val x)) (amp (F64.val x)) p) ∧
  Ends64 f

/-- `Spec64` with the two signs apart, as the proofs have it. -/
def Signs64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x → F64.Close64 (f x) (psi (F64.val x)) p) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 0 → (∀ n : ℤ, F64.val x ≠ n) →
    F64.Close64 (f x) (psi (F64.val x)) p ∨
      (F64.Fin64 (f x) ∧ |F64.val (f x) - psi (F64.val x)| ≤ 2 ^ p * (1 / 2 ^ 53))) ∧
  Ends64 f

theorem Signs64.spec {f : Binary64 → Binary64} {p : ℤ} (h : Signs64 f p) : Spec64 f p := by
  refine ⟨fun x fx h0 hn => ?_, h.2.2⟩
  rcases lt_or_gt_of_ne h0 with k | k
  · rcases h.2.1 x fx k (hn k) with c | ⟨a, b⟩
    · exact c.amp _
    · refine .inl ⟨a, b.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
      rw [amp, ite_eq_left k, show (2 : ℝ) ^ (-53 : ℤ) * 1 = 1 / 2 ^ 53 by norm_num]
      exact le_max_right _ _
  · exact (h.1 x fx k).amp _

/-- `digammaf` on `±0`, the negative integers, `±∞` and NaN. -/
def Ends32 (f : Binary32 → Binary32) : Prop :=
  f F32.zero32 = F32.ninf32 ∧ f Mathri.Tgamma.nzero32 = F32.inf32 ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x < 0 → (∃ n : ℤ, F32.val x = n) → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F32.inf32 = F32.inf32 ∧ ExecFloat.Binary.isNaN (f F32.ninf32) = true ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- `2^p` binary32 ulp of `ψ(x)` at every finite `x` but the poles, `±∞` only where a value within `2^p` ulp lies beyond
the largest finite binary32; and the ends. -/
def Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 → (F32.val x < 0 → ∀ n : ℤ, F32.val x ≠ n) →
    Pow.Close32 (f x) (psi (F32.val x)) p) ∧
  Ends32 f

/-- A binary32 MathriIR function together with its `Spec32`. -/
structure Certified32 where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Spec32 fn.run p

/-- A binary64 MathriIR function together with its `Spec64`. -/
structure Certified64 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Spec64 fn.run p

end Mathri.Special.Digamma
