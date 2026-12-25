/-
The sign that a zero part of the argument gives a result. On a cut that runs along an axis, the sign
of the zero says from which side the argument comes, and the exact value is the limit from there
(`sideIm`, `sideRe`): the part that jumps has the magnitude of the principal value and the sign of
that zero. The programs compute magnitudes and set the sign last (`sgF`, `sgF64`).
-/
module

public import Mathri.Complex.Sqrt.Parts
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F64.Sign
import Mathri.F64.Class
import Mathri.F64.Exact
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Complex

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val zero64 rndF)

/-- Whether the sign bit is set. -/
def neg32 (y : Binary32) : Bool := decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits y)
def neg64 (y : Binary64) : Bool := decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits y)

/-- `m` with the sign of `y`, for an `m` whose sign bit is clear. -/
def sg32 (y m : Binary32) : Binary32 := if neg32 y then -m else m
def sg64 (y m : Binary64) : Binary64 := if neg64 y then -m else m

/-- `w = f(x + iy)` on the side of the cut that the sign of a zero `y` (`neg`: `-0`) says: at
`y = 0` the imaginary part has the magnitude of the principal value's and that sign. -/
noncomputable def sideIm (w : ℂ) (y : ℝ) (neg : Bool) : ℂ :=
  if y = 0 then ⟨w.re, if neg then -|w.im| else |w.im|⟩ else w

/-- As `sideIm`, for cuts on the imaginary axis: the sign of a zero `x` is that of the real part. -/
noncomputable def sideRe (w : ℂ) (x : ℝ) (neg : Bool) : ℂ :=
  if x = 0 then ⟨if neg then -|w.re| else |w.re|, w.im⟩ else w

/-- `m` or `-m`, as the program chooses. -/
def sgE {Γ : List Ty} (y m : Exp Γ .f32) : Exp Γ .f32 := .ite (isNegE y) (.neg m) m
def sgE64 {Γ : List Ty} (y m : Exp Γ .f64) : Exp Γ .f64 := .ite (isNeg64E y) (.neg64 m) m
/-- The same in binary64, by the sign of a binary32. -/
def sgXE {Γ : List Ty} (y : Exp Γ .f32) (m : Exp Γ .f64) : Exp Γ .f64 := .ite (isNegE y) (.neg64 m) m

def sgX (y : Binary32) (m : Binary64) : Binary64 := if neg32 y then -m else m

theorem isNegE_eq {Γ : List Ty} (y : Exp Γ .f32) (ρ : Env Γ) :
    (isNegE y).eval ρ = neg32 (y.eval ρ) := by
  rw [Bool.eq_iff_iff, isNegE_iff]; exact decide_eq_true_iff.symm

theorem isNeg64E_eq {Γ : List Ty} (y : Exp Γ .f64) (ρ : Env Γ) :
    (isNeg64E y).eval ρ = neg64 (y.eval ρ) := by
  rw [Bool.eq_iff_iff, isNeg64E_iff]; exact decide_eq_true_iff.symm

theorem sgE_eval {Γ : List Ty} (y m : Exp Γ .f32) (ρ : Env Γ) :
    (sgE y m).eval ρ = sg32 (y.eval ρ) (m.eval ρ) := by
  unfold sg32; rw [← isNegE_eq]; rfl

theorem sgE64_eval {Γ : List Ty} (y m : Exp Γ .f64) (ρ : Env Γ) :
    (sgE64 y m).eval ρ = sg64 (y.eval ρ) (m.eval ρ) := by
  unfold sg64; rw [← isNeg64E_eq]; rfl

theorem sgXE_eval {Γ : List Ty} (y : Exp Γ .f32) (m : Exp Γ .f64) (ρ : Env Γ) :
    (sgXE y m).eval ρ = sgX (y.eval ρ) (m.eval ρ) := by
  unfold sgX; rw [← isNegE_eq]; rfl

theorem neg32_val {y : Binary32} (hy : F32.Fin32 y) :
    (0 < F32.val y → neg32 y = false) ∧ (F32.val y < 0 → neg32 y = true) := by
  obtain ⟨h1, h2, -, -⟩ := F32.val_word_sign y hy
  unfold neg32
  constructor
  · intro h; exact decide_eq_false (fun h' => absurd (h2 h') (not_le.2 h))
  · intro h; exact decide_eq_true (by by_contra h'; exact absurd (h1 (not_le.1 h')) (not_le.2 h))

theorem neg64_val {y : Binary64} (hy : Fin64 y) :
    (0 < val y → neg64 y = false) ∧ (val y < 0 → neg64 y = true) := by
  obtain ⟨h1, h2, -, -⟩ := F64.val_word_sign y hy
  unfold neg64
  constructor
  · intro h; exact decide_eq_false (fun h' => absurd (h2 h') (not_le.2 h))
  · intro h; exact decide_eq_true (by by_contra h'; exact absurd (h1 (not_le.1 h')) (not_le.2 h))

/-- A value whose imaginary part has the sign of `y` is its own magnitude with that sign, at
`y = 0` too. -/
theorem sideIm_eq {w : ℂ} {y : ℝ} {neg : Bool} (h1 : 0 < y → 0 ≤ w.im) (h2 : y < 0 → w.im ≤ 0)
    (n1 : 0 < y → neg = false) (n2 : y < 0 → neg = true) :
    (sideIm w y neg).re = w.re ∧ (sideIm w y neg).im = if neg then -|w.im| else |w.im| := by
  unfold sideIm
  rcases lt_trichotomy y 0 with h | h | h
  · rw [ite_eq_right h.ne, n2 h, ite_eq_left rfl, abs_of_nonpos (h2 h), neg_neg]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_left h]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h.ne', n1 h, ite_eq_right (by decide), abs_of_nonneg (h1 h)]; exact ⟨rfl, rfl⟩

/-- The same where the imaginary part has the sign of `-y`. -/
theorem sideIm_eq' {w : ℂ} {y : ℝ} {neg : Bool} (h1 : 0 < y → w.im ≤ 0) (h2 : y < 0 → 0 ≤ w.im)
    (n1 : 0 < y → neg = false) (n2 : y < 0 → neg = true) :
    (sideIm w y (!neg)).re = w.re ∧ (sideIm w y (!neg)).im = if neg then |w.im| else -|w.im| := by
  unfold sideIm
  rcases lt_trichotomy y 0 with h | h | h
  · rw [ite_eq_right h.ne, n2 h, ite_eq_left rfl, abs_of_nonneg (h2 h)]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_left h]; cases neg <;> exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h.ne', n1 h, ite_eq_right (by decide), abs_of_nonpos (h1 h), neg_neg]
    exact ⟨rfl, rfl⟩

theorem sideRe_eq {w : ℂ} {x : ℝ} {neg : Bool} (h1 : 0 < x → 0 ≤ w.re) (h2 : x < 0 → w.re ≤ 0)
    (n1 : 0 < x → neg = false) (n2 : x < 0 → neg = true) :
    (sideRe w x neg).im = w.im ∧ (sideRe w x neg).re = if neg then -|w.re| else |w.re| := by
  unfold sideRe
  rcases lt_trichotomy x 0 with h | h | h
  · rw [ite_eq_right h.ne, n2 h, ite_eq_left rfl, abs_of_nonpos (h2 h), neg_neg]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_left h]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h.ne', n1 h, ite_eq_right (by decide), abs_of_nonneg (h1 h)]; exact ⟨rfl, rfl⟩

/-! ## The last step to binary32 -/

theorem Nr.close32 {n b : ℕ} {m : Binary64} {r : ℝ} (h : Nr n b m r) (hn : n ≤ 1000) :
    Close32 (rndF m) r 0 :=
  h.rel.close32 ((nU_le hn).2.trans (by norm_num))

/-- A magnitude with a sign, rounded. -/
theorem Nr.close32_sg {n b : ℕ} {m : Binary64} {r : ℝ} (h : Nr n b m r) (hn : n ≤ 1000)
    (y : Binary32) : Close32 (rndF (sgX y m)) (if neg32 y then -r else r) 0 := by
  unfold sgX
  cases neg32 y
  · exact h.close32 hn
  · exact h.rel.neg.close32 ((nU_le hn).2.trans (by norm_num))

/-- The same with the sign turned. -/
theorem Nr.close32_sg' {n b : ℕ} {m : Binary64} {r : ℝ} (h : Nr n b m r) (hn : n ≤ 1000)
    (y : Binary32) : Close32 (rndF (sgX y (-m))) (if neg32 y then r else -r) 0 := by
  have hk := (nU_le hn).2.trans (show (1 : ℝ) / 2 ^ 42 ≤ 2 ^ (-26 : ℤ) by norm_num)
  unfold sgX
  cases neg32 y
  · exact h.rel.neg.close32 hk
  · have := h.rel.neg.neg.close32 hk
    rwa [neg_neg r] at this

theorem eq_zero32' {x : Binary32} (hx : F32.Fin32 x) (h : F32.val x = 0) :
    x = F32.zero32 ∨ x = -F32.zero32 := by
  have h1 := F32.word_zero hx h
  have h2 := F32.bits32_lt x
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000)
    with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; decide

theorem eq_zero64' {x : Binary64} (hx : Fin64 x) (h : val x = 0) : x = zero64 ∨ x = -zero64 := by
  have h1 := F64.word_zero hx h
  have h2 := F64.toNatBits_lt64 x
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨
    ExecFloat.Binary.toNatBits x = 0x8000000000000000) with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; decide

/-- `+0` with the sign of a zero `y` is `y`. -/
theorem rnd_sg_zero {y : Binary32} (hy : F32.Fin32 y) (h : F32.val y = 0) :
    rndF (sgX y zero64) = y := by
  rcases eq_zero32' hy h with rfl | rfl <;> decide

theorem rnd_sg_zero' {y : Binary32} (hy : F32.Fin32 y) (h : F32.val y = 0) :
    rndF (sgX y (-zero64)) = -y := by
  rcases eq_zero32' hy h with rfl | rfl <;> decide

theorem rnd_zero32 : rndF zero64 = F32.zero32 := by decide

theorem sg64_zero {y : Binary64} (hy : Fin64 y) (h : val y = 0) : sg64 y zero64 = y := by
  rcases eq_zero64' hy h with rfl | rfl <;> decide

/-! ## Infinities and NaNs -/

theorem not_fin_inf {x : Binary32} (h : Inf32 x) : ¬ F32.Fin32 x := by
  rcases h with rfl | rfl <;> decide

theorem not_fin_nan {x : Binary32} (h : NaN32 x) : ¬ F32.Fin32 x := F32.nan_not_fin h

theorem not_inf_nan {x : Binary32} (h : NaN32 x) : ¬ Inf32 x := by
  rintro (rfl | rfl) <;> revert h <;> unfold NaN32 <;> decide

theorem not_inf_fin {x : Binary32} (h : F32.Fin32 x) : ¬ Inf32 x := fun h' => not_fin_inf h' h

theorem nan_sub' {a b : Binary32} (h : NaN32 a ∨ NaN32 b) : NaN32 (a - b) := by
  unfold NaN32 ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hSub]
  exact Formats.BinaryInterchange.Model.isNaN_sub_of_isNaN h

theorem inf_sg (y : Binary32) : Inf32 (sg32 y F32.inf32) := by
  unfold sg32; cases neg32 y
  · exact .inl rfl
  · right; decide

/-- Finite `x` and `y`. -/
def bothFinE {Γ : List Ty} (x y : Exp Γ .f32) : Exp Γ .bool :=
  .expect (.ite (isFinE x) (isFinE y) (.bconst false)) true

theorem bothFinE_iff {Γ : List Ty} (x y : Exp Γ .f32) (ρ : Env Γ) :
    (bothFinE x y).eval ρ = true ↔ F32.Fin32 (x.eval ρ) ∧ F32.Fin32 (y.eval ρ) := by
  rw [← isFinE_iff, ← isFinE_iff]
  change (if (isFinE x).eval ρ = true then (isFinE y).eval ρ else false) = true ↔ _
  cases (isFinE x).eval ρ <;> simp

theorem ite_t {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ}
    (h : b.eval ρ = true) : (Exp.ite b p q).eval ρ = p.eval ρ := ite_eq_left h

theorem ite_f {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ}
    (h : ¬ b.eval ρ = true) : (Exp.ite b p q).eval ρ = q.eval ρ := ite_eq_right h

/-- A conditional whose test and arms are known. -/
theorem ite_ev {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ} {P : Prop}
    [Decidable P] {v w : t.denote} (hb : b.eval ρ = true ↔ P) (hp : p.eval ρ = v)
    (hq : q.eval ρ = w) : (Exp.ite b p q).eval ρ = if P then v else w := by
  by_cases h : P
  · rw [ite_eq_left h, ← hp]; exact ite_t (hb.2 h)
  · rw [ite_eq_right h, ← hq]; exact ite_f (fun h' => h (hb.1 h'))

theorem isInf_ev {Γ : List Ty} (a : Exp Γ .f32) (ρ : Env Γ) :
    (isInfE a).eval ρ = true ↔ Inf32 (a.eval ρ) := isInfE_iff ρ a

/-- A program of two binary32 arguments that tests them for finiteness first. -/
theorem run_fin {f : Fn2I} {p q : Exp [.f32, .f32] (.tup [.f32, .f32])}
    (hb : f.body = .ite (bothFinE (v# 1) (v# 0)) p q) {x y : Binary32} (hx : F32.Fin32 x)
    (hy : F32.Fin32 y) :
    f.run x y = ((p.eval (.cons y (.cons x .nil))).1, (p.eval (.cons y (.cons x .nil))).2.1) := by
  have e : f.body.eval (.cons y (.cons x .nil)) = p.eval (.cons y (.cons x .nil)) := by
    rw [hb]; exact ite_t ((bothFinE_iff (v# 1) (v# 0) (.cons y (.cons x .nil))).2 ⟨hx, hy⟩)
  unfold Fn2I.run
  rw [e]

theorem run_special {f : Fn2I} {p q : Exp [.f32, .f32] (.tup [.f32, .f32])}
    (hb : f.body = .ite (bothFinE (v# 1) (v# 0)) p q) {x y : Binary32}
    (hf : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) :
    f.run x y = ((q.eval (.cons y (.cons x .nil))).1, (q.eval (.cons y (.cons x .nil))).2.1) := by
  have e : f.body.eval (.cons y (.cons x .nil)) = q.eval (.cons y (.cons x .nil)) := by
    rw [hb]
    exact ite_f (fun h' => hf ((bothFinE_iff (v# 1) (v# 0) (.cons y (.cons x .nil))).1 h'))
  unfold Fn2I.run
  rw [e]

end Mathri.Complex
