/-
The binary64 programs of the square roots: the test for finiteness that comes first, the choice of a
sign, NaNs, and the quotient of two results with their errors, underflow included.
-/
module

public import Mathri.Complex.Sqrt.Sign
public import Mathri.Complex.Sqrt.Scaled
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.F64.Word
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Complex

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val zero64)

theorem inf64_not_fin {x : Binary64} (h : Inf64 x) : ¬ Fin64 x := by
  rcases h with rfl | rfl <;> decide

theorem not_fin_nan64 {x : Binary64} (h : NaN64 x) : ¬ Fin64 x := F64.nan_not_fin h

theorem not_inf_nan64 {x : Binary64} (h : NaN64 x) : ¬ Inf64 x := by
  rintro (rfl | rfl) <;> revert h <;> unfold NaN64 <;> decide

theorem not_inf_fin64 {x : Binary64} (h : Fin64 x) : ¬ Inf64 x := fun h' => inf64_not_fin h' h

theorem nan_sub64' {a b : Binary64} (h : NaN64 a ∨ NaN64 b) : NaN64 (a - b) := by
  unfold NaN64 ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hSub]
  exact Formats.BinaryInterchange.Model.isNaN_sub_of_isNaN h

theorem inf_sg64 (y : Binary64) : Inf64 (sg64 y F64.inf64) := by
  unfold sg64; cases neg64 y
  · exact .inl rfl
  · right; decide

theorem isInf64_ev {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) :
    (isInf64E a).eval ρ = true ↔ Inf64 (a.eval ρ) := isInf64E_iff ρ a

/-- Finite `x` and `y`. -/
def bothFin64E {Γ : List Ty} (x y : Exp Γ .f64) : Exp Γ .bool :=
  .expect (.ite (isFin64E x) (isFin64E y) (.bconst false)) true

theorem bothFin64E_iff {Γ : List Ty} (x y : Exp Γ .f64) (ρ : Env Γ) :
    (bothFin64E x y).eval ρ = true ↔ Fin64 (x.eval ρ) ∧ Fin64 (y.eval ρ) := by
  rw [← isFin64E_iff, ← isFin64E_iff]
  change (if (isFin64E x).eval ρ = true then (isFin64E y).eval ρ else false) = true ↔ _
  cases (isFin64E x).eval ρ <;> simp

theorem run_fin64 {f : Fn2DI} {p q : Exp [.f64, .f64] (.tup [.f64, .f64])}
    (hb : f.body = .ite (bothFin64E (v# 1) (v# 0)) p q) {x y : Binary64} (hx : Fin64 x)
    (hy : Fin64 y) {a b : Binary64} (he : p.eval (.cons y (.cons x .nil)) = (a, b, ())) :
    f.run x y = (a, b) := by
  have e : f.body.eval (.cons y (.cons x .nil)) = (a, b, ()) := by
    rw [hb, ← he]
    exact ite_t ((bothFin64E_iff (v# 1) (v# 0) (.cons y (.cons x .nil))).2 ⟨hx, hy⟩)
  unfold Fn2DI.run
  rw [e]

theorem run_special64 {f : Fn2DI} {p q : Exp [.f64, .f64] (.tup [.f64, .f64])}
    (hb : f.body = .ite (bothFin64E (v# 1) (v# 0)) p q) {x y : Binary64}
    (hf : ¬ (Fin64 x ∧ Fin64 y)) {a b : Binary64}
    (he : q.eval (.cons y (.cons x .nil)) = (a, b, ())) : f.run x y = (a, b) := by
  have e : f.body.eval (.cons y (.cons x .nil)) = (a, b, ()) := by
    rw [hb, ← he]
    exact ite_f (fun h' => hf ((bothFin64E_iff (v# 1) (v# 0) (.cons y (.cons x .nil))).1 h'))
  unfold Fn2DI.run
  rw [e]

/-- Setting a sign keeps the accuracy of a finite result. -/
theorem close64_sg {o y : Binary64} {O : ℝ} {p : ℤ} (hf : Fin64 o) (hO : F64.Close64 o O p) :
    F64.Close64 (sg64 y o) (if neg64 y then -O else O) p := by
  unfold sg64
  cases neg64 y
  · exact hO
  · rcases hO with ⟨h1, h2⟩ | ⟨h1, -⟩
    · refine .inl ⟨F64.neg_fin h1, ?_⟩
      rw [ite_eq_left rfl, ite_eq_left rfl, F64.val_neg h1, F64.ulp_neg,
        show -val o - -O = -(val o - O) by ring, abs_neg]
      exact h2
    · refine absurd hf ?_
      rw [h1]; unfold F64.infOf64; split_ifs <;> decide

/-! ## Quotients -/

/-- `w` within `n` units and `e` of `r ≥ 0`. -/
structure Ab (n : ℕ) (e : ℝ) (w : Binary64) (r : ℝ) : Prop where
  fin : Fin64 w
  nn : 0 ≤ r
  err : |val w - r| ≤ n * U * r + e

/-- The unit of the absolute errors: half the least subnormal. -/
noncomputable def eta : ℝ := 2 ^ (-1075 : ℤ)

theorem eta_pos : 0 < eta := by unfold eta; positivity

theorem rn_ab {w : Binary64} {z : ℝ}
    (h : Fin64 w ∧ val w = Formats.BinaryInterchange.Model.roundAt F64.fmt z) :
    |val w - z| ≤ 1 / 2 ^ 53 * |z| + eta := by
  rw [h.2]
  refine (F64.round_err z).trans (le_of_eq ?_)
  unfold F64.u F64.η eta
  norm_num

/-- **Rounding a value with an error.** One unit more, and `eta`. -/
theorem Ab.round {n : ℕ} {e z r : ℝ} {w : Binary64} (hn : n ≤ 100) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hz : |z - r| ≤ (n * U + 1 / 2 ^ 80) * r + e)
    (hw : Fin64 w ∧ val w = Formats.BinaryInterchange.Model.roundAt F64.fmt z) :
    Ab (n + 1) (e * (1 + 1 / 2 ^ 50) + eta) w r := by
  refine ⟨hw.1, hr, ?_⟩
  have h1 := rn_ab hw
  have hn' : (n : ℝ) ≤ 100 := by exact_mod_cast hn
  have h2 : |z| ≤ r + ((n * U + 1 / 2 ^ 80) * r + e) := by
    have := abs_le.1 hz
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hr]
  have h3 := abs_sub_le (val w) z r
  have h4 : (n : ℝ) * U * r ≤ 1 / 2 ^ 46 * r := by
    refine mul_le_mul_of_nonneg_right ?_ hr
    have := mul_le_mul_of_nonneg_right hn' U_pos.le
    refine this.trans ?_
    unfold U; norm_num
  have h5 : ((n + 1 : ℕ) : ℝ) * U * r = n * U * r + (1 / 2 ^ 53 + 1 / 2 ^ 73) * r := by
    push_cast
    have : U = 1 / 2 ^ 53 + 1 / 2 ^ 73 := by unfold U; norm_num
    linear_combination r * this
  rw [h5]
  linarith only [h1, h2, h3, h4, hz, hr, he]

/-- **A quotient**, with the absolute error of the dividend scaled along. -/
theorem Ab.div {n m : ℕ} {e r s : ℝ} {a b : Binary64} (ha : Ab n e a r) (hb : Rel b s (m * U))
    (hs : 0 < s) (hn : n + m ≤ 100) (he : 0 ≤ e) (hr : r / s ≤ 2 ^ 1000) (hes : e / s ≤ 1) :
    Ab (n + m + 1) (e / s * (1 + 1 / 2 ^ 40) + eta) (a / b) (r / s) := by
  obtain ⟨b1, b2⟩ := hb
  obtain ⟨a1, hr0, a2⟩ := ha
  have hU : U = 1 / 2 ^ 53 + 1 / 2 ^ 73 := by unfold U; norm_num
  have hnr : (n : ℝ) + m ≤ 100 := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hU0 := U_pos
  have hmU : m * U ≤ 1 / 2 ^ 46 := by
    refine (mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) ≤ 100) hU0.le).trans ?_
    rw [hU]; norm_num
  have hnU : n * U ≤ 1 / 2 ^ 46 := by
    refine (mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) ≤ 100) hU0.le).trans ?_
    rw [hU]; norm_num
  have hmU0 := mul_nonneg hm0 hU0.le
  have hnU0 := mul_nonneg hn0 hU0.le
  rw [abs_of_pos hs] at b2
  obtain ⟨b3, b4⟩ := abs_le.1 b2
  obtain ⟨a3, a4⟩ := abs_le.1 a2
  -- the divisor over `s`, the dividend over `s`
  obtain ⟨t, ht⟩ : ∃ t, val b = s * t := ⟨val b / s, by field_simp⟩
  obtain ⟨q, hq⟩ : ∃ q, r = s * q := ⟨r / s, by field_simp⟩
  obtain ⟨g, hg⟩ : ∃ g, e = s * g := ⟨e / s, by field_simp⟩
  obtain ⟨p, hp⟩ : ∃ p, val a = s * p := ⟨val a / s, by field_simp⟩
  have eq : r / s = q := by rw [hq]; field_simp
  have eg : e / s = g := by rw [hg]; field_simp
  rw [eq] at hr ⊢
  rw [eg] at hes ⊢
  have q0 : 0 ≤ q := by rw [← eq]; exact div_nonneg hr0 hs.le
  have g0 : 0 ≤ g := by rw [← eg]; exact div_nonneg he hs.le
  have t1 : 1 - m * U ≤ t := by
    refine le_of_mul_le_mul_left ?_ hs; rw [← ht]; linarith only [b3]
  have t2 : t ≤ 1 + m * U := by
    refine le_of_mul_le_mul_left ?_ hs; rw [← ht]; linarith only [b4]
  have p1 : q - (n * U * q + g) ≤ p := by
    refine le_of_mul_le_mul_left ?_ hs; rw [← hp]
    calc s * (q - (n * U * q + g)) = r - (n * U * r + e) := by rw [hq, hg]; ring
      _ ≤ _ := by linarith only [a3]
  have p2 : p ≤ q + (n * U * q + g) := by
    refine le_of_mul_le_mul_left ?_ hs; rw [← hp]
    calc val a ≤ r + (n * U * r + e) := by linarith only [a4]
      _ = _ := by rw [hq, hg]; ring
  have t0 : 0 < t := by linarith only [t1, hmU]
  have ez : val a / val b = p / t := by rw [hp, ht, mul_div_mul_left _ _ hs.ne']
  generalize hM : (m : ℝ) * U = M at *
  generalize hN : (n : ℝ) * U = K at *
  have hz : |p / t - q| ≤ ((n + m : ℕ) * U + 1 / 2 ^ 80) * q + g * (1 + 1 / 2 ^ 42) := by
    have eK : ((n + m : ℕ) : ℝ) * U = K + M := by push_cast; rw [← hM, ← hN]; ring
    rw [eK]
    have k1 := mul_nonneg hnU0 q0
    have k2 := mul_nonneg hmU0 q0
    have k3 := mul_le_mul_of_nonneg_left hmU k1
    have k4 := mul_le_mul_of_nonneg_left hmU k2
    have k3' := mul_nonneg k1 hmU0
    have k4' := mul_nonneg k2 hmU0
    have k5 := mul_le_mul_of_nonneg_left hmU g0
    have k5' := mul_nonneg g0 hmU0
    have k6 := mul_le_mul_of_nonneg_right hnU q0
    have k7 := mul_le_mul_of_nonneg_right hmU q0
    have fin1 : K * q * M ≤ 1 / 2 ^ 92 * q := by linarith only [k3, k6]
    have fin2 : M * q * M ≤ 1 / 2 ^ 92 * q := by linarith only [k4, k7]
    generalize hE : (K + M + 1 / 2 ^ 80) * q + g * (1 + 1 / 2 ^ 42) = E
    have eE : E = K * q + M * q + 1 / 2 ^ 80 * q + g + g * (1 / 2 ^ 42) := by rw [← hE]; ring
    have eEM : E * M = K * q * M + M * q * M + 1 / 2 ^ 80 * (M * q) + g * M + (g * M) / 2 ^ 42 := by
      rw [eE]; ring
    have hE0 : 0 ≤ E := by rw [eE]; linarith only [k1, k2, q0, g0]
    have hEM : E * M ≤ 1 / 2 ^ 80 * q + g / 2 ^ 42 := by
      rw [eEM]; linarith only [fin1, fin2, k7, k5, q0, g0]
    have hEM0 : 0 ≤ E * M := mul_nonneg hE0 hmU0
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ t0]
      rcases le_total 0 (q - E) with h | h
      · refine (mul_le_mul_of_nonneg_left t2 h).trans ?_
        linarith only [p1, eE, hEM0, q0, g0]
      · refine (mul_le_mul_of_nonpos_left t1 h).trans ?_
        linarith only [p1, eE, hEM, k2, q0, g0]
    · rw [sub_le_iff_le_add, div_le_iff₀ t0]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left t1 (add_nonneg hE0 q0))
      linarith only [p2, eE, hEM, q0, g0]
  have hb0 : val b ≠ 0 := by rw [ht]; exact (mul_pos hs t0).ne'
  have hw : Fin64 (a / b) ∧ val (a / b) =
      Formats.BinaryInterchange.Model.roundAt F64.fmt (p / t) := by
    have f := F64.div_fin a1 b1 hb0 (by
      rw [ez]
      have eK : ((n + m : ℕ) : ℝ) * U = K + M := by push_cast; rw [← hM, ← hN]; ring
      rw [eK] at hz
      obtain ⟨z1, z2⟩ := abs_le.1 hz
      have k6 := mul_le_mul_of_nonneg_right hnU q0
      have k7 := mul_le_mul_of_nonneg_right hmU q0
      have h1 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
      have h2 : (2 : ℝ) ^ 1000 * 8 ≤ 2 ^ (1023 : ℤ) := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add,
          show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_ofNat 2 1023]
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      refine le_trans ?_ h2
      generalize (2 : ℝ) ^ 1000 = B at *
      rw [abs_le]
      constructor <;> linarith only [z1, z2, k6, k7, h1, hr, hes, q0, g0])
    exact ⟨f, by rw [← ez]; exact F64.div_val b1 f⟩
  have := Ab.round (n := n + m) hn (mul_nonneg g0 (by norm_num)) q0 hz hw
  refine ⟨this.fin, this.nn, this.err.trans ?_⟩
  linarith only [g0]

end Mathri.Complex
