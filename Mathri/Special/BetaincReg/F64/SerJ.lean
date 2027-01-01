/-
The front factor times the series: `I_y(B, A)` within `6.3` units of `2^-53` of it and of `1 - I_y(B, A)` (`seJ_spec`), in the program's form
`(v.1 + v.2)·2^(k - 2048)`.
-/
module

public import Mathri.Special.BetaincReg.F64.SerF
public import Mathri.Special.BetaincReg.F64.Front
import Mathri.Special.BetaincReg.F64.SerCell
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The head of a pair of moderate size, far from an overflow. -/
theorem Da.big {E X : ℝ} {p : Pair} (h : Da E p X) (hE : E ≤ |X|) (hX : |X| ≤ 2 ^ 300) : |val p.1| ≤ 2 ^ 900 := by
  have h1 := abs_sub_abs_le_abs_sub (val p.1) (-val p.2)
  rw [abs_neg, sub_neg_eq_add] at h1
  have h2 := abs_sub_abs_le_abs_sub (val p.1 + val p.2) X
  linarith only [h1, h2, h.err, h.sh, hX, hE, abs_nonneg (val p.1), (by norm_num : ((2 : ℝ) ^ 300 + 1) * 4 ≤ 2 ^ 900)]

/-- **A product of pairs with relative errors.** -/
theorem Da.mulR (b : Bool) {p q : Pair} {e f X Y : ℝ} (hp : Da (e * X) p X) (hq : Da (f * Y) q Y) (e0 : 0 ≤ e) (f0 : 0 ≤ f) (e1 : e ≤ 1 / 2 ^ 20) (f1 : f ≤ 1 / 2 ^ 20)
    (X0 : 1 / 2 ^ 40 ≤ X) (X1 : X ≤ 2 ^ 440) (Y0 : 1 / 2 ^ 840 ≤ Y) (Y1 : Y ≤ 2 ^ 440) :
    Da ((e + f + e * f + 1 / 2 ^ 90) * (X * Y)) (pMul b p q) (X * Y) ∧ Nm (pMul b p q) := by
  have px : 0 < X := lt_of_lt_of_le (by positivity) X0
  have py : 0 < Y := lt_of_lt_of_le (by positivity) Y0
  have rg : ∀ {Z e V : ℝ} (n : ℕ), 0 < Z → 1 / 2 ^ n ≤ Z → Z ≤ 2 ^ 440 → e ≤ 1 / 2 ^ 20 → |V - Z| ≤ e * Z → 1 / 2 ^ (n + 1) ≤ V ∧ V ≤ 2 ^ 441 := by
    intro Z e V n hz z0 z1 e1 h
    have m := mul_le_mul_of_nonneg_right e1 hz.le
    have h := abs_le.1 h
    rw [show (1 : ℝ) / 2 ^ (n + 1) = 1 / 2 ^ n / 2 by rw [pow_succ]; field_simp, show (2 : ℝ) ^ 441 = 2 ^ 440 * 2 by rw [pow_succ]]
    exact ⟨by linarith only [h.1, m, z0, hz], by linarith only [h.2, m, z1, hz]⟩
  obtain ⟨u0, u1⟩ := rg 40 px X0 X1 e1 hp.err
  obtain ⟨v0, v1⟩ := rg 840 py Y0 Y1 f1 hq.err
  have r := rel px.le py.le e0 hp.err hq.err
  have hp := hp.self
  have hq := hq.self
  generalize val p.1 + val p.2 = U at *
  generalize val q.1 + val q.2 = V at *
  have U0 : 0 < U := lt_of_lt_of_le (by positivity) u0
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) v0
  have b1 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ (40 + 1) * (1 / 2 ^ (840 + 1)) := by
    rw [div_mul_div_comm, ← pow_add, one_mul]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have b2 : (2 : ℝ) ^ 441 * 2 ^ 441 ≤ 2 ^ 890 := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b3 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ (40 + 1) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have b5 : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ (840 + 1) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have b4 : (2 : ℝ) ^ 441 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨m, n⟩ := Dw.mul b hp hq (by norm_num) (by norm_num) ⟨by rw [abs_of_pos U0]; exact b3.trans u0, by rw [abs_of_pos U0]; exact u1.trans b4⟩
    ⟨by rw [abs_of_pos V0]; exact b5.trans v0, by rw [abs_of_pos V0]; exact v1.trans b4⟩
    ⟨by rw [abs_of_pos (mul_pos U0 V0)]; exact b1.trans (mul_le_mul u0 v0 (by positivity) U0.le),
     by rw [abs_of_pos (mul_pos U0 V0)]; exact (mul_le_mul u1 v1 V0.le (by positivity)).trans b2⟩
  refine ⟨(Da.to m r).mono ?_, n⟩
  rw [abs_of_pos (mul_pos U0 V0)]
  have r2 := (abs_le.1 r).2
  have ef : e * f ≤ 1 / 2 ^ 20 := (mul_le_mul e1 f1 f0 (by positivity)).trans (by norm_num)
  have s := mul_le_mul_of_nonneg_right (by linarith only [ef, e1, f1] : e + f + e * f ≤ 3 / 2 ^ 20) (mul_pos px py).le
  linarith only [r2, s, mul_pos px py]

variable {A B x y : ℝ}

/-- **What the front factor is**: `x^a·y^B·Γ(A+B)/(Γ(A)·Γ(1+B))`. -/
theorem frT_eq (c : ℕ) (a : ℝ) (hA : 8 ≤ A) (hB : 0 < B) (hx : 0 < x) (h0 : 0 < y) :
    (2 : ℝ) ^ (Real.logb 2 x * a + Real.logb 2 ((A + (B - 1) / 2) * y) * B - kcV c * (B - c - 1 / 2)) * ggG c A B =
      x ^ a * y ^ B * Real.Gamma (A + B) / (Real.Gamma A * Real.Gamma (1 + B)) := by
  have l0 : 0 < A + (B - 1) / 2 := by linarith only [hA, hB]
  have g1 := Real.Gamma_pos_of_pos (by linarith only [hA] : 0 < A)
  have g2 := Real.Gamma_pos_of_pos (by linarith only [hB] : 0 < 1 + B)
  have g3 := Real.Gamma_pos_of_pos (by linarith only [hA, hB] : 0 < A + B)
  have l2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hR : 0 < x ^ a * y ^ B * Real.Gamma (A + B) / (Real.Gamma A * Real.Gamma (1 + B)) := by positivity
  rw [← Real.exp_log hR, ggG, Real.rpow_def_of_pos (by norm_num), ← Real.exp_add, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) g3.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_mul g1.ne' g2.ne', Real.log_rpow hx, Real.log_rpow h0, Real.logb, Real.logb, Real.log_mul l0.ne' h0.ne']
  congr 1
  field_simp
  ring

theorem ggRho_le {c : ℕ} (hc : c < 8) : ((ggRho c : ℕ) : ℝ) ≤ 1100 := by
  have : ∀ c < 8, ggRho c ≤ 1100 := by decide
  exact_mod_cast this c hc

/-- **The series row.** `t` the factor `D`, `f` the series: the product is within `6.3 u` of `I` and of `1 - I`. -/
theorem seJ_spec (b : Bool) {ap yp D : Pair} {B : Binary64} {c : ℕ} {G : ℝ} (hc : c < 8) (cB : c ≤ val B) (Bc : val B < c + 1) (ha : Dw 0 ap A) (na : Nm ap)
    (hA : 8 ≤ A) (hA' : A ≤ 2 ^ 835) (fB : Fin64 B) (h1 : 1 ≤ val B) (hy : 1 / 2 ^ 888 ≤ y) (hyp : Dw (2 ^ 10) yp y) (ny : Nm yp)
    (h : 2 * (A + (val B - 1) / 2) * y ≤ val B * (1 + 1 / 2 ^ 40) * (2 - y)) (hD : Da ((ggRho c + 40) / 1000 / 2 ^ 53 * G) D G) (G0 : 1 / 2 ^ 19 ≤ G) (G1 : G ≤ 2 ^ 5) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ 63 / 10 ∧ Da (κ / 2 ^ 53 * (G * srS A (val B) y 0)) (pMul b D (seF b ap B yp)) (G * srS A (val B) y 0) ∧ Nm (pMul b D (seF b ap B yp)) ∧
      srS A (val B) y 0 ≤ 13 ∧ 6 / 100 ≤ κ ∧ κ * srS A (val B) y 0 ≤ 4 * val B ∧ ∀ K : ℝ, G * K = srT A (val B) y → G * srS A (val B) y 0 * K = betainc (val B) A y ∧
        κ / 2 ^ 53 * betainc (val B) A y ≤ 63 / 10 / 2 ^ 53 * (1 - betainc (val B) A y) := by
  have h0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have h8 : val B ≤ 8 := by
    have : (c : ℝ) + 1 ≤ 8 := by exact_mod_cast hc
    linarith only [Bc, this]
  obtain ⟨y1, c1, c2, c4⟩ := ser_cell hA h1 hc cB Bc h0 h
  have A0 : 0 < A := by linarith only [hA]
  have B0 : 0 < val B := by linarith only [h1]
  have y1' : y < 1 := by linarith only [y1]
  have h' : A * y ≤ val B * (1 + 1 / 2 ^ 40) - val B * y + y / 2 := by
    have := mul_pos B0 h0
    linarith only [h, this]
  obtain ⟨f, -⟩ := seF_spec b ha na hA hA' fB h1 h8 hy y1 hyp ny h
  have o := srS_one A0 B0 h0 y1' 0
  have o' := srS_le13 hA h1 h8 h0 y1 h' 0
  have e0 := (srE_le A0 B0 h0 y1' (srS_le13 hA h1 h8 h0 y1 h') 60).1
  have r0 : (0 : ℝ) ≤ ggRho c := Nat.cast_nonneg _
  have r1 := ggRho_le hc
  have b1 : (1 : ℝ) / 2 ^ 40 ≤ 1 / 2 ^ 19 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have b1' : (1 : ℝ) / 2 ^ 840 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have b2 : (2 : ℝ) ^ 5 ≤ 2 ^ 440 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have g0 : 0 < G := lt_of_lt_of_le (by positivity) G0
  obtain ⟨m, n⟩ := Da.mulR b hD f (by positivity) (by positivity) (by linarith only [r1]) (by linarith only [c1, r0]) (b1.trans G0) (G1.trans b2)
    (by linarith only [o, b1']) (by linarith only [o', b2])
  have P0 : 0 < G * srS A (val B) y 0 := mul_pos g0 (by linarith only [o])
  refine ⟨srE A (val B) y 60 + (ggRho c + 60) / 1000, by positivity, c1, m.mono (mul_le_mul_of_nonneg_right ?_ P0.le), n, o', by linarith only [e0, r0], c4, fun K hG => ?_⟩
  · have := mul_le_mul (by linarith only [r1] : ((ggRho c : ℝ) + 40) / 1000 / 2 ^ 53 ≤ 2 / 2 ^ 53) (by
      linarith only [c1, r0] : (srE A (val B) y 60 + 1 / 100) / 2 ^ 53 ≤ 7 / 2 ^ 53)
      (by positivity) (by positivity)
    linarith only [this]
  · have I := inc_eq A0 B0 h0 y1'
    have c0 : c - 1 + 1 = c := by
      have : 0 < c := by
        by_contra k
        rw [Nat.eq_zero_of_not_pos k] at Bc
        norm_num at Bc
        linarith only [Bc, h1]
      omega
    have w := srW_le (B := val B) A0 h0 y1' (c - 1) (by exact_mod_cast (by rw [c0]; exact cB : ((c - 1 + 1 : ℕ) : ℝ) ≤ val B))
    refine ⟨by rw [I, ← hG]; ring, ?_⟩
    have t := mul_le_mul_of_nonneg_left c2 (srT_pos A0 B0 h0 y1').le
    rw [I] at w ⊢
    linarith only [w, t]

end Mathri.Special.BetaincReg.F64
