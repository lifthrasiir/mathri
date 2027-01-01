/-
The table path and the fraction path of the kernel from the start of the recurrence in `B` on: `D·B·F/(y·A)` as `(v.1 + v.2)·2^K` against `I_x(A, B)`
(`kerT_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.KerF
public import Mathri.Special.BetaincReg.F64.Head
public import Mathri.Special.BetaincReg.F64.Down
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {A x : ℝ}

/-- The start of the recurrence: `F = p/q` is `bPhi`, within `e`. -/
structure DnSt (A β x e M : ℝ) (F : Pair × Pair) : Prop where
  ex : ∃ Q P, Dw (2 ^ 10) F.2 Q ∧ Da (e * P) F.1 P ∧ 1 / 2 ^ 10 ≤ Q ∧ Q ≤ M ∧ 1 / 2 ^ 10 ≤ P ∧ P ≤ 16 * M ∧ P = bPhi A β x * Q
  lo : 1 / 2 ^ 10 ≤ bPhi A β x
  hi : bPhi A β x ≤ 2 ^ 10

/-- **After `m` steps, the factor of the front.** -/
theorem dnR_spec (b : Bool) {β B : Binary64} {y yA : Pair} {F : Pair × Pair} {e w M : ℝ} {m : ℕ} (hA : 8 ≤ A) (x0 : 0 < x) (x1 : x < 1) (fβ : Fin64 β) (β0 : 0 < val β)
    (β1 : val β ≤ 1) (hm : m ≤ 7) (hβ : 0 < m → 1 / 2 ^ 52 ≤ val β) (fB : Fin64 B) (hB : val B = val β + m) (B0 : 1 / 2 ^ 780 ≤ val B)
    (hy : Dw (2 ^ 10) y (1 - x)) (hw : Dw (2 ^ 10) yA ((1 - x) * A)) (Y0 : 1 / 2 ^ 838 ≤ 1 - x) (W0 : 1 / 8 ≤ (1 - x) * A)
    (w0 : 16 ≤ w) (W1 : (1 - x) * A + 8 ≤ w) (w1 : w ≤ 2 ^ 11) (hM : M * w ^ 7 ≤ 2 ^ 864) (hF : DnSt A (val β) x e M F) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 40) :
    ∃ f, 0 < f ∧ 1 / 2 ^ 812 ≤ f ∧ f ≤ 2 ^ 70 ∧ f ≤ 2 ^ 64 * val B ∧ Da ((e + 1 / 2 ^ 69) * f) (dnF b B yA (dnL b β y yA F m)) f ∧ Nm
      (dnF b B yA (dnL b β y yA F m)) ∧ srT A (val B) (1 - x) * f = betainc A (val B) x := by
  obtain ⟨⟨Q, P, q, p, q0, q1, p0, p1, h⟩, lo, hi⟩ := hF
  have m1 : (m : ℝ) ≤ 7 := by exact_mod_cast hm
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  obtain ⟨r0, r1⟩ := bPhi_range hA β0 β1 x0 x1 W0 lo hi m hm
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) (q0.trans q1)
  have wp : 0 < w := by linarith only [w0]
  have Mw : M * w ^ m ≤ 2 ^ 864 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [w0]) hm) M0.le).trans hM
  have key : ∃ Q' P', Dw (2 ^ 10 + m * 2 ^ 11) (dnL b β y yA F m).2 Q' ∧ Da ((e + m / 2 ^ 76) * P') (dnL b β y yA F m).1 P' ∧
      1 / 2 ^ (10 + 3 * m) ≤ Q' ∧ Q' ≤ M * w ^ m ∧ 1 / 2 ^ (10 + 3 * m) ≤ P' ∧ P' ≤ 16 * (M * w ^ m) ∧ P' = bPhi A (val β + m) x * Q' := by
    rcases Nat.eq_zero_or_pos m with hz | hz
    · subst hz
      refine ⟨Q, P, by rw [Nat.cast_zero, zero_mul, add_zero]; exact q, by rw [Nat.cast_zero, zero_div, add_zero]; exact p, q0, by rw [pow_zero, mul_one]; exact q1, p0,
        by rw [pow_zero, mul_one]; exact p1, by rw [Nat.cast_zero, add_zero]; exact h⟩
    · exact dnL_spec b hA x0 x1 fβ (hβ hz) β1 hy hw Y0 W0 w0 W1 w1 hM q p e0 e1 q0 q1 p0 p1 h m hm
  obtain ⟨Q', P', q', p', a0, a1, b0, b1, h'⟩ := key
  have l1 : (1 : ℝ) / 2 ^ 40 ≤ 1 / 2 ^ (10 + 3 * m) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have l2 : (2 : ℝ) ^ (10 + 7 * m) ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) (by omega)
  have l3 : (16 : ℝ) * 2 ^ 864 = 2 ^ 868 := by norm_num
  have l4 : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 10 := by norm_num
  rw [← hB] at r0 r1 h'
  have B8 : val B ≤ 8 := by rw [hB]; linarith only [β1, m1]
  obtain ⟨d, n, i⟩ := dnF_spec b hA x0 x1 fB B0 B8 hw W0 (by linarith only [W1, w1]) q' p' (by positivity)
    (by linarith only [m1, (by norm_num : (2 : ℝ) ^ 10 + 7 * 2 ^ 11 ≤ 2 ^ 15)]) (by linarith only [e1, m1, (by norm_num : (1 : ℝ) / 2 ^ 40 + 7 / 2 ^ 76 ≤ 1 / 2 ^ 30)])
    (l1.trans a0) (a1.trans Mw) (l1.trans b0) (by linarith only [b1, Mw, l3]) h' (l4.trans r0) (r1.trans l2)
  have W' : 0 < (1 - x) * A := by linarith only [W0]
  have Bp : 0 < val B := lt_of_lt_of_le (by positivity) B0
  have F0 : 0 < bPhi A (val B) x := lt_of_lt_of_le (by positivity) r0
  have f0 : 0 < val B * bPhi A (val B) x / ((1 - x) * A) := by positivity
  refine ⟨_, f0, ?_, ?_, ?_, d.mono (mul_le_mul_of_nonneg_right (by linarith only [m1]) f0.le), n, i⟩
  · rw [le_div_iff₀ W']
    have := mul_le_mul B0 r0 (by positivity) Bp.le
    have t : (1 : ℝ) / 2 ^ 812 * 2 ^ 11 ≤ 1 / 2 ^ 780 * (1 / 2 ^ 10) := by norm_num
    linarith only [this, t, mul_le_mul_of_nonneg_left (by linarith only [W1, w1] : (1 - x) * A ≤ 2 ^ 11) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 812)]
  · rw [div_le_iff₀ W']
    have := mul_le_mul B8 (r1.trans l2) F0.le (by norm_num)
    linarith only [this, W0]
  · rw [div_le_iff₀ W']
    have := mul_le_mul_of_nonneg_left (r1.trans l2) Bp.le
    have t := mul_le_mul_of_nonneg_left W0 Bp.le
    linarith only [this, t, Bp]

/-- **The product with the front factor.** -/
theorem kerT_spec (b : Bool) {f G I εd εf : ℝ} {D p : Pair} {K : ℤ} (hD : Da (εd * G) D G) (G0 : 1 / 2 ^ 19 ≤ G) (G1 : G ≤ 2 ^ 5) (hf : Da (εf * f) p f)
    (d0 : 0 ≤ εd) (d1 : εd ≤ 2 / 2 ^ 53) (e0 : 0 ≤ εf) (e1 : εf ≤ 7 / 2 ^ 53) (f1 : f ≤ 2 ^ 70) (B0 : 1 / 2 ^ 812 ≤ f) (hI : G * f * 2 ^ K = I) :
    Fin64 (pMul b D p).1 ∧ Fin64 (pMul b D p).2 ∧ Nm (pMul b D p) ∧ Hb K (val (pMul b D p).1) ∧
      |(val (pMul b D p).1 + val (pMul b D p).2) * 2 ^ K - I| ≤ (εd + εf + 1 / 2 ^ 80) * I := by
  have b1 : (1 : ℝ) / 2 ^ 40 ≤ 1 / 2 ^ 19 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have b2 : (2 : ℝ) ^ 5 ≤ 2 ^ 440 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b3 : (1 : ℝ) / 2 ^ 840 ≤ 1 / 2 ^ 812 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have b4 : (2 : ℝ) ^ 70 ≤ 2 ^ 440 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨m, n⟩ := Da.mulR b hD hf d0 e0 (d1.trans (by norm_num)) (e1.trans (by norm_num)) (b1.trans G0) (G1.trans b2) (b3.trans B0) (f1.trans b4)
  have K0 : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have P0 : 0 < G * f := mul_pos (lt_of_lt_of_le (by positivity) G0) (lt_of_lt_of_le (by positivity) B0)
  have P1 : G * f ≤ 2 ^ 5 * 2 ^ 70 := mul_le_mul G1 f1 (lt_of_lt_of_le (by positivity) B0).le (by positivity)
  have P2 : 1 / 2 ^ 19 * (1 / 2 ^ 812) ≤ G * f := mul_le_mul G0 B0 (by positivity) ((by positivity : (0 : ℝ) ≤ 1 / 2 ^ 19).trans G0)
  have k : εd + εf + εd * εf + 1 / 2 ^ 90 ≤ 1 / 2 := by
    have := mul_le_mul d1 e1 e0 (by positivity)
    linarith only [this, d1, e1, (by norm_num : 2 / 2 ^ 53 * (7 / 2 ^ 53) + (9 : ℝ) / 2 ^ 53 + 1 / 2 ^ 90 ≤ 1 / 2)]
  refine ⟨m.fh, m.fl, n, m.hb (by rw [abs_of_pos P0]; exact mul_le_mul_of_nonneg_right k P0.le) (by rw [abs_of_pos P0]; exact le_trans (by norm_num) P2) (by rw [abs_of_pos P0]; exact P1.trans (by norm_num)) K, ?_⟩
  rw [← hI, ← sub_mul, abs_mul, abs_of_pos K0, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (m.err.trans (mul_le_mul_of_nonneg_right ?_ P0.le)) K0.le
  have := mul_le_mul d1 e1 e0 (by positivity)
  linarith only [this]

end Mathri.Special.BetaincReg.F64
