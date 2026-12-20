/-
**The kernel of `cbrtf` in any rounding mode**: for a finite nonzero `x`, `y = cbY m wd` (`wd` the
word of `x` in binary64) is finite and within `2^-49·|∛x|` of `∛x` (`ker_err`).

`|x| = 2^i·M·2^(3k)` (`k = q - 150`), so `∛x = ±∛(2^i·M)·2^k`; `core_err` bounds `G·Q` against
`∛(2^i·M)`, and the last product rounds once more.
-/
module

public import Mathri.Cbrt.Err
public import Mathri.Cbrt.F32.Dec

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.F64 FloatLib.Floats Mathri.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `|x| = 2^i·M·2^(3k)`. -/
private theorem wordAbs_split3 {w : ℕ} (hE1 : 874 ≤ w % 2 ^ 63 / 2 ^ 52) :
    wordAbs (w % 2 ^ 63) = 2 ^ ((w % 2 ^ 63 / 2 ^ 52 - 573) % 3) *
      (((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) / 2 ^ 52) *
      2 ^ (3 * ((((w % 2 ^ 63 / 2 ^ 52 - 573) / 3 : ℕ) : ℤ) - 150)) := by
  unfold wordAbs
  rw [show w % 2 ^ 63 % 2 ^ 52 = w % 2 ^ 52 by omega]
  set E := w % 2 ^ 63 / 2 ^ 52
  set i := (E - 573) % 3
  set q := (E - 573) / 3
  have e : ((E : ℕ) : ℤ) - 1075 = (i : ℤ) + 3 * ((q : ℤ) - 150) - 52 := by omega
  rw [e, zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast]
  ring

/-- The sign `±1` of a word. -/
private theorem cbrt_sgn (b : Prop) [Decidable b] (v : ℝ) :
    cbrt ((if b then 1 else -1) * v) = (if b then 1 else -1) * cbrt v := by
  split_ifs
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, cbrt_neg]

private theorem abs_sgn (b : Prop) [Decidable b] : |(if b then (1 : ℝ) else -1)| = 1 := by
  split_ifs <;> simp

/-- The last product and the triangle. -/
private theorem last {y T A B K σ : ℝ} (hσ : |σ| = 1) (hK : 2 ^ (-50 : ℤ) ≤ K) (hB : 1 ≤ B)
    (hA0 : 0 ≤ A) (hT : T = σ * (K * B))
    (hy : |y - σ * (K * A)| ≤ 2 * u * |σ * (K * A)| + 2 * η)
    (hAB : |A - B| ≤ 3 / 2 ^ 51 * B) : |y - T| ≤ 1 / 2 ^ 49 * |T| := by
  have hK0 : 0 < K := lt_of_lt_of_le (two_zpow_pos _) hK
  have hZ : |T| = K * B := by rw [hT, abs_mul, hσ, one_mul, abs_of_pos (by positivity)]
  rw [hZ]
  have h1 : |σ * (K * A)| = K * A := by rw [abs_mul, hσ, one_mul, abs_of_nonneg (by positivity)]
  rw [h1] at hy
  have h2 : |σ * (K * A) - T| = K * |A - B| := by
    rw [hT, ← mul_sub, ← mul_sub, abs_mul, hσ, one_mul, abs_mul, abs_of_pos hK0]
  have h3 : K * |A - B| ≤ K * (3 / 2 ^ 51 * B) := mul_le_mul_of_nonneg_left hAB hK0.le
  have hA : K * A ≤ K * B * (1 + 3 / 2 ^ 51) := by
    have := (abs_le.1 hAB).2
    have := mul_le_mul_of_nonneg_left this hK0.le
    linarith only [this]
  have hKB : 2 ^ (-50 : ℤ) ≤ K * B := by
    have := mul_le_mul_of_nonneg_left hB hK0.le
    linarith only [this, hK]
  have hη : 2 * η ≤ 1 / 2 ^ 53 * 2 ^ (-50 : ℤ) := by norm_num [η]
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  rw [hu] at hy
  calc |y - T| ≤ |y - σ * (K * A)| + |σ * (K * A) - T| := abs_sub_le _ _ _
    _ ≤ 1 / 2 ^ 49 * (K * B) := by
        rw [h2]
        have hKB0 : 0 ≤ K * B := by positivity
        generalize (2 : ℝ) ^ (-50 : ℤ) = p at hKB hη
        linarith only [hy, h3, hA, hKB, hη, hKB0]

/-- **The kernel's error.** -/
theorem ker_err (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x) (h0 : Mathri.F32.val x ≠ 0) :
    Fin64 (cbY m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x)))) ∧
    |val (cbY m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x)))) -
      cbrt (Mathri.F32.val x)| ≤ 1 / 2 ^ 49 * |cbrt (Mathri.F32.val x)| := by
  obtain ⟨hw, hE1, hE2, -, hv⟩ := dec m hx h0
  set w := ExecFloat.Binary.toNatBits (extM m x)
  obtain ⟨hRl, hGl, ht⟩ := cbTabOK_spec Data.tabOK
  set E := w % 2 ^ 63 / 2 ^ 52 with hEd
  set j := w % 2 ^ 52 / 2 ^ 45 with hjd
  have hj : j < 128 := by omega
  obtain ⟨fr, hR, hti⟩ := ht j hj
  set i := (E - 573) % 3 with hid
  obtain ⟨hgE, fg, hG⟩ := hti i (by omega)
  set q := (E - 573) / 3 with hqd
  have hq1 : 100 ≤ q := by omega
  have hq2 : q ≤ 192 := by omega
  unfold cbY
  rw [cbR_eq hw hRl, cbScale_eq hw hE1 hE2 hGl hgE]
  obtain ⟨fs, vs⟩ := cbSig_spec hw
  -- the interval of `j`
  have hF1 : j * 2 ^ 45 ≤ w % 2 ^ 52 := by omega
  have hF2 : w % 2 ^ 52 ≤ (j + 1) * 2 ^ 45 := by omega
  have hM1 : 1 + (j : ℝ) / 128 ≤ val (cbSig (BitVec.ofNat 64 w)) := by
    have h : ((2 ^ 52 + j * 2 ^ 45 : ℕ) : ℝ) ≤ ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ 52 + j * 2 ^ 45 ≤ 2 ^ 52 + w % 2 ^ 52)
    rw [vs, le_div_iff₀ (by norm_num)]
    push_cast at h ⊢
    linarith only [h]
  have hM2 : val (cbSig (BitVec.ofNat 64 w)) ≤ 1 + ((j : ℝ) + 1) / 128 := by
    have h : ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) ≤ ((2 ^ 52 + (j + 1) * 2 ^ 45 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ 52 + w % 2 ^ 52 ≤ 2 ^ 52 + (j + 1) * 2 ^ 45)
    rw [vs, div_le_iff₀ (by norm_num)]
    push_cast at h ⊢
    linarith only [h]
  obtain ⟨fQ, q1, q2, hcore⟩ := core_err m fs fr hR hG hM1 hM2
  -- the scale
  set gw := (Data.G.getD (128 * i + j) 0).toNat
  have hs : (if w < 2 ^ 63 then 0 else 2 ^ 63) = 0 ∨ (if w < 2 ^ 63 then 0 else 2 ^ 63) = 2 ^ 63 := by
    split_ifs
    exacts [.inl rfl, .inr rfl]
  obtain ⟨fsc, vsc⟩ := scale_val (s := if w < 2 ^ 63 then 0 else 2 ^ 63) hgE hq1 hq2 hs
  have hσ : (if (if w < 2 ^ 63 then 0 else 2 ^ 63) = 0 then (1 : ℝ) else -1) =
      if w < 2 ^ 63 then 1 else -1 := by
    by_cases h : w < 2 ^ 63
    · rw [ite_eq_left h, ite_eq_left rfl, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right (by norm_num), ite_eq_right h]
  rw [hσ, ← (g_val hgE).2] at vsc
  set σ : ℝ := if w < 2 ^ 63 then 1 else -1
  set sc := (ExecFloat.Binary.ofNatBits (gw + q * 2 ^ 52 - 150 * 2 ^ 52 + if w < 2 ^ 63 then 0 else 2 ^ 63) :
    Binary64)
  set Qc := cbPolyM m (sub64M m (mul64M m (cbSig (BitVec.ofNat 64 w))
    (ExecFloat.Binary.ofNatBits (Data.R.getD j 0).toNat)) (f64w wOne64))
  set G := val (ExecFloat.Binary.ofNatBits gw : Binary64)
  set M := val (cbSig (BitVec.ofNat 64 w))
  set K : ℝ := 2 ^ ((q : ℤ) - 150)
  have hK : 2 ^ (-50 : ℤ) ≤ K := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hK2 : K ≤ 2 ^ 42 := by
    rw [show (2 : ℝ) ^ 42 = 2 ^ (42 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hscQ : val sc * val Qc = σ * (K * (G * val Qc)) := by rw [vsc]; ring
  have hσ1 : |σ| = 1 := abs_sgn _
  have hG2 : G ≤ 2 := hG.g2
  have hbig : |val sc * val Qc| ≤ 2 ^ (1023 : ℤ) := by
    rw [hscQ, abs_mul, hσ1, one_mul, abs_of_nonneg (by have := hG.g0; positivity)]
    have : K * (G * val Qc) ≤ 2 ^ 42 * (2 * 2) := by
      have := mul_le_mul hG2 q2 (by linarith only [q1]) (by norm_num)
      exact mul_le_mul hK2 this (by have := hG.g0; positivity) (by norm_num)
    refine this.trans ?_
    rw [show (2 : ℝ) ^ 42 * (2 * 2) = 2 ^ (44 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fy, ey⟩ := mulM_err m fsc fQ hbig
  refine ⟨fy, ?_⟩
  rw [hscQ] at ey
  -- `∛x = σ·K·∛(2^i·M)`
  have hT : cbrt (Mathri.F32.val x) = σ * (K * cbrt (2 ^ i * M)) := by
    rw [hv, wordAbs_split3 hE1, ← vs, cbrt_sgn, cbrt_mul, cbrt_two_zpow_three]
    ring
  have hB : 1 ≤ cbrt (2 ^ i * M) := by
    have h1 : cbrt 1 = 1 := cbrt_eq_of_pow3 (by norm_num)
    rw [← h1]
    refine cbrt_le_cbrt ?_
    have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hj0 : (0 : ℝ) ≤ j / 128 := by positivity
    have hM : 1 ≤ M := le_trans (by linarith only [hj0]) hM1
    nlinarith only [this, hM]
  exact last hσ1 hK hB (by have := hG.g0; nlinarith only [this, q1]) hT ey hcore

end Mathri.Cbrt.F32
