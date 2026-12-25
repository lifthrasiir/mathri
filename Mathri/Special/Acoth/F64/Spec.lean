/-
**The binary64 `acoth` is within `4` ulp** (`acothF_spec`), with no axiom, on any faithful `log1p`:
`a - 1` is exact below `2^53`, the quotient `2/(a - 1)` is rounded once, and `log(1 + ·)` keeps its
relative error (`Mathri.F64.near_ulp`); from `2^53` up `acoth a = 1/a` to `2^-53`, relative.
-/
module

public import Mathri.Special.Acoth.F64.Fn
public import Mathri.Special.Acoth.Spec
public import Mathri.Log1p.Spec
import Mathri.Special.F64.NearU
import Mathri.F64.Err
import Mathri.Special.F32.Via64
import Mathri.F64.Class
import Mathri.Asinh.Spec
import Mathri.Asinh.F64.AtanhCore

@[expose] public section

namespace Mathri.Special.Acoth

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem w1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem w2 : Fin64 (d64 0x4000000000000000) ∧ val (d64 0x4000000000000000) = 2 := by
  have := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem w53 : Fin64 (d64 0x4340000000000000) ∧ val (d64 0x4340000000000000) = 2 ^ 53 := by
  have := of_decodes (w := 0x4340000000000000) (q := 2 ^ 53) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `a - 1` is a binary64 for a binary64 `1 < a < 2^53`. -/
theorem sub_one_grid {A : ℝ} (hg : OnGrid A) (h1 : 1 < A) (h2 : A < 2 ^ 53) :
    OnGrid (A - 1) ∧ 1 / 2 ^ 52 ≤ A - 1 := by
  have h0 : 0 < A := by linarith only [h1]
  obtain ⟨k, k1, k2⟩ := exists_mem_Ico_zpow h0 (by norm_num : (1 : ℝ) < 2)
  have hk0 : 0 < k + 1 := by
    have := h1.trans k2
    rw [show (1 : ℝ) = 2 ^ (0 : ℤ) by norm_num, zpow_lt_zpow_iff_right₀ (by norm_num)] at this
    exact this
  have hk1 : k < 53 := by
    have := k1.trans_lt h2
    rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, zpow_lt_zpow_iff_right₀ (by norm_num)] at this
    exact this
  obtain ⟨n, hn⟩ := exists_int_of_le hg k (by rwa [abs_of_pos h0])
  obtain ⟨j, hj⟩ : ∃ j : ℕ, k = 52 - j := ⟨(52 - k).toNat, by omega⟩
  have hp : (0 : ℝ) < 2 ^ (k - 52) := by positivity
  have e1 : (1 : ℝ) = ((2 ^ j : ℤ) : ℝ) * 2 ^ (k - 52) := by
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), show (j : ℤ) + (k - 52) = 0 by omega, zpow_zero]
  have hA : A - 1 = ((n - 2 ^ j : ℤ) : ℝ) * 2 ^ (k - 52) := by
    rw [Int.cast_sub, sub_mul, ← hn, ← e1]
  have hpos : 0 < n - 2 ^ j := by
    have : 0 < ((n - 2 ^ j : ℤ) : ℝ) := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hp.le
      rw [← hA] at this; linarith only [this, h1]
    exact_mod_cast this
  constructor
  · refine ⟨n - 2 ^ j, k - 52, hA, ?_, by omega⟩
    have hlt : ((n - 2 ^ j : ℤ) : ℝ) < 2 ^ (53 : ℤ) := by
      refine lt_of_mul_lt_mul_right ?_ hp.le
      rw [← hA, ← zpow_add₀ (by norm_num), show (53 : ℤ) + (k - 52) = k + 1 by ring]
      linarith only [k2]
    rw [abs_of_pos hpos]; exact_mod_cast hlt
  · have h3 : (1 : ℝ) ≤ ((n - 2 ^ j : ℤ) : ℝ) := by exact_mod_cast hpos
    rw [hA]
    calc (1 : ℝ) / 2 ^ 52 = 1 * 2 ^ (-52 : ℤ) := by norm_num
      _ ≤ _ := mul_le_mul h3 (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)
        (by linarith only [h3])

theorem acoth_log {A : ℝ} (h : 1 < A) : Real.artanh A⁻¹ = Real.log (1 + 2 / (A - 1)) / 2 := by
  have h0 : 0 < A := by linarith only [h]
  have h1 : A - 1 ≠ 0 := by linarith only [h]
  rw [Mathri.Asinh.artanh_half (inv_nonneg.2 h0.le) (inv_lt_one_of_one_lt₀ h)]
  congr 2
  field_simp
  ring

private theorem m900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 60 := by
  rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem m1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 60 :=
  (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans m900

/-- Half of a faithful `log(1 + q')`. -/
private theorem small_case {L : Binary64 → Binary64} (hL : Mathri.Log1p.Log1pSpec64 L 0)
    {a : Binary64} (fa : Fin64 a) (h1 : 1 < val a) (h2 : val a < 2 ^ 53) :
    Fin64 (L (d64 0x4000000000000000 / (a - d64 0x3ff0000000000000)) * d64 0x3fe0000000000000) ∧
      |val (L (d64 0x4000000000000000 / (a - d64 0x3ff0000000000000)) * d64 0x3fe0000000000000) -
        Real.artanh (val a)⁻¹| ≤ 4 * ulp (Real.artanh (val a)⁻¹) := by
  obtain ⟨g1, g2⟩ := sub_one_grid (onGrid_val fa) h1 h2
  rw [acoth_log h1]
  set A := val a
  have fd : Fin64 (a - d64 0x3ff0000000000000) := sub_fin fa w1.1 (by
    rw [w1.2, abs_of_pos (by linarith only [h1])]
    refine le_trans (show A - 1 ≤ 2 ^ 64 from ?_) two64_le
    have : (2 : ℝ) ^ 53 ≤ 2 ^ 64 := by norm_num
    linarith only [h2, this])
  have vd : val (a - d64 0x3ff0000000000000) = A - 1 := by
    rw [sub_exact fd (by rw [w1.2]; exact g1), w1.2]
  have hd : 0 < A - 1 := by linarith only [h1]
  set q := 2 / (A - 1) with hq
  have q0 : 1 / 2 ^ 52 ≤ q := by
    rw [hq, div_le_div_iff₀ (by norm_num) hd]
    have : (2 : ℝ) ^ 53 = 2 * 2 ^ 52 := by norm_num
    linarith only [h2, this]
  have q1 : q ≤ 2 ^ 53 := by
    rw [hq, div_le_iff₀ hd]
    have := mul_le_mul_of_nonneg_left g2 (by positivity : (0 : ℝ) ≤ 2 ^ 53)
    have e : (2 : ℝ) ^ 53 * (1 / 2 ^ 52) = 2 := by norm_num
    linarith only [this, e]
  have qp : 0 < q := lt_of_lt_of_le (by positivity) q0
  have fq : Fin64 (d64 0x4000000000000000 / (a - d64 0x3ff0000000000000)) :=
    div_fin w2.1 fd (by rw [vd]; exact hd.ne') (by
      rw [w2.2, vd, abs_of_pos qp]
      exact q1.trans ((by norm_num : (2 : ℝ) ^ 53 ≤ 2 ^ 64).trans two64_le))
  have vq := div_val fd fq
  rw [w2.2, vd] at vq
  have nq : NearU (1 + 1 / 2 ^ 40) (val (d64 0x4000000000000000 / (a - d64 0x3ff0000000000000))) q := by
    rw [vq]
    exact near_rn (by rw [abs_of_pos qp]; exact m900.trans (le_trans (by norm_num) q0))
  set Q := val (d64 0x4000000000000000 / (a - d64 0x3ff0000000000000))
  have hQ : q / 2 ≤ Q := by
    have h := (abs_le.1 nq).1
    rw [abs_of_pos qp] at h
    linarith only [h, qp]
  obtain ⟨fy, ey⟩ := hL.1 _ fq (by linarith only [hQ, qp] : (-1 : ℝ) < Q)
  rw [zpow_zero, one_mul] at ey
  have key : |val (L (d64 0x4000000000000000 / (a - d64 0x3ff0000000000000))) - Real.log (1 + q)| ≤
      (1 + 1 / 2 ^ 40 + 2) * ulp (Real.log (1 + q)) := near_ulp Mathri.Real.subHom_log1p (by norm_num) (by norm_num) qp.le nq ey
  set y := val (L (d64 0x4000000000000000 / (a - d64 0x3ff0000000000000)))
  set F := Real.log (1 + q)
  have hF0 : 1 / 2 ^ 54 ≤ F := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + q by linarith only [qp])
    have h3 : 1 - (1 + q)⁻¹ = q / (1 + q) := by field_simp; ring
    rw [h3] at h
    refine le_trans ?_ h
    rw [div_le_div_iff₀ (by norm_num) (by linarith only [qp])]
    have e : (2 : ℝ) ^ 54 = 4 * 2 ^ 52 := by norm_num
    rw [div_le_iff₀ (by norm_num)] at q0
    rw [e]
    have : q ≤ q * 2 ^ 52 := le_mul_of_one_le_right qp.le (by norm_num)
    linarith only [q0, this]
  have hF1 : F ≤ 2 ^ 53 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + q by linarith only [qp])
    linarith only [this, q1]
  have hFp : 0 < F := lt_of_lt_of_le (by positivity) hF0
  have hu := ulp_le_rel (v := F) (by rw [abs_of_pos hFp]; exact m1000.trans (le_trans (by norm_num) hF0))
  rw [abs_of_pos hFp] at hu
  obtain ⟨k1, k2⟩ := abs_le.1 key
  have y0 : F / 2 ≤ y := by linarith only [k1, hu, hFp]
  have y1 : y ≤ 2 * F := by linarith only [k2, hu, hFp]
  have yp : 0 < y := by linarith only [y0, hFp]
  obtain ⟨fm, vm⟩ := half_exact fy
    (by rw [abs_of_pos yp]; exact m1000.trans (le_trans (by norm_num) (show 1 / 2 ^ 55 ≤ y by
      have : (1 : ℝ) / 2 ^ 55 = 1 / 2 ^ 54 / 2 := by norm_num
      linarith only [this, y0, hF0])))
    (by rw [abs_of_pos yp]; have : (2 : ℝ) * 2 ^ 53 ≤ 2 ^ 64 := by norm_num
        linarith only [y1, hF1, this])
  refine ⟨fm, ?_⟩
  rw [vm]
  have hU : ulp F ≤ 2 * ulp (F / 2) := ulp_le_two (by
    rw [abs_of_pos hFp, abs_of_pos (by linarith only [hFp])]; linarith only [hFp])
  have hU0 : 0 ≤ ulp F := le_trans (by positivity) (ulp_ge F)
  rw [show y - F = 2 * (y / 2 - F / 2) by ring, abs_mul, abs_two] at key
  linarith only [key, hU, hU0]

/-- **`acoth a`** for a finite `a > 1`. -/
theorem acothK_spec {L : Binary64 → Binary64} (hL : Mathri.Log1p.Log1pSpec64 L 0)
    {a : Binary64} (fa : Fin64 a) (h1 : 1 < val a) :
    Fin64 (acothK L a) ∧
      |val (acothK L a) - Real.artanh (val a)⁻¹| ≤ 4 * ulp (Real.artanh (val a)⁻¹) := by
  unfold acothK
  split_ifs with h
  · rw [lt_iff fa w53.1, w53.2] at h
    exact small_case hL fa h1 h
  · rw [lt_iff fa w53.1, w53.2, not_lt] at h
    have h0 : 0 < val a := by linarith only [h1]
    have ht : (val a)⁻¹ ≤ 1 / 2 ^ 26 := by
      rw [one_div]
      exact inv_anti₀ (by positivity) ((by norm_num : (2 : ℝ) ^ 26 ≤ 2 ^ 53).trans h)
    have f : Fin64 (d64 0x3ff0000000000000 / a) := div_fin w1.1 fa h0.ne' (by
      rw [w1.2, one_div, abs_of_pos (inv_pos.2 h0)]
      exact ht.trans ((by norm_num : (1 : ℝ) / 2 ^ 26 ≤ 2 ^ 64).trans two64_le))
    refine ⟨f, ?_⟩
    rw [div_val fa f, w1.2, one_div]
    exact small_ulp (Mathri.Asinh.atanh_tiny_real (inv_nonneg.2 h0.le) ht)

theorem acothR_neg (v : ℝ) : acothR (-v) = -acothR v := by
  unfold acothR; rw [inv_neg, Mathri.Asinh.artanh_odd]

/-- **`acoth` is within `4` ulp**, with no axiom. -/
theorem acothF_spec {L : Binary64 → Binary64} (hL : Mathri.Log1p.Log1pSpec64 L 0) :
    AcothSpec64 (acothF L) 2 := by
  refine ⟨fun x hx h1 => ?_, rfl, rfl, ?_, ?_, fun x hx h1 => ?_, fun x hx => ?_⟩
  · obtain ⟨fa, va⟩ := absW_fin hx
    unfold acothF
    rw [ite_eq_left ((lt_iff w1.1 fa).2 (by rw [w1.2, va]; exact h1))]
    have k := acothK_spec hL fa (by rw [va]; exact h1)
    rw [va] at k
    have := odd_shell (g := acothR) acothR_neg hx k.1 k.2
    rwa [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num] at this
  · unfold acothF acothK
    rw [ite_eq_left (by decide), ite_eq_right (by decide)]; decide +kernel
  · unfold acothF acothK
    rw [ite_eq_left (by decide), ite_eq_right (by decide)]; decide +kernel
  · obtain ⟨fa, va⟩ := absW_fin hx
    unfold acothF
    rw [ite_eq_right (by rw [lt_iff w1.1 fa, w1.2, va]; exact not_lt.2 h1.le), ite_eq_right ?_]
    · exact sp64_isNaN_nan
    · intro h
      have e : d64 (absW x).toNat = d64 0x3ff0000000000000 := by
        rw [← ExecFloat.Binary.ofNatBits_toNatBits (d64 (absW x).toNat), ← sp64_bits, h]; rfl
      rw [e, w1.2] at va; exact absurd h1 (by rw [← va]; exact lt_irrefl _)
  · have hn := absW_nan hx
    unfold acothF
    rw [ite_eq_right (lt_nan_right hn), ite_eq_right ?_]
    · exact sp64_isNaN_nan
    · intro h
      have e : d64 (absW x).toNat = d64 0x3ff0000000000000 := by
        rw [← ExecFloat.Binary.ofNatBits_toNatBits (d64 (absW x).toNat), ← sp64_bits, h]; rfl
      rw [e] at hn; exact absurd w1.1 (nan_not_fin hn)

end Mathri.Special.Acoth
