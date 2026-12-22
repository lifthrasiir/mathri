/-
`compoundnf(x, 2)` for `2^53 ≤ x < 2^64` (`Mathri.Compoundn.cmBig`): `b ≤ x²` decides the side of
`b`, since `x²` and `b` are multiples of `2^(2e)` and `0 < 2x + 1 < 2^(2e)`.
-/
module

public import Mathri.Compoundn.F32.CR.Big
import Mathri.F64.Exact
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **`n = 2`**, `x < 2^64`. -/
theorem cmBig_two {x : Binary32} (hx : F32.Fin32 x) (h53 : (2 : ℝ) ^ 53 ≤ F32.val x)
    (h64 : F32.val x < 2 ^ 64) :
    Mathri.Cbrt.F32.CellOf ((1 + F32.val x) ^ (2 : ℤ)) (cmBig 2 x) := by
  obtain ⟨m, e, hm1, hm2, he1, -, hxv⟩ := cm_decomp hx h53
  obtain ⟨fX, vX⟩ := ext_spec hx
  set X := extF x
  have hm1r : (2 ^ 23 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm2r : (m : ℝ) ≤ 2 ^ 24 - 1 := by
    have : (m : ℝ) + 1 ≤ 2 ^ 24 := by exact_mod_cast (show m + 1 ≤ 2 ^ 24 by omega)
    linarith only [this]
  have hP : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) _
  have he40 : e ≤ 40 := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (41 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ 23 * 2 ^ (41 : ℤ) ≤ F32.val x := by
      rw [hxv]; exact mul_le_mul hm1r h1 (by positivity) (by positivity)
    norm_num at this; linarith only [this, h64]
  have hP40 : (2 : ℝ) ^ e ≤ 2 ^ (40 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he40
  -- `d = x²`, exact
  have hdg : OnGrid (val X * val X) := by
    have e1 : val X * val X = (((m * m : ℕ) : ℤ) : ℝ) * 2 ^ (2 * e) := by
      rw [vX, hxv, two_mul, zpow_add₀ (by norm_num)]; push_cast; ring
    rw [e1]
    refine onGrid_of_int _ _ ?_ (by omega)
    rw [abs_of_nonneg (by positivity)]
    have : m * m < 2 ^ 53 := by nlinarith only [hm2]
    exact_mod_cast this
  have hx0 : 0 < F32.val x := by linarith only [h53, show (0 : ℝ) < 2 ^ 53 by positivity]
  have hxm : F32.val x ≤ 2 ^ 64 - 2 ^ 40 := by
    rw [hxv]
    calc (m : ℝ) * 2 ^ e ≤ (2 ^ 24 - 1) * 2 ^ (40 : ℤ) :=
          mul_le_mul hm2r hP40 hP.le (by norm_num)
      _ = 2 ^ 64 - 2 ^ 40 := by norm_num
  have hdf : Fin64 (X * X) := mul_fin fX fX (by
    rw [vX, abs_mul_self]; nlinarith only [hxm, hx0])
  have hdv : val (X * X) = F32.val x ^ 2 := by rw [mul_exact hdf hdg, vX]; ring
  have ha : cmBigA 2 X = X * X := by simp [cmBigA]
  have hup : cmBigUp 2 X (cmR25 (X * X)) = !decide (X * X < cmR25 (X * X)) := by simp [cmBigUp]
  unfold cmBig
  rw [ha, hup]
  have hd1 : val (X * X) ≤ 2 ^ 128 - 2 ^ 105 + 2 ^ 81 := by
    rw [hdv]; nlinarith only [hxm, hx0]
  have hd0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val (X * X) := by
    rw [hdv]; nlinarith only [h53, show (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 by norm_num]
  have hv : (1 + F32.val x) ^ (2 : ℤ) = val (X * X) + (2 * F32.val x + 1) := by
    rw [hdv, zpow_two]; ring
  obtain ⟨fb, q, j, hq1, hq2, -, -, hbv, hab, -⟩ :=
    cmR25_spec hdf hd0 (by linarith only [hd1, show (2 : ℝ) ^ 128 + 2 ^ 81 ≤ 2 ^ 1000 by norm_num])
  refine cm_cell_of hdf hd0 hd1 ?_ _ (fun h => ?_) (fun h => ?_)
  · rw [hv, add_sub_cancel_left, abs_of_pos (by linarith only [hx0]), hdv]
    nlinarith only [h53, hx0]
  · -- `b ≤ d < v`
    have h' : ¬ X * X < cmR25 (X * X) := by simpa using h
    rw [lt_iff hdf fb] at h'
    rw [hv]; linarith only [h', hx0]
  · -- `d < b`: `b - d ≥ 2^(2e)`
    have h' : X * X < cmR25 (X * X) := by simpa using h
    rw [lt_iff hdf fb] at h'
    have hq1r : (2 ^ 24 : ℝ) ≤ q := by exact_mod_cast hq1
    have hq2r : (q : ℝ) < 2 ^ 25 := by exact_mod_cast hq2
    have hd2 : val (X * X) = ((m * m : ℕ) : ℝ) * 2 ^ (2 * e) := by
      rw [hdv, hxv, two_mul, zpow_add₀ (by norm_num)]; push_cast; ring
    have hmm : (2 ^ 46 : ℝ) ≤ ((m * m : ℕ) : ℝ) := by push_cast; nlinarith only [hm1r]
    have hE : (0 : ℝ) < 2 ^ (2 * e) := zpow_pos (by norm_num) _
    have hj : 2 * e ≤ j := by
      by_contra hc
      have h1 : (2 : ℝ) ^ j ≤ 2 ^ (2 * e - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (2 * e - 1) = 2 ^ (2 * e) / 2 := by
        rw [zpow_sub₀ (by norm_num)]; norm_num
      have h3 : val (cmR25 (X * X)) < 2 ^ 25 * (2 ^ (2 * e) / 2) := by
        rw [hbv, ← h2]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hq2r (zpow_pos (by norm_num) _))
          (mul_le_mul_of_nonneg_left h1 (by norm_num))
      have h4 : (2 ^ 46 : ℝ) * 2 ^ (2 * e) ≤ val (X * X) := by
        rw [hd2]; exact mul_le_mul_of_nonneg_right hmm hE.le
      nlinarith only [h3, h4, h', hE]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = j - 2 * e := ⟨(j - 2 * e).toNat, by omega⟩
    have hb2 : val (cmR25 (X * X)) = ((q * 2 ^ t : ℕ) : ℝ) * 2 ^ (2 * e) := by
      rw [hbv, show j = (t : ℤ) + 2 * e by omega, zpow_add₀ (by norm_num), zpow_natCast]
      push_cast; ring
    have hK : (((q * 2 ^ t : ℕ) : ℤ) - ((m * m : ℕ) : ℤ) : ℤ) ≥ 1 := by
      have : ((m * m : ℕ) : ℝ) < ((q * 2 ^ t : ℕ) : ℝ) := by
        rw [hd2, hb2] at h'; exact lt_of_mul_lt_mul_right h' hE.le
      have : m * m < q * 2 ^ t := by exact_mod_cast this
      omega
    have hK' : (1 : ℝ) ≤ ((q * 2 ^ t : ℕ) : ℝ) - ((m * m : ℕ) : ℝ) := by exact_mod_cast hK
    have hgap : val (X * X) + 2 ^ (2 * e) ≤ val (cmR25 (X * X)) := by
      rw [hd2, hb2]; nlinarith only [hK', hE]
    -- `2x + 1 < 2^(2e)`
    have hx2 : 2 * F32.val x + 1 < 2 ^ (2 * e) := by
      have h1 : (2 : ℝ) ^ (2 * e) = 2 ^ e * 2 ^ e := by rw [two_mul, zpow_add₀ (by norm_num)]
      have h2 : (2 : ℝ) ^ (30 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he1
      rw [hxv, h1]
      have h3 : (m : ℝ) * 2 ^ e * 2 + 1 < 2 ^ 24 * 2 ^ e * 2 + 2 ^ e := by
        nlinarith only [hm2r, hP, h2]
      nlinarith only [h3, h2, hP]
    rw [hv]; linarith only [hgap, hx2]

end Mathri.Compoundn
