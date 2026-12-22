/-
`compoundnf(x, -1)` for `x ≥ 2^53` (`Mathri.Compoundn.cmBig`): `b < 1 - b·x` decides the side of
`b`, `b·x` and `1 - b·x` exact; `1 - b·x` is a multiple of `2^(j+e) > b`, so never `b`.
-/
module

public import Mathri.Compoundn.F32.CR.Big
import Mathri.F64.Exact
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **`n = -1`**. -/
theorem cmBig_m1 {x : Binary32} (hx : F32.Fin32 x) (h53 : (2 : ℝ) ^ 53 ≤ F32.val x) :
    Mathri.Cbrt.F32.CellOf ((1 + F32.val x) ^ (-1 : ℤ)) (cmBig (-1) x) := by
  obtain ⟨m, e, hm1, hm2, he1, he2, hxv⟩ := cm_decomp hx h53
  obtain ⟨fX, vX⟩ := ext_spec hx
  obtain ⟨f1, v1⟩ := wOne64_spec
  set X := extF x
  have hm1r : (2 ^ 23 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm2r : (m : ℝ) < 2 ^ 24 := by exact_mod_cast hm2
  have hP : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) _
  have hx0 : 0 < F32.val x := by linarith only [h53, show (0 : ℝ) < 2 ^ 53 by positivity]
  have hxM : F32.val x ≤ 2 ^ 129 := by
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (105 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he2
    rw [hxv]; calc (m : ℝ) * 2 ^ e ≤ 2 ^ 24 * 2 ^ (105 : ℤ) := by gcongr
      _ = 2 ^ 129 := by norm_num
  -- `a = RN(1/x)`
  have hq : |val (d64 wOne64) / val X| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, vX, abs_of_pos (by positivity), div_le_iff₀ hx0]; nlinarith only [h53]
  have fa : Fin64 (d64 wOne64 / X) := div_fin f1 fX (by rw [vX]; exact hx0.ne') hq
  have ha := roundAt_err (val (d64 wOne64) / val X)
  rw [← div_val fX fa, v1, vX, abs_of_pos (show (0 : ℝ) < 1 / F32.val x by positivity)] at ha
  set a := d64 wOne64 / X with had
  have hua : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num
  rw [hua] at ha
  have hix : 1 / 2 ^ 129 ≤ 1 / F32.val x := one_div_le_one_div_of_le (by positivity) hxM
  have hix2 : 1 / F32.val x ≤ 1 / 2 ^ 53 := one_div_le_one_div_of_le (by positivity) h53
  have hyx : 1 / F32.val x * F32.val x = 1 := by field_simp
  set y := 1 / F32.val x with hy
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  have hη2 : η ≤ y / 2 ^ 800 := by
    calc η ≤ 1 / 2 ^ 1000 := hη
      _ ≤ 1 / 2 ^ 129 / 2 ^ 800 := by norm_num
      _ ≤ y / 2 ^ 800 := by gcongr
  have hav1 : y * (1 - 1 / 2 ^ 52) ≤ val a := by linarith only [ha1, hη2, hix]
  have hav2 : val a ≤ y * (1 + 1 / 2 ^ 52) := by linarith only [ha2, hη2, hix]
  have hA : cmBigA (-1) X = a := by simp [cmBigA, had, d64, f64w]
  have hU : ∀ b, cmBigUp (-1) X b = decide (b < d64 wOne64 - b * X) := by
    intro b; simp [cmBigUp, d64, f64w]
  unfold cmBig
  rw [hA, hU]
  have ha0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val a := by
    have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 129 * (1 - 1 / 2 ^ 52) := by norm_num
    have h4 : 1 / 2 ^ 129 * (1 - 1 / 2 ^ 52) ≤ y * (1 - 1 / 2 ^ 52) :=
      mul_le_mul_of_nonneg_right hix (by norm_num)
    exact le_trans this (le_trans h4 hav1)
  have ha1' : val a ≤ 2 ^ 128 - 2 ^ 105 + 2 ^ 81 := by
    have : 1 / 2 ^ 53 * (1 + 1 / 2 ^ 52) ≤ (2 ^ 128 - 2 ^ 105 + 2 ^ 81 : ℝ) := by norm_num
    linarith only [this, hav2, hix2]
  have hv : (1 + F32.val x) ^ (-1 : ℤ) = 1 / (1 + F32.val x) := by rw [zpow_neg_one, one_div]
  -- `v` within `2^-53/x` of `1/x`
  have hvx : |1 / (1 + F32.val x) - y| ≤ y / 2 ^ 53 := by
    have h1 : 0 < 1 + F32.val x := by linarith only [hx0]
    have e : 1 / (1 + F32.val x) - y = -(y * (1 / (1 + F32.val x))) := by
      rw [hy]; field_simp; ring
    have h2 : 1 / (1 + F32.val x) ≤ 1 / 2 ^ 53 :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [h53])
    have h3 : 0 ≤ y := by rw [hy]; positivity
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    calc y * (1 / (1 + F32.val x)) ≤ y * (1 / 2 ^ 53) := mul_le_mul_of_nonneg_left h2 h3
      _ = y / 2 ^ 53 := by ring
  obtain ⟨fb, q, j, hq1, hq2, -, -, hbv, hab, -⟩ :=
    cmR25_spec fa ha0 (by linarith only [ha1', show (2 : ℝ) ^ 128 + 2 ^ 81 ≤ 2 ^ 1000 by norm_num])
  set b := cmR25 a with hbd
  have hq1r : (2 ^ 24 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq2r : (q : ℝ) < 2 ^ 25 := by exact_mod_cast hq2
  have hJ : (0 : ℝ) < 2 ^ j := zpow_pos (by norm_num) _
  have hbJ : 2 ^ 24 * 2 ^ j ≤ val b := by rw [hbv]; exact mul_le_mul_of_nonneg_right hq1r hJ.le
  have hab' := abs_le.1 hab
  have p1 : (2 : ℝ) ^ (j - 1) = 2 ^ j / 2 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  rw [p1] at hab'
  -- `b·x` is near `1`
  have hAx1 : 1 - 1 / 2 ^ 52 ≤ val a * F32.val x := by
    have := mul_le_mul_of_nonneg_right hav1 hx0.le
    nlinarith only [this, hyx]
  have hAx2 : val a * F32.val x ≤ 1 + 1 / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_right hav2 hx0.le
    nlinarith only [this, hyx]
  have hJB : 2 ^ j / 2 ≤ val b / 2 ^ 25 := by linarith only [hbJ]
  have hBx2 : val b * F32.val x ≤ 1 + 1 / 2 ^ 23 := by
    have h1 : val b * (1 - 1 / 2 ^ 25) ≤ val a := by linarith only [hab'.1, hJB]
    have h2 := mul_le_mul_of_nonneg_right h1 hx0.le
    nlinarith only [h2, hAx2]
  have hBx1 : 1 - 1 / 2 ^ 23 ≤ val b * F32.val x := by
    have h1 : val a ≤ val b * (1 + 1 / 2 ^ 25) := by linarith only [hab'.2, hJB]
    have h2 := mul_le_mul_of_nonneg_right h1 hx0.le
    nlinarith only [h2, hAx1]
  -- `T = b·X`, exact
  have hE : (0 : ℝ) < 2 ^ e := hP
  have hBx : val b * F32.val x = ((q * m : ℕ) : ℝ) * 2 ^ (j + e) := by
    rw [hbv, hxv, zpow_add₀ (by norm_num)]; push_cast; ring
  have hqm1 : (2 ^ 47 : ℝ) ≤ ((q * m : ℕ) : ℝ) := by push_cast; nlinarith only [hq1r, hm1r]
  have hqm2 : ((q * m : ℕ) : ℝ) < 2 ^ 49 := by push_cast; nlinarith only [hq2r, hm2r, hq1r, hm1r]
  have hje : j + e ≤ -46 := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (-45 : ℤ) ≤ 2 ^ (j + e) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ 47 * 2 ^ (-45 : ℤ) ≤ ((q * m : ℕ) : ℝ) * 2 ^ (j + e) :=
      mul_le_mul hqm1 h1 (by positivity) (by positivity)
    rw [show (2 : ℝ) ^ 47 * 2 ^ (-45 : ℤ) = 4 by norm_num] at h2
    linarith only [h2, hBx, hBx2]
  have hje2 : -200 ≤ j + e := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (j + e) ≤ 2 ^ (-201 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : ((q * m : ℕ) : ℝ) * 2 ^ (j + e) ≤ 2 ^ 49 * 2 ^ (-201 : ℤ) :=
      mul_le_mul hqm2.le h1 (by positivity) (by positivity)
    rw [show (2 : ℝ) ^ 49 * 2 ^ (-201 : ℤ) = 1 / 2 ^ 152 by norm_num] at h2
    linarith only [h2, hBx, hBx1]
  have hTg : OnGrid (val b * val X) := by
    rw [vX, hBx]
    refine onGrid_of_int ((q * m : ℕ) : ℤ) _ ?_ (by omega)
    rw [abs_of_nonneg (by positivity)]
    have : q * m < 2 ^ 53 := by nlinarith only [hq2, hm2]
    exact_mod_cast this
  have fT : Fin64 (b * X) := mul_fin fb fX (by
    rw [vX, abs_of_pos (by linarith only [hBx1])]
    linarith only [hBx2, show (1 : ℝ) + 1 / 2 ^ 23 ≤ 2 ^ (1023 : ℤ) by norm_num])
  have vT : val (b * X) = val b * F32.val x := by rw [mul_exact fT hTg, vX]
  obtain ⟨fS, vS⟩ := sub_sterb f1 fT (by rw [v1, vT]; linarith only [hBx1])
    (by rw [v1, vT]; linarith only [hBx2]) (by rw [v1]; norm_num)
  rw [v1, vT] at vS
  have h1x : 0 < 1 + F32.val x := by linarith only [hx0]
  refine cm_cell_of fa ha0 ha1' ?_ _ (fun h => ?_) (fun h => ?_)
  · rw [hv]
    have h3 : |1 / (1 + F32.val x) - val a| ≤ |1 / (1 + F32.val x) - y| + |y - val a| :=
      abs_sub_le _ _ _
    have h4 : |y - val a| ≤ y / 2 ^ 52 + y / 2 ^ 800 := by
      rw [abs_sub_comm]; rw [abs_le]; constructor <;> nlinarith only [ha1, ha2, hη2]
    have hy0 : 0 ≤ y := by rw [hy]; positivity
    have h5 : y ≤ val a * (1 + 1 / 2 ^ 50) := by nlinarith only [hav1, hy0]
    nlinarith only [h3, h4, h5, hvx, hy0]
  · -- `b < 1 - b·x`: `b·(1 + x) < 1`
    have h' := of_decide_eq_true h
    rw [lt_iff fb fS, vS] at h'
    rw [hv, lt_div_iff₀ h1x]; linarith only [h']
  · have h' := of_decide_eq_false h
    rw [lt_iff fb fS, vS, not_lt] at h'
    -- `1 - b·x ≠ b`: `1 - b·x` is a multiple of `2^(j+e) > b`
    have hne : 1 - val b * F32.val x ≠ val b := by
      intro heq
      obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = -(j + e) := ⟨(-(j + e)).toNat, by omega⟩
      have h1 : (1 : ℝ) = 2 ^ t * 2 ^ (j + e) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ht]; simp
      have hjE : (2 : ℝ) ^ (j + e) = 2 ^ j * 2 ^ e := zpow_add₀ (by norm_num) _ _
      have h2 : ((2 ^ t : ℕ) - (q * m : ℕ) : ℝ) * 2 ^ e = q := by
        have := heq
        rw [hBx, hbv] at this
        nth_rewrite 1 [h1] at this
        rw [hjE] at this
        push_cast
        have hJ' : (2 : ℝ) ^ j ≠ 0 := hJ.ne'
        apply mul_right_cancel₀ hJ'
        push_cast at this
        linear_combination this
      have hK : (0 : ℝ) < ((2 ^ t : ℕ) - (q * m : ℕ) : ℝ) := by
        by_contra hc
        have : ((2 ^ t : ℕ) - (q * m : ℕ) : ℝ) * 2 ^ e ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hE.le
        linarith only [this, h2, hq1r]
      have hK1 : (1 : ℝ) ≤ ((2 ^ t : ℕ) - (q * m : ℕ) : ℝ) := by
        have : q * m < 2 ^ t := by
          have : ((q * m : ℕ) : ℝ) < ((2 ^ t : ℕ) : ℝ) := by linarith only [hK]
          exact_mod_cast this
        have : ((q * m + 1 : ℕ) : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this ⊢; linarith only [this]
      have h30 : (2 : ℝ) ^ (30 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he1
      have : (2 : ℝ) ^ (30 : ℤ) ≤ q := by
        rw [← h2]; nlinarith only [hK1, h30, hE]
      rw [show (2 : ℝ) ^ (30 : ℤ) = 1073741824 by norm_num] at this
      linarith only [this, hq2r]
    have h'' : 1 - val b * F32.val x < val b := lt_of_le_of_ne h' hne
    rw [hv, div_lt_iff₀ h1x]; linarith only [h'']

end Mathri.Compoundn
