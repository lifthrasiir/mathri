/-
Relative errors in units of `2^-53`: `NearU k y z` says `|y - z| ≤ k·2^-53·|z|`. One rounded
operation adds `1` and products of errors a little more (`2^-40`); a subhomogeneous function
(`Mathri.Special.Real.SubHom`) keeps the error of its argument, so a faithful kernel on an argument within
`k` units is within `k + 2` ulp (`near_ulp`).
-/
module

public import Mathri.F64.EFT
public import Mathri.Special.Real.SubHom
import Mathri.F64.Abs
public import Mathri.F64.Word
import Mathri.F64.Class

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `y` is within `k` units of `2^-53`, relative, of `z`. -/
def NearU (k y z : ℝ) : Prop := |y - z| ≤ k / 2 ^ 53 * |z|

theorem NearU.mono {k k' y z : ℝ} (h : NearU k y z) (hk : k ≤ k') : NearU k' y z :=
  h.trans (mul_le_mul_of_nonneg_right (by linarith only [hk]) (abs_nonneg _))

theorem NearU.refl (z : ℝ) : NearU 0 z z := by unfold NearU; simp

/-- As a factor `1 + d`. -/
theorem near_iff {k y z : ℝ} (hk : 0 ≤ k) : NearU k y z ↔ ∃ d, |d| ≤ k / 2 ^ 53 ∧ y = z * (1 + d) := by
  constructor
  · intro h
    by_cases hz : z = 0
    · refine ⟨0, by simpa using by positivity, ?_⟩
      unfold NearU at h; rw [hz, abs_zero, mul_zero] at h
      have := abs_nonpos_iff.1 h
      rw [hz, zero_mul]; linarith only [this]
    · refine ⟨(y - z) / z, ?_, by field_simp; ring⟩
      rw [abs_div, div_le_iff₀ (abs_pos.2 hz)]; exact h
  · rintro ⟨d, hd, rfl⟩
    unfold NearU
    rw [show z * (1 + d) - z = d * z by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)

private theorem two_err {k j d e : ℝ} (hk' : k ≤ 16) (hj' : j ≤ 16)
    (hd : |d| ≤ k / 2 ^ 53) (he : |e| ≤ j / 2 ^ 53) : |d + e + d * e| ≤ (k + j + 1 / 2 ^ 40) / 2 ^ 53 := by
  have h1 : |d * e| ≤ 1 / 2 ^ 93 := by
    rw [abs_mul]
    calc |d| * |e| ≤ (16 / 2 ^ 53) * (16 / 2 ^ 53) :=
          mul_le_mul (hd.trans (by linarith only [hk'])) (he.trans (by linarith only [hj']))
            (abs_nonneg _) (by positivity)
      _ ≤ _ := by norm_num
  have h2 := abs_add_le (d + e) (d * e)
  have h3 := abs_add_le d e
  linarith only [h1, h2, h3, hd, he]

theorem NearU.trans {k j x y z : ℝ} (hk : 0 ≤ k) (hj : 0 ≤ j) (hk' : k ≤ 16) (hj' : j ≤ 16)
    (h : NearU k y z) (h' : NearU j x y) : NearU (k + j + 1 / 2 ^ 40) x z := by
  obtain ⟨d, hd, rfl⟩ := (near_iff hk).1 h
  obtain ⟨e, he, rfl⟩ := (near_iff hj).1 h'
  exact (near_iff (by positivity)).2 ⟨_, two_err hk' hj' hd he, by ring⟩

theorem NearU.mul {k j a a' b b' : ℝ} (hk : 0 ≤ k) (hj : 0 ≤ j) (hk' : k ≤ 16) (hj' : j ≤ 16)
    (h : NearU k a a') (h' : NearU j b b') : NearU (k + j + 1 / 2 ^ 40) (a * b) (a' * b') := by
  obtain ⟨d, hd, rfl⟩ := (near_iff hk).1 h
  obtain ⟨e, he, rfl⟩ := (near_iff hj).1 h'
  exact (near_iff (by positivity)).2 ⟨_, two_err hk' hj' hd he, by ring⟩

/-- The reciprocal. -/
theorem NearU.inv {k a a' : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 16) (h : NearU k a a') :
    NearU (k + 1 / 2 ^ 40) a⁻¹ a'⁻¹ := by
  obtain ⟨d, hd, rfl⟩ := (near_iff hk).1 h
  have hd16 : |d| ≤ 16 / 2 ^ 53 := hd.trans (by linarith only [hk'])
  obtain ⟨d1, d2⟩ := abs_le.1 hd16
  have hp : 0 < 1 + d := by
    have : (16 : ℝ) / 2 ^ 53 < 1 := by norm_num
    linarith only [d1, this]
  refine (near_iff (by positivity)).2 ⟨-d / (1 + d), ?_, ?_⟩
  · rw [abs_div, abs_neg, abs_of_pos hp, div_le_iff₀ hp]
    have h1 : (k + 1 / 2 ^ 40) / 2 ^ 53 * (1 - 16 / 2 ^ 53) ≤ (k + 1 / 2 ^ 40) / 2 ^ 53 * (1 + d) :=
      mul_le_mul_of_nonneg_left (by linarith only [d1]) (by positivity)
    refine le_trans ?_ h1
    linarith only [hd, hk, hk']
  · rw [mul_inv, show 1 + -d / (1 + d) = (1 + d)⁻¹ by field_simp; ring]

/-- The square root keeps the error (it halves it). -/
theorem NearU.sqrt {k a a' : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 16) (h0 : 0 ≤ a') (h : NearU k a a') :
    NearU k (Real.sqrt a) (Real.sqrt a') := by
  obtain ⟨d, hd, rfl⟩ := (near_iff hk).1 h
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have hp : 0 ≤ 1 + d := by
    have : k / 2 ^ 53 ≤ 1 := by linarith only [hk']
    linarith only [d1, this]
  refine (near_iff hk).2 ⟨Real.sqrt (1 + d) - 1, ?_, by rw [Real.sqrt_mul h0]; ring⟩
  have hs := Real.sqrt_nonneg (1 + d)
  have hq := Real.mul_self_sqrt hp
  have hs1 : 0 < Real.sqrt (1 + d) + 1 := by linarith only [hs]
  rw [show Real.sqrt (1 + d) - 1 = d / (Real.sqrt (1 + d) + 1) by
    rw [eq_div_iff hs1.ne']; linarith only [hq], abs_div, abs_of_pos hs1]
  exact (div_le_self (abs_nonneg d) (by linarith only [hs])).trans hd

/-- One rounding of a normal real. -/
theorem near_rn {z : ℝ} (hz : (2 : ℝ) ^ (-900 : ℤ) ≤ |z|) :
    NearU (1 + 1 / 2 ^ 40) (Model.roundAt fmt z) z := by
  have h := roundAt_err z
  have hη : η ≤ 1 / 2 ^ 93 * |z| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity))
    rw [show (1 : ℝ) / 2 ^ 93 = 2 ^ (-93 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  unfold NearU
  rw [show u = 1 / 2 ^ 53 by norm_num] at h
  linarith only [h, hη]

theorem ulp_le_two {a b : ℝ} (h : |a| ≤ 2 * |b|) : ulp a ≤ 2 * ulp b := by
  by_cases ha : a = 0
  · refine (Model.ulpAt_mono fmt (show |a| ≤ |b| by rw [ha, abs_zero]; exact abs_nonneg _)).trans ?_
    have := (ulp64_ge_min b); have h0 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
    linarith only [this, h0]
  · obtain ⟨c, hc, hu, hb, -⟩ := ulp_spec b
    have := ulp_le_of_lt (E := c + 54) ha (by omega) (by
      rw [show c + 54 = c + 53 + 1 by ring, zpow_add_one₀ (by norm_num)]
      linarith only [h, hb])
    rw [hu]
    rwa [show c + 54 - 53 = c + 1 by ring, zpow_add_one₀ (by norm_num), mul_comm] at this

/-- **A faithful kernel on a near argument**: within `k + 2` ulp. -/
theorem near_ulp {f : ℝ → ℝ} (hf : Mathri.Real.SubHom f) {k t t' r : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 16)
    (ht : 0 ≤ t) (h : NearU k t' t) (hr : |r - f t'| ≤ ulp (f t')) :
    |r - f t| ≤ (k + 2) * ulp (f t) := by
  have hft := hf.nonneg ht
  have he := hf.err (ε := k / 2 ^ 53) ht (by positivity) (by linarith only [hk'])
    (by unfold NearU at h; rwa [abs_of_nonneg ht] at h)
  have h1 : ulp (f t') ≤ 2 * ulp (f t) := ulp_le_two (by
    have := abs_sub_abs_le_abs_sub (f t') (f t)
    have h2 : k / 2 ^ 53 * f t ≤ 1 * f t :=
      mul_le_mul_of_nonneg_right (by linarith only [hk']) hft
    rw [abs_of_nonneg hft] at this ⊢
    linarith only [this, he, h2])
  have h3 := ulp_ge (f t)
  rw [abs_of_nonneg hft, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hk
  have h5 := abs_add_le (r - f t') (f t' - f t)
  rw [show r - f t' + (f t' - f t) = r - f t by ring] at h5
  linarith only [hr, he, h1, h4, h5]

/-- Within `2^-54`, relative, before the last rounding: faithful. -/
theorem faithful_rel {v L : ℝ} (h : |v - L| ≤ |L| / 2 ^ 54) : |Model.roundAt fmt v - L| ≤ ulp L := by
  refine faithful (h.trans ?_)
  have := ulp_ge L
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [this]

/-- An ulp of a normal real is at most `2^-52` of it. -/
theorem ulp_le_rel {v : ℝ} (h : (2 : ℝ) ^ (-1000 : ℤ) ≤ |v|) : ulp v ≤ |v| / 2 ^ 52 := by
  have h0 : 0 < |v| := lt_of_lt_of_le (by positivity) h
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow h0 (by norm_num : (1 : ℝ) < 2)
  have hn : -1000 < n + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h.trans_lt h2)
  refine (ulp_le_of_lt (E := n + 1) (abs_pos.1 h0) (by omega) h2).trans ?_
  rw [show n + 1 - 53 = n + -52 by ring, zpow_add₀ (by norm_num),
    show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]
  linarith only [h1]

/-- A real within `2^-53`, relative, of `F` rounds to within `4` ulp of it. -/
theorem small_ulp {t F : ℝ} (h : |t - F| ≤ |F| / 2 ^ 53) : |Model.roundAt fmt t - F| ≤ 4 * ulp F := by
  have h1 := roundAt_err t
  have h2 := ulp_ge F
  have h3 := ulp64_ge_min F
  have h4 := abs_sub_abs_le_abs_sub t F
  have h5 := abs_add_le (Model.roundAt fmt t - t) (t - F)
  rw [show Model.roundAt fmt t - t + (t - F) = Model.roundAt fmt t - F by ring] at h5
  rw [show η = 2 ^ (-1074 : ℤ) / 2 by
    rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring] at h1
  rw [show u = 1 / 2 ^ 53 by norm_num] at h1
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h2
  have h0 := abs_nonneg F
  linarith only [h, h1, h2, h3, h4, h5, h0]

/-- Halving a normal value is exact. -/
theorem half_exact {y : Binary64} (fy : Fin64 y) (h : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val y|)
    (h' : |val y| ≤ 2 ^ 64) :
    Fin64 (y * d64 0x3fe0000000000000) ∧ val (y * d64 0x3fe0000000000000) = val y / 2 := by
  obtain ⟨fh, vh⟩ : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
    have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have fm : Fin64 (y * d64 0x3fe0000000000000) := mul_fin fy fh (by
    rw [vh, abs_mul]
    refine le_trans ?_ (show (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) by
      rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := abs_nonneg (val y); linarith only [this, h'])
  refine ⟨fm, ?_⟩
  obtain ⟨m, e, hv, hm, he⟩ := onGrid_val fy
  have hg : OnGrid (val y / 2) := by
    refine ⟨m, e - 1, by rw [hv, zpow_sub_one₀ (by norm_num)]; ring, hm, ?_⟩
    by_contra hc
    have he' : e = -1074 := by omega
    rw [hv, he', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-1074 : ℤ))] at h
    have hm' : |(m : ℝ)| < 2 ^ (53 : ℤ) := by exact_mod_cast hm
    have h3 := h.trans_lt (mul_lt_mul_of_pos_right hm' (by positivity : (0 : ℝ) < 2 ^ (-1074 : ℤ)))
    rw [← zpow_add₀ (by norm_num), zpow_lt_zpow_iff_right₀ (by norm_num)] at h3
    norm_num at h3
  rw [mul_val fm, vh, show val y * (1 / 2) = val y / 2 by ring, roundAt_of_onGrid hg]

/-! ## The magnitude and the sign, by value -/

/-- `|x|`, as the programs compute it (`absW`). -/
theorem absW_eq (x : Binary64) : d64 (absW x).toNat = ExecFloat.Binary.abs x := by
  rw [sp64_absW, abs_eq_word]

theorem absW_fin {x : Binary64} (hx : Fin64 x) :
    Fin64 (d64 (absW x).toNat) ∧ val (d64 (absW x).toNat) = |val x| := by
  rw [absW_eq]; exact ⟨abs_fin hx, val_abs hx⟩

theorem absW_nan {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (d64 (absW x).toNat) = true := by
  have h := sp64_nan_word hx
  have ht : ExecFloat.Binary.toNatBits (d64 (absW x).toNat) = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [sp64_absW]; exact toNatBits_ofNatBits_lt _ (by omega)
  cases hn : ExecFloat.Binary.isNaN (d64 (absW x).toNat)
  · have := word_not_nan hn
    rw [ht, Nat.mod_mod] at this; omega
  · rfl

/-- **The odd shell by value**: the sign of `x` put on a result near `g(|x|)`. -/
theorem odd_shell {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x r : Binary64} (hx : Fin64 x)
    (hr : Fin64 r) {c : ℝ} (h : |val r - g (|val x|)| ≤ c * ulp (g (|val x|))) :
    Fin64 (a64Sgn r x) ∧ |val (a64Sgn r x) - g (val x)| ≤ c * ulp (g (val x)) := by
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  rw [sp64_sgn]
  split_ifs with hs
  · rw [abs_of_nonneg (s1 hs)] at h; exact ⟨hr, h⟩
  · rw [abs_of_nonpos (s2 (by omega)), hodd, ulp_neg] at h
    refine ⟨neg_fin hr, ?_⟩
    rw [val_neg hr, show -val r - g (val x) = -(val r - -g (val x)) by ring, abs_neg]; exact h

theorem lt_nan_right {a b : Binary64} (h : ExecFloat.Binary.isNaN b = true) : ¬ a < b :=
  ExecFloat.Binary.not_lt_of_isNaN (Or.inr h)

end Mathri.F64
