/-
**The binary64 `acoth_p0` is faithful** (`acothF_spec`), with no axiom, given the kernel data of the
binary64 `log2` (`Mathri.Log2.L64Inst`): with `ℓ = log(1 + 2/(a - 1)) = 2·acoth a`, `lnPN` gets `(X, c)`
with `log X + c` within `2^-60·ℓ` of `ℓ` (`lnD_spec`), so its value before the last rounding is within
`ℓ/2^54`, and halving it is exact (`Mathri.Asinh.atanh_half_ulp`).
-/
module

public import Mathri.Special.Acoth.F64.P0.Fn
public import Mathri.Special.Acoth.Spec
import Mathri.Special.Acoth.F64.Spec
import Mathri.Special.F64.NearU
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.Special.F32.Via64
import Mathri.Special.Real.RecipArg
import Mathri.Log1p.F64.P0.Red
import Mathri.Asinh.F64.P0.NoFma.Spec
import Mathri.Asinh.F64.AtanhSpec
import Mathri.Asinh.F64.AtanhCore

@[expose] public section

namespace Mathri.Special.Acoth.P0

open Mathri.F64 Mathri.Log2 Mathri.Asinh Mathri.Log1p FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

private theorem w1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem w2 : Fin64 (d64 0x4000000000000000) ∧ val (d64 0x4000000000000000) = 2 := by
  have := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem w25 : Fin64 (d64 0x4198000000000000) ∧ val (d64 0x4198000000000000) = 3 * 2 ^ 25 := by
  have := of_decodes (w := 0x4198000000000000) (q := 3 * 2 ^ 25) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem le1023 {v : ℝ} (h : |v| ≤ 2 ^ 64) : |v| ≤ 2 ^ (1023 : ℤ) := big64 h

private theorem zp {k : ℤ} {n : ℕ} (h : k ≤ -n) : (2 : ℝ) ^ k ≤ 1 / 2 ^ n := by
  rw [show (1 : ℝ) / 2 ^ n = 2 ^ (-(n : ℤ)) by rw [zpow_neg, zpow_natCast, one_div]]
  exact zpow_le_zpow_right₀ (by norm_num) h

/-- `|t - artanh t| ≤ artanh t/2^54` for `0 ≤ t ≤ 1/(3·2^25)`. -/
private theorem artanh_tiny {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / (3 * 2 ^ 25)) :
    |v - Real.artanh v| ≤ |Real.artanh v| / 2 ^ 54 := by
  have hv2 : v < 1 := lt_of_le_of_lt hv1 (by norm_num)
  have hv : |v| < 1 := by rwa [abs_of_nonneg hv0]
  have k1 := Real.abs_log_sub_add_sum_range_le hv 3
  have k2 := Real.abs_log_sub_add_sum_range_le (x := -v) (by rwa [abs_neg]) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at k1 k2
  norm_num at k1 k2
  rw [abs_of_nonneg hv0] at k1 k2
  have h30 : 0 ≤ v ^ 3 := pow_nonneg hv0 3
  have h43 : v ^ 4 ≤ v ^ 3 / 2 ^ 26 := by
    rw [show v ^ 4 = v ^ 3 * v by ring]
    have := mul_le_mul_of_nonneg_left hv1 h30
    have e : v ^ 3 * (1 / (3 * 2 ^ 25)) ≤ v ^ 3 / 2 ^ 26 := by
      rw [div_eq_mul_one_div (v ^ 3) (2 ^ 26 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by norm_num) h30
    exact this.trans e
  have hd : v ^ 4 / (1 - v) ≤ 2 * v ^ 4 := by
    rw [div_le_iff₀ (by linarith only [hv2])]
    have h4 : 0 ≤ v ^ 4 := by positivity
    have h5 : 1 ≤ 2 * (1 - v) := by
      have : (1 : ℝ) / (3 * 2 ^ 25) ≤ 1 / 2 := by norm_num
      linarith only [hv1, this]
    have := mul_le_mul_of_nonneg_left h5 h4
    linarith only [this]
  have h3 : v ^ 3 ≤ v * (1 / (3 * 2 ^ 25)) ^ 2 := by
    rw [show v ^ 3 = v * v ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hv1 2) hv0
  have e9 : ((1 : ℝ) / (3 * 2 ^ 25)) ^ 2 = 1 / (9 * 2 ^ 50) := by norm_num
  rw [e9] at h3
  have hL := artanh_half hv0 hv2
  rw [Real.log_div (by linarith only [hv0]) (by linarith only [hv2])] at hL
  obtain ⟨a1, a2⟩ := abs_le.1 k1
  obtain ⟨b1, b2⟩ := abs_le.1 k2
  have l1 : v - Real.artanh v ≤ 0 := by rw [hL]; linarith only [a1, a2, b1, b2, hd, h43, h30]
  have l2 : Real.artanh v - v ≤ v ^ 3 / 3 + 2 * (v ^ 3 / 2 ^ 26) := by
    rw [hL]; linarith only [a1, a2, b1, b2, hd, h43, h30]
  rw [abs_of_nonpos l1, abs_of_nonneg (Real.artanh_nonneg hv0)]
  linarith only [l2, hv0, l1, h3]

/-- The rounded quotient `q = 2/d` and its correction `e ≈ (2 - q·d)/(d + 2)`. -/
private theorem quot_ok {d : Binary64} (fd : Fin64 d) (h0 : 1 / 2 ^ 52 ≤ val d)
    (h1 : val d ≤ 3 * 2 ^ 25) :
    Fin64 (d64 0x4000000000000000 / d) ∧ 1 / 2 ^ 27 ≤ val (d64 0x4000000000000000 / d) ∧
      2 / (3 * 2 ^ 25) ≤ 2 / val d ∧ 2 / val d ≤ 2 ^ 53 ∧
      Fin64 (resN true (d64 0x4000000000000000 / d) d (d64 0x4000000000000000) /
        (d + d64 0x4000000000000000)) ∧
      |val (resN true (d64 0x4000000000000000 / d) d (d64 0x4000000000000000) /
        (d + d64 0x4000000000000000)) -
          (Real.log (1 + 2 / val d) - Real.log (1 + val (d64 0x4000000000000000 / d)))| ≤
        1 / 2 ^ 100 + 1 / 2 ^ 101 ∧
      |val (resN true (d64 0x4000000000000000 / d) d (d64 0x4000000000000000) /
        (d + d64 0x4000000000000000))| ≤ 1 / 2 ^ 51 := by
  have hd : 0 < val d := lt_of_lt_of_le (by positivity) h0
  set q0 := 2 / val d with hq0
  have q1 : 2 / (3 * 2 ^ 25) ≤ q0 := div_le_div_of_nonneg_left (by norm_num) hd h1
  have q2 : q0 ≤ 2 ^ 53 := by
    rw [hq0, div_le_iff₀ hd]
    have := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 2 ^ 53)
    norm_num at this ⊢; linarith only [this]
  have qp : 0 < q0 := by positivity
  -- the rounded quotient
  have fq : Fin64 (d64 0x4000000000000000 / d) := div_fin w2.1 fd hd.ne' (by
    rw [w2.2, ← hq0]; exact le1023 (by rw [abs_of_pos qp]; exact q2.trans (by norm_num)))
  have vq := div_val fd fq
  rw [w2.2, ← hq0] at vq
  have nq := near_rn (z := q0) (by
    rw [abs_of_pos qp]
    exact (zp (n := 26) (by norm_num)).trans (le_trans (by norm_num) q1))
  rw [← vq] at nq
  set q := d64 0x4000000000000000 / d
  have nq' : |val q - q0| ≤ (1 + 1 / 2 ^ 40) / 2 ^ 53 * q0 := by
    unfold NearU at nq; rwa [abs_of_pos qp] at nq
  obtain ⟨n1, n2⟩ := abs_le.1 nq'
  have hq1 : 1 / 2 ^ 27 ≤ val q := by
    have : (1 : ℝ) / 2 ^ 27 ≤ 2 / (3 * 2 ^ 25) / 2 := by norm_num
    linarith only [this, n1, q1, qp]
  have hq2 : val q ≤ 2 ^ 54 := by
    have : (2 : ℝ) ^ 54 = 2 * 2 ^ 53 := by norm_num
    linarith only [this, n2, q2, qp]
  have hqp : 0 < val q := lt_of_lt_of_le (by positivity) hq1
  -- the residual
  have hr : |2 - val q * val d| ≤ 203 / 100 / 2 ^ 53 := by
    have e : 2 - val q * val d = -((val q - q0) * val d) := by
      rw [hq0]; field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_right nq' hd.le).trans ?_
    rw [mul_assoc, show q0 * val d = 2 by rw [hq0]; field_simp]; norm_num
  have h484 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 100 := zp (by norm_num)
  have h500 : (2 : ℝ) ^ 64 ≤ 2 ^ (500 : ℤ) := by
    rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have hqd : 0 < val q * val d := mul_pos hqp hd
  obtain ⟨fR, vR⟩ := resN_spec true fq fd w2.1
    (by rw [abs_of_pos hqp]; exact h484.trans (le_trans (by norm_num) hq1))
    (by rw [abs_of_pos hqp]; exact (hq2.trans (by norm_num)).trans h500)
    (by rw [abs_of_pos hd]; exact h484.trans (le_trans (by norm_num) h0))
    (by rw [abs_of_pos hd]; exact (h1.trans (by norm_num)).trans h500)
    (by rw [abs_of_pos hqd]
        refine le_trans (show _ ≤ (2 : ℝ) ^ 64 from ?_)
          (h500.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
        have : (3 : ℝ) ≤ 2 ^ 64 := by norm_num
        linarith only [r1, this])
    (by rw [w2.2]
        exact le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) one_le_two)
    (by rw [w2.2, abs_sub_comm]; exact hr.trans (by norm_num))
  rw [w2.2] at vR
  have key := Mathri.Real.log1p_recip hd (r := 2 - val q * val d) rfl (hr.trans (by norm_num))
  rw [← hq0] at key
  set R := resN true q d (d64 0x4000000000000000)
  set r := 2 - val q * val d
  have eR := rn_err r
  rw [← vR] at eR
  -- the correction
  have fD : Fin64 (d + d64 0x4000000000000000) := add_fin fd w2.1 (by
    rw [w2.2]
    refine le1023 ?_
    rw [abs_of_pos (by linarith only [hd])]; norm_num at h1 ⊢; linarith only [h1])
  have hd2 : 2 ≤ val d + 2 := by linarith only [hd]
  have nD := near_rn (z := val d + 2) (by
    rw [abs_of_pos (by linarith only [hd2])]
    exact (zp (n := 25) (by norm_num)).trans (le_trans (by norm_num) hd2))
  rw [← w2.2, ← add_val fD, w2.2] at nD
  set D := val (d + d64 0x4000000000000000)
  have hD : 1 ≤ D := by
    have := (abs_le.1 nD).1
    rw [abs_of_pos (show 0 < val d + 2 by linarith only [hd2])] at this
    linarith only [this, hd2]
  have hDp : 0 < D := by linarith only [hD]
  have nI := nD.inv (by norm_num) (by norm_num)
  have wi0 : 0 < (val d + 2)⁻¹ := inv_pos.2 (by linarith only [hd2])
  have wi : (val d + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hd2])
  have eI : |D⁻¹ - (val d + 2)⁻¹| ≤ 2 / 2 ^ 53 := by
    refine le_trans (show |D⁻¹ - (val d + 2)⁻¹| ≤ _ from nI) ?_
    rw [abs_of_pos wi0]
    refine (mul_le_mul_of_nonneg_left wi (by positivity)).trans (by norm_num)
  have bDi : |D⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.2 hDp)]; exact inv_le_one_of_one_le₀ hD
  have eR' : |val R - r| ≤ 1 / 2 ^ 104 := by
    have h3 : (203 : ℝ) / 100 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 104 := by norm_num
    linarith only [eR, hr, h3]
  have bR : |val R| ≤ 3 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub (val R) r
    have h3 : (1 : ℝ) / 2 ^ 104 + 203 / 100 / 2 ^ 53 ≤ 3 / 2 ^ 53 := by norm_num
    linarith only [this, eR', hr, h3]
  have bRD : |val R / D| ≤ 3 / 2 ^ 53 := by
    rw [div_eq_mul_inv, abs_mul]
    refine (mul_le_mul bR bDi (abs_nonneg _) (by positivity)).trans (by norm_num)
  have fe : Fin64 (R / (d + d64 0x4000000000000000)) := div_fin fR fD hDp.ne'
    (le1023 (bRD.trans (by norm_num)))
  have ee := rn_err (val R / D)
  rw [← div_val fD fe] at ee
  set e := R / (d + d64 0x4000000000000000)
  have ee' : |val e - r / (val d + 2)| ≤ 1 / 2 ^ 101 := by
    have e1 : |val R / D - r / (val d + 2)| ≤ 1 / 2 ^ 104 + 203 / 100 / 2 ^ 53 * (2 / 2 ^ 53) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, show val R * D⁻¹ - r * (val d + 2)⁻¹ =
        (val R - r) * D⁻¹ + r * (D⁻¹ - (val d + 2)⁻¹) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have k1 := mul_le_mul eR' bDi (abs_nonneg _) (by positivity)
      have k2 := mul_le_mul hr eI (abs_nonneg _) (by positivity)
      linarith only [k1, k2]
    have k := abs_add_le (val e - val R / D) (val R / D - r / (val d + 2))
    rw [sub_add_sub_cancel] at k
    have h3 : (3 : ℝ) / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 200 + (1 / 2 ^ 104 + 203 / 100 / 2 ^ 53 * (2 / 2 ^ 53)) ≤
        1 / 2 ^ 101 := by norm_num
    linarith only [k, ee, bRD, e1, h3]
  have be : |val e| ≤ 1 / 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub (val e) (val R / D)
    have h3 : (3 : ℝ) / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 200 + 3 / 2 ^ 53 ≤ 1 / 2 ^ 51 := by norm_num
    linarith only [this, ee, bRD, h3]
  obtain ⟨m1, m2⟩ := abs_le.1 key
  have hr49 : |r| / 2 ^ 49 ≤ 1 / 2 ^ 100 := by
    refine (div_le_div_of_nonneg_right hr (by positivity)).trans (by norm_num)
  obtain ⟨g1, g2⟩ := abs_le.1 ee'
  refine ⟨fq, hq1, q1, q2, fe, ?_, be⟩
  rw [abs_le]; constructor <;> linarith only [g1, g2, m1, m2, hr49]

/-- `1 + q = X + T` and `log(1 + q) - log X`, by the rounded `T/X`. -/
private theorem onep_ok {q : Binary64} (fq : Fin64 q) (hq1 : 1 / 2 ^ 27 ≤ val q) :
    Fin64 (log1pT q).1 ∧ 1 / 2 ≤ val (log1pT q).1 ∧ Fin64 ((log1pT q).2 / (log1pT q).1) ∧
      |val ((log1pT q).2 / (log1pT q).1) - (Real.log (1 + val q) - Real.log (val (log1pT q).1))| ≤
        1 / 2 ^ 104 + 1 / 2 ^ 103 ∧ |val ((log1pT q).2 / (log1pT q).1)| ≤ 1 / 2 ^ 104 + 1 / 2 ^ 52 := by
  have hqp : 0 < val q := lt_of_lt_of_le (by positivity) hq1
  -- `1 + q = X + T`
  obtain ⟨fX, fT, hsum, -, hT⟩ := log1pT_spec fq (by
      have : (1 : ℝ) / 2 ^ 53 ≤ 1 := by norm_num
      linarith only [hqp, this])
    (word_normal (by rw [abs_of_pos hqp]; exact le_trans (by norm_num) hq1))
  set X := (log1pT q).1
  set T := (log1pT q).2
  obtain ⟨t1, t2⟩ := abs_le.1 hT
  have hX : 1 / 2 ≤ val X := by
    by_contra hc
    rw [not_le] at hc
    linarith only [hc, hsum, t2, hqp]
  have hXp : 0 < val X := by linarith only [hX]
  set ε := val T / val X with hε
  have bε : |ε| ≤ 1 / 2 ^ 52 := by
    rw [hε, abs_div, abs_of_pos hXp, div_le_iff₀ hXp]; linarith only [hT]
  have fε : Fin64 (T / X) := div_fin fT fX hXp.ne' (le1023 (by
    rw [← hε]; exact bε.trans (by norm_num)))
  have eε := rn_err ε
  rw [hε, ← div_val fX fε, ← hε] at eε
  have eε' : |val (T / X) - ε| ≤ 1 / 2 ^ 104 := by
    have h3 : (1 : ℝ) / 2 ^ 52 / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 104 := by norm_num
    linarith only [eε, bε, h3]
  -- `log(1 + q) = log X + log(1 + ε)`
  obtain ⟨p1, p2⟩ := abs_le.1 bε
  have h1ε : 0 < 1 + ε := by
    have : (1 : ℝ) / 2 ^ 52 < 1 := by norm_num
    linarith only [p1, this]
  have hlog : Real.log (1 + val q) = Real.log (val X) + Real.log (1 + ε) := by
    rw [← Real.log_mul hXp.ne' h1ε.ne', ← hsum, hε]
    congr 1; field_simp
  have lε : |Real.log (1 + ε) - ε| ≤ 1 / 2 ^ 103 := by
    have a1 := Real.log_le_sub_one_of_pos h1ε
    have a2 := Real.one_sub_inv_le_log_of_pos h1ε
    have a3 : 1 - (1 + ε)⁻¹ = ε - ε ^ 2 / (1 + ε) := by field_simp; ring
    have a4 : ε ^ 2 / (1 + ε) ≤ 1 / 2 ^ 103 := by
      rw [div_le_iff₀ h1ε]
      have : ε ^ 2 ≤ (1 / 2 ^ 52) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) bε 2
      have h5 : ((1 : ℝ) / 2 ^ 52) ^ 2 ≤ 1 / 2 ^ 103 * (1 / 2) := by norm_num
      have h6 : (1 : ℝ) / 2 ^ 103 * (1 / 2) ≤ 1 / 2 ^ 103 * (1 + ε) :=
        mul_le_mul_of_nonneg_left (by
          have : (1 : ℝ) / 2 ^ 52 ≤ 1 / 2 := by norm_num
          linarith only [p1, this]) (by positivity)
      exact this.trans (h5.trans h6)
    rw [a3] at a2
    rw [abs_le]; constructor <;> linarith only [a1, a2, a4, (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 103)]
  refine ⟨fX, hX, fε, ?_, ?_⟩
  · obtain ⟨g5, g6⟩ := abs_le.1 eε'
    obtain ⟨g7, g8⟩ := abs_le.1 lε
    rw [abs_le]; constructor <;> linarith only [g5, g6, g7, g8, hlog]
  · have k2 := abs_sub_abs_le_abs_sub (val (T / X)) ε
    linarith only [k2, eε', bε]

section
variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

/-- **`log(1 + 2/d)`**, before its last rounding, for `2^-52 ≤ d ≤ 3·2^25`. -/
private theorem lnD_spec (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) {d : Binary64} (fd : Fin64 d)
    (h0 : 1 / 2 ^ 52 ≤ val d) (h1 : val d ≤ 3 * 2 ^ 25) :
    1 / 2 ^ 26 ≤ Real.log (1 + 2 / val d) ∧ Real.log (1 + 2 / val d) ≤ 2 ^ 54 ∧ Fin64 (lnD W d) ∧
      ∃ v : ℝ, val (lnD W d) = Model.roundAt fmt v ∧
        |v - Real.log (1 + 2 / val d)| ≤ Real.log (1 + 2 / val d) / 2 ^ 54 := by
  obtain ⟨fq, hq1, q1, q2, fe, ee, be⟩ := quot_ok fd h0 h1
  obtain ⟨fX, hX, fε, eε, bε⟩ := onep_ok fq hq1
  unfold lnD
  dsimp only
  have qp : 0 < 2 / val d := lt_of_lt_of_le (by positivity) q1
  set q0 := 2 / val d
  set q := d64 0x4000000000000000 / d
  set e := resN true q d (d64 0x4000000000000000) / (d + d64 0x4000000000000000)
  set X := (log1pT q).1
  set T := (log1pT q).2
  -- the sum
  have bs : |val (T / X) + val e| ≤ 1 / 2 ^ 50 := by
    have k1 := abs_add_le (val (T / X)) (val e)
    have h3 : (1 : ℝ) / 2 ^ 104 + 1 / 2 ^ 52 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 50 := by norm_num
    linarith only [k1, bε, be, h3]
  have fc : Fin64 (T / X + e) := add_fin fε fe (le1023 (bs.trans (by norm_num)))
  have ec := rn_err (val (T / X) + val e)
  rw [← add_val fc] at ec
  have ec' : |val (T / X + e) - (val (T / X) + val e)| ≤ 1 / 2 ^ 102 := by
    have h3 : (1 : ℝ) / 2 ^ 50 / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 102 := by norm_num
    linarith only [ec, bs, h3]
  -- `ℓ`
  set ℓ := Real.log (1 + q0)
  have hℓ : 1 / 2 ^ 26 ≤ ℓ := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < 1 + 2 / (3 * 2 ^ 25))
      (by linarith only [q1] : 1 + 2 / (3 * 2 ^ 25) ≤ 1 + q0)
    have h2 := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + 2 / (3 * 2 ^ 25))
    have h3 : (1 : ℝ) / 2 ^ 26 ≤ 1 - (1 + 2 / (3 * 2 ^ 25))⁻¹ := by norm_num
    exact h3.trans (h2.trans h)
  have hℓ1 : ℓ ≤ 750 := by
    have h := Real.log_le_log (by linarith only [qp] : 0 < 1 + q0)
      (show 1 + q0 ≤ 2 ^ (54 : ℕ) by norm_num at q2 ⊢; linarith only [q2])
    rw [Real.log_pow] at h; push_cast at h
    linarith only [h, Mathri.Real.log2_lt]
  obtain ⟨g1, g2⟩ := abs_le.1 ee
  obtain ⟨g3, g4⟩ := abs_le.1 ec'
  obtain ⟨g5, g6⟩ := abs_le.1 eε
  obtain ⟨b1, b2⟩ := abs_le.1 bs
  have tot : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 101 + 1 / 2 ^ 102 + 1 / 2 ^ 104 + 1 / 2 ^ 103 ≤
      1 / 2 ^ 26 / 2 ^ 60 := by norm_num
  have hXlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X := (zp (n := 1) (by norm_num)).trans (by norm_num; linarith only [hX])
  obtain ⟨fy, v, hv, ev⟩ := lnPN_spec hI hP fX hXlo fc (ℓ := ℓ) (le_trans (by norm_num) hℓ) hℓ1
    (by
      have : (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 102 ≤ 1 / 2 ^ 26 / 16 := by norm_num
      rw [abs_le]; constructor <;> linarith only [g3, g4, b1, b2, this, hℓ])
    (by
      rw [abs_le]
      constructor <;> linarith only [g1, g2, g3, g4, g5, g6, tot, hℓ])
  exact ⟨hℓ, hℓ1.trans (by norm_num), fy, v, hv, ev⟩

/-- **`acoth a`** for a finite `a > 1`. -/
theorem acothK_spec (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) {a : Binary64} (fa : Fin64 a)
    (h1 : 1 < val a) :
    Fin64 (acothK W a) ∧
      |val (acothK W a) - Real.artanh (val a)⁻¹| ≤ ulp (Real.artanh (val a)⁻¹) := by
  have h0 : 0 < val a := by linarith only [h1]
  unfold acothK
  split_ifs with h
  · rw [lt_iff fa w25.1, w25.2] at h
    obtain ⟨g1, g2⟩ := sub_one_grid (onGrid_val fa) h1 (h.trans (by norm_num))
    have fd : Fin64 (a - d64 0x3ff0000000000000) := sub_fin fa w1.1 (by
      rw [w1.2]
      refine le1023 ?_
      rw [abs_of_pos (by linarith only [h1])]; norm_num at h ⊢; linarith only [h])
    have vd : val (a - d64 0x3ff0000000000000) = val a - 1 := by
      rw [sub_exact fd (by rw [w1.2]; exact g1), w1.2]
    obtain ⟨l1, l2, fy, v, hv, ev⟩ := lnD_spec hI hP fd (by rw [vd]; exact g2)
      (by rw [vd]; linarith only [h])
    rw [vd] at l1 l2 ev
    rw [acoth_log h1]
    exact atanh_half_ulp fy hv l1 l2 ev
  · rw [lt_iff fa w25.1, w25.2, not_lt] at h
    have hi : 0 < (val a)⁻¹ := inv_pos.2 h0
    have ht : (val a)⁻¹ ≤ 1 / (3 * 2 ^ 25) := by rw [one_div]; exact inv_anti₀ (by positivity) h
    have f : Fin64 (d64 0x3ff0000000000000 / a) := div_fin w1.1 fa h0.ne' (by
      rw [w1.2, one_div]
      exact le1023 (by rw [abs_of_pos hi]; exact ht.trans (by norm_num)))
    refine ⟨f, ?_⟩
    rw [div_val fa f, w1.2, one_div]
    exact faithful_rel (artanh_tiny hi.le ht)

/-- **`acoth_p0` is faithful**, with no axiom. -/
theorem acothF_spec (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) : AcothSpec64 (acothF W) 0 := by
  have one_of_bits : ∀ x : Binary64, bits64 (d64 (absW x).toNat) = 0x3ff0000000000000#64 →
      d64 (absW x).toNat = d64 0x3ff0000000000000 := fun x h => by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (d64 (absW x).toNat), ← sp64_bits, h]; rfl
  refine ⟨fun x hx h1 => ?_, rfl, rfl, ?_, ?_, fun x hx h1 => ?_, fun x hx => ?_⟩
  · obtain ⟨fa, va⟩ := absW_fin hx
    unfold acothF
    rw [ite_eq_left ((lt_iff w1.1 fa).2 (by rw [w1.2, va]; exact h1))]
    have k := acothK_spec hI hP fa (by rw [va]; exact h1)
    rw [va] at k
    exact odd_shell (g := acothR) acothR_neg hx k.1 (by rw [zpow_zero, one_mul]; exact k.2)
  · unfold acothF acothK
    rw [ite_eq_left (by decide), ite_eq_right (by decide)]; decide +kernel
  · unfold acothF acothK
    rw [ite_eq_left (by decide), ite_eq_right (by decide)]; decide +kernel
  · obtain ⟨fa, va⟩ := absW_fin hx
    unfold acothF
    rw [ite_eq_right (by rw [lt_iff w1.1 fa, w1.2, va]; exact not_lt.2 h1.le), ite_eq_right ?_]
    · exact sp64_isNaN_nan
    · intro h
      rw [one_of_bits x h, w1.2] at va; exact absurd h1 (by rw [← va]; exact lt_irrefl _)
  · have hn := absW_nan hx
    unfold acothF
    rw [ite_eq_right (lt_nan_right hn), ite_eq_right ?_]
    · exact sp64_isNaN_nan
    · intro h
      rw [one_of_bits x h] at hn; exact absurd w1.1 (nan_not_fin hn)

end

end Mathri.Special.Acoth.P0
