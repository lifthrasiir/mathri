/-
`x^y` far from every rounding boundary of binary32 (`PowFar`): from the axiom `Mathri.TMD.powf_tmd`
in the searched ranges of `y`, and in closed form outside them.

* `|y|` below the ranges (`0 ≤ y ≤ 0x1.3d46d6p-32`, `-0x1.715476p-32 ≤ y ≤ 0`): `|y·log x|` stays
  below `2^-25` on the side of `1 - 2^-25` and below `2^-24` on the other, so `x^y` lies strictly
  between the midpoints around `1` (`powFar_tiny`).
* `|y|` above them (`y ≥ 0x1.9fe368p+30`, `y ≤ -0x1.62e43p+30`): for `x ≠ 1`, `x ≥ 1 + 2^-23` or
  `x ≤ 1 - 2^-24`, so `|log x| ≥ 2^-24 + 2^-49 - 2^-72` and `x^y` lies `2^-20` below `2^-150`
  relatively or outside `[2^-151, 2^128]` (`powf_huge`, `powFar_huge`).

`powf_unsearched` splits the words outside the searched ranges into these two cases.
-/
module

public import Mathri.Pow.F32.CR.TMD
public import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.RoundNear

@[expose] public section

namespace Mathri.Pow

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

set_option exponentiation.threshold 400
set_option maxRecDepth 10000

/-- `v` rounds as everything within `2^-100·v` of it, or is the midpoint of the two roundings. -/
def PowFar (v : ℝ) : Prop :=
  Model.roundAt fmt (v - v / 2 ^ 100) = Model.roundAt fmt (v + v / 2 ^ 100) ∨
    2 * v = Model.roundAt fmt (v - v / 2 ^ 100) + Model.roundAt fmt (v + v / 2 ^ 100)

/-! ## Rounding near `1` and below `2^-150` -/

theorem roundAt_one {z : ℝ} (h1 : 1 - 1 / 2 ^ 25 < z) (h2 : z < 1 + 1 / 2 ^ 24) :
    Model.roundAt fmt z = 1 := by
  have k0 : (2 : ℝ) ^ (0 : ℤ) = 1 := by norm_num
  rcases lt_or_ge z 1 with hz | hz
  · have k1 : (2 : ℝ) ^ ((-24 : ℤ) + 23) = 1 / 2 := by norm_num
    have k2 : (2 : ℝ) ^ ((-24 : ℤ) + 25) = 2 := by norm_num
    have k3 : (2 : ℝ) ^ (-24 : ℤ) / 2 = 1 / 2 ^ 25 := by norm_num
    have e := roundAt_eq_pow (z := z) (K := -24) (T := 0) (by norm_num) (by norm_num)
      (roundAt_mul_of_binade (by norm_num) (by rw [k1]; linarith only [h1])
        (by rw [k2]; linarith only [hz]))
      (by rw [k0, k3, abs_lt]; constructor <;> linarith only [h1, hz])
    rwa [k0] at e
  · have k1 : (2 : ℝ) ^ ((-23 : ℤ) + 23) = 1 := by norm_num
    have k2 : (2 : ℝ) ^ ((-23 : ℤ) + 25) = 4 := by norm_num
    have k3 : (2 : ℝ) ^ (-23 : ℤ) / 2 = 1 / 2 ^ 24 := by norm_num
    have e := roundAt_eq_pow (z := z) (K := -23) (T := 0) (by norm_num) (by norm_num)
      (roundAt_mul_of_binade (by norm_num) (by rw [k1]; linarith only [hz])
        (by rw [k2]; linarith only [h2]))
      (by rw [k0, k3, abs_lt]; constructor <;> linarith only [h2, hz])
    rwa [k0] at e

theorem roundAt_tiny {z : ℝ} (h : |z| < 1 / 2 ^ 150) : Model.roundAt fmt z = 0 := by
  have hg : OnGrid (((0 : ℤ) : ℝ) * 2 ^ (-149 : ℤ)) := ⟨0, -149, rfl, by norm_num, le_refl _⟩
  have k : (2 : ℝ) ^ (-149 : ℤ) / 2 = 1 / 2 ^ 150 := by norm_num
  have e := roundAt_eq_of_near (roundAt_mul_of_le z (le_refl _)) hg
    (by rw [Int.cast_zero, zero_mul, sub_zero, k]; exact h)
  rwa [Int.cast_zero, zero_mul] at e

theorem powFar_one {v : ℝ} (h1 : 1 - 1 / 2 ^ 25 + 1 / 2 ^ 90 ≤ v) (h2 : v ≤ 1 + 1 / 2 ^ 24 - 1 / 2 ^ 90) :
    PowFar v := by
  left
  have hv2 : v ≤ 2 := by linarith only [h2]
  have hb1 : v / 2 ^ 100 ≤ 2 / 2 ^ 100 := div_le_div_of_nonneg_right hv2 (by norm_num)
  have hb0 : 0 ≤ v / 2 ^ 100 := div_nonneg (by linarith only [h1]) (by norm_num)
  have c1 : (2 : ℝ) / 2 ^ 100 < 1 / 2 ^ 90 := by norm_num
  rw [roundAt_one (by linarith only [h1, hb1, c1]) (by linarith only [h2, hb0]),
    roundAt_one (by linarith only [h1, hb0]) (by linarith only [h2, hb1, c1])]

private theorem powFar_zero {v : ℝ} (h0 : 0 ≤ v) (h : v ≤ (1 - 1 / 2 ^ 20) / 2 ^ 150) : PowFar v := by
  left
  have hv1 : v ≤ 1 / 2 ^ 150 := by
    have : (1 - 1 / 2 ^ 20 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 150 := by norm_num
    linarith only [h, this]
  have hb1 : v / 2 ^ 100 ≤ 1 / 2 ^ 150 / 2 ^ 100 := div_le_div_of_nonneg_right hv1 (by norm_num)
  have hb0 : 0 ≤ v / 2 ^ 100 := div_nonneg h0 (by norm_num)
  have c1 : (1 - 1 / 2 ^ 20 : ℝ) / 2 ^ 150 + 1 / 2 ^ 150 / 2 ^ 100 < 1 / 2 ^ 150 := by norm_num
  have c2 : (0 : ℝ) < 1 / 2 ^ 150 := by norm_num
  rw [roundAt_tiny (by rw [abs_lt]; constructor <;> linarith only [h, hb0, hb1, c1, c2, h0]),
    roundAt_tiny (by rw [abs_lt]; constructor <;> linarith only [h, hb0, hb1, c1, c2, h0])]

/-! ## Bounds on `log x` -/

/-- A positive finite binary32 lies in `[2^-149, 2^128)`. -/
theorem val_pos_bounds {x : Binary32} (hx : Fin32 x) (h0 : 0 < val x) :
    (1 : ℝ) / 2 ^ 149 ≤ val x ∧ val x < 2 ^ 128 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨m, e, he, -, he'⟩ := onGrid_val hx
    have h2e : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
    have hm0 : (0 : ℝ) < m := (mul_pos_iff_of_pos_right h2e).1 (he ▸ h0)
    have hm1 : (1 : ℝ) ≤ m := by
      have : (0 : ℤ) < m := by exact_mod_cast hm0
      exact_mod_cast this
    have hk : (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) := by norm_num
    rw [he, hk]
    calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he'
      _ = 1 * 2 ^ e := (one_mul _).symm
      _ ≤ m * 2 ^ e := mul_le_mul_of_nonneg_right hm1 h2e.le
  · have h := abs_val_lt x hx
    rw [abs_of_pos h0] at h
    exact_mod_cast h

private theorem log_val_bounds {x : Binary32} (hx : Fin32 x) (h0 : 0 < val x) :
    -(149 * Real.log 2) ≤ Real.log (val x) ∧ Real.log (val x) ≤ 128 * Real.log 2 := by
  obtain ⟨h1, h2⟩ := val_pos_bounds hx h0
  constructor
  · have := Real.log_le_log (by norm_num) h1
    rw [one_div, Real.log_inv, Real.log_pow] at this; push_cast at this; linarith only [this]
  · have := Real.log_le_log h0 h2.le
    rw [Real.log_pow] at this; push_cast at this; linarith only [this]

private theorem powR_eq_exp {x y : ℝ} (hx : 0 < x) : powR x y = Real.exp (Real.log x * y) :=
  Real.rpow_def_of_pos hx y

private theorem exp_nat_log2 (n : ℕ) : Real.exp (n * Real.log 2) = 2 ^ n := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-! ## Small `|y|` -/

private theorem powFar_exp {a : ℝ} (h1 : -((1 : ℝ) / 2 ^ 25 - 1 / 2 ^ 90) ≤ a) (h2 : a ≤ 6 / 5 / 2 ^ 25) :
    PowFar (Real.exp a) := by
  apply powFar_one
  · have := Real.add_one_le_exp a
    linarith only [this, h1]
  · have hB : Real.exp a ≤ Real.exp (6 / 5 / 2 ^ 25) := Real.exp_le_exp.2 h2
    have hB' := Real.exp_bound_div_one_sub_of_interval' (x := 6 / 5 / 2 ^ 25) (by norm_num) (by norm_num)
    have c : (1 : ℝ) / (1 - 6 / 5 / 2 ^ 25) ≤ 1 + 1 / 2 ^ 24 - 1 / 2 ^ 90 := by norm_num
    linarith only [hB, hB', c]

/-- **Small `|y|`**: `x^y` lies strictly between the midpoints around `1`. -/
private theorem powFar_tiny {x y : Binary32} (hx : Fin32 x) (h0 : 0 < val x)
    (hy : (0 ≤ val y ∧ val y ≤ 0x13d46d6 / 2 ^ 56) ∨ (-(0x1715476 / 2 ^ 56) ≤ val y ∧ val y ≤ 0)) :
    PowFar (powR (val x) (val y)) := by
  rw [powR_eq_exp h0]
  obtain ⟨l1, l2⟩ := log_val_bounds hx h0
  have L := Real.log_two_lt_d9
  have L0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  apply powFar_exp
  · rcases hy with ⟨y0, y1⟩ | ⟨y0, y1⟩
    · have p1 := mul_le_mul_of_nonneg_right l1 y0
      have p3 := mul_le_mul_of_nonneg_left y1 L0.le
      have p4 := mul_le_mul_of_nonneg_right L.le (show (0 : ℝ) ≤ 0x13d46d6 / 2 ^ 56 by norm_num)
      norm_num at p4 ⊢
      linarith only [p1, p3, p4]
    · have p1 := mul_le_mul_of_nonpos_right l2 y1
      have p3 := mul_le_mul_of_nonneg_left y0 L0.le
      have p4 := mul_le_mul_of_nonneg_right L.le (show (0 : ℝ) ≤ 0x1715476 / 2 ^ 56 by norm_num)
      norm_num at p4 ⊢
      linarith only [p1, p3, p4]
  · rcases hy with ⟨y0, y1⟩ | ⟨y0, y1⟩
    · have p2 := mul_le_mul_of_nonneg_right l2 y0
      have p3 := mul_le_mul_of_nonneg_left y1 L0.le
      have p4 := mul_le_mul_of_nonneg_right L.le (show (0 : ℝ) ≤ 0x13d46d6 / 2 ^ 56 by norm_num)
      norm_num at p4 ⊢
      linarith only [p2, p3, p4]
    · have p2 := mul_le_mul_of_nonpos_right l1 y1
      have p3 := mul_le_mul_of_nonneg_left y0 L0.le
      have p4 := mul_le_mul_of_nonneg_right L.le (show (0 : ℝ) ≤ 0x1715476 / 2 ^ 56 by norm_num)
      norm_num at p4 ⊢
      linarith only [p2, p3, p4]

/-! ## Large `|y|` -/

/-- `log(1 - 2^-24)`, from the series. -/
private theorem log_one_sub_m24 : Real.log (1 - 1 / 2 ^ 24) ≤ -(1 / 2 ^ 24 + 1 / 2 ^ 49 - 1 / 2 ^ 71) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 2 ^ 24) (by norm_num) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 24)] at h
  have h' := (abs_le.1 h).2
  norm_num at h' ⊢
  linarith only [h']

/-- A positive finite binary32 other than `1`, through its word. -/
private theorem log_ne_one {x : Binary32} (hx : Fin32 x) (h0 : 0 < val x) (h1 : val x ≠ 1) :
    Real.log (val x) ≤ -(1 / 2 ^ 24 + 1 / 2 ^ 49 - 1 / 2 ^ 71) ∨
      1 / 2 ^ 23 / (1 + 1 / 2 ^ 23) ≤ Real.log (val x) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra h; have := (val_word_sign x hx).2.1 (by omega); linarith only [this, h0]
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt hw
  have ha : |val x| = val x := abs_of_pos h0
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) 0x3f800000 with h | h | h
  · left
    have hle := word_lt_le32 hx (c := 0x3f800000) (by norm_num) (by omega)
    have e : wordAbs32 (0x3f800000 - 1) = 1 - 1 / 2 ^ 24 := by unfold wordAbs32; norm_num
    rw [ha, e] at hle
    exact (Real.log_le_log h0 hle).trans log_one_sub_m24
  · exfalso; apply h1
    have := (word_cmp32 hx (c := 0x3f800000) (by norm_num)).2.1 (by omega)
    have e : wordAbs32 0x3f800000 = 1 := by unfold wordAbs32; norm_num
    rwa [ha, e] at this
  · right
    have hge : 1 + 1 / 2 ^ 23 ≤ val x := by
      have e : wordAbs32 0x3f800001 = 1 + 1 / 2 ^ 23 := by unfold wordAbs32; norm_num
      rcases (show ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800001 ∨
          0x3f800001 < ExecFloat.Binary.toNatBits x % 2 ^ 31 by omega) with h' | h'
      · have := (word_cmp32 hx (c := 0x3f800001) (by norm_num)).2.1 h'; rw [ha, e] at this
        exact this.ge
      · have := (word_cmp32 hx (c := 0x3f800001) (by norm_num)).2.2 h'; rw [ha, e] at this
        exact this.le
    have h2 := Real.one_sub_inv_le_log_of_pos (x := 1 + 1 / 2 ^ 23) (by norm_num)
    have h3 := Real.log_le_log (by norm_num) hge
    have e : (1 : ℝ) - (1 + 1 / 2 ^ 23)⁻¹ = 1 / 2 ^ 23 / (1 + 1 / 2 ^ 23) := by field_simp; ring
    rw [e] at h2
    exact h2.trans h3

/-- `x^y ≤ (1 - 2^-20)·2^-150` from `y·log x + 150·log 2 ≤ -2^-19`. -/
private theorem exp_le_uf {a : ℝ} (h : a + 150 * Real.log 2 ≤ -(1 / 2 ^ 19)) :
    Real.exp a ≤ (1 - 1 / 2 ^ 20) / 2 ^ 150 := by
  have e1 : Real.exp a * 2 ^ 150 = Real.exp (a + 150 * Real.log 2) := by
    rw [Real.exp_add, show (150 : ℝ) * Real.log 2 = ((150 : ℕ) : ℝ) * Real.log 2 by norm_num,
      exp_nat_log2]
  have e2 : Real.exp (a + 150 * Real.log 2) ≤ Real.exp (-(1 / 2 ^ 19)) := Real.exp_le_exp.2 h
  have e3 : Real.exp (-(1 / 2 ^ 19)) * Real.exp (1 / 2 ^ 19) = 1 := by
    rw [← Real.exp_add]; simp
  have e4 := Real.add_one_le_exp (1 / 2 ^ 19 : ℝ)
  have e5 : 0 ≤ Real.exp (-(1 / 2 ^ 19)) := (Real.exp_pos _).le
  have e6 : Real.exp (-(1 / 2 ^ 19)) * (1 / 2 ^ 19 + 1) ≤ 1 := by
    calc Real.exp (-(1 / 2 ^ 19)) * (1 / 2 ^ 19 + 1)
        ≤ Real.exp (-(1 / 2 ^ 19)) * Real.exp (1 / 2 ^ 19) := mul_le_mul_of_nonneg_left e4 e5
      _ = 1 := e3
  have e7 : Real.exp (-(1 / 2 ^ 19)) ≤ 1 - 1 / 2 ^ 20 := by
    by_contra hc; rw [not_le] at hc
    have : (1 - 1 / 2 ^ 20 : ℝ) * (1 / 2 ^ 19 + 1) < Real.exp (-(1 / 2 ^ 19)) * (1 / 2 ^ 19 + 1) :=
      mul_lt_mul_of_pos_right hc (by norm_num)
    have c : (1 : ℝ) ≤ (1 - 1 / 2 ^ 20) * (1 / 2 ^ 19 + 1) := by norm_num
    linarith only [this, c, e6]
  rw [le_div_iff₀ (by norm_num), e1]
  exact e2.trans e7

/-- `2^128 < x^y` from `128·log 2 < y·log x`. -/
private theorem exp_gt_128 {a : ℝ} (h : 128 * Real.log 2 < a) : (2 : ℝ) ^ 128 < Real.exp a := by
  rw [← exp_nat_log2]; push_cast; exact Real.exp_lt_exp.2 h

/-- `x^y < 2^-151` from `y·log x < -151·log 2`. -/
private theorem exp_lt_151 {a : ℝ} (h : a < -(151 * Real.log 2)) : Real.exp a < 1 / 2 ^ 151 := by
  rw [one_div, ← exp_nat_log2, ← Real.exp_neg]; push_cast; exact Real.exp_lt_exp.2 h

/-- **Large `|y|`**: with `2^-151 ≤ x^y ≤ 2^128`, `x^y` lies below `2^-150` by `2^-20`
relatively, or `x = 1`. -/
theorem powf_huge {x y : Binary32} (hx : Fin32 x) (h0 : 0 < val x)
    (hy : 0x19fe368 / 2 ^ 24 * 2 ^ 30 ≤ val y ∨ val y ≤ -(0x162e43 / 2 ^ 20 * 2 ^ 30))
    (hv1 : 1 / 2 ^ 151 ≤ powR (val x) (val y)) (hv2 : powR (val x) (val y) ≤ 2 ^ 128) :
    val x = 1 ∨ powR (val x) (val y) ≤ (1 - 1 / 2 ^ 20) / 2 ^ 150 := by
  by_cases h1 : val x = 1
  · exact .inl h1
  right
  rw [powR_eq_exp h0] at hv1 hv2 ⊢
  have L := Real.log_two_lt_d9
  have L0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases log_ne_one hx h0 h1 with hl | hl <;> rcases hy with hy | hy
  · -- `x < 1`, `y > 0`: below `2^-150`
    apply exp_le_uf
    have y0 : 0 ≤ val y := le_trans (by norm_num) hy
    have p1 := mul_le_mul_of_nonneg_right hl y0
    have p2 := mul_le_mul_of_nonpos_left hy (show -(1 / 2 ^ 24 + 1 / 2 ^ 49 - 1 / 2 ^ 71 : ℝ) ≤ 0 by norm_num)
    norm_num at p1 p2 ⊢
    linarith only [p1, p2, L]
  · -- `x < 1`, `y < 0`: above `2^128`
    exfalso
    have p1 := mul_le_mul_of_nonpos_right hl (le_trans hy (by norm_num))
    have p2 := mul_le_mul_of_nonpos_left hy (show -(1 / 2 ^ 24 + 1 / 2 ^ 49 - 1 / 2 ^ 71 : ℝ) ≤ 0 by norm_num)
    have := exp_gt_128 (a := Real.log (val x) * val y) (by norm_num at p1 p2 ⊢; linarith only [p1, p2, L])
    linarith only [this, hv2]
  · -- `x > 1`, `y > 0`: above `2^128`
    exfalso
    have y0 : 0 ≤ val y := le_trans (by norm_num) hy
    have p1 := mul_le_mul_of_nonneg_right hl y0
    have p2 := mul_le_mul_of_nonneg_left hy (show (0 : ℝ) ≤ 1 / 2 ^ 23 / (1 + 1 / 2 ^ 23) by norm_num)
    have := exp_gt_128 (a := Real.log (val x) * val y) (by norm_num at p1 p2 ⊢; linarith only [p1, p2, L])
    linarith only [this, hv2]
  · -- `x > 1`, `y < 0`: below `2^-151`
    exfalso
    have p1 := mul_le_mul_of_nonpos_right hl (le_trans hy (by norm_num))
    have p2 := mul_le_mul_of_nonneg_left hy (show (0 : ℝ) ≤ 1 / 2 ^ 23 / (1 + 1 / 2 ^ 23) by norm_num)
    have := exp_lt_151 (a := Real.log (val x) * val y) (by norm_num at p1 p2 ⊢; linarith only [p1, p2, L])
    linarith only [this, hv1]

private theorem powFar_huge {x y : Binary32} (hx : Fin32 x) (h0 : 0 < val x)
    (hy : 0x19fe368 / 2 ^ 24 * 2 ^ 30 ≤ val y ∨ val y ≤ -(0x162e43 / 2 ^ 20 * 2 ^ 30))
    (hv1 : 1 / 2 ^ 151 ≤ powR (val x) (val y)) (hv2 : powR (val x) (val y) ≤ 2 ^ 128) :
    PowFar (powR (val x) (val y)) := by
  rcases powf_huge hx h0 hy hv1 hv2 with h1 | h
  · rw [h1, powR, Real.one_rpow]; exact powFar_one (by norm_num) (by norm_num)
  · exact powFar_zero (by rw [powR_eq_exp h0]; exact (Real.exp_pos _).le) h

/-! ## Every `y` -/

private theorem wordAbs_ge {y : Binary32} (hy : Fin32 y) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : c ≤ ExecFloat.Binary.toNatBits y % 2 ^ 31) : wordAbs32 c ≤ |val y| := by
  rcases Nat.eq_or_lt_of_le h with h' | h'
  · exact ((word_cmp32 hy hc).2.1 h'.symm).ge
  · exact ((word_cmp32 hy hc).2.2 h').le

/-- **Outside the searched ranges**, `|y|` is tiny or huge. -/
theorem powf_unsearched {y : Binary32} (hy : Fin32 y)
    (hs : ¬ Mathri.TMD.powfSearched (ExecFloat.Binary.toNatBits y)) :
    ((0 ≤ val y ∧ val y ≤ 0x13d46d6 / 2 ^ 56) ∨ (-(0x1715476 / 2 ^ 56) ≤ val y ∧ val y ≤ 0)) ∨
      (0x19fe368 / 2 ^ 24 * 2 ^ 30 ≤ val y ∨ val y ≤ -(0x162e43 / 2 ^ 20 * 2 ^ 30)) := by
  unfold Mathri.TMD.powfSearched at hs
  have hw := bits32_lt y
  have hm := word_fin hy
  obtain ⟨sg0, sg1, -, -⟩ := val_word_sign y hy
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits y) (2 ^ 31) with hp | hn
  · have y0 := sg0 hp
    have hmod : ExecFloat.Binary.toNatBits y % 2 ^ 31 = ExecFloat.Binary.toNatBits y :=
      Nat.mod_eq_of_lt hp
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits y) 0x2f9ea36c with ht | hh
    · left; left
      refine ⟨y0, ?_⟩
      rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits y % 2 ^ 31) (2 ^ 23) with hz | hz
      · have := abs_val_lt_of_word32 hz
        rw [abs_of_nonneg y0] at this
        exact this.le.trans (by norm_num)
      · have := word_lt_le32 hy (c := 0x2f9ea36c) (by norm_num) (by omega)
        have e : wordAbs32 (0x2f9ea36c - 1) = 0x13d46d6 / 2 ^ 56 := by unfold wordAbs32; norm_num
        rwa [abs_of_nonneg y0, e] at this
    · right; left
      have := wordAbs_ge hy (c := 0x4ecff1b4) (by norm_num) (by omega)
      have e : wordAbs32 0x4ecff1b4 = 0x19fe368 / 2 ^ 24 * 2 ^ 30 := by unfold wordAbs32; norm_num
      rwa [abs_of_nonneg y0, e] at this
  · have y0 := sg1 hn
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits y) 0xafb8aa3c with ht | hh
    · left; right
      refine ⟨?_, y0⟩
      rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits y % 2 ^ 31) (2 ^ 23) with hz | hz
      · have := abs_val_lt_of_word32 hz
        rw [abs_of_nonpos y0] at this
        have c : (2 : ℝ) ^ (-126 : ℤ) ≤ 0x1715476 / 2 ^ 56 := by norm_num
        have := this.trans_le c
        linarith only [this]
      · have := word_lt_le32 hy (c := 0x2fb8aa3c) (by norm_num) (by omega)
        have e : wordAbs32 (0x2fb8aa3c - 1) = 0x1715476 / 2 ^ 56 := by unfold wordAbs32; norm_num
        rw [abs_of_nonpos y0, e] at this
        linarith only [this]
    · right; right
      have := wordAbs_ge hy (c := 0x4eb17219) (by norm_num) (by omega)
      have e : wordAbs32 0x4eb17219 = 0x162e432 / 2 ^ 24 * 2 ^ 30 := by unfold wordAbs32; norm_num
      rw [abs_of_nonpos y0, e] at this
      have c : (0x162e43 / 2 ^ 20 * 2 ^ 30 : ℝ) ≤ 0x162e432 / 2 ^ 24 * 2 ^ 30 := by norm_num
      linarith only [this, c]

/-- **`x^y` is far from every rounding boundary**, for positive finite `x` and finite `y` with
`2^-151 ≤ x^y ≤ 2^128`: by the axiom in the searched ranges, in closed form outside them. -/
theorem powf_far {x y : Binary32} (hx : Fin32 x) (h0 : 0 < val x) (hy : Fin32 y)
    (hv1 : 1 / 2 ^ 151 ≤ powR (val x) (val y)) (hv2 : powR (val x) (val y) ≤ 2 ^ 128) :
    PowFar (powR (val x) (val y)) := by
  by_cases hs : Mathri.TMD.powfSearched (ExecFloat.Binary.toNatBits y)
  · exact Mathri.TMD.powf_tmd x y hx h0 hy hs hv1 hv2
  rcases powf_unsearched hy hs with h | h
  · exact powFar_tiny hx h0 h
  · exact powFar_huge hx h0 h hv1 hv2

end Mathri.Pow
