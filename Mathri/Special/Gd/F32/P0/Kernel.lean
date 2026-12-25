/-
The kernels of `gdf` and `logcoshf` (`Mathri.Special.Gd.gdK`, `Mathri.Special.Gd.lcK`): within `2^-25` relatively of
`arctan(sinh a)` and `log(cosh a)`, `a = |x|`, for every finite `x ≠ 0` (`gdK_spec`, `lcK_spec`).
-/
module

public import Mathri.Special.Gd.F32.P0.Fn
import Mathri.Sinh.F32.AnyMode.Kernel
import Mathri.Asinh.F32.AnyMode.Lp
import Mathri.Asinh.F32.Kernel
import Mathri.Log2.F64.Inst
import Mathri.Log1p.Real
import Mathri.Atan.F32.AnyMode.Core
import Mathri.Atan.F32.AnyMode.Kernel
import Mathri.Atan.F32.Arc
import Mathri.Atan.F64.PnAtanKer
import Mathri.Atan.F64.SpecReal
import Mathri.Real.Atan
import Mathri.Real.Sinh
import Mathri.F64.ModeDiv
import Mathri.F64.Sign
import Mathri.F32.Cmp
import Mathri.F32.Dual
import Mathri.F32.Sign
import Mathri.Special.Ndtr.F64.Square
import Mathri.Exp.F32.Inst

@[expose] public section

namespace Mathri.Special.Gd

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

private theorem one_spec : Fin64 (f64w wOne) ∧ val (f64w wOne) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩
private theorem half_spec : Fin64 (f64w wHalf) ∧ val (f64w wHalf) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩
private theorem quart_spec : Fin64 (f64w wQuart) ∧ val (f64w wQuart) = 1 / 4 := by
  obtain ⟨f, v⟩ := of_decodes (w := wQuart) (q := 1 / 4) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩
private theorem ln2_spec : Fin64 (f64w wLn2) ∧ |val (f64w wLn2) - Real.log 2| ≤ 1 / 2 ^ 29 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLn2) (q := 6243314768165359 / 9007199254740992)
    (by decide +kernel)
  refine ⟨f, ?_⟩
  unfold f64w; rw [v]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  push_cast
  norm_num at h1 h2 ⊢
  exact abs_le.2 ⟨by linarith only [h2], by linarith only [h1]⟩
private theorem pi2_spec : Fin64 (f64w wPI2) ∧ |val (f64w wPI2) - Real.pi / 2| ≤ 1 / 2 ^ 50 := by
  obtain ⟨f, e⟩ := Mathri.Atan.wPI2_spec
  have := Real.pi_le_four
  exact ⟨f, e.trans (by linarith only [this])⟩

/-- The half-ulp and the least subnormal, as rationals. -/
private theorem err_num {y z : ℝ} (h : |y - z| ≤ 2 * u * |z| + 2 * η) (hz : 1 / 2 ^ 900 ≤ |z|) :
    |y - z| ≤ 1 / 2 ^ 51 * |z| := by
  have h1 : 2 * η ≤ 1 / 2 ^ 952 := by norm_num [η]
  have h2 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  rw [h2] at h
  have h3 : (1 : ℝ) / 2 ^ 952 = 1 / 2 ^ 52 * (1 / 2 ^ 900) := by norm_num
  have h4 := mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
  linarith only [h, h1, h3, h4]

/-- `|x|` in binary64. -/
theorem absK_spec {x : Binary32} (hx : F32.Fin32 x) :
    Fin64 (absK (wordOf x &&& 0x7fffffff#32)) ∧
      val (absK (wordOf x &&& 0x7fffffff#32)) = |F32.val x| := by
  obtain ⟨f, v, -⟩ := Mathri.Atan.ofWM_spec .nearest hx
  exact ⟨f, v⟩

/-- The least nonzero `|x|`. -/
private theorem abs_ge {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    1 / 2 ^ 149 ≤ |F32.val x| := by
  have := F32.min_le_abs_val hx h0
  rwa [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at this

theorem lt32 {x : Binary32} (hx : F32.Fin32 x)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42000000) : |F32.val x| < 32 := by
  have := (F32.word_cmp32 hx (c := 0x42000000) (by norm_num)).1 h
  rwa [show F32.wordAbs32 0x42000000 = 32 by unfold F32.wordAbs32; norm_num] at this

theorem ge32 {x : Binary32} (hx : F32.Fin32 x)
    (h : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42000000) : 32 ≤ |F32.val x| := by
  have hc := F32.word_cmp32 hx (c := 0x42000000) (by norm_num)
  rw [show F32.wordAbs32 0x42000000 = 32 by unfold F32.wordAbs32; norm_num] at hc
  rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x42000000 ∨
    0x42000000 < ExecFloat.Binary.toNatBits x % 2 ^ 31) with h | h
  · exact (hc.2.1 h).ge
  · exact (hc.2.2 h).le

/-- `sinh a`, relatively. -/
private theorem shK_spec {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (h : |F32.val x| < 32) :
    Fin64 (shK (wordOf x &&& 0x7fffffff#32)) ∧
      |val (shK (wordOf x &&& 0x7fffffff#32)) - Real.sinh (|F32.val x|)| ≤
        1 / 2 ^ 41 * Real.sinh (|F32.val x|) := by
  obtain ⟨f, e, -⟩ := Mathri.Sinh.sinhKerM_spec .nearest Mathri.Sinh.F32.Inst.inst
    Mathri.Exp.F32.Inst.poly63 hx (by linarith only [h, show (32 : ℝ) ≤ 11719932 / 131072 by norm_num]) h0
  exact ⟨f, e⟩

/-- `sinh a ≤ 2^63` below `32`. -/
private theorem sinh_le {a : ℝ} (h : a < 32) : Real.sinh a ≤ 2 ^ 63 := by
  have h1 : Real.sinh a ≤ Real.exp a := by
    rw [Real.sinh_eq]
    have p1 := Real.exp_pos a
    have p2 := Real.exp_pos (-a)
    linarith only [p1, p2]
  have h2 : Real.exp a ≤ Real.exp 1 ^ 32 := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith only [h])
  have h3 : Real.exp 1 ^ 32 ≤ (2.7182818286 : ℝ) ^ 32 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 32
  have h4 : (2.7182818286 : ℝ) ^ 32 ≤ 2 ^ 63 := by norm_num
  linarith only [h1, h2, h3, h4]

/-- A nonnegative value has no sign bit. -/
private theorem pos_word {y : Binary64} (fy : Fin64 y) (h : 0 < val y) :
    ExecFloat.Binary.toNatBits y % 2 ^ 63 = ExecFloat.Binary.toNatBits y ∧
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).toNat = ExecFloat.Binary.toNatBits y := by
  have h1 : ExecFloat.Binary.toNatBits y < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign y fy).2.1 (by omega); linarith only [this, h]
  exact ⟨Nat.mod_eq_of_lt h1, by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)⟩

/-! ## `gd` -/

/-- The first steps for `s ≤ 1`, on reals. -/
private theorem gd_small {σ s y : ℝ} (hσ : 1 / 2 ^ 12 ≤ σ) (hs : |s - σ| ≤ 1 / 2 ^ 41 * σ)
    (hs1 : s ≤ 1) (hy : |y - Real.arctan s| ≤ Real.arctan s / 2 ^ 50 + 1 / 2 ^ 48) :
    |y - Real.arctan σ| ≤ 1 / 2 ^ 25 * Real.arctan σ := by
  have hσ0 : 0 < σ := lt_of_lt_of_le (by norm_num) hσ
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have hs0 : 0 ≤ s := by norm_num at s1; linarith only [s1, hσ0]
  have hσ1 : σ ≤ 11 / 10 := by norm_num at s1; linarith only [s1, hs1]
  have hl := Mathri.Atan.sp64_atan_lip hs0 hσ0.le
  have hA := Mathri.Real.div_one_add_sq_le_arctan hσ0.le
  have h2 : σ * (4 / 10) ≤ σ / (1 + σ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h3 : σ ^ 2 ≤ (11 / 10) ^ 2 := pow_le_pow_left₀ hσ0.le hσ1 2
    have := mul_le_mul_of_nonneg_left h3 hσ0.le
    linarith only [this, hσ0]
  have hsa : Real.arctan s ≤ s := Real.arctan_le_self hs0
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  obtain ⟨l1, l2⟩ := abs_le.1 (hl.trans hs)
  norm_num at y1 y2 l1 l2 hσ ⊢
  exact abs_le.2 ⟨by linarith only [y1, l1, hA, h2, hσ, hsa, hs1, hσ0],
    by linarith only [y2, l2, hA, h2, hσ, hsa, hs1, hσ0]⟩

/-- `s > 1`. -/
private theorem gd_large {σ s q p z y : ℝ} (hs : |s - σ| ≤ 1 / 2 ^ 41 * σ) (hσ : 0 < σ)
    (hs1 : 1 ≤ s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : |q - 1 / s| ≤ 1 / 2 ^ 51 * |1 / s|)
    (hp : |p - Real.pi / 2| ≤ 1 / 2 ^ 50)
    (hz : |z - Real.arctan q| ≤ Real.arctan q / 2 ^ 50 + 1 / 2 ^ 48)
    (hy : |y - (p - z)| ≤ 1 / 2 ^ 51 * |p - z|) :
    |y - Real.arctan σ| ≤ 1 / 2 ^ 25 * Real.arctan σ := by
  have hs0 : 0 < s := by linarith only [hs1]
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have hσ9 : 9 / 10 ≤ σ := by norm_num at s2; linarith only [s2, hs1]
  have e1 : |1 / s - 1 / σ| ≤ 1 / 2 ^ 41 := by
    rw [div_sub_div _ _ hs0.ne' hσ.ne', abs_div, abs_of_pos (mul_pos hs0 hσ),
      div_le_iff₀ (mul_pos hs0 hσ), one_mul, mul_one, abs_sub_comm]
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_mul_of_one_le_left hσ.le hs1
  have hi1 : 1 / s ≤ 1 := by rw [div_le_one hs0]; exact hs1
  rw [abs_of_pos (show 0 < 1 / s by positivity)] at hq
  have hl := Mathri.Atan.sp64_atan_lip hq0 (show 0 ≤ 1 / σ by positivity)
  have e2 : |q - 1 / σ| ≤ 1 / 2 ^ 40 := by
    have := abs_sub_le q (1 / s) (1 / σ)
    norm_num at this hq e1 hi1 ⊢; linarith only [this, hq, e1, hi1]
  have hF : Real.arctan σ = Real.pi / 2 - Real.arctan (1 / σ) := by
    rw [one_div, Real.arctan_inv_of_pos hσ]; ring
  have hA := Mathri.Real.div_one_add_sq_le_arctan (show (0 : ℝ) ≤ 9 / 10 by norm_num)
  have hA2 := Real.arctan_strictMono.monotone hσ9
  have hqa : Real.arctan q ≤ q := Real.arctan_le_self hq0
  have hqa0 : 0 ≤ Real.arctan q := Real.arctan_nonneg.2 hq0
  have hp4 := Real.pi_le_four
  have hp3 := Real.pi_gt_three
  obtain ⟨l1, l2⟩ := abs_le.1 (hl.trans e2)
  generalize Real.arctan (1 / σ) = A at l1 l2 hF
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have hpz : |p - z| ≤ 3 := by
    norm_num at p1 p2 z1 z2
    exact abs_le.2 ⟨by linarith only [p1, z2, hqa, hq1, hp3], by linarith only [p2, z1, hqa, hq1, hqa0, hp4]⟩
  obtain ⟨y1, y2⟩ := abs_le.1 (hy.trans (mul_le_mul_of_nonneg_left hpz (by positivity)))
  norm_num at y1 y2 l1 l2 p1 p2 z1 z2 hA ⊢
  exact abs_le.2 ⟨by linarith only [y1, l1, l2, p1, z1, z2, hF, hA, hA2, hqa, hq1],
    by linarith only [y2, l1, l2, p2, z1, z2, hF, hA, hA2, hqa, hq1]⟩

/-- `sinh a ≤ a + a³/5` for `0 ≤ a ≤ 2^-12`. -/
theorem sinh_le_tiny {a : ℝ} (h0 : 0 ≤ a) (h : a ≤ 1 / 2 ^ 12) : Real.sinh a ≤ a + a ^ 3 / 5 := by
  have h2 : a ^ 2 ≤ (1 / 2 ^ 12) ^ 2 := pow_le_pow_left₀ h0 h 2
  have h1 : a ≤ 1 := h.trans (by norm_num)
  have t := (abs_le.1 (Mathri.Real.sinh_taylor9 h0 h1)).2
  have p3 : 0 ≤ a ^ 3 := by positivity
  have p5 : a ^ 5 ≤ a ^ 3 * (1 / 2 ^ 12) ^ 2 := by
    rw [show a ^ 5 = a ^ 3 * a ^ 2 by ring]; exact mul_le_mul_of_nonneg_left h2 p3
  have q : ∀ n, 5 ≤ n → a ^ n ≤ a ^ 5 := fun n hn => pow_le_pow_of_le_one h0 h1 hn
  have q7 := q 7 (by norm_num)
  have q9 := q 9 (by norm_num)
  have q11 := q 11 (by norm_num)
  norm_num at t p5 ⊢
  linarith only [t, p3, p5, q7, q9, q11]

/-- `a ≤ 2^-12`. -/
private theorem gd_tiny {a : ℝ} (h0 : 0 < a) (h : a ≤ 1 / 2 ^ 12) :
    |a - Real.arctan (Real.sinh a)| ≤ 1 / 2 ^ 25 * Real.arctan (Real.sinh a) := by
  have h2 : a ^ 2 ≤ (1 / 2 ^ 12) ^ 2 := pow_le_pow_left₀ h0.le h 2
  have h3 := mul_le_mul_of_nonneg_left h2 h0.le
  have hs := Real.self_le_sinh_iff.2 h0.le
  have h4 := Mathri.Atan.pn_arctan_ge h0.le
  have h5 := Real.arctan_strictMono.monotone hs
  have h6 : Real.arctan (Real.sinh a) ≤ Real.sinh a := Real.arctan_le_self (h0.le.trans hs)
  have h7 := sinh_le_tiny h0.le h
  have e : a ^ 3 = a * a ^ 2 := by ring
  rw [e] at h4 h7
  norm_num at h3 ⊢
  exact abs_le.2 ⟨by linarith only [h6, h7, h3, h4, h5, h0], by linarith only [h4, h5, h3, h0]⟩

/-- `a ≥ 32`. -/
private theorem gd_big {a p : ℝ} (h : 32 ≤ a) (hp : |p - Real.pi / 2| ≤ 1 / 2 ^ 50) :
    |p - Real.arctan (Real.sinh a)| ≤ 1 / 2 ^ 25 * Real.arctan (Real.sinh a) := by
  have h1 : (2 : ℝ) ^ 40 ≤ Real.sinh a := by
    have h2 : Real.exp 1 ^ 32 ≤ Real.exp a := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith only [h])
    have h3 : (2.7 : ℝ) ^ 32 ≤ Real.exp 1 ^ 32 :=
      pow_le_pow_left₀ (by norm_num) (by have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith only [this]) 32
    have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h])
    rw [Real.sinh_eq]
    have h5 : (2 : ℝ) * 2 ^ 40 + 1 ≤ 2.7 ^ 32 := by norm_num
    linarith only [h2, h3, h4, h5]
  have hσ : 0 < Real.sinh a := lt_of_lt_of_le (by positivity) h1
  have hF : Real.arctan (Real.sinh a) = Real.pi / 2 - Real.arctan (1 / Real.sinh a) := by
    rw [one_div, Real.arctan_inv_of_pos hσ]; ring
  have h5 : 1 / Real.sinh a ≤ 1 / 2 ^ 40 := one_div_le_one_div_of_le (by positivity) h1
  have h6 : 0 ≤ 1 / Real.sinh a := by positivity
  have h7 := Real.arctan_le_self h6
  have h8 := Real.arctan_nonneg.2 h6
  have hp3 := Real.pi_gt_three
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  rw [hF]
  generalize Real.arctan (1 / Real.sinh a) = A at h7 h8 ⊢
  generalize 1 / Real.sinh a = B at h5 h7
  norm_num at p1 p2 h5 h8 ⊢
  exact abs_le.2 ⟨by linarith only [p1, h7, h8, h5, hp3], by linarith only [p2, h7, h8, h5, hp3]⟩

/-- **The kernel of `gdf`.** -/
theorem gdK_spec {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    Fin64 (gdK (wordOf x &&& 0x7fffffff#32)) ∧
      |val (gdK (wordOf x &&& 0x7fffffff#32)) - Real.arctan (Real.sinh (|F32.val x|))| ≤
        1 / 2 ^ 25 * Real.arctan (Real.sinh (|F32.val x|)) := by
  have ha0 := abs_pos.2 h0
  unfold gdK
  rw [F32.ax_toNat, show (0x39800001#32).toNat = 0x39800001 from rfl,
    show (0x42000000#32).toNat = 0x42000000 from rfl,
    show (0x3ff0000000000001#64).toNat = 0x3ff0000000000001 from rfl]
  have hc := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
  rw [show F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 by unfold F32.wordAbs32; norm_num] at hc
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800001
  · rw [ite_eq_left h1]
    obtain ⟨f, v⟩ := absK_spec hx
    have : |F32.val x| ≤ 1 / 2 ^ 12 := by
      rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 ∨
        ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x39800000) with h | h
      · exact (hc.1 h).le
      · exact (hc.2.1 h).le
    exact ⟨f, by rw [v]; exact gd_tiny ha0 this⟩
  rw [ite_eq_right h1]
  have h12 : 1 / 2 ^ 12 ≤ |F32.val x| := (hc.2.2 (by omega)).le
  by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42000000
  · rw [ite_eq_left h2]
    have hlt := lt32 hx h2
    obtain ⟨sf, se⟩ := shK_spec hx h0 hlt
    have hσa := Real.self_le_sinh_iff.2 ha0.le
    have hσ : 1 / 2 ^ 12 ≤ Real.sinh (|F32.val x|) := h12.trans hσa
    have hσ0 : 0 < Real.sinh (|F32.val x|) := lt_of_lt_of_le (by norm_num) hσ
    set s := shK (wordOf x &&& 0x7fffffff#32)
    have hs0 : 0 < val s := by
      have := (abs_le.1 se).1; norm_num at this; linarith only [this, hσ0]
    obtain ⟨w1, w2⟩ := pos_word sf hs0
    have hcs := word_cmp sf (c := 0x3ff0000000000000) (by norm_num)
    rw [show wordAbs 0x3ff0000000000000 = 1 by unfold wordAbs; norm_num, w1, abs_of_pos hs0] at hcs
    rw [w2]
    by_cases h3 : ExecFloat.Binary.toNatBits s < 0x3ff0000000000001
    · rw [ite_eq_left h3]
      have hs1 : val s ≤ 1 := by
        rcases (by omega : ExecFloat.Binary.toNatBits s < 0x3ff0000000000000 ∨
          ExecFloat.Binary.toNatBits s = 0x3ff0000000000000) with h | h
        · exact (hcs.1 h).le
        · exact (hcs.2.1 h).le
      obtain ⟨kf, ke⟩ := Mathri.Atan.atKM_spec .nearest Mathri.Atan.F32.Data.inst sf hs0.le hs1
      exact ⟨kf, gd_small hσ se hs1 ke⟩
    · rw [ite_eq_right h3]
      have hs1 : 1 ≤ val s := (hcs.2.2 (by omega)).le
      obtain ⟨of', ov⟩ := one_spec
      obtain ⟨pf, pe⟩ := pi2_spec
      have hsb : val s ≤ 2 ^ 64 := by
        have := (abs_le.1 se).2; have h5 := sinh_le hlt
        norm_num at this h5 ⊢; linarith only [this, h5]
      have hi1 : 1 / val s ≤ 1 := by rw [div_le_one hs0]; exact hs1
      have hi2 : 1 / 2 ^ 64 ≤ 1 / val s := one_div_le_one_div_of_le hs0 hsb
      have hqr : |val (f64w wOne) / val s| ≤ 2 ^ (1023 : ℤ) := by
        rw [ov, abs_of_pos (by positivity)]; exact hi1.trans (by norm_num)
      obtain ⟨qf, qe⟩ := divM_err .nearest of' sf hs0.ne' hqr
      have qn := divM_nonneg .nearest of' sf (by rw [ov]; norm_num) hs0 hqr
      have q1 : val (div64M .nearest (f64w wOne) s) ≤ 1 := by
        obtain ⟨-, v⟩ := divM_spec .nearest of' sf hs0.ne' hqr
        rw [ov] at v
        have := Model.roundAt_mono fmt hi1 .nearest
        have g1 : OnGrid (1 : ℝ) := by have := Mathri.F64.onGrid_val of'; rwa [ov] at this
        rw [roundAtM_of_onGrid .nearest g1] at this
        rw [show val (div64M .nearest (f64w wOne) s) = _ from v]; exact this
      rw [ov] at qe
      obtain ⟨kf, ke⟩ := Mathri.Atan.atKM_spec .nearest Mathri.Atan.F32.Data.inst qf qn q1
      change Fin64 (atK (div64M .nearest (f64w wOne) s)) at kf
      change |val (atK (div64M .nearest (f64w wOne) s)) - _| ≤ _ at ke
      have ka : Real.arctan (val (div64M .nearest (f64w wOne) s)) ≤ 1 :=
        (Real.arctan_le_self qn).trans q1
      have ka0 := Real.arctan_nonneg.2 qn
      obtain ⟨k1, k2⟩ := abs_le.1 ke
      obtain ⟨p1, p2⟩ := abs_le.1 pe
      have hp4 := Real.pi_le_four
      have hp3 := Real.pi_gt_three
      norm_num at k1 k2 p1 p2
      have hb1 : 1 / 4 ≤ val (f64w wPI2) - val (atK (div64M .nearest (f64w wOne) s)) := by
        norm_num; linarith only [k2, p1, ka, hp3]
      have hb2 : val (f64w wPI2) - val (atK (div64M .nearest (f64w wOne) s)) ≤ 4 := by
        norm_num; linarith only [k1, p2, ka0, ka, hp4]
      obtain ⟨rf, re⟩ := subM_err .nearest pf kf (by
        rw [abs_of_nonneg (le_trans (by norm_num) hb1)]; exact hb2.trans (by norm_num))
      refine ⟨rf, gd_large se hσ0 hs1 qn q1 (err_num qe ?_) pe ke (err_num re ?_)⟩
      · rw [abs_of_pos (by positivity)]; exact le_trans (by norm_num) hi2
      · rw [abs_of_nonneg (le_trans (by norm_num) hb1)]; exact le_trans (by norm_num) hb1
  · rw [ite_eq_right h2]
    obtain ⟨pf, pe⟩ := pi2_spec
    exact ⟨pf, gd_big (ge32 hx h2) pe⟩

/-! ## `logcosh` -/

/-- `log(1 + u)` under a relative change of `u`. -/
private theorem log1p_rel {u v δ : ℝ} (hu : 0 < u) (hδ : δ ≤ 1 / 4) (h : |v - u| ≤ δ * u) :
    |Real.log (1 + v) - Real.log (1 + u)| ≤ 2 * δ * Real.log (1 + u) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hδ0 : 0 ≤ δ := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) hu
    linarith only [this, h1, h2]
  have hδu : δ * u ≤ 1 / 4 * u := mul_le_mul_of_nonneg_right hδ hu.le
  have hv : 3 / 4 * u ≤ v := by linarith only [h1, hδu]
  have pu : 0 < 1 + u := by linarith only [hu]
  have pv : 0 < 1 + v := by linarith only [hu, hv]
  have hL : u / (1 + u) ≤ Real.log (1 + u) := by
    have := Real.one_sub_inv_le_log_of_pos pu
    rwa [show 1 - (1 + u)⁻¹ = u / (1 + u) by field_simp; ring] at this
  have hd0 : 0 ≤ δ * (u / (1 + u)) := by positivity
  have key : δ * (u / (1 + u)) ≤ δ * Real.log (1 + u) := mul_le_mul_of_nonneg_left hL hδ0
  have e : Real.log (1 + v) - Real.log (1 + u) = Real.log ((1 + v) / (1 + u)) :=
    (Real.log_div pv.ne' pu.ne').symm
  have up := Real.log_le_sub_one_of_pos (show 0 < (1 + v) / (1 + u) by positivity)
  have lo := Real.one_sub_inv_le_log_of_pos (show 0 < (1 + v) / (1 + u) by positivity)
  rw [e, abs_le]
  constructor
  · have h3 : -(2 * (δ * (u / (1 + u)))) ≤ 1 - ((1 + v) / (1 + u))⁻¹ := by
      rw [inv_div, show 1 - (1 + u) / (1 + v) = (v - u) / (1 + v) by field_simp; ring,
        le_div_iff₀ pv,
        show -(2 * (δ * (u / (1 + u)))) * (1 + v) = -(δ * u) * (2 * (1 + v) / (1 + u)) by
          field_simp]
      have h4 : 1 ≤ 2 * (1 + v) / (1 + u) := by
        rw [le_div_iff₀ pu]; linarith only [hv, hu]
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hδ0 hu.le)
      linarith only [h5, h1]
    linarith only [h3, lo, key]
  · have h3 : (1 + v) / (1 + u) - 1 ≤ δ * (u / (1 + u)) := by
      rw [show (1 + v) / (1 + u) - 1 = (v - u) / (1 + u) by field_simp; ring,
        show δ * (u / (1 + u)) = δ * u / (1 + u) by ring]
      exact div_le_div_of_nonneg_right h2 pu.le
    linarith only [h3, up, key, hd0]

/-- `s·s` against `sinh² a`. -/
private theorem sq_rel {σ s w : ℝ} (hσ : 1 / 2 ^ 149 ≤ σ) (hs : |s - σ| ≤ 1 / 2 ^ 41 * σ)
    (hw : |w - s * s| ≤ 1 / 2 ^ 51 * |s * s|) : |w - σ ^ 2| ≤ 1 / 2 ^ 38 * σ ^ 2 := by
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have hs0 : 0 ≤ s := by norm_num at s1; linarith only [s1, hσ0]
  have hd : |s * s - σ ^ 2| ≤ 1 / 2 ^ 41 * σ * (3 * σ) := by
    rw [show s * s - σ ^ 2 = (s - σ) * (s + σ) by ring, abs_mul]
    refine mul_le_mul hs ?_ (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (by linarith only [hs0, hσ0])]
    norm_num at s2; linarith only [s2, hσ0]
  rw [abs_of_nonneg (mul_self_nonneg s)] at hw
  have h2 : 0 ≤ σ ^ 2 := sq_nonneg σ
  rw [show 1 / 2 ^ 41 * σ * (3 * σ) = 3 / 2 ^ 41 * σ ^ 2 by ring] at hd
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  norm_num at d1 d2 w1 w2 ⊢
  exact abs_le.2 ⟨by linarith only [d1, d2, w1, w2, h2], by linarith only [d1, d2, w1, w2, h2]⟩

/-- `log(cosh a) = log(1 + sinh² a)/2`. -/
private theorem logcosh_eq (a : ℝ) : Real.log (Real.cosh a) = Real.log (1 + Real.sinh a ^ 2) / 2 := by
  rw [show 1 + Real.sinh a ^ 2 = Real.cosh a ^ 2 by rw [Real.cosh_sq]; ring, Real.log_pow]
  push_cast; ring

/-- The steps for `u ≥ 2^-13`. -/
private theorem lc_main {U w l y L : ℝ} (hU : 0 < U) (hw : |w - U| ≤ 1 / 2 ^ 38 * U)
    (hw0 : 1 / 2 ^ 13 ≤ w) (hl : |l - Real.log (1 + w)| ≤ Real.log (1 + w) / 2 ^ 30)
    (hy : |y - l * (1 / 2)| ≤ 1 / 2 ^ 51 * |l * (1 / 2)|) (hL : L = Real.log (1 + U) / 2) :
    |y - L| ≤ 1 / 2 ^ 25 * L := by
  have h := log1p_rel hU (by norm_num : (1 : ℝ) / 2 ^ 38 ≤ 1 / 4) hw
  have hU0 : 0 ≤ Real.log (1 + U) := Real.log_nonneg (by linarith only [hU])
  have hW0 : 0 ≤ Real.log (1 + w) := Real.log_nonneg (by linarith only [hw0, show (0:ℝ) < 1 / 2 ^ 13 by positivity])
  have hl0 : 0 ≤ l := by
    have := (abs_le.1 hl).1; norm_num at this; linarith only [this, hW0]
  rw [abs_of_nonneg (show 0 ≤ l * (1 / 2) by linarith only [hl0])] at hy
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  rw [hL]
  norm_num at h1 h2 l1 l2 y1 y2 ⊢
  exact abs_le.2 ⟨by linarith only [h1, h2, l1, l2, y1, y2, hU0],
    by linarith only [h1, h2, l1, l2, y1, y2, hU0]⟩

/-- The steps for `u < 2^-13`. -/
private theorem lc_small {U w q r y L : ℝ} (hU : 0 < U) (hw : |w - U| ≤ 1 / 2 ^ 38 * U)
    (hw0 : 0 < w) (hw1 : w ≤ 1 / 2 ^ 13) (hq : |q - w * (1 / 4)| ≤ 1 / 2 ^ 51 * |w * (1 / 4)|)
    (hr : |r - (1 / 2 - q)| ≤ 1 / 2 ^ 51 * |1 / 2 - q|)
    (hy : |y - w * r| ≤ 1 / 2 ^ 51 * |w * r|) (hL : L = Real.log (1 + U) / 2) :
    |y - L| ≤ 1 / 2 ^ 25 * L := by
  have h := log1p_rel hU (by norm_num : (1 : ℝ) / 2 ^ 38 ≤ 1 / 4) hw
  have hs := Mathri.Log1p.log1p_ser (x := w) (by
    rw [abs_of_pos hw0]; exact hw1.trans (by norm_num))
  rw [abs_of_pos hw0] at hs
  have hU0 : 0 ≤ Real.log (1 + U) := Real.log_nonneg (by linarith only [hU])
  rw [abs_of_pos (show 0 < w * (1 / 4) by positivity)] at hq
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have hq1 : |1 / 2 - q| ≤ 1 := by
    norm_num at q1 q2 hw1 ⊢
    exact abs_le.2 ⟨by linarith only [q2, hw1, hw0], by linarith only [q1, hw1, hw0]⟩
  have hr' := hr.trans (mul_le_mul_of_nonneg_left hq1 (by positivity))
  -- `r` against `1/2 - w/4`
  have hr2 : |r - (1 / 2 - w / 4)| ≤ 1 / 2 ^ 50 := by
    obtain ⟨r1, r2⟩ := abs_le.1 hr'
    norm_num at q1 q2 r1 r2 hw1 ⊢
    exact abs_le.2 ⟨by linarith only [q1, q2, r1, r2, hw1, hw0], by linarith only [q1, q2, r1, r2, hw1, hw0]⟩
  have hwr : |w * r - (w / 2 - w ^ 2 / 4)| ≤ w * (1 / 2 ^ 50) := by
    rw [show w * r - (w / 2 - w ^ 2 / 4) = w * (r - (1 / 2 - w / 4)) by ring, abs_mul,
      abs_of_pos hw0]
    exact mul_le_mul_of_nonneg_left hr2 hw0.le
  have hw2 : w ^ 2 ≤ w * (1 / 2 ^ 13) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hw1 hw0.le
  have hw20 : 0 ≤ w ^ 2 := sq_nonneg w
  have hw3 : w ^ 3 ≤ w * (1 / 2 ^ 26) := by
    rw [show w ^ 3 = w * w ^ 2 by ring]
    refine mul_le_mul_of_nonneg_left ?_ hw0.le
    exact (pow_le_pow_left₀ hw0.le hw1 2).trans (by norm_num)
  have hw30 : 0 ≤ w ^ 3 := by positivity
  have hw4 : w ^ 4 ≤ w * (1 / 2 ^ 39) := by
    rw [show w ^ 4 = w * w ^ 3 by ring]
    refine mul_le_mul_of_nonneg_left ?_ hw0.le
    exact (pow_le_pow_left₀ hw0.le hw1 3).trans (by norm_num)
  obtain ⟨m1, m2⟩ := abs_le.1 hwr
  have hwrb : |w * r| ≤ w := by
    norm_num at m1 m2 hw2
    exact abs_le.2 ⟨by linarith only [m1, hw2, hw0], by linarith only [m2, hw20, hw0]⟩
  obtain ⟨y1, y2⟩ := abs_le.1 (hy.trans (mul_le_mul_of_nonneg_left hwrb (by positivity)))
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  rw [hL]
  norm_num at h1 h2 s1 s2 y1 y2 m1 m2 hw2 hw3 hw4 ⊢
  exact abs_le.2 ⟨by linarith only [h1, h2, s1, s2, y1, y2, m1, m2, hw2, hw3, hw4, hw20, hw30, hw0, hU0],
    by linarith only [h1, h2, s1, s2, y1, y2, m1, m2, hw2, hw3, hw4, hw20, hw30, hw0, hU0]⟩

/-- `a ≥ 32`: `log(cosh a)` is `a - log 2` within `2^-24`. -/
private theorem lc_big {a : ℝ} (h : 32 ≤ a) :
    a - Real.log 2 ≤ Real.log (Real.cosh a) ∧
      Real.log (Real.cosh a) ≤ a - Real.log 2 + 1 / 2 ^ 24 := by
  have pa := Real.exp_pos a
  have pn := Real.exp_pos (-a)
  have hc : Real.cosh a = Real.exp a / 2 * (1 + Real.exp (-a) * Real.exp (-a)) := by
    have : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    rw [Real.cosh_eq, mul_add, mul_one,
      show Real.exp a / 2 * (Real.exp (-a) * Real.exp (-a)) =
        Real.exp a * Real.exp (-a) * Real.exp (-a) / 2 by ring, this]
    ring
  have h1 : Real.exp (-a) ≤ 1 / 2 ^ 12 := by
    have h2 := Real.add_one_le_exp (a / 4)
    have h3 : (9 : ℝ) ^ 4 ≤ Real.exp (a / 4) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [h2, h]) 4
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (a / 4) = a by push_cast; ring] at h3
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (le_trans (by norm_num) h3)
  have h2 : Real.exp (-a) * Real.exp (-a) ≤ 1 / 2 ^ 12 * (1 / 2 ^ 12) :=
    mul_le_mul h1 h1 pn.le (by positivity)
  have p2 : 0 < Real.exp (-a) * Real.exp (-a) := by positivity
  have hl : Real.log (Real.cosh a) =
      a - Real.log 2 + Real.log (1 + Real.exp (-a) * Real.exp (-a)) := by
    rw [hc, Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by norm_num),
      Real.log_exp]
  have l1 := Real.log_nonneg (show 1 ≤ 1 + Real.exp (-a) * Real.exp (-a) by linarith only [p2])
  have l2 := Real.log_le_sub_one_of_pos
    (show 0 < 1 + Real.exp (-a) * Real.exp (-a) by linarith only [p2])
  norm_num at h2
  rw [hl]
  norm_num at l2 ⊢
  exact ⟨l1, by linarith only [l2, h2]⟩

/-- **The kernel of `logcoshf`.** -/
theorem lcK_spec {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    Fin64 (lcK (wordOf x &&& 0x7fffffff#32)) ∧
      |val (lcK (wordOf x &&& 0x7fffffff#32)) - Real.log (Real.cosh |F32.val x|)| ≤
        1 / 2 ^ 25 * Real.log (Real.cosh |F32.val x|) := by
  have ha0 := abs_pos.2 h0
  have hhu : ∀ {z : ℝ}, 1 / 2 ^ 900 ≤ z → 1 / 2 ^ 900 ≤ |z| := fun h => h.trans (le_abs_self _)
  unfold lcK
  rw [F32.ax_toNat, show (0x42000000#32).toNat = 0x42000000 from rfl,
    show (0x3f20000000000000#64).toNat = 0x3f20000000000000 from rfl]
  by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42000000
  · rw [ite_eq_left h2]
    have hlt := lt32 hx h2
    obtain ⟨sf, se⟩ := shK_spec hx h0 hlt
    have hσ : 1 / 2 ^ 149 ≤ Real.sinh (|F32.val x|) :=
      (abs_ge hx h0).trans (Real.self_le_sinh_iff.2 ha0.le)
    have hσ0 : 0 < Real.sinh (|F32.val x|) := lt_of_lt_of_le (by positivity) hσ
    have hσ1 := sinh_le hlt
    have hL := logcosh_eq |F32.val x|
    set σ := Real.sinh (|F32.val x|)
    set s := shK (wordOf x &&& 0x7fffffff#32)
    obtain ⟨s1, s2⟩ := abs_le.1 se
    have hslo : 1 / 2 ^ 150 ≤ val s := by norm_num at s1 hσ ⊢; linarith only [s1, hσ]
    have hshi : val s ≤ 2 ^ 64 := by norm_num at s2 hσ1 ⊢; linarith only [s2, hσ1]
    have hs0 : 0 < val s := lt_of_lt_of_le (by positivity) hslo
    have hss : 1 / 2 ^ 300 ≤ val s * val s :=
      le_trans (by norm_num) (mul_le_mul hslo hslo (by positivity) hs0.le)
    have hss1 : val s * val s ≤ 2 ^ 128 :=
      (mul_le_mul hshi hshi hs0.le (by positivity)).trans (by norm_num)
    obtain ⟨wf, we⟩ := mulM_err .nearest sf sf (by
      rw [abs_of_pos (mul_pos hs0 hs0)]; exact hss1.trans (by norm_num))
    replace we := err_num we (hhu (le_trans (by norm_num) hss))
    change Fin64 (mul64M .nearest s s) at wf
    change |val (mul64M .nearest s s) - _| ≤ _ at we
    set w := mul64M .nearest s s
    have hr := sq_rel hσ se we
    rw [abs_of_pos (mul_pos hs0 hs0)] at we
    obtain ⟨w1, w2⟩ := abs_le.1 we
    have hwlo : 1 / 2 ^ 301 ≤ val w := by norm_num at w1 hss ⊢; linarith only [w1, hss]
    have hwhi : val w ≤ 2 ^ 130 := by norm_num at w2 hss1 ⊢; linarith only [w2, hss1, hss]
    have hw0 : 0 < val w := lt_of_lt_of_le (by positivity) hwlo
    have hU : 0 < σ ^ 2 := by positivity
    obtain ⟨e1, e2⟩ := pos_word wf hw0
    have hwa : wordAbs 0x3f20000000000000 = 1 / 2 ^ 13 := by unfold wordAbs; norm_num
    obtain ⟨hf, hv⟩ := half_spec
    rw [e2]
    by_cases h3 : ExecFloat.Binary.toNatBits w < 0x3f20000000000000
    · rw [ite_eq_left h3]
      have hw1 := (Mathri.Special.Ndtr.mag_lt wf hw0.le (by norm_num) hwa (by rw [e1]; exact h3)).le
      obtain ⟨qf, qv⟩ := quart_spec
      obtain ⟨f1, d1⟩ := mulM_err .nearest wf qf (by
        rw [qv, abs_of_pos (by positivity)]; norm_num at hw1 ⊢; linarith only [hw1])
      rw [qv] at d1
      replace d1 := err_num d1 (hhu (by norm_num at hwlo ⊢; linarith only [hwlo]))
      change |val (mul64M .nearest w (f64w wQuart)) - _| ≤ _ at d1
      change Fin64 (mul64M .nearest w (f64w wQuart)) at f1
      set q := mul64M .nearest w (f64w wQuart)
      have d1' := d1
      rw [abs_of_pos (show 0 < val w * (1 / 4) by positivity)] at d1'
      obtain ⟨q1, q2⟩ := abs_le.1 d1'
      have hq0 : 0 ≤ val q := by norm_num at q1; linarith only [q1, hw0]
      have hq1 : val q ≤ 1 / 4 := by norm_num at q2 hw1; linarith only [q2, hw1, hw0]
      obtain ⟨f2, d2⟩ := subM_err .nearest hf f1 (by
        rw [hv, abs_of_nonneg (by linarith only [hq1])]
        exact le_trans (by linarith only [hq0] : _ ≤ (1 : ℝ)) (by norm_num))
      rw [hv] at d2
      replace d2 := err_num d2 (hhu (le_trans (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 4)
        (by linarith only [hq1])))
      change |val (sub64M .nearest (f64w wHalf) q) - _| ≤ _ at d2
      change Fin64 (sub64M .nearest (f64w wHalf) q) at f2
      set r := sub64M .nearest (f64w wHalf) q
      have d2' := d2
      rw [abs_of_pos (show 0 < 1 / 2 - val q by linarith only [hq1])] at d2'
      obtain ⟨r1, r2⟩ := abs_le.1 d2'
      have hr0 : 1 / 8 ≤ val r := by norm_num at r1; linarith only [r1, hq1, hq0]
      have hr1 : val r ≤ 1 := by norm_num at r2; linarith only [r2, hq1, hq0]
      have hwr : 1 / 2 ^ 301 * (1 / 8) ≤ val w * val r :=
        mul_le_mul hwlo hr0 (by norm_num) hw0.le
      have hwr1 : val w * val r ≤ 2 ^ 130 * 1 :=
        mul_le_mul hwhi hr1 (by linarith only [hr0]) (by positivity)
      obtain ⟨f3, d3⟩ := mulM_err .nearest wf f2 (by
        rw [abs_of_pos (lt_of_lt_of_le (by positivity) hwr)]; exact hwr1.trans (by norm_num))
      replace d3 := err_num d3 (hhu (le_trans (by norm_num) hwr))
      exact ⟨f3, lc_small hU hr hw0 hw1 d1 d2 d3 hL⟩
    · rw [ite_eq_right h3]
      have hw1 := Mathri.Special.Ndtr.le_mag wf hw0.le (by norm_num) hwa (by rw [e1]; omega)
      obtain ⟨lf, le'⟩ := Mathri.Asinh.lpM_spec .nearest Mathri.Log2.F64.Inst.inst
        Mathri.Log2.F64.Inst.pinst wf hw1 hwhi
      change Fin64 (lpK w) at lf
      change |val (lpK w) - _| ≤ _ at le'
      have hl1 := Mathri.Asinh.log1p_ge14 hw1
      have hl2 : Real.log (1 + val w) ≤ 2 ^ 130 := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + val w by linarith only [hw0])
        linarith only [this, hwhi]
      obtain ⟨l1, l2⟩ := abs_le.1 le'
      have hb1 : 1 / 2 ^ 15 ≤ val (lpK w) := by norm_num at l1 hl1 ⊢; linarith only [l1, hl1]
      have hb2 : val (lpK w) ≤ 2 ^ 131 := by norm_num at l2 hl2 ⊢; linarith only [l2, hl2]
      have hb0 : 0 < val (lpK w) := lt_of_lt_of_le (by positivity) hb1
      obtain ⟨f3, d3⟩ := mulM_err .nearest lf hf (by
        rw [hv, abs_of_pos (by positivity)]
        exact le_trans (by linarith only [hb2, hb0] : _ ≤ (2 : ℝ) ^ 131) (by norm_num))
      rw [hv] at d3
      replace d3 := err_num d3 (hhu (le_trans (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 15 * (1 / 2))
        (by linarith only [hb1])))
      exact ⟨f3, lc_main hU hr hw1 le' d3 hL⟩
  · rw [ite_eq_right h2]
    have h32 := ge32 hx h2
    obtain ⟨af, av⟩ := absK_spec hx
    obtain ⟨lf, le'⟩ := ln2_spec
    have hmax : |F32.val x| ≤ 2 ^ 128 := (F32.abs_val_lt x hx).le.trans_eq (by norm_num)
    obtain ⟨b1, b2⟩ := lc_big h32
    generalize Real.log (Real.cosh |F32.val x|) = F at b1 b2 ⊢
    have g1 := Real.log_two_gt_d9
    have g2 := Real.log_two_lt_d9
    obtain ⟨l1, l2⟩ := abs_le.1 le'
    norm_num at l1 l2 g1 g2 b2
    have hd : 0 < |F32.val x| - val (f64w wLn2) := by linarith only [h32, l2, g2]
    obtain ⟨f3, d3⟩ := subM_err .nearest af lf (by
      rw [av, abs_of_pos hd]
      exact le_trans (by linarith only [hmax, l1, g1] : _ ≤ (2 : ℝ) ^ 128) (by norm_num))
    rw [av] at d3
    replace d3 := err_num d3 (hhu (le_trans (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1)
      (by linarith only [h32, l2, g2])))
    refine ⟨f3, ?_⟩
    rw [abs_of_pos hd] at d3
    change |val (sub64M .nearest (absK (wordOf x &&& 0x7fffffff#32)) (f64w wLn2)) - _| ≤ _ at d3
    obtain ⟨d1, d2⟩ := abs_le.1 d3
    generalize val (sub64M .nearest (absK (wordOf x &&& 0x7fffffff#32)) (f64w wLn2)) = y at d1 d2 ⊢
    norm_num at d1 d2 ⊢
    exact abs_le.2 ⟨by linarith only [d1, d2, l1, l2, g1, g2, b1, b2, h32],
      by linarith only [d1, d2, l1, l2, g1, g2, b1, b2, h32]⟩

/-- The kernel of `logcoshf` is in the binary32 range. -/
theorem lcK_max {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    |val (lcK (wordOf x &&& 0x7fffffff#32))| ≤ F32.maxR := by
  by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42000000
  · refine small_max (Real.log_nonneg (Real.one_le_cosh _)) ?_ (lcK_spec hx h0).2
    have h3 : Real.cosh |F32.val x| ≤ Real.exp |F32.val x| := by
      rw [Real.cosh_eq]
      have := Real.exp_le_exp.2 (show -|F32.val x| ≤ |F32.val x| by
        have := abs_nonneg (F32.val x); linarith only [this])
      linarith only [this]
    have h4 := Real.log_le_log (Real.cosh_pos _) h3
    rw [Real.log_exp] at h4
    have := lt32 hx h2
    exact (h4.trans this.le).trans (by norm_num)
  · unfold lcK
    rw [F32.ax_toNat, show (0x42000000#32).toNat = 0x42000000 from rfl, ite_eq_right h2]
    have h32 := ge32 hx h2
    obtain ⟨af, av⟩ := absK_spec hx
    obtain ⟨lf, le'⟩ := ln2_spec
    have hm := F32.abs_val_le_max hx
    have g1 := Real.log_two_gt_d9
    have g2 := Real.log_two_lt_d9
    obtain ⟨l1, l2⟩ := abs_le.1 le'
    norm_num at l1 l2 g1 g2
    have hmax : |F32.val x| ≤ 2 ^ 128 := (F32.abs_val_lt x hx).le.trans_eq (by norm_num)
    obtain ⟨-, v⟩ := subM_spec .nearest af lf (by
      rw [av, abs_of_pos (by linarith only [h32, l2, g2])]
      exact le_trans (by linarith only [hmax, l1, g1] : _ ≤ (2 : ℝ) ^ 128) (by norm_num))
    rw [av] at v
    have m1 := Model.roundAt_mono fmt (show |F32.val x| - val (f64w wLn2) ≤ |F32.val x| by
      linarith only [l1, g1]) .nearest
    have m2 := Model.roundAt_mono fmt (show 0 ≤ |F32.val x| - val (f64w wLn2) by
      linarith only [l2, g2, h32]) .nearest
    have ga : OnGrid |F32.val x| := by have := Mathri.F64.onGrid_val af; rwa [av] at this
    rw [roundAtM_of_onGrid .nearest ga, ← v] at m1
    rw [roundAtM_of_onGrid .nearest onGrid_zero, ← v] at m2
    rw [show val (sub64M .nearest (absK (wordOf x &&& 0x7fffffff#32)) (f64w wLn2)) = _ from rfl,
      abs_of_nonneg m2]
    exact m1.trans hm

end Mathri.Special.Gd
