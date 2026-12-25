/-
The core of `siluf` in any rounding mode (`Mathri.Special.Silu.siluC`): within `5·2^-51·S(x)` of
`S(x) = 1/(1 + e^-x)` for `-109 < x < 18` (`siluC_err`), and the real facts about `S` that place
`silu x = x·S(x)` outside it (`siluS_real`):

* around `0`, `1/2 < S(x) < 1/2 + x/4` for `x > 0`, and `S(-x) = 1 - S(x)`;
* `1 - S(x) < e^-x ≤ e^-18 < 2^-25` for `x ≥ 18`;
* `-x·S(x) < -x·e^x < 2^-150` for `x ≤ -109`.
-/
module

public import Mathri.Special.Silu.F32.GateSpec
public import Mathri.Special.Silu.F32.Fn
public import Mathri.Special.Silu.Spec
public import Mathri.Exp2.F64.AnyMode.Data
import Mathri.F64.ModeDiv
import Mathri.F64.Mode
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.Silu

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

/-- `S(x) = 1/(1 + e^-x)`. -/
noncomputable def siluS (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

theorem silu_eq (x : ℝ) : silu x = x * siluS x := by unfold silu siluS; ring

/-! ## The real function -/

private theorem den_pos (x : ℝ) : 0 < 1 + Real.exp (-x) := by have := Real.exp_pos (-x); linarith

theorem siluS_pos (x : ℝ) : 0 < siluS x := div_pos one_pos (den_pos x)

theorem siluS_lt_one (x : ℝ) : siluS x < 1 := by
  unfold siluS
  rw [div_lt_one (den_pos x)]
  linarith only [Real.exp_pos (-x)]

/-- `S(-x) = 1 - S(x)`. -/
theorem siluS_neg (x : ℝ) : siluS (-x) = 1 - siluS x := by
  unfold siluS
  have h1 := den_pos x
  have h2 := den_pos (-x)
  have h3 : Real.exp (- -x) * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [eq_sub_iff_add_eq, div_add_div _ _ h2.ne' h1.ne', div_eq_one_iff_eq (by positivity)]
  linear_combination -h3

/-- `S(-x) = e^-x/(1 + e^-x)`. -/
theorem siluS_neg' (x : ℝ) : siluS (-x) = Real.exp (-x) / (1 + Real.exp (-x)) := by
  rw [siluS_neg]; unfold siluS
  have h1 := den_pos x
  field_simp; ring

private theorem near_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2 ^ 26) :
    1 / 2 < siluS x ∧ siluS x < 1 / 2 + 1 / 2 ^ 27 := by
  unfold siluS
  have hd := den_pos x
  have e1 : Real.exp (-x) < 1 := by rw [Real.exp_lt_one_iff]; linarith only [h0]
  have e2 : 1 - x ≤ Real.exp (-x) := by have := Real.add_one_le_exp (-x); linarith only [this]
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hd]; linarith only [e1]
  · rw [div_lt_iff₀ hd]
    nlinarith only [e2, h1, h0]

private theorem exp18 : Real.exp (-18) < 1 / 2 ^ 25 := by
  have h1 := Real.exp_one_gt_d9
  have e : Real.exp 18 = Real.exp 1 ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (2.7 : ℝ) ^ 18 ≤ Real.exp 1 ^ 18 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [h1]) 18
  rw [Real.exp_neg, inv_eq_one_div]
  refine one_div_lt_one_div_of_lt (by norm_num) ?_
  rw [e]
  exact lt_of_lt_of_le (by norm_num) h2

set_option maxRecDepth 20000 in
/-- `t·e^-t < 2^-150` at `t = 109`, stated for a variable, which keeps the literal folded. -/
private theorem exp109 {t : ℝ} (ht : t = 109) : t * Real.exp (-t) < 1 / 2 ^ 150 := by
  have h1 := Real.exp_one_gt_d9
  have h2 : (2 : ℝ) ^ 157 ≤ Real.exp t := by
    have e : Real.exp t = Real.exp 1 ^ 109 := by rw [← Real.exp_nat_mul, ht]; norm_num
    rw [e]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182)
      (by linarith only [h1]) 109)
    norm_num
  have h3 : Real.exp (-t) ≤ 1 / 2 ^ 157 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) h2
  have h4 : t * Real.exp (-t) ≤ t * (1 / 2 ^ 157) :=
    mul_le_mul_of_nonneg_left h3 (by rw [ht]; norm_num)
  refine lt_of_le_of_lt h4 ?_
  rw [ht]; norm_num

/-- `t·e^-t` decreases from `1` on. -/
private theorem mul_exp_neg_le {s t : ℝ} (hs : 1 ≤ s) (ht : s ≤ t) :
    t * Real.exp (-t) ≤ s * Real.exp (-s) := by
  have hs0 : 0 < s := by linarith only [hs]
  have h1 : t ≤ s * Real.exp (t - s) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - s)) hs0.le
    have h2 : 0 ≤ (s - 1) * (t - s) :=
      mul_nonneg (by linarith only [hs]) (by linarith only [ht])
    linarith only [this, h2]
  have e : Real.exp (-s) = Real.exp (t - s) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

theorem siluS_real : ActReal siluS 18 109 where
  pos := siluS_pos
  lt_one := siluS_lt_one
  nearP _ h0 h1 := near_pos h0 h1
  nearN x h0 h1 := by
    obtain ⟨a, b⟩ := near_pos (x := -x) (by linarith only [h0]) (by linarith only [h1])
    rw [siluS_neg] at a b
    constructor <;> linarith only [a, b]
  big x hx := by
    have h1 := siluS_neg x
    have h2 : siluS (-x) < Real.exp (-x) := by
      rw [siluS_neg', div_lt_iff₀ (den_pos x)]
      have := Real.exp_pos (-x)
      nlinarith only [this]
    have h3 : Real.exp (-x) ≤ Real.exp (-18) := Real.exp_le_exp.2 (by linarith only [hx])
    linarith only [h1, h2, h3, exp18]
  small x hx := by
    have h2 : siluS x < Real.exp x := by
      have h := siluS_neg' (-x)
      rw [neg_neg] at h
      rw [h, div_lt_iff₀ (by have := Real.exp_pos x; linarith only [this])]
      have := Real.exp_pos x
      nlinarith only [this]
    have hx0 : 0 < -x := by linarith only [hx]
    have h3 := mul_lt_mul_of_pos_left h2 hx0
    have h4 := mul_exp_neg_le (s := 109) (t := -x) (by norm_num) (by linarith only [hx])
    have h5 := exp109 (t := 109) rfl
    rw [neg_neg] at h4
    exact (h3.trans_le h4).trans h5

theorem silu_bounds : Bounds 18 109 wB wE where
  hB := by unfold F32.wordAbs32 wB; norm_num
  hE := by unfold F32.wordAbs32 wE; norm_num
  loB := by decide
  hiB := by decide
  loE := by decide
  hiE := by decide
  leB := by norm_num
  leE := by norm_num

/-! ## The core -/

/-- A quotient: `N ≈ N₀` within `e₁` and `d ≈ D` within `e₂`, relative, and one rounding. -/
theorem quot_real {N N0 d D y e1 e2 : ℝ} (hN0 : 0 < N0) (hD : 0 < D) (h1 : 0 ≤ e1) (h2 : 0 ≤ e2)
    (h2' : e2 ≤ 1 / 2 ^ 20) (h1' : e1 ≤ 1 / 2 ^ 20)
    (hN : |N - N0| ≤ e1 * N0) (hd : |d - D| ≤ e2 * D)
    (hq : 1 / 2 ^ 900 ≤ N0 / D) (hy : |y - N / d| ≤ 2 * u * |N / d| + 2 * η) :
    |y - N0 / D| ≤ ((e1 + e2) * (1 + 1 / 2 ^ 18) + 5 / 2 ^ 54) * (N0 / D) := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 70 * (1 / 2 ^ 900) := by norm_num [η]
  rw [hu] at hy
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have hdD : D * (1 - 1 / 2 ^ 20) ≤ d := by
    have := mul_le_mul_of_nonneg_right h2' hD.le; linarith only [this, d1]
  have hd0 : 0 < d := lt_of_lt_of_le (by linarith only [hD]) hdD
  set Q := N0 / D with hQ
  have hQ0 : 0 < Q := div_pos hN0 hD
  have hN0' : N0 = Q * D := by rw [hQ]; field_simp
  have hq1 : |N / d - Q| ≤ (e1 + e2) * (1 + 1 / 2 ^ 19) * Q := by
    have e : N / d - Q = ((N - N0) + Q * (D - d)) / d := by rw [hN0']; field_simp; ring
    rw [e, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    have t := abs_add_le (N - N0) (Q * (D - d))
    rw [abs_mul, abs_of_pos hQ0, abs_sub_comm D d] at t
    have t2 := mul_le_mul_of_nonneg_left hd hQ0.le
    rw [hN0'] at hN
    have hA : 0 ≤ (e1 + e2) * Q := mul_nonneg (add_nonneg h1 h2) hQ0.le
    have t3 := mul_le_mul_of_nonneg_left hdD hA
    have t4 := mul_nonneg hA hD.le
    rw [hN0'] at t ⊢
    linarith only [t, t2, hN, t3, t4]
  have ha : |N / d| ≤ |N / d - Q| + Q := by
    have := abs_add_le (N / d - Q) Q
    rwa [sub_add_cancel, abs_of_pos hQ0] at this
  have hs := abs_add_le (y - N / d) (N / d - Q)
  rw [sub_add_sub_cancel] at hs
  have hA : 0 ≤ (e1 + e2) * Q := mul_nonneg (add_nonneg h1 h2) hQ0.le
  have hB : (e1 + e2) * Q ≤ 1 / 2 ^ 19 * Q :=
    mul_le_mul_of_nonneg_right (by linarith only [h1', h2']) hQ0.le
  linarith only [hs, hy, ha, hq1, hη, hq, hA, hB, hQ0]

/-- `1 + E` for `E ≈ V ≤ 1`, with one rounding. -/
private theorem den_real {E V d : ℝ} (hV0 : 0 < V) (hE : |E - V| ≤ 5 / 2 ^ 54 * V)
    (hd : |d - (1 + E)| ≤ 2 * u * |1 + E| + 2 * η) :
    |d - (1 + V)| ≤ 10 / 2 ^ 54 * (1 + V) := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 70 := by norm_num [η]
  rw [hu] at hd
  have h1 := abs_add_le (1 + V) (E - V)
  rw [show 1 + V + (E - V) = 1 + E by ring,
    abs_of_pos (by linarith only [hV0] : 0 < 1 + V)] at h1
  have h2 := abs_add_le (d - (1 + E)) (E - V)
  rw [show d - (1 + E) + (E - V) = d - (1 + V) by ring] at h2
  linarith only [h1, h2, hd, hE, hη, hV0]

theorem one64 : Fin64 (f64w wOne) ∧ val (f64w wOne) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

/-- `|x|` from the word that the core gets, as a binary64. -/
theorem ext_abs (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    Fin64 (extM m (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)).toNat)) ∧
    val (extM m (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)).toNat)) = |F32.val x| := by
  have e : (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)).toNat : Binary32) =
      ExecFloat.Binary.abs x := by
    have hw := F32.bits32_lt x
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← F32.toNatBits_abs32 x,
      ExecFloat.Binary.ofNatBits_toNatBits]
  rw [e]
  obtain ⟨f, v⟩ := extM_spec m (F32.abs_fin hx)
  exact ⟨f, by rw [v, F32.val_abs hx]⟩

private theorem exp_low {a : ℝ} (ha : a < 109) : (1 : ℝ) / 2 ^ 218 ≤ Real.exp (-a) := by
  have h1 := Real.exp_one_lt_d9
  have e : Real.exp 109 = Real.exp 1 ^ 109 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 109 ≤ (4 : ℝ) ^ 109 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h1]) 109
  have h3 : Real.exp (-109) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith only [ha])
  refine le_trans ?_ h3
  rw [Real.exp_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
  rw [e]
  exact h2.trans (by norm_num)

/-- **The core**, for `-109 < x < 18`. -/
theorem siluC_err : CoreErr siluS 18 109 (siluC T512) := by
  intro m x hx hlo hE hB p hp
  obtain ⟨zf, zv⟩ := ext_abs m hx
  set A := extM m (ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)).toNat) with hA
  have ha109 : |F32.val x| < 109 := abs_lt.2 ⟨hE, by linarith only [hB]⟩
  have ha0 : 0 < |F32.val x| := lt_of_lt_of_le (by positivity) hlo
  have nf := neg_fin zf
  have nv : val (-A) = -|F32.val x| := by rw [val_neg zf, zv]
  obtain ⟨Ef, Ee, -⟩ := Exp.expE_spec tab512OK m nf (by
    rw [nv, abs_neg, abs_abs]; linarith only [ha109])
  rw [nv] at Ee
  set V := Real.exp (-|F32.val x|) with hV
  have hV0 : 0 < V := Real.exp_pos _
  have hV1 : V ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [ha0])
  have hVl : (1 : ℝ) / 2 ^ 218 ≤ V := exp_low ha109
  set E := Exp.expE T512 m (-A) with hEd
  obtain ⟨onf, onv⟩ := one64
  have hEa : |val E| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val E) V
    rw [abs_of_pos hV0] at this
    linarith only [this, Ee, hV1, hV0]
  have big : (2 : ℝ) ^ (10 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨df, de⟩ := addM_err (m := m) onf Ef (by
    rw [onv]
    refine le_trans ?_ big
    have := abs_add_le (1 : ℝ) (val E)
    rw [abs_one] at this
    have h8 : (2 : ℝ) ^ (10 : ℤ) = 1024 := by norm_num
    linarith only [this, hEa, h8])
  rw [onv] at de
  have hd := den_real hV0 Ee de
  have hD : 0 < 1 + V := by linarith only [hV0]
  have hdpos : 0 < val (ExecFloat.Binary.add (f64w wOne) E m) := by
    have := (abs_le.1 hd).1; linarith only [this, hV0]
  have hdge : 1 / 2 ≤ val (ExecFloat.Binary.add (f64w wOne) E m) := by
    have := (abs_le.1 hd).1; linarith only [this, hV0, hV1]
  -- the numerator
  obtain ⟨N, N0, hNdef, Nf, hN0, hNe, hNb, hS, hq⟩ : ∃ (N : Binary64) (N0 : ℝ),
      (if p = true then f64w wOne else E) = N ∧ Fin64 N ∧ 0 < N0 ∧ |val N - N0| ≤ 5 / 2 ^ 54 * N0 ∧
        |val N| ≤ 2 ∧ siluS (F32.val x) = N0 / (1 + V) ∧ 1 / 2 ^ 300 ≤ N0 / (1 + V) := by
    have hlow : ∀ t : ℝ, 1 / 2 ^ 218 ≤ t → (1 : ℝ) / 2 ^ 300 ≤ t / (1 + V) := by
      intro t ht
      rw [le_div_iff₀ hD]
      have : (1 : ℝ) / 2 ^ 300 * (1 + V) ≤ 1 / 2 ^ 300 * 2 :=
        mul_le_mul_of_nonneg_left (by linarith only [hV1]) (by positivity)
      refine this.trans (le_trans ?_ ht); norm_num
    by_cases hps : p = true
    · have hxp := hp.1 hps
      refine ⟨f64w wOne, 1, ite_eq_left hps, onf, one_pos, ?_, ?_, ?_, hlow 1 (by norm_num)⟩
      · rw [onv, sub_self, abs_zero]; norm_num
      · rw [onv, abs_one]; norm_num
      · rw [hV, abs_of_pos hxp]; rfl
    · have hxn : F32.val x < 0 := by
        have h1 : ¬ 0 < F32.val x := fun h => hps (hp.2 h)
        exact lt_of_le_of_ne (not_lt.1 h1) (abs_pos.1 ha0)
      refine ⟨E, V, ite_eq_right hps, Ef, hV0, Ee, hEa, ?_, hlow V hVl⟩
      have := siluS_neg' (-F32.val x)
      rw [neg_neg] at this
      have hVx : V = Real.exp (F32.val x) := by rw [hV, abs_of_neg hxn, neg_neg]
      rw [this, hVx]
  have hquot : |val N / val (ExecFloat.Binary.add (f64w wOne) E m)| ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans ?_ big
    rw [abs_div, abs_of_pos hdpos, div_le_iff₀ hdpos]
    have h8 : (2 : ℝ) ^ (10 : ℤ) = 1024 := by norm_num
    rw [h8]; linarith only [hNb, hdge]
  obtain ⟨yf, ye⟩ := divM_err m Nf df hdpos.ne' hquot
  have hr := quot_real hN0 hD (by positivity) (by positivity) (by norm_num) (by norm_num) hNe hd
    (le_trans (by norm_num) hq) ye
  have hval : siluC T512 m p (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)) =
      ExecFloat.Binary.div N (ExecFloat.Binary.add (f64w wOne) E m) m := by
    rw [← hNdef]; rfl
  rw [hval, hS]
  refine ⟨yf, hr.trans ?_, hq⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) (div_pos hN0 hD).le

end Mathri.Special.Silu
