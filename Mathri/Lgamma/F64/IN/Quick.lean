/-
The binary64 `lgamma_in` in front of a slower program: the quick kernel (`Mathri.Lgamma.lgQInFn`)
gives a strict enclosure where that program does, `lgQIn_spec`.
-/
module

public import Mathri.Lgamma.F64.QuickFn
import Mathri.F64.TwoSum
import Mathri.F64.Abs
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Tgamma FloatLib.Floats
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000

/-- **The ends of `_in`** where they pass the neighbour test. -/
private theorem ends_encl (nf : Bool) {T : List (BitVec 64)} (hT : LgQuickOK T) {x : Binary64}
    (hdom : tgQDom x) (hf : lgQFar nf T x)
    (hn : nbrOKS (lgQEnds nf T x).1 (lgQEnds nf T x).2) :
    EnclX (lgQEnds nf T x).1 (lgQEnds nf T x).2 (Real.log |Real.Gamma (val x)|) := by
  obtain ⟨-, -, fq, fo, hq, μ, d, μ0, μ1, ho, hd, fE, hE, hE59, ft, ht, htE⟩ :=
    lgQK_spec nf hT hdom
  have hf' := (lt_iff ft (abs_fin fq)).1 hf
  rw [val_abs fq] at hf'
  unfold lgQEnds lgQHalf at hn ⊢
  dsimp only at hn ⊢
  set q := (lgQK nf T x).1
  set o := (lgQK nf T x).2
  set E := fw (tgQW T 13 x)
  set t := val (fw (tgQW T 14 x))
  have M0 : (0 : ℝ) ≤ μ := le_trans (by positivity) μ0
  have d0 : 0 ≤ d := (abs_nonneg _).trans hd
  have h4 : (0 : ℝ) ≤ 2 / 2 ^ 53 * μ := by positivity
  have E0 : 0 ≤ val E := by linarith only [hE, d0, h4]
  have t0 : 1 / 2 ^ 15 ≤ t := by
    have n : (1 : ℝ) / 2 ^ 15 = 4 * (1 / 2 ^ 17) := by norm_num
    linarith only [ht, μ0, n]
  have q900 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val q| := by
    refine le_trans ?_ (t0.trans hf'.le)
    rw [show (1 : ℝ) / 2 ^ 15 = 2 ^ (-15 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fH, i, vH, i1, i2⟩ := nbrHalf_spec (K := 0x0350000000000001#64) (D := 1) (by decide)
    (by norm_num) (by norm_num) fq q900
  set H := nbrHalf 0x0350000000000001#64 q
  have I0 := two_zpow_pos i
  set P : ℝ := 2 ^ i with hP
  have vH' : val H = P * (1 - 1 / 2 ^ 53) := by rw [vH]; norm_num
  have P1 : P ≤ 50 / 2 ^ 53 := by
    rw [le_div_iff₀ (by positivity)]; exact i1.trans hq
  have P2 : t / 2 ^ 54 ≤ P := by
    rw [div_le_iff₀ (by positivity)]; exact (hf'.trans i2).le
  have EP : val E * (1 + 1 / 2 ^ 30) ≤ P / 4 := by
    have : t / 2 ^ 56 = t / 2 ^ 54 / 4 := by ring
    linarith only [htE, P2, this]
  have EP' : val E ≤ P / 4 := by
    linarith only [EP, mul_nonneg E0 (show (0 : ℝ) ≤ 1 / 2 ^ 30 by positivity)]
  have one : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have P3 : P ≤ 1 / 2 ^ 47 := P1.trans (by norm_num)
  have P4 : 1 / 2 ^ 69 ≤ P := by
    have : (1 : ℝ) / 2 ^ 69 = 1 / 2 ^ 15 / 2 ^ 54 := by norm_num
    rw [this]; exact (div_le_div_of_nonneg_right t0 (by positivity)).trans P2
  -- `w`
  have HE : |val H - val E| ≤ P := by
    rw [vH', abs_le]
    constructor <;> linarith only [EP', E0, I0]
  obtain ⟨fw', -, ew⟩ := op_sub fH fE ((HE.trans (P3.trans (by norm_num))).trans one)
  set w := H - E
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t2 : (1 : ℝ) / 2 ^ 200 ≤ P * (1 / 2 ^ 120) := by
    have := mul_le_mul_of_nonneg_right P4 (show (0 : ℝ) ≤ 1 / 2 ^ 120 by positivity)
    exact le_trans (by norm_num) this
  have ew' : |val w - (val H - val E)| ≤ P * (1 / 2 ^ 53 + 1 / 2 ^ 120) := by
    have := mul_le_mul_of_nonneg_left HE (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    linarith only [ew, this, t1, t2]
  obtain ⟨z1, z2⟩ := abs_le.1 ew'
  rw [vH'] at z1 z2
  have w1 : |val w| ≤ 1 / 2 ^ 46 := by
    rw [abs_le]
    have n : (1 : ℝ) / 2 ^ 47 * 2 = 1 / 2 ^ 46 := by norm_num
    constructor <;> linarith only [z1, z2, EP', E0, I0, P3, n]
  have ow : |val o| + |val w| ≤ μ + 1 / 2 ^ 46 := add_le_add ho w1
  have ow1 : μ + 1 / 2 ^ 46 ≤ 1 := by
    have n : (1 : ℝ) / 2 ^ 8 + 1 / 2 ^ 46 ≤ 1 := by norm_num
    linarith only [μ1, n]
  obtain ⟨f1, -, e1⟩ := op_sub fo fw' ((((abs_sub _ _).trans ow).trans ow1).trans one)
  obtain ⟨f2, -, e2⟩ := op_add fo fw' ((((abs_add_le _ _).trans ow).trans ow1).trans one)
  have m1 := mul_le_mul_of_nonneg_left ((abs_sub (val o) (val w)).trans ow)
    (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
  have m2 := mul_le_mul_of_nonneg_left ((abs_add_le (val o) (val w)).trans ow)
    (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
  set ε : ℝ := 1 / 2 ^ 53 * (μ + 1 / 2 ^ 46) + 1 / 2 ^ 200 with hε
  have e1' : |val (o - w) - (val o - val w)| ≤ ε := by linarith only [e1, m1, t1, hε]
  have e2' : |val (o + w) - (val o + val w)| ≤ ε := by linarith only [e2, m2, t1, hε]
  have ε1 : ε ≤ 1 := by
    have n : (1 : ℝ) / 2 ^ 53 * 1 + 1 / 2 ^ 200 ≤ 1 := by norm_num
    linarith only [hε, n, mul_le_mul_of_nonneg_left ow1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)]
  have h100 : (100 : ℝ) ≤ 2 ^ 1000 := le_trans (by norm_num) (pow_le_pow_right₀
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 7 ≤ 1000))
  have c1 : |val (o - w)| ≤ 2 := by
    linarith only [abs_le_of_sub e1', abs_sub (val o) (val w), ow, ow1, ε1]
  have c2 : |val (o + w)| ≤ 2 := by
    linarith only [abs_le_of_sub e2', abs_add_le (val o) (val w), ow, ow1, ε1]
  obtain ⟨g1, v1, r1⟩ := op_add fq f1
    (by linarith only [abs_add_le (val q) (val (o - w)), hq, c1, h100])
  obtain ⟨g2, v2, -⟩ := op_add fq f2
    (by linarith only [abs_add_le (val q) (val (o + w)), hq, c2, h100])
  refine (nbrS_core (V := val q + val o) (w := val w) (e := d) (ε := ε) (δ := 1 - val w / P) (i := i)
    g1 g2 ?_ hn v1 v2 ?_ ?_ ?_ ?_ hd ?_).1
  · -- `lo` is not small
    have s1 : t / 2 ≤ |val q + val (o - w)| := by
      have a1 := abs_sub_abs_le_abs_sub (val q) (-val (o - w))
      rw [abs_neg, sub_neg_eq_add] at a1
      have a2 : |val (o - w)| ≤ ε + (μ + 1 / 2 ^ 46) := by
        linarith only [abs_le_of_sub e1', abs_sub (val o) (val w), ow]
      have n : 1 / 2 ^ 53 * (1 / 2 ^ 8 + 1 / 2 ^ 46) + 1 / 2 ^ 200 + 1 / 2 ^ 46 ≤
          (1 : ℝ) / 2 ^ 15 / 4 := by norm_num
      linarith only [a1, a2, hf', ht, t0, n, hε, μ1]
    have s2 : t / 4 ≤ |val (q + (o - w))| := by
      have a1 := abs_sub_abs_le_abs_sub (val q + val (o - w)) (val (q + (o - w)))
      rw [abs_sub_comm] at a1
      have a3 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 53 ≤ 1 / 8 by norm_num)
        (abs_nonneg (val q + val (o - w)))
      have n : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 15 / 16 := by norm_num
      linarith only [a1, a3, r1, s1, t0, t1, n]
    refine le_trans ?_ s2
    refine le_trans ?_ (div_le_div_of_nonneg_right t0 (by norm_num))
    rw [show (1 : ℝ) / 2 ^ 15 / 4 = 2 ^ (-17 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · rw [show val q + val (o - w) - (val q + val o - val w) = val (o - w) - (val o - val w) by ring]
    exact e1'
  · rw [show val q + val (o + w) - (val q + val o + val w) = val (o + w) - (val o + val w) by ring]
    exact e2'
  · rw [← hP]; field_simp; ring
  · have : 3 / 4 ≤ val w / P := by
      rw [le_div_iff₀ I0]
      have n : val E * (1 + 1 / 2 ^ 30) ≤ P / 4 := EP
      have E1 : P * (1 / 2 ^ 52 + 1 / 2 ^ 120) ≤ val E * (1 / 2 ^ 30) ∨ val E ≤ P / 8 := by
        by_cases c : val E ≤ P / 8
        · exact .inr c
        · left
          have := mul_le_mul_of_nonneg_right (not_le.1 c).le (show (0 : ℝ) ≤ 1 / 2 ^ 30 by positivity)
          have k := mul_le_mul_of_nonneg_left
            (show (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 120 ≤ 1 / 8 * (1 / 2 ^ 30) by norm_num) I0.le
          linarith only [this, k]
      rcases E1 with c | c
      · linarith only [z1, n, c]
      · have k := mul_le_mul_of_nonneg_left
          (show (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 120 ≤ 1 / 8 by norm_num) I0.le
        linarith only [z1, c, k]
    linarith only [this]
  · have e : (1 - val w / P) * 2 ^ i = P - val w := by rw [← hP]; field_simp
    rw [e]
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 46) + 1 / 2 ^ 200 + 1 / 2 ^ 47 * (1 / 2 ^ 120) <
        1 / 2 ^ 53 * (1 / 2 ^ 17) := by norm_num
    have k := mul_le_mul_of_nonneg_right P3 (show (0 : ℝ) ≤ 1 / 2 ^ 120 by positivity)
    linarith only [z2, hE, hε, n, k, μ0]

/-- **`_in`.** -/
theorem lgQIn_spec (nf : Bool) {T : List (BitVec 64)} (hT : LgQuickOK T) {g : Fn1DI}
    (hg : LgammaSpec64In g.run) (wide cold name : String) :
    LgammaSpec64In (lgQInFn nf T g wide cold name).run := by
  obtain ⟨h1, h2, h3⟩ := hg
  have off : ∀ x, ¬(Fin64 x ∧ Reg (val x)) → (lgQInFn nf T g wide cold name).run x = g.run x :=
    fun x hx => by
      rw [lgQIn_run, ite_eq_right]
      exact fun c => hx ⟨(lgQK_spec nf hT c.1).1, (lgQK_spec nf hT c.1).2.1⟩
  have zero : ∀ x, val x = 1 ∨ val x = 2 → (lgQInFn nf T g wide cold name).run x = g.run x :=
    fun x hx => by
      rw [lgQIn_run, ite_eq_right]
      exact fun c => (zero_fails nf hT hx c.1).2 c.2
  refine ⟨fun x fx reg => ?_, lg_ends_congr h2 (fun x hx => by rw [off x hx])
    (by rw [zero _ (.inl val_w1)]) (by rw [zero _ (.inr val_w2)]), lg_ends_congr h3 (fun x hx => by rw [off x hx])
    (by rw [zero _ (.inl val_w1)]) (by rw [zero _ (.inr val_w2)])⟩
  rw [lgQIn_run]
  split_ifs with hd
  · exact nbrSelS_enclX (fun h => ends_encl nf hT hd.1 hd.2 h) (h1 x fx reg)
  · exact h1 x fx reg

end Mathri.Lgamma
