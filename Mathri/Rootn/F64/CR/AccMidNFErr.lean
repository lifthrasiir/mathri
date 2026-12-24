/-
**The width of the FMA-free mid path** (`Mathri.Rootn.AccMidNF`, `Mathri.Compoundn.AccMidNF`):
`mid_coreN`, `Mathri.Rootn.mid_core` for

    w = (RN(|Xh|·2^-98) + T)·ln2⁺ + 2^-93(1 + 2^-20)

The product is exact for `|Xh|·2^-98` normal; below, the `dX` is taken at the rounded product.
-/
module

public import Mathri.Rootn.F64.CR.AccMidErr
import all Mathri.Rootn.F64.CR.AccMidErr
import Mathri.F64.EFT
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Rootn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (absF)

set_option exponentiation.threshold 2000

/-- **The last steps of the FMA-free mid path**: `mid_core` with the width's product
`|Xh|·2^-98` rounded on its own. -/
theorem mid_coreN {q l T : Binary64} (fq : Fin64 q) (fl : Fin64 l) (fT : Fin64 T) {Z X c : ℝ}
    (hZ : |Z| ≤ 2 ^ 50) (hq : |val q - Z| ≤ u * |Z| + η) (hl : |val l| ≤ |Z| / 2 ^ 50 + 8 * η)
    (hX : |val q + val l - X| ≤ |X| / 2 ^ 100 + c + |Z| / 2 ^ 103 + 8 * η)
    (hXZ : |X| ≤ |Z| * (1 + 1 / 2 ^ 40) + 2 * c) (hc0 : 1 / 2 ^ 160 ≤ c) (hc1 : c ≤ 1 / 2 ^ 81)
    (hT : |val T - c| ≤ u * c + η) :
    let Xh := q + l
    let Xl := l - (Xh - q)
    let w := (absF Xh * d64 w2m98 + T) * d64 wLn2u + d64 w2m93
    Fin64 Xh ∧ Fin64 Xl ∧ Fin64 w ∧ |val Xl| ≤ |val Xh| / 2 ^ 52 ∧
      (|val Xh| ≤ 1100 → ∃ dX : ℝ, dX ≤ 1 / 2 ^ 80 ∧ |val Xh + val Xl - X| ≤ dX ∧
        Real.log 2 * dX * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 93 ≤ val w) := by
  intro Xh Xl w
  have hu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have hη0 : (0 : ℝ) < η := two_zpow_pos _
  have hη : η ≤ 1 / 2 ^ 300 := by
    unfold η
    refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show (-1075 : ℤ) ≤ -300 by norm_num)) ?_
    norm_num
  obtain ⟨E, hEq⟩ : ∃ E : ℝ, E = η := ⟨_, rfl⟩
  have rerr : ∀ z : ℝ, |Model.roundAt fmt z - z| ≤ u * |z| + E := fun z => by
    rw [hEq]; exact roundAt_err z
  have hE45 : (2 : ℝ) ^ (-1030 : ℤ) = 2 ^ 45 * E ∧ (2 : ℝ) ^ (-1025 : ℤ) = 2 ^ 50 * E := by
    rw [hEq]; unfold η
    constructor <;> rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] <;> norm_num
  rw [← hEq] at hη0 hη hq hl hX hT
  have hηE := hη
  have hZ0 := abs_nonneg Z
  have hc : 0 ≤ c := le_trans (by positivity) hc0
  have hq' := abs_le.1 hq
  rw [hu] at hq'
  have hqZ : |val q| ≤ |Z| * (1 + 1 / 2 ^ 53) + E := by
    have := abs_sub_abs_le_abs_sub (val q) Z
    rw [hu] at hq
    linarith only [this, hq]
  have hqZ' : |Z| * (1 - 1 / 2 ^ 53) - E ≤ |val q| := by
    have := abs_sub_abs_le_abs_sub Z (val q)
    rw [abs_sub_comm] at this
    rw [hu] at hq
    linarith only [this, hq]
  have hq60 : |val q| ≤ 2 ^ 60 := by linarith only [hqZ, hZ, hηE]
  have hl60 : |val l| ≤ 2 ^ 60 := by linarith only [hl, hZ, hηE]
  have htail : |val l| ≤ |val q| / 4 ∨
      (|val q| ≤ 2 ^ (-1025 : ℤ) ∧ |val l| ≤ 2 ^ (-1025 : ℤ)) := by
    obtain ⟨e, e5⟩ := hE45
    rcases le_or_gt (2 ^ (-1030 : ℤ)) |Z| with h | h
    · rw [e] at h
      exact Or.inl (by linarith only [hl, hqZ', h, hη0])
    · rw [e] at h
      rw [e5]
      exact Or.inr ⟨by linarith only [hqZ, h, hη0, hZ0], by linarith only [hl, h, hη0, hZ0]⟩
  obtain ⟨fXh, fXl, hsum, hXl'⟩ := mid_f2s fq fl hq60 hl60 htail
  have hXl : |val (l - (q + l - q))| ≤ |val (q + l)| / 2 ^ 52 :=
    hXl'.trans (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by norm_num))
  have vXh : val Xh = Model.roundAt fmt (val q + val l) := add_val fXh
  have hXhq : |val Xh| ≤ 2 ^ 62 := by
    have h1 := rerr (val q + val l)
    rw [← vXh, hu] at h1
    have h2 := abs_add_le (val q) (val l)
    have := abs_sub_abs_le_abs_sub (val Xh) (val q + val l)
    linarith only [this, h1, h2, hq60, hl60, hηE]
  obtain ⟨fa, va⟩ := Mathri.Exp2.absF_spec fXh
  obtain ⟨f98, v98⟩ := w98_val
  obtain ⟨fL, hLge, hLle⟩ := ln2u_val
  obtain ⟨f93, v93⟩ := w93_val
  have hT2 : |val T| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val T) c
    rw [abs_of_nonneg hc] at this
    have h1 := mul_le_mul_of_nonneg_left hc1 (show 0 ≤ u by unfold u; positivity)
    rw [hu] at hT h1
    linarith only [this, hT, h1, hηE, hc1]
  have hprod : |val (absF Xh) * val (d64 w2m98)| ≤ 1 := by
    rw [va, v98, abs_mul, abs_abs, abs_of_pos (show (0 : ℝ) < 1 / 2 ^ 98 by positivity)]
    have := mul_le_mul_of_nonneg_right hXhq (show (0 : ℝ) ≤ 1 / 2 ^ 98 by norm_num)
    linarith only [this]
  have big : ∀ {v : ℝ}, |v| ≤ 8 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by norm_num)
  have h98 : (0 : ℝ) ≤ val (d64 w2m98) := by rw [v98]; positivity
  have fP : Fin64 (absF Xh * d64 w2m98) := mul_fin fa f98 (big (hprod.trans (by norm_num)))
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = val (absF Xh * d64 w2m98) := ⟨_, rfl⟩
  have vp : p = Model.roundAt fmt (|val Xh| * (1 / 2 ^ 98)) := by
    rw [hp, mul_val fP, va, v98]
  have hmono : ∀ b : ℤ, |b| ≤ 2 ^ 53 → ∀ e : ℤ, -1074 ≤ e → e ≤ 900 →
      |val Xh| * (1 / 2 ^ 98) ≤ (b : ℝ) * 2 ^ e → p ≤ (b : ℝ) * 2 ^ e := by
    intro b hb e he1 he2 h
    have h' := Model.roundAt_mono fmt h
    rwa [roundAt_of_onGrid (onGrid_of_int_le b e hb he1), ← vp] at h'
  have hp0 : 0 ≤ p := by
    have h' := Model.roundAt_mono fmt
      (show (0 : ℝ) ≤ |val Xh| * (1 / 2 ^ 98) from mul_nonneg (abs_nonneg _) (by positivity))
    rwa [roundAt_of_onGrid onGrid_zero, ← vp] at h'
  have hp36 : p ≤ 1 / 2 ^ 36 := by
    have := hmono 1 (by norm_num) (-36) (by norm_num) (by norm_num) (by
      have := mul_le_mul_of_nonneg_right hXhq (show (0 : ℝ) ≤ 1 / 2 ^ 98 by norm_num)
      refine this.trans (by norm_num))
    refine this.trans (by norm_num)
  have hf1 : |val (absF Xh * d64 w2m98) + val T| ≤ 2 := by
    rw [← hp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hp0]
    have : (1 : ℝ) / 2 ^ 36 ≤ 1 := by norm_num
    linarith only [this, hp36, hT2]
  have ff : Fin64 (absF Xh * d64 w2m98 + T) := add_fin fP fT (hf1.trans (by norm_num))
  have vf := add_val ff
  have hfb : |val (absF Xh * d64 w2m98 + T)| ≤ 4 := by
    have h1 := rerr (val (absF Xh * d64 w2m98) + val T)
    rw [← vf, hu] at h1
    have := abs_sub_abs_le_abs_sub (val (absF Xh * d64 w2m98 + T))
      (val (absF Xh * d64 w2m98) + val T)
    linarith only [this, h1, hf1, hηE]
  have hfL : |val ((absF Xh * d64 w2m98 + T)) * val (d64 wLn2u)| ≤ 4 := by
    have hL0 : 0 ≤ val (d64 wLn2u) := le_trans (by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity) hLge
    rw [abs_mul, abs_of_nonneg hL0]
    exact (mul_le_mul hfb hLle hL0 (by norm_num)).trans_eq (mul_one _)
  have fm : Fin64 ((absF Xh * d64 w2m98 + T) * d64 wLn2u) :=
    mul_fin ff fL (big (hfL.trans (by norm_num)))
  have vm := mul_val fm
  have hmb : |val ((absF Xh * d64 w2m98 + T) * d64 wLn2u)| ≤ 6 := by
    have h1 := rerr (val ((absF Xh * d64 w2m98 + T)) *
      val (d64 wLn2u))
    rw [← vm, hu] at h1
    have := abs_sub_abs_le_abs_sub (val ((absF Xh * d64 w2m98 + T) *
      d64 wLn2u)) (val ((absF Xh * d64 w2m98 + T)) * val (d64 wLn2u))
    linarith only [this, h1, hfL, hηE]
  have fw : Fin64 w := add_fin fm f93 (big (by
    refine (abs_add_le _ _).trans ?_
    rw [v93, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 ^ 93 + 1 / 2 ^ 113 by positivity)]
    have : (1 : ℝ) / 2 ^ 93 + 1 / 2 ^ 113 ≤ 1 := by norm_num
    linarith only [hmb, this]))
  have vw : val w = Model.roundAt fmt (val ((absF Xh * d64 w2m98 + T) *
      d64 wLn2u) + val (d64 w2m93)) := add_val fw
  refine ⟨fXh, fXl, fw, hXl, fun h1100 => ?_⟩
  obtain ⟨a, haeq⟩ : ∃ a : ℝ, a = p * 2 ^ 98 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [haeq]; exact mul_nonneg hp0 (by positivity)
  have ha62 : a ≤ 2 ^ 62 := by
    have := mul_le_mul_of_nonneg_right hp36 (show (0 : ℝ) ≤ 2 ^ 98 by positivity)
    rw [haeq]; refine this.trans (by norm_num)
  have halow : |val Xh| * (1 - 1 / 2 ^ 53) - 2 ^ 98 * E ≤ a := by
    have h1 := rerr (|val Xh| * (1 / 2 ^ 98))
    rw [← vp, hu, abs_of_nonneg
      (mul_nonneg (abs_nonneg (val Xh)) (show (0 : ℝ) ≤ 1 / 2 ^ 98 by positivity))] at h1
    have h2 := mul_le_mul_of_nonneg_right (abs_le.1 h1).1 (show (0 : ℝ) ≤ 2 ^ 98 by positivity)
    rw [haeq]
    linear_combination h2
  have h1100a : |val Xh| ≤ 1100 → a ≤ 1100 := fun h => by
    have h' := hmono 1100 (by norm_num) (-98) (by norm_num) (by norm_num) (by
      have := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 1 / 2 ^ 98 by norm_num)
      refine this.trans (le_of_eq (by norm_num)))
    have := mul_le_mul_of_nonneg_right h' (show (0 : ℝ) ≤ 2 ^ 98 by positivity)
    rw [haeq]; refine this.trans (le_of_eq (by norm_num))
  refine ⟨a / 2 ^ 99 + c + c / 2 ^ 60, ?_, ?_, ?_⟩
  · have : (1100 : ℝ) / 2 ^ 99 + 1 / 2 ^ 81 + 1 / 2 ^ 81 / 2 ^ 60 ≤ 1 / 2 ^ 80 := by norm_num
    linarith only [this, h1100a h1100, hc1]
  · have hXh : |Z| * (1 - 1 / 2 ^ 49) - 12 * E ≤ |val Xh| := by
      have h1 := rerr (val q + val l)
      rw [← vXh, hu] at h1
      have h2 := abs_sub_abs_le_abs_sub (val q + val l) (val Xh)
      rw [abs_sub_comm] at h2
      have h3 := abs_sub_abs_le_abs_sub (val q) (-val l)
      rw [sub_neg_eq_add, abs_neg] at h3
      linarith only [h1, h2, h3, hqZ', hl, hZ0, hη0]
    have haZ : |Z| * (1 - 1 / 2 ^ 48) - 2 ^ 99 * E ≤ a := by
      have h1 := mul_le_mul_of_nonneg_right hXh (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 53 by norm_num)
      have e : (|Z| * (1 - 1 / 2 ^ 49) - 12 * E) * (1 - 1 / 2 ^ 53) =
          |Z| * ((1 - 1 / 2 ^ 49) * (1 - 1 / 2 ^ 53)) - 12 * (1 - 1 / 2 ^ 53) * E := by ring
      have h2 := mul_le_mul_of_nonneg_left
        (show (1 : ℝ) - 1 / 2 ^ 48 ≤ (1 - 1 / 2 ^ 49) * (1 - 1 / 2 ^ 53) by norm_num) hZ0
      have h3 := mul_le_mul_of_nonneg_right
        (show 12 * (1 - (1 : ℝ) / 2 ^ 53) + 2 ^ 98 ≤ 2 ^ 99 by norm_num) hη0.le
      linarith only [h1, e, h2, h3, halow]
    rw [show val Xh + val Xl = val q + val l from hsum]
    refine hX.trans ?_
    have hsmall : 9 * E + 2 * c / 2 ^ 100 ≤ c / 2 ^ 60 := by
      have h1 : E ≤ c / 2 ^ 100 := by
        refine le_trans ?_ (show (1 : ℝ) / 2 ^ 160 / 2 ^ 100 ≤ c / 2 ^ 100 by gcongr)
        exact le_trans hηE (by norm_num)
      linarith only [h1, hc]
    linarith only [hXZ, haZ, hsmall, hZ0]
  · have hK : Real.log 2 * (a / 2 ^ 99 + c + c / 2 ^ 60) * (1 + 1 / 2 ^ 20) =
        (Real.log 2 * (1 + 1 / 2 ^ 20)) * (a / 2 ^ 99 + c + c / 2 ^ 60) := by ring
    rw [hK]
    have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith only [this]
    refine width_real (T := val T) ha0 ha62 hc0 hc1 (hEq ▸ hT) hLge hLle ?_
      (f := val (absF Xh * d64 w2m98 + T))
      (m := val ((absF Xh * d64 w2m98 + T) * d64 wLn2u)) ?_ vm
      (by rw [vw, v93]) rfl
    · have h1 : Real.log 2 * 1 ≤ Real.log 2 * (1 + 1 / 2 ^ 20) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
          (by linarith only [hlog])
      linarith only [h1, hlog, hLge]
    · rw [vf, ← hp, haeq]; congr 1; ring

end Mathri.Rootn
