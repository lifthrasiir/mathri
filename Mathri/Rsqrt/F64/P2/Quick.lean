/-
`mathri_rsqrt_p2` on `2^-1022 ≤ x < 2^1020`: `√x·(1/x)`, the root and the division side by side, where
`1/√x` waits for the root before it divides. Three roundings leave it within `3.8·2^-53/√x` (`side_err`), below 4 ulp.
Elsewhere `slow`, a whole program within 4 ulp, called cold. No FMA.
-/
module

public import Mathri.Rsqrt.F64.CR.FastWide
public import Mathri.Rsqrt.F64.Spec
public import Mathri.IR.Cold
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Special
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Rsqrt.F64.P2

open Mathri.IR Mathri.F64 Mathri.Rsqrt.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The model. -/
def sideF (slow : Binary64 → Binary64) (x : Binary64) : Binary64 := if wRange x then fP x else slow x

/-- The program. The arm computes on `z = x` in the range and on `1` out of it, where an SPMD version
runs it too: `√x·(1/x)` would raise invalid at `±0` and overflow at a subnormal `x`. -/
def sideFn (slow : Fn1D) (slowName name : String) : Fn1D := ⟨name,
  -- c: [c, x]
  .note (.rem "sqrt(x)*(1/x) for 2^-1022 <= x < 2^1020, within 3.8*2^-53 (relative).") <|
  .let_ "c" (.ult (.isub (.bits64 (v# 0)) (.word 0x0010000000000000#64)) (.word 0x7fa0000000000000#64))
  (.ite (.expect (v# 0) true)
    -- z: [z, c, x]
    (.let_ "z" (.ite (v# 0) (v# 1) (.f64 wOne64))
      (.mul64 (.sqrt64 (v# 0)) (.div64 (.f64 wOne64) (v# 0))))
    (slow.cold slowName (v# 1)))⟩

theorem sideFn_run (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (sideFn slow slowName name).run x = sideF slow.run x := by
  unfold sideFn sideF Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  by_cases h : wRange x
  · rw [ite_eq_left h, ite_eq_left (show _ < _ from h), ite_eq_left (show _ < _ from h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ _ < _ from h)]; rfl

/-- One rounding of `z ≥ 2^-1020`, as a relative error. -/
private theorem rn_rel' {z : ℝ} (hz : (2 : ℝ) ^ (-1020 : ℤ) ≤ z) :
    ∃ δ, Model.roundAt fmt z = z * (1 + δ) ∧ |δ| ≤ 5 / 4 / 2 ^ 53 := by
  have hz0 : 0 < z := (two_zpow_pos _).trans_le hz
  refine ⟨(Model.roundAt fmt z - z) / z, by field_simp; ring, ?_⟩
  rw [abs_div, abs_of_pos hz0, div_le_iff₀ hz0]
  have h := roundAt_err z
  rw [abs_of_pos hz0, u_val] at h
  have h1 : η ≤ 1 / 4 / 2 ^ 53 * 2 ^ (-1020 : ℤ) := by norm_num [η]
  have h2 := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 4 / 2 ^ 53)
  linarith only [h, h1, h2]

/-- **The error of `√x·(1/x)`** in round-to-nearest. -/
theorem side_err {x : Binary64} (R : InRange x) :
    Fin64 (fP x) ∧ |val (fP x) - rsqrtR (val x)| ≤ 38 / 10 / 2 ^ 53 * rsqrtR (val x) := by
  obtain ⟨y1, y2⟩ := R.y
  have hX0 : 0 < val x := (two_zpow_pos _).trans_le R.lo
  have haX := Real.mul_self_sqrt hX0.le
  have ha0 : 0 < Real.sqrt (val x) := Real.sqrt_pos.2 hX0
  have fs : Fin64 (fS x) := sqrt_fin R.fin hX0.le
  have vs : val (fS x) = Model.roundAt fmt (Real.sqrt (val x)) := sqrt_val R.fin hX0.le
  have a1 : (2 : ℝ) ^ (-1020 : ℤ) ≤ Real.sqrt (val x) := by
    rw [Real.le_sqrt (two_zpow_pos _).le hX0.le, sq, ← zpow_add₀ (by norm_num)]
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans R.lo
  obtain ⟨α, hα, bα⟩ := rn_rel' a1
  have r1 : (2 : ℝ) ^ (-1020 : ℤ) ≤ 1 / val x := by
    rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le hX0 R.hi
  have r2 : 1 / val x ≤ 2 ^ (1022 : ℤ) := by
    rw [show (1022 : ℤ) = - -1022 by norm_num, zpow_neg _ (-1022), ← one_div]
    exact one_div_le_one_div_of_le (two_zpow_pos _) R.lo
  obtain ⟨f1, v1⟩ : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
    have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have ft : Fin64 (fT x) := div_fin f1 R.fin hX0.ne' (by
    rw [v1, abs_of_pos (by positivity)]
    exact r2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have vt : val (fT x) = Model.roundAt fmt (1 / val x) := by
    have := div_val (a := d64 wOne64) R.fin ft; rwa [v1] at this
  obtain ⟨β, hβ, bβ⟩ := rn_rel' r1
  rw [← vs] at hα
  rw [← vt] at hβ
  unfold rsqrtR at *
  generalize Real.sqrt (val x) = a at *
  have hst : val (fS x) * val (fT x) = a⁻¹ * ((1 + α) * (1 + β)) := by rw [hα, hβ, ← haX]; field_simp
  have y0 : 0 < a⁻¹ := inv_pos.2 ha0
  have c : ∀ {z : ℝ}, |z| ≤ 5 / 4 / 2 ^ 53 → |z| ≤ 1 / 2 ^ 20 := fun h => h.trans (by norm_num)
  have mαβ : |α * β| ≤ 5 / 4 / 2 ^ 53 * (1 / 2 ^ 20) := pm bα (c bβ)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = α + β + α * β := ⟨_, rfl⟩
  have hσb : |σ| ≤ 251 / 100 / 2 ^ 53 := by
    rw [hσ]; exact (abs_add_three _ _ _).trans ((add_le_add_three bα bβ mαβ).trans (by norm_num))
  have e : (1 + α) * (1 + β) = 1 + σ := by rw [hσ]; ring
  rw [e] at hst
  have hσ' := abs_le.1 (hσb.trans (show _ ≤ (1 : ℝ) / 8 by norm_num))
  have p1 : 7 / 8 * a⁻¹ ≤ val (fS x) * val (fT x) := by
    rw [hst]
    have := mul_le_mul_of_nonneg_left (show 7 / 8 ≤ 1 + σ by linarith only [hσ'.1]) y0.le
    linarith only [this]
  have p2 : val (fS x) * val (fT x) ≤ 2 * a⁻¹ := by
    rw [hst]
    have := mul_le_mul_of_nonneg_left (show 1 + σ ≤ 2 by linarith only [hσ'.2]) y0.le
    linarith only [this]
  have fp : Fin64 (fP x) := mul_fin fs ft (by
    rw [abs_of_nonneg (by linarith only [p1, y0])]
    refine (p2.trans (mul_le_mul_of_nonneg_left y2 (by norm_num))).trans (by norm_num))
  have vp : val (fP x) = Model.roundAt fmt (val (fS x) * val (fT x)) := mul_val fp
  obtain ⟨γ, hγ, bγ⟩ := rn_rel' (z := val (fS x) * val (fT x)) (by
    have : (2 : ℝ) ^ (-1020 : ℤ) ≤ 7 / 8 * 2 ^ (-510 : ℤ) := by norm_num
    exact this.trans ((mul_le_mul_of_nonneg_left y1 (by norm_num)).trans p1))
  refine ⟨fp, ?_⟩
  rw [vp, hγ, hst, show a⁻¹ * (1 + σ) * (1 + γ) - a⁻¹ = (σ + γ + σ * γ) * a⁻¹ by ring, abs_mul, abs_of_pos y0]
  refine mul_le_mul_of_nonneg_right ?_ y0.le
  exact (abs_add_three _ _ _).trans ((add_le_add_three hσb bγ (pm hσb (c bγ))).trans (by norm_num))

/-- **The program is within 4 ulp**, given a slow path that is. -/
theorem sideFn_spec {slow : Fn1D} (hS : RsqrtSpec64 slow.run 2) (slowName name : String) :
    RsqrtSpec64 (sideFn slow slowName name).run 2 := by
  rw [show (sideFn slow slowName name).run = sideF slow.run from
    funext (sideFn_run slow slowName name)]
  obtain ⟨hin, e1, e2, e3, e4, e5, e6⟩ := hS
  have hp : ∀ {x : Binary64}, wRange x → Fin64 x ∧ 0 < val x := fun h =>
    ⟨(wRange_spec h).fin, (two_zpow_pos _).trans_le (wRange_spec h).lo⟩
  have hslow : ∀ {x : Binary64}, ¬ wRange x → sideF slow.run x = slow.run x := fun h => by
    unfold sideF; rw [ite_eq_right h]
  refine ⟨fun x hx hpos => ?_, ?_, ?_, ?_, fun x hx hneg => ?_, ?_, fun x hx => ?_⟩
  · by_cases h : wRange x
    · unfold sideF
      rw [ite_eq_left h]
      obtain ⟨fp, bp⟩ := side_err (wRange_spec h)
      have hr : 0 ≤ rsqrtR (val x) := (inv_pos.2 (Real.sqrt_pos.2 hpos)).le
      have hu := ulp_ge (rsqrtR (val x))
      rw [abs_of_nonneg hr, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
      refine ⟨fp, bp.trans ?_⟩
      rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
      linarith only [hu, hr]
    · rw [hslow h]; exact hin x hx hpos
  · rw [hslow (by unfold wRange zero64; decide)]; exact e1
  · rw [hslow (by unfold wRange nzero64; decide)]; exact e2
  · rw [hslow (by unfold wRange inf64; decide)]; exact e3
  · rw [hslow (fun h => absurd (hp h).2 (not_lt.2 hneg.le))]; exact e4 x hx hneg
  · rw [hslow (by unfold wRange ninf64; decide)]; exact e5
  · rw [hslow (fun h => sp64_nan_not_fin hx (hp h).1)]; exact e6 x hx

end Mathri.Rsqrt.F64.P2
