/-
One program of the binary32 `sinpi`, `cospi` or `tanpi` for every rounding mode, made of two
(docs/pif.md, "Every rounding mode", `Mathri.F32.dualFn`): in round-to-nearest-even the table
program of `mathri_{sin,cos,tan}pif_cr` (`Mathri.Pi.F32.Inst`, correctly rounded to nearest under
`Mathri.TMD.*pif_tmd`), in the other five modes the CellPoly program (`Mathri.Pi.F32.CR.CellPoly`,
correctly rounded in every mode under `Mathri.TMD.*pif_cell`).

The test of the mode and the joining of the two programs are `Mathri.F32.Dual`; here, the
families' `.cr` promises as their promises in `.nearest`.
-/
module

public import Mathri.Pi.F32.CR.CellPoly.SinSpec
public import Mathri.Pi.F32.CR.CellPoly.CosSpec
public import Mathri.Pi.F32.CR.CellPoly.TanSpec
public import Mathri.F32.Dual
import Mathri.Pi.F32.Red

@[expose] public section

namespace Mathri.Pi

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **A correct rounding to nearest is `IsRound .nearest`** for a value of magnitude at least
`2^-148`. -/
theorem isRound_nearest_of_acc {v : ℝ} (hv0 : 2 ^ (-148 : ℤ) ≤ |v|) {y : Binary32}
    (h : Acc32 none y v) : F32.IsRound .nearest v y :=
  F32.isRound_nearest_of_rn h.1 h.2
    (lt_of_lt_of_le (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)) hv0)

private theorem maxR_60 : (2 : ℝ) ^ 60 ≤ F32.maxR := by
  rw [F32.maxR, F32.posMax_eq, show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; norm_num

/-- **`IsRound .nearest` is a correct rounding to nearest** for a value of magnitude at most
`2^60`. -/
theorem acc_of_isRound_nearest {v : ℝ} (hv : |v| ≤ 2 ^ 60) {y : Binary32}
    (h : F32.IsRound .nearest v y) : Acc32 none y v :=
  F32.rn_of_isRound_nearest (hv.trans maxR_60) h

/-- Off the multiples of `1/2`, `|sin(πA)|` and `|cos(πA)|` are at least `2^-148`. -/
private theorem pi_lower {x : Binary32} (hx : F32.Fin32 x) (h2 : ∀ n : ℤ, 2 * F32.val x ≠ n) :
    2 ^ (-148 : ℤ) ≤ |Real.sin (Real.pi * F32.val x)| ∧
      2 ^ (-148 : ℤ) ≤ |Real.cos (Real.pi * F32.val x)| := by
  have h := sincos_pi_lower (F32.onGrid_val hx) h2
  have hs := Real.abs_sin_le_one (Real.pi * F32.val x)
  have hc := Real.abs_cos_le_one (Real.pi * F32.val x)
  have e : (2 : ℝ) ^ (-148 : ℤ) = 1 / 2 ^ 148 := by norm_num
  rw [e]
  constructor <;> nlinarith [abs_nonneg (Real.sin (Real.pi * F32.val x)),
    abs_nonneg (Real.cos (Real.pi * F32.val x))]

/-- **`sinpi`'s `.cr` promise is its promise in round-to-nearest-even.** -/
theorem sinPiSpec32RM_of_cr {f : Binary32 → Binary32} (h : SinPiSpec32 f none) :
    SinPiSpec32RM .nearest f := by
  refine ⟨fun x hx hni => ?_, h.2.1, h.2.2⟩
  refine isRound_nearest_of_acc ?_ (h.1 x hx hni)
  by_cases h2 : ∀ n : ℤ, 2 * F32.val x ≠ n
  · exact (pi_lower hx h2).1
  · simp only [not_forall, not_not] at h2
    obtain ⟨n, hn⟩ := h2
    -- `x = n/2` with `n` odd: `|sin(πx)| = 1`
    have hodd : Odd n := by
      rcases Int.even_or_odd n with ⟨k, hk⟩ | hk
      · exact absurd (by rw [hk] at hn; push_cast at hn; linarith) (hni k)
      · exact hk
    obtain ⟨k, rfl⟩ := hodd
    have e : Real.pi * F32.val x = Real.pi / 2 + k * Real.pi := by
      have : F32.val x = k + 1 / 2 := by push_cast at hn; linarith
      rw [this]; ring
    rw [e, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one, abs_zpow, abs_neg, abs_one,
      one_zpow]
    norm_num

/-- **`cospi`'s `.cr` promise is its promise in round-to-nearest-even.** -/
theorem cosPiSpec32RM_of_cr {f : Binary32 → Binary32} (h : CosPiSpec32 f none) :
    CosPiSpec32RM .nearest f := by
  refine ⟨fun x hx hnh => ?_, h.2.1, h.2.2⟩
  refine isRound_nearest_of_acc ?_ (h.1 x hx hnh)
  by_cases h2 : ∀ n : ℤ, 2 * F32.val x ≠ n
  · exact (pi_lower hx h2).2
  · simp only [not_forall, not_not] at h2
    obtain ⟨n, hn⟩ := h2
    -- `x = n/2` with `n` even: `|cos(πx)| = 1`
    have hev : Even n := by
      rcases Int.even_or_odd n with hk | ⟨k, hk⟩
      · exact hk
      · exact absurd (by rw [hk] at hn; push_cast at hn; linarith) (hnh k)
    obtain ⟨k, rfl⟩ := hev
    have e : Real.pi * F32.val x = k * Real.pi := by
      have : F32.val x = k := by push_cast at hn; linarith
      rw [this]; ring
    rw [e, Real.cos_int_mul_pi, abs_zpow, abs_neg, abs_one, one_zpow]
    norm_num

/-! ## The two programs as one -/

/-- **`sinpi` in every mode** from the `.cr` program and a program correct in every mode. -/
theorem pcDual_sin (name : String) {f g : Fn1} (hf : SinPiSpec32 f.run none)
    (hg : ∀ m, SinPiSpec32RM m (g.runM m)) (m : Mode) :
    SinPiSpec32RM m ((F32.dualFn name f g).runM m) :=
  F32.dualFn_spec _ name (sinPiSpec32RM_of_cr hf) (fun m _ => hg m) m

/-- **`cospi` in every mode** from the `.cr` program and a program correct in every mode. -/
theorem pcDual_cos (name : String) {f g : Fn1} (hf : CosPiSpec32 f.run none)
    (hg : ∀ m, CosPiSpec32RM m (g.runM m)) (m : Mode) :
    CosPiSpec32RM m ((F32.dualFn name f g).runM m) :=
  F32.dualFn_spec _ name (cosPiSpec32RM_of_cr hf) (fun m _ => hg m) m

/-! ## `tanpi` -/

/-- Off the multiples of `1/2`, `|cos(πx)|` is at least `2^-51`. -/
private theorem cos_lower {x : Binary32} (hx : F32.Fin32 x) (h2 : ∀ n : ℤ, 2 * F32.val x ≠ n) :
    1 / 2 ^ 51 ≤ |Real.cos (Real.pi * F32.val x)| := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d2
  by_cases hA : 2 ^ (-29 : ℤ) ≤ |F32.val x|
  · have h22 : |F32.val x| < 2 ^ 22 := by
      by_contra hc
      obtain ⟨k, hk⟩ := pc_half_of_big hx (not_lt.1 hc)
      exact h2 k hk
    have h2a : ∀ k : ℤ, 2 * |F32.val x| ≠ k := by
      intro k e
      rcases abs_choice (F32.val x) with e' | e' <;> rw [e'] at e
      · exact h2 k e
      · exact h2 (-k) (by push_cast; linarith)
    obtain ⟨K, hK, -, -, -, -, hcv, -, hkc, -, hcos, -⟩ :=
      pcTan_path .nearest hx (Or.inr hA) (by linarith)
    have hrc : F64.val (pcRC .nearest x) = pcRR true (|F32.val x| - K) := by rw [hcv]; simp [pcRR]
    obtain ⟨c0, c1⟩ := pcRR_strict true hK h2a
    rw [← hrc] at c0 c1
    have c52 := pc_r52 c0 hkc
    have hsin := Real.mul_le_sin (x := Real.pi * F64.val (pcRC .nearest x)) (by positivity)
      (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * F64.val (pcRC .nearest x)) = 2 * F64.val (pcRC .nearest x) := by
      field_simp
    rw [e] at hsin
    have hs0 : 0 ≤ Real.sin (Real.pi * F64.val (pcRC .nearest x)) := by linarith
    rw [hcos, abs_mul, abs_of_nonneg hs0]
    have hg : |pcSgn (pcSgC .nearest x)| = 1 := by unfold pcSgn; split_ifs <;> simp
    rw [hg, one_mul]
    have c52' : (1 : ℝ) / 2 ^ 52 ≤ F64.val (pcRC .nearest x) := by
      rw [show (1 : ℝ) / 2 ^ 52 = 2 ^ (-52 : ℤ) by norm_num]; exact c52
    linarith only [hsin, c52']
  · have hA' : |F32.val x| ≤ 1 / 2 ^ 29 := by
      rw [show (1 : ℝ) / 2 ^ 29 = 2 ^ (-29 : ℤ) by norm_num]; linarith
    have ht : |Real.pi * F32.val x| ≤ 1 / 2 ^ 26 := by
      rw [abs_mul, abs_of_pos hpi]
      have := mul_le_mul hpi4.le hA' (abs_nonneg _) (by norm_num)
      linarith
    have ht1 : |Real.pi * F32.val x| ≤ 1 := ht.trans (by norm_num)
    have hb := Real.cos_bound ht1
    obtain ⟨b1, -⟩ := abs_le.1 hb
    have q2 : (Real.pi * F32.val x) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.pi * F32.val x)]
    have q4 : |Real.pi * F32.val x| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg _) ht1
    have hc : 1 / 4 ≤ Real.cos (Real.pi * F32.val x) := by nlinarith
    rw [abs_of_pos (by linarith)]
    linarith

/-- Off the multiples of `1/2`, `2^-148 ≤ |tan(πx)| ≤ 2^60`. -/
theorem pt_tan_bounds {x : Binary32} (hx : F32.Fin32 x) (h2 : ∀ n : ℤ, 2 * F32.val x ≠ n) :
    2 ^ (-148 : ℤ) ≤ |Real.tan (Real.pi * F32.val x)| ∧
      |Real.tan (Real.pi * F32.val x)| ≤ 2 ^ 60 := by
  have hc := cos_lower hx h2
  have hl := (pi_lower hx h2).1
  have hc1 := Real.abs_cos_le_one (Real.pi * F32.val x)
  have hs1 := Real.abs_sin_le_one (Real.pi * F32.val x)
  have hc0 : 0 < |Real.cos (Real.pi * F32.val x)| := lt_of_lt_of_le (by norm_num) hc
  rw [Real.tan_eq_sin_div_cos, abs_div]
  constructor
  · rw [le_div_iff₀ hc0]
    have := mul_le_mul_of_nonneg_left hc1 (by positivity : (0 : ℝ) ≤ 2 ^ (-148 : ℤ))
    nlinarith
  · rw [div_le_iff₀ hc0]
    have : (2 : ℝ) ^ 60 * (1 / 2 ^ 51) ≤ 2 ^ 60 * |Real.cos (Real.pi * F32.val x)| := by gcongr
    have e : (2 : ℝ) ^ 60 * (1 / 2 ^ 51) = 2 ^ 9 := by norm_num
    linarith

/-- **Round-to-nearest**: `tanpif`'s promise in `.nearest` gives the family's `.cr` promise. -/
theorem tanPiSpec32_of_RM {f : Binary32 → Binary32} (h : TanPiSpec32RM .nearest f) :
    TanPiSpec32 f none :=
  ⟨fun x hx h2 => acc_of_isRound_nearest (pt_tan_bounds hx h2).2 (h.1 x hx h2), h.2.1, h.2.2.1,
    h.2.2.2⟩

/-- **`tanpi`'s `.cr` promise is its promise in round-to-nearest-even.** -/
theorem tanPiSpec32RM_of_cr {f : Binary32 → Binary32} (h : TanPiSpec32 f none) :
    TanPiSpec32RM .nearest f :=
  ⟨fun x hx h2 => isRound_nearest_of_acc (pt_tan_bounds hx h2).1
    (h.1 x hx h2), h.2.1, h.2.2.1, h.2.2.2⟩

/-- **`tanpi` in every mode** from the `.cr` program and a program correct in every mode. -/
theorem pcDual_tan (name : String) {f g : Fn1} (hf : TanPiSpec32 f.run none)
    (hg : ∀ m, TanPiSpec32RM m (g.runM m)) (m : Mode) :
    TanPiSpec32RM m ((F32.dualFn name f g).runM m) :=
  F32.dualFn_spec _ name (tanPiSpec32RM_of_cr hf) (fun m _ => hg m) m

end Mathri.Pi
