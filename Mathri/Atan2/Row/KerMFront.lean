/-
The constant angle of the every-mode kernel `Mathri.Atan2.Row.KerM`: `fh + l` is `C + g·t` up to `2^-95·|F|`
(`km_front`).
-/
module

public import Mathri.Atan2.Row.KerM
public import Mathri.Atan2.Row.Arg
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.Atan2.F64.P0.RowRed
import Mathri.Atan2.F64.P0.RowSpec
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The constant of the row leads the angle of the centre. -/
private theorem km_ord {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg κ F H A₀ C₀ a b c t C g) :
    val C = 0 ∨ (1 / 2 ^ 100 ≤ |val C| ∧ val t ≤ |val C|) := by
  have hκ0 : 0 < κ := by linarith only [A.κ0]
  have hA4 : A₀ ≤ Real.pi / 4 := by
    rw [A.eA, ← Real.arctan_one]; exact Real.arctan_strictMono.monotone A.c1
  rcases A.C_ge with h | h
  · left
    have := A.eC
    rw [h, abs_zero, mul_zero, sub_zero] at this
    exact abs_nonpos_iff.1 this
  · right
    have k1 := abs_sub_abs_le_abs_sub C₀ (val C)
    rw [abs_sub_comm] at k1
    have k2 := A.eC
    have k3 := mul_le_mul_of_nonneg_left hA4 hκ0.le
    have k4 := (abs_le.1 A.et).2
    have k5 := mul_le_mul A.κ0 (show (1 : ℝ) ≤ Real.pi / 2 by linarith only [Real.pi_gt_three])
      (by norm_num) hκ0.le
    constructor <;> linarith only [k1, k2, k3, k4, k5, h, A.t0]

/-- **The constant angle** `C₀ + g·κ·A₀`: `fh` and what it misses. -/
theorem km_front {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg κ F H A₀ C₀ a b c t C g) (m : Mode)
    (hF : 1 / 2 ^ 61 ≤ |F|) :
    Fin64 (kmFront m t C g).1 ∧ Fin64 (kmFront m t C g).2 ∧
      |val (kmFront m t C g).1 + val (kmFront m t C g).2 - (val g * val t + val C)| ≤ |F| / 2 ^ 95 ∧
      |val (kmFront m t C g).2| ≤ |F| / 2 ^ 48 ∧ |val (kmFront m t C g).1| ≤ 7 ∧
      |val (kmFront m t C g).1| ≤ 5 * |F| ∧ |C₀| + 2 * val t ≤ 4.02 * |F| ∧
      (val (kmFront m t C g).1 = 0 ∨ (1 / 2 ^ 100 ≤ |val (kmFront m t C g).1| ∧
        κ * |H| ≤ 0.99 * |val (kmFront m t C g).1| ∧ |F| ≤ 1.2 * |val (kmFront m t C g).1|)) := by
  have hS := (kc_front A hF true).2.2.2.2.2.2.1
  have g1 := A.g1
  have hF0 : 0 < |F| := lt_of_lt_of_le (by positivity) hF
  have hκ0 : 0 < κ := by linarith only [A.κ0]
  have gt : |val g * val t| = val t := by rw [abs_mul, g1, one_mul, abs_of_nonneg A.t0]
  have t1 := A.t1
  have t0 := A.t0
  have C4 := A.C4
  have hC0 := abs_nonneg C₀
  have hCC : |val C| ≤ |C₀| * (1 + 1 / 2 ^ 53) := by
    have := abs_le_of_sub A.eC; linarith only [this]
  have hX := abs_add_le (val g * val t) (val C)
  rw [gt] at hX
  have hXF : |val g * val t + val C| ≤ 4.03 * |F| := by linarith only [hX, hCC, hS, t0, hF0]
  have tη : 1 / 2 ^ 1000 ≤ |F| / 2 ^ 400 := by
    have := div_le_div_of_nonneg_right hF (show (0 : ℝ) ≤ 2 ^ 400 by positivity)
    exact le_trans (by norm_num) this
  have ta : |F| / 2 ^ 400 ≤ 0.001 / 2 ^ 104 * |F| := by
    have : (1 : ℝ) / 2 ^ 400 ≤ 0.001 / 2 ^ 104 := by norm_num
    have := mul_le_mul_of_nonneg_right this hF0.le; linarith only [this]
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have ggt : OnGrid (val g * val t) := by
    rcases abs_cases (val g) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at g1
    · rw [g1, one_mul]; exact onGrid_val A.ft
    · rw [show val g = -1 by linarith only [g1], neg_one_mul]; exact onGrid_neg (onGrid_val A.ft)
  have vfh := (fmaM_val m A.fg A.ft A.fC (le_trans (by linarith only [hX, t1, C4] : _ ≤ (5 : ℝ))
    (le_trans (by norm_num) big))).2
  obtain ⟨ffh, efh, -⟩ := am_fmaM m A.fg A.ft A.fC g1.le (show |val t| ≤ 1 by rwa [abs_of_nonneg t0]) C4 (by norm_num)
  unfold kmFront
  dsimp only
  have gCf : OnGrid (val C - val (ExecFloat.Binary.fma g t C m)) := by
    rw [vfh]
    rcases km_ord A with h | ⟨h1, h2⟩
    · rw [h, add_zero, roundAtM_of_onGrid m ggt, zero_sub]; exact onGrid_neg ggt
    · rw [add_comm]
      exact f2s_first_onGrid m (onGrid_val A.fC) ggt (by rw [gt]; exact h2) (le_trans (by norm_num) h1)
  generalize ExecFloat.Binary.fma g t C m = fh at *
  have dX : |val g * val t + val C - val fh| ≤ 4.04 / 2 ^ 52 * |F| := by
    rw [abs_sub_comm]; linarith only [efh, hXF, tη, ta, hF0]
  have hf5 : |val fh| ≤ 5 * |F| := by
    have := abs_le_of_sub efh; linarith only [this, hXF, tη, ta, hF0]
  have hf7 : |val fh| ≤ 7 := by
    have := abs_le_of_sub efh
    have t : (5 : ℝ) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 := by norm_num
    linarith only [this, hX, t1, C4, t]
  have hd : |val C - val fh| ≤ 16 := by
    have := abs_sub (val C) (val fh); linarith only [this, C4, hf7]
  obtain ⟨fd, vd⟩ := subM_exact m A.fC ffh (hd.trans (le_trans (by norm_num) big)) gCf
  have bd : |val (ExecFloat.Binary.sub C fh m)| ≤ 16 := by rw [vd]; exact hd
  obtain ⟨fl, el, -⟩ := am_fmaM m A.fg A.ft fd g1.le (show |val t| ≤ 1 by rwa [abs_of_nonneg t0]) bd (by norm_num)
  rw [vd, show val g * val t + (val C - val fh) = val g * val t + val C - val fh by ring] at el
  generalize ExecFloat.Binary.fma g t (ExecFloat.Binary.sub C fh m) m = l at *
  refine ⟨ffh, fl, ?_, ?_, hf7, hf5, hS, ?_⟩
  · rw [show val fh + val l - (val g * val t + val C) = val l - (val g * val t + val C - val fh) by ring]
    linarith only [el, dX, tη, ta, hF0]
  · have := abs_le_of_sub el; linarith only [this, dX, tη, ta, hF0]
  rcases A.cases with ⟨-, h1, h2, -⟩ | ⟨h, -⟩
  · left
    have hC : val C = 0 := by
      have := A.eC
      rw [h2, abs_zero, mul_zero, sub_zero] at this
      exact abs_nonpos_iff.1 this
    rw [vfh, h1, hC, mul_zero, add_zero]
    exact roundAtM_of_onGrid m onGrid_zero
  · right
    have e : F = (val g * val t + val C) - (val C - C₀) - val g * (val t - κ * A₀) +
        val g * (κ * Real.arctan H) := by linear_combination A.eF
    have k1 := abs_add_le ((val g * val t + val C) - (val C - C₀) -
      val g * (val t - κ * A₀)) (val g * (κ * Real.arctan H))
    rw [← e] at k1
    have k2 := abs_sub ((val g * val t + val C) - (val C - C₀)) (val g * (val t - κ * A₀))
    have k3 := abs_sub (val g * val t + val C) (val C - C₀)
    have k5 : |val g * (val t - κ * A₀)| ≤ val t / 2 ^ 52 := by rw [abs_mul, g1, one_mul]; exact A.et
    have k6 : |val g * (κ * Real.arctan H)| ≤ κ * |H| := by
      rw [abs_mul, g1, one_mul, abs_mul, abs_of_pos hκ0]
      exact mul_le_mul_of_nonneg_left (Mathri.Real.abs_arctan_le H) hκ0.le
    have k7 := A.eC
    have k8 := abs_sub_abs_le_abs_sub (val g * val t + val C) (val g * val t + val C - val fh)
    rw [sub_sub_cancel] at k8
    have h8 : 0.863 * |F| ≤ |val fh| := by
      linarith only [k1, k2, k3, k5, k6, k7, k8, dX, h, hS, t0, hC0, hF0]
    exact ⟨by linarith only [h8, hF], by linarith only [h8, h, hF0], by linarith only [h8, hF0]⟩

end Mathri.Atan2.Row
