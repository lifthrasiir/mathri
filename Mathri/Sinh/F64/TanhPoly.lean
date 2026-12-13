/-
The polynomial path of the binary64 `tanh` (`Mathri.Sinh.thPolyF`) on `2^-27 ≤ a < 1/8`: each
FMA step of Horner's scheme stays within `2^-51` of `P(s)`'s (`th_step`), `z·h` within `s·2^-50` of
`s·P(s)`, so `a + a·(z·h)` is within `a·2^-56` of `a·(1 + s·P(s))`, itself within `a·2^-58` of
`tanh a` (`Mathri.Sinh.tanh_poly`); the last FMA then rounds faithfully (`thPoly_spec`).
-/
module

public import Mathri.Sinh.F64.TanhFn
import Mathri.Real.Tanh
public import Mathri.Sin.F64.Kernel
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 Mathri.Sin FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The coefficients -/

set_option maxRecDepth 10000

theorem tc3 : Fin64 (d64 wTC3) ∧ val (d64 wTC3) = -6004799503160661 / 2 ^ 54 := by
  have := of_decodes (w := wTC3) (q := -6004799503160661 / 2 ^ 54) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩
theorem tc5 : Fin64 (d64 wTC5) ∧ val (d64 wTC5) = 4803839602528529 / 2 ^ 55 := by
  have := of_decodes (w := wTC5) (q := 4803839602528529 / 2 ^ 55) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩
theorem tc7 : Fin64 (d64 wTC7) ∧ val (d64 wTC7) = -1944411267690119 / 2 ^ 55 := by
  have := of_decodes (w := wTC7) (q := -1944411267690119 / 2 ^ 55) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩
theorem tc9 : Fin64 (d64 wTC9) ∧ val (d64 wTC9) = 3151725453510781 / 2 ^ 57 := by
  have := of_decodes (w := wTC9) (q := 3151725453510781 / 2 ^ 57) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩
theorem tc11 : Fin64 (d64 wTC11) ∧ val (d64 wTC11) = -5109307421409853 / 2 ^ 59 := by
  have := of_decodes (w := wTC11) (q := -5109307421409853 / 2 ^ 59) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩
theorem tc13 : Fin64 (d64 wTC13) ∧ val (d64 wTC13) = 258840103791599 / 2 ^ 56 := by
  have := of_decodes (w := wTC13) (q := 258840103791599 / 2 ^ 56) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩
theorem tc15 : Fin64 (d64 wTC15) ∧ val (d64 wTC15) = -6713851087910371 / 2 ^ 62 := by
  have := of_decodes (w := wTC15) (q := -6713851087910371 / 2 ^ 62) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

/-! ## Horner's scheme on reals -/

/-- One FMA step `h' = RN(z·h + c)` against `c + s·H`. -/
theorem th_step {z s h H c h' : ℝ} (hz : |z - s| ≤ s / 2 ^ 52) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 64)
    (hh : |h - H| ≤ 1 / 2 ^ 51) (hH : |H| ≤ 1 / 2) (hc : |c| ≤ 34 / 100)
    (e : |h' - (z * h + c)| ≤ 1 / 9007199254740992 * |z * h + c| + 1 / 2 ^ 200) :
    |h' - (c + s * H)| ≤ 1 / 2 ^ 51 ∧ |c + s * H| ≤ 1 / 2 ∧ |h'| ≤ 1 := by
  have hb : |h| ≤ 1 := by have := abs_sub_abs_le_abs_sub h H; linarith only [this, hh, hH]
  have k1 : |(z - s) * h| ≤ s / 2 ^ 52 * 1 := pm hz hb
  have k2 : |s * (h - H)| ≤ s * (1 / 2 ^ 51) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_left hh hs0
  have k3 : |s * H| ≤ s * (1 / 2) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_left hH hs0
  have d : z * h + c - (c + s * H) = (z - s) * h + s * (h - H) := by ring
  have k1' := abs_le.1 k1
  have k2' := abs_le.1 k2
  have k3' := abs_le.1 k3
  have hc' := abs_le.1 hc
  have b1 : |z * h + c - (c + s * H)| ≤ 1 / 2 ^ 56 := by
    rw [d, abs_le]; constructor <;> linarith only [k1'.1, k1'.2, k2'.1, k2'.2, hs, hs0]
  have b2 : |c + s * H| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith only [hc'.1, hc'.2, k3'.1, k3'.2, hs, hs0]
  have b1' := abs_le.1 b1
  have b2' := abs_le.1 b2
  have b3 : |z * h + c| ≤ 1 / 2 + 1 / 2 ^ 56 := by
    rw [abs_le]; constructor <;> linarith only [b1'.1, b1'.2, b2'.1, b2'.2]
  have e' := abs_le.1 e
  have ha := abs_nonneg (z * h + c)
  refine ⟨?_, b2, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [e'.1, e'.2, b1'.1, b1'.2, b3, ha]
  · rw [abs_le]; constructor <;> linarith only [e'.1, e'.2, b1'.1, b1'.2, b2'.1, b2'.2, b3, ha]

/-- The product `w = RN(z·h)` against `s·H`. -/
theorem th_last {z s h H w : ℝ} (hz : |z - s| ≤ s / 2 ^ 52) (hs0 : 1 / 2 ^ 54 ≤ s)
    (hh : |h - H| ≤ 1 / 2 ^ 51) (hH : |H| ≤ 1 / 2)
    (e : |w - z * h| ≤ 1 / 9007199254740992 * |z * h| + 1 / 2 ^ 200) :
    |w - s * H| ≤ s / 2 ^ 50 := by
  have hs : 0 ≤ s := le_trans (by norm_num) hs0
  have hb : |h| ≤ 1 := by have := abs_sub_abs_le_abs_sub h H; linarith only [this, hh, hH]
  have k1 : |(z - s) * h| ≤ s / 2 ^ 52 * 1 := pm hz hb
  have k2 : |s * (h - H)| ≤ s * (1 / 2 ^ 51) := by
    rw [abs_mul, abs_of_nonneg hs]; exact mul_le_mul_of_nonneg_left hh hs
  have k3 : |s * H| ≤ s * (1 / 2) := by
    rw [abs_mul, abs_of_nonneg hs]; exact mul_le_mul_of_nonneg_left hH hs
  have d : z * h - s * H = (z - s) * h + s * (h - H) := by ring
  have k1' := abs_le.1 k1
  have k2' := abs_le.1 k2
  have k3' := abs_le.1 k3
  have b1 : |z * h - s * H| ≤ s / 2 ^ 52 + s / 2 ^ 51 := by
    rw [d, abs_le]; constructor <;> linarith only [k1'.1, k1'.2, k2'.1, k2'.2]
  have b1' := abs_le.1 b1
  have b3 : |z * h| ≤ s := by
    rw [abs_le]; constructor <;> linarith only [b1'.1, b1'.2, k3'.1, k3'.2, hs]
  have e' := abs_le.1 e
  rw [abs_le]; constructor <;> linarith only [e'.1, e'.2, b1'.1, b1'.2, b3, hs0]

/-! ## The path -/

/-- **The polynomial path is faithful** on `2^-27 ≤ a < 1/8`. -/
theorem thPoly_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 27 ≤ val a) (h1 : val a < 1 / 8) :
    Fin64 (thPolyF a) ∧ |val (thPolyF a) - Real.tanh (val a)| ≤ ulp (Real.tanh (val a)) := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have aa : |val a| ≤ 1 / 8 := by rw [abs_of_pos ha0]; exact h1.le
  set s := val a ^ 2 with hsd
  have hs0 : 1 / 2 ^ 54 ≤ s := by
    have : (1 / 2 ^ 27 : ℝ) ^ 2 ≤ val a ^ 2 := pow_le_pow_left₀ (by norm_num) h0 2
    rw [hsd]; norm_num at this ⊢; linarith only [this]
  have hs1 : s ≤ 1 / 64 := by rw [hsd]; nlinarith only [ha0, h1]
  have hsp : 0 ≤ s := le_trans (by norm_num) hs0
  -- `z`
  obtain ⟨fz, ez, -⟩ := rn_mul fa fa aa aa (by norm_num)
  have ez' := weaken_η ez
  rw [← sq, ← hsd, abs_of_nonneg hsp] at ez'
  have hz : |val (a * a) - s| ≤ s / 2 ^ 52 := by
    have := abs_le.1 ez'
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hs0]
  have az : |val (a * a)| ≤ 1 := by
    have := abs_le.1 hz; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hs1, hsp]
  obtain ⟨f3, v3⟩ := tc3
  obtain ⟨f5, v5⟩ := tc5
  obtain ⟨f7, v7⟩ := tc7
  obtain ⟨f9, v9⟩ := tc9
  obtain ⟨f11, v11⟩ := tc11
  obtain ⟨f13, v13⟩ := tc13
  obtain ⟨f15, v15⟩ := tc15
  have c3 : |val (d64 wTC3)| ≤ 34 / 100 := by
    rw [v3, abs_le]; constructor <;> norm_num
  have c5 : |val (d64 wTC5)| ≤ 34 / 100 := by
    rw [v5, abs_le]; constructor <;> norm_num
  have c7 : |val (d64 wTC7)| ≤ 34 / 100 := by
    rw [v7, abs_le]; constructor <;> norm_num
  have c9 : |val (d64 wTC9)| ≤ 34 / 100 := by
    rw [v9, abs_le]; constructor <;> norm_num
  have c11 : |val (d64 wTC11)| ≤ 34 / 100 := by
    rw [v11, abs_le]; constructor <;> norm_num
  have c13 : |val (d64 wTC13)| ≤ 34 / 100 := by
    rw [v13, abs_le]; constructor <;> norm_num
  have c15 : |val (d64 wTC15)| ≤ 34 / 100 := by
    rw [v15, abs_le]; constructor <;> norm_num
  have a1 : ∀ c : ℝ, |c| ≤ 34 / 100 → |c| ≤ 1 := fun c h => h.trans (by norm_num)
  have a15 : |val (d64 wTC15) - val (d64 wTC15)| ≤ 1 / 2 ^ 51 := by simp
  -- Horner
  simp only [thPolyF]
  obtain ⟨g13, e13, -⟩ := rn_fma fz f15 f13 az (a1 _ c15) (a1 _ c13) (by norm_num)
  obtain ⟨d13, b13, a13⟩ := th_step hz hsp hs1 a15 (c15.trans (by norm_num)) c13 (weaken_η e13)
  obtain ⟨g11, e11, -⟩ := rn_fma fz g13 f11 az a13 (a1 _ c11) (by norm_num)
  obtain ⟨d11, b11, a11⟩ := th_step hz hsp hs1 d13 b13 c11 (weaken_η e11)
  obtain ⟨g9, e9, -⟩ := rn_fma fz g11 f9 az a11 (a1 _ c9) (by norm_num)
  obtain ⟨d9, b9, a9⟩ := th_step hz hsp hs1 d11 b11 c9 (weaken_η e9)
  obtain ⟨g7, e7, -⟩ := rn_fma fz g9 f7 az a9 (a1 _ c7) (by norm_num)
  obtain ⟨d7, b7, a7⟩ := th_step hz hsp hs1 d9 b9 c7 (weaken_η e7)
  obtain ⟨g5, e5, -⟩ := rn_fma fz g7 f5 az a7 (a1 _ c5) (by norm_num)
  obtain ⟨d5, b5, a5⟩ := th_step hz hsp hs1 d7 b7 c5 (weaken_η e5)
  obtain ⟨g3, e3, -⟩ := rn_fma fz g5 f3 az a5 (a1 _ c3) (by norm_num)
  obtain ⟨d3, b3, a3⟩ := th_step hz hsp hs1 d5 b5 c3 (weaken_η e3)
  obtain ⟨gw, ew, aw⟩ := rn_mul fz g3 az a3 (by norm_num)
  have dw := th_last hz hs0 d3 b3 (weaken_η ew)
  -- the exact polynomial is `thP s`
  have hP : val (d64 wTC3) + s * (val (d64 wTC5) + s * (val (d64 wTC7) + s * (val (d64 wTC9) +
      s * (val (d64 wTC11) + s * (val (d64 wTC13) + s * val (d64 wTC15)))))) = thP s := by
    rw [v3, v5, v7, v9, v11, v13, v15, thP]
  rw [hP] at dw
  generalize ExecFloat.Binary.fma (a * a) _ (d64 wTC3) = h at gw aw dw
  generalize a * a * h = w at gw aw dw
  obtain ⟨fy, -, -⟩ := rn_fma fa gw fa aa (B := 3) (C := 1 / 8) (by linarith only [aw])
    (by rw [abs_of_pos ha0]; exact h1.le) (by norm_num)
  refine ⟨fy, ?_⟩
  rw [fma_val fy]
  apply faithful
  -- `a + a·w` against `tanh a`
  have tp := tanh_poly ha0.le h1.le
  rw [← hsd] at tp
  have k : |val a * val w - val a * (s * thP s)| ≤ val a * (s / 2 ^ 50) := by
    rw [← mul_sub, abs_mul, abs_of_pos ha0]; exact mul_le_mul_of_nonneg_left dw ha0.le
  have ks : val a * (s / 2 ^ 50) ≤ val a / 2 ^ 56 := by
    rw [show val a / 2 ^ 56 = val a * (1 / 64 / 2 ^ 50) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [hs1]) ha0.le
  have m : |val a * (s * thP s)| ≤ val a * (s * (1 / 2)) := by
    rw [abs_mul, abs_of_pos ha0]; exact mul_le_mul_of_nonneg_left (thP_small hsp hs1) ha0.le
  have m2 : val a * (s * (1 / 2)) ≤ val a * (1 / 128) :=
    mul_le_mul_of_nonneg_left (by linarith only [hs1]) ha0.le
  have m' := abs_le.1 m
  have k' := abs_le.1 k
  rw [show val a * (1 + s * thP s) = val a + val a * (s * thP s) by ring] at tp
  have tp' := abs_le.1 tp
  have hu := ulp_ge (Real.tanh (val a))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hT := le_abs_self (Real.tanh (val a))
  rw [abs_le]; constructor <;>
    linarith only [m'.1, m'.2, m2, k'.1, k'.2, ks, tp'.1, tp'.2, hu, hT, ha0]

end Mathri.Sinh
