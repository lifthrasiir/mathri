/-
The polynomial path of the binary64 `tanh` program of every mode (`Mathri.Sinh.thaPoly`) on
`2^-27 ≤ a < 1/8`, every operation within `2^-52·|v| + 2^-199` of its exact result `v`
(`Mathri.Exp2.weakM`): each FMA step of Horner's scheme stays within `2^-51` of `P(s)`'s
(`tha_step`, as `p0`'s `Mathri.Sinh.th_step` with twice the error), `z·h` within `s·2^-49` of
`s·P(s)` (`tha_last`), and `a + a·(z·h)` within `11·2^-58·a` of `tanh a` with
`Mathri.Sinh.tanh_poly` (`thaPoly_real`); `fixDD` then ends faithful (`thaPoly_spec`).
-/
module

public import Mathri.Sinh.F64.AnyMode.TanhFn
import Mathri.Sinh.F64.TanhPoly
import Mathri.Real.Tanh
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- One FMA step `h' = fma(z, h, c)` in any mode, against `c + s·H`. -/
theorem tha_step {z s h H c h' : ℝ} (hz : |z - s| ≤ s / 2 ^ 51) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 64)
    (hh : |h - H| ≤ 1 / 2 ^ 51) (hH : |H| ≤ 1 / 2) (hc : |c| ≤ 34 / 100)
    (e : |h' - (z * h + c)| ≤ 1 / 4503599627370496 * |z * h + c| + 1 / 2 ^ 199) :
    |h' - (c + s * H)| ≤ 1 / 2 ^ 51 ∧ |c + s * H| ≤ 1 / 2 ∧ |h'| ≤ 1 := by
  have hb : |h| ≤ 1 := by have := abs_sub_abs_le_abs_sub h H; linarith only [this, hh, hH]
  have k1 : |(z - s) * h| ≤ s / 2 ^ 51 * 1 := pm hz hb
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

/-- The product `w = z·h` in any mode, against `s·H`. -/
theorem tha_last {z s h H w : ℝ} (hz : |z - s| ≤ s / 2 ^ 51) (hs0 : 1 / 2 ^ 54 ≤ s)
    (hh : |h - H| ≤ 1 / 2 ^ 51) (hH : |H| ≤ 1 / 2)
    (e : |w - z * h| ≤ 1 / 4503599627370496 * |z * h| + 1 / 2 ^ 199) :
    |w - s * H| ≤ s / 2 ^ 49 := by
  have hs : 0 ≤ s := le_trans (by norm_num) hs0
  have hb : |h| ≤ 1 := by have := abs_sub_abs_le_abs_sub h H; linarith only [this, hh, hH]
  have k1 : |(z - s) * h| ≤ s / 2 ^ 51 * 1 := pm hz hb
  have k2 : |s * (h - H)| ≤ s * (1 / 2 ^ 51) := by
    rw [abs_mul, abs_of_nonneg hs]; exact mul_le_mul_of_nonneg_left hh hs
  have k3 : |s * H| ≤ s * (1 / 2) := by
    rw [abs_mul, abs_of_nonneg hs]; exact mul_le_mul_of_nonneg_left hH hs
  have d : z * h - s * H = (z - s) * h + s * (h - H) := by ring
  have k1' := abs_le.1 k1
  have k2' := abs_le.1 k2
  have k3' := abs_le.1 k3
  have b1 : |z * h - s * H| ≤ s / 2 ^ 51 + s / 2 ^ 51 := by
    rw [d, abs_le]; constructor <;> linarith only [k1'.1, k1'.2, k2'.1, k2'.2]
  have b1' := abs_le.1 b1
  have b3 : |z * h| ≤ s := by
    rw [abs_le]; constructor <;> linarith only [b1'.1, b1'.2, k3'.1, k3'.2, hs]
  have e' := abs_le.1 e
  rw [abs_le]; constructor <;> linarith only [e'.1, e'.2, b1'.1, b1'.2, b3, hs0]

/-- The path on reals: `l = a·w` rounded, `w` within `s·2^-49` of `s·P`, against `V = tanh a`. -/
theorem thaPoly_real {a s P w l V : ℝ} (ha1 : 1 / 2 ^ 27 ≤ a) (hs : s ≤ 1 / 64)
    (hP : |s * P| ≤ s * (1 / 2)) (dw : |w - s * P| ≤ s / 2 ^ 49)
    (el : |l - a * w| ≤ 1 / 4503599627370496 * |a * w| + 1 / 2 ^ 199)
    (tp : |V - a * (1 + s * P)| ≤ a / 2 ^ 58) :
    |a + l - V| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |V| ∧ |l| ≤ |a| / 4 ∧ a / 2 ≤ V := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha1
  have k : |a * w - a * (s * P)| ≤ a * (s / 2 ^ 49) := by
    rw [← mul_sub, abs_mul, abs_of_pos ha0]; exact mul_le_mul_of_nonneg_left dw ha0.le
  have ks : a * (s / 2 ^ 49) ≤ a * (1 / 2 ^ 55) :=
    mul_le_mul_of_nonneg_left (by linarith only [hs]) ha0.le
  have m : |a * (s * P)| ≤ a * (s * (1 / 2)) := by
    rw [abs_mul, abs_of_pos ha0]; exact mul_le_mul_of_nonneg_left hP ha0.le
  have m2 : a * (s * (1 / 2)) ≤ a * (1 / 128) :=
    mul_le_mul_of_nonneg_left (by linarith only [hs]) ha0.le
  have k' := abs_le.1 k
  have m' := abs_le.1 m
  have aw : |a * w| ≤ a / 64 := by
    rw [abs_le]; constructor <;> linarith only [k'.1, k'.2, ks, m'.1, m'.2, m2, ha0]
  have el' := abs_le.1 el
  have dl : |l - a * w| ≤ a / 2 ^ 57 := by
    rw [abs_le]; constructor <;> linarith only [el'.1, el'.2, aw, ha1]
  have dl' := abs_le.1 dl
  have aw' := abs_le.1 aw
  rw [show a * (1 + s * P) = a + a * (s * P) by ring] at tp
  have tp' := abs_le.1 tp
  have hV : a / 2 ≤ V := by linarith only [tp'.1, m'.1, m2, ha0]
  refine ⟨?_, ?_, hV⟩
  · rw [abs_of_pos (by linarith only [hV, ha0] : (0 : ℝ) < V), abs_le]
    constructor <;> linarith only [tp'.1, tp'.2, dl'.1, dl'.2, k'.1, k'.2, ks, m'.1, m2, ha0]
  · rw [abs_of_pos ha0, abs_le]; constructor <;> linarith only [dl'.1, dl'.2, aw'.1, aw'.2, ha0]

set_option maxHeartbeats 1000000 in
/-- **The polynomial path is faithful** in round-down, round-up and round-toward-zero on
`2^-27 ≤ a < 1/8`. -/
theorem thaPoly_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {a : Binary64}
    (fa : Fin64 a) (h0 : 1 / 2 ^ 27 ≤ val a) (h1 : val a < 1 / 8) :
    Fin64 (thaPoly m a) ∧ |val (thaPoly m a) - Real.tanh (val a)| ≤ ulp (Real.tanh (val a)) := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have aa : |val a| ≤ 1 / 8 := by rw [abs_of_pos ha0]; exact h1.le
  set s := val a ^ 2 with hsd
  have hs0 : 1 / 2 ^ 54 ≤ s := by
    have : (1 / 2 ^ 27 : ℝ) ^ 2 ≤ val a ^ 2 := pow_le_pow_left₀ (by norm_num) h0 2
    rw [hsd]; norm_num at this ⊢; linarith only [this]
  have hs1 : s ≤ 1 / 64 := by
    have : val a ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ ha0.le h1.le 2
    rw [hsd]; norm_num at this ⊢; linarith only [this]
  have hsp : 0 ≤ s := le_trans (by norm_num) hs0
  -- `z`
  obtain ⟨fz, ez, -⟩ := rm_mul m fa fa aa aa (by norm_num)
  have ez' := weakM ez
  rw [← sq, ← hsd, abs_of_nonneg hsp] at ez'
  have hz : |val (ExecFloat.Binary.mul a a m) - s| ≤ s / 2 ^ 51 := by
    have := abs_le.1 ez'
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hs0]
  have az : |val (ExecFloat.Binary.mul a a m)| ≤ 1 := by
    have := abs_le.1 hz; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hs1, hsp]
  obtain ⟨f3, v3⟩ := tc3
  obtain ⟨f5, v5⟩ := tc5
  obtain ⟨f7, v7⟩ := tc7
  obtain ⟨f9, v9⟩ := tc9
  obtain ⟨f11, v11⟩ := tc11
  obtain ⟨f13, v13⟩ := tc13
  obtain ⟨f15, v15⟩ := tc15
  have c3 : |val (d64 wTC3)| ≤ 34 / 100 := by rw [v3, abs_le]; constructor <;> norm_num
  have c5 : |val (d64 wTC5)| ≤ 34 / 100 := by rw [v5, abs_le]; constructor <;> norm_num
  have c7 : |val (d64 wTC7)| ≤ 34 / 100 := by rw [v7, abs_le]; constructor <;> norm_num
  have c9 : |val (d64 wTC9)| ≤ 34 / 100 := by rw [v9, abs_le]; constructor <;> norm_num
  have c11 : |val (d64 wTC11)| ≤ 34 / 100 := by rw [v11, abs_le]; constructor <;> norm_num
  have c13 : |val (d64 wTC13)| ≤ 34 / 100 := by rw [v13, abs_le]; constructor <;> norm_num
  have c15 : |val (d64 wTC15)| ≤ 34 / 100 := by rw [v15, abs_le]; constructor <;> norm_num
  have a1 : ∀ c : ℝ, |c| ≤ 34 / 100 → |c| ≤ 1 := fun c h => h.trans (by norm_num)
  have a15 : |val (d64 wTC15) - val (d64 wTC15)| ≤ 1 / 2 ^ 51 := by simp
  -- Horner
  unfold thaPoly
  dsimp only
  obtain ⟨g13, e13, -⟩ := rm_fma m fz f15 f13 az (a1 _ c15) (a1 _ c13) (by norm_num)
  obtain ⟨d13, b13, a13⟩ := tha_step hz hsp hs1 a15 (c15.trans (by norm_num)) c13 (weakM e13)
  obtain ⟨g11, e11, -⟩ := rm_fma m fz g13 f11 az a13 (a1 _ c11) (by norm_num)
  obtain ⟨d11, b11, a11⟩ := tha_step hz hsp hs1 d13 b13 c11 (weakM e11)
  obtain ⟨g9, e9, -⟩ := rm_fma m fz g11 f9 az a11 (a1 _ c9) (by norm_num)
  obtain ⟨d9, b9, a9⟩ := tha_step hz hsp hs1 d11 b11 c9 (weakM e9)
  obtain ⟨g7, e7, -⟩ := rm_fma m fz g9 f7 az a9 (a1 _ c7) (by norm_num)
  obtain ⟨d7, b7, a7⟩ := tha_step hz hsp hs1 d9 b9 c7 (weakM e7)
  obtain ⟨g5, e5, -⟩ := rm_fma m fz g7 f5 az a7 (a1 _ c5) (by norm_num)
  obtain ⟨d5, b5, a5⟩ := tha_step hz hsp hs1 d7 b7 c5 (weakM e5)
  obtain ⟨g3, e3, -⟩ := rm_fma m fz g5 f3 az a5 (a1 _ c3) (by norm_num)
  obtain ⟨d3, b3, a3⟩ := tha_step hz hsp hs1 d5 b5 c3 (weakM e3)
  obtain ⟨gw, ew, aw⟩ := rm_mul m fz g3 az a3 (by norm_num)
  have dw := tha_last hz hs0 d3 b3 (weakM ew)
  have hP : val (d64 wTC3) + s * (val (d64 wTC5) + s * (val (d64 wTC7) + s * (val (d64 wTC9) +
      s * (val (d64 wTC11) + s * (val (d64 wTC13) + s * val (d64 wTC15)))))) = thP s := by
    rw [v3, v5, v7, v9, v11, v13, v15, thP]
  rw [hP] at dw
  generalize ExecFloat.Binary.mul (ExecFloat.Binary.mul a a m) _ m = w at gw aw dw
  obtain ⟨gl, el, -⟩ := rm_mul m fa gw aa (aw.trans (by norm_num : 2 * (1 * 1) + 1 ≤ (3 : ℝ)))
    (by norm_num)
  have tp := tanh_poly ha0.le h1.le
  rw [← hsd] at tp
  obtain ⟨hV, hl, hpos⟩ := thaPoly_real h0 hs1 (thP_small hsp hs1) dw (weakM el) tp
  exact fixDD_faithful hm fa gl (by rw [abs_of_pos ha0]; exact le_trans (by norm_num) h0)
    (by rw [abs_of_pos ha0]; exact h1.le.trans (by norm_num)) hl
    (by
      have t : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 28 := by norm_num
      rw [abs_of_pos (by linarith only [hpos, ha0])]
      exact t.trans (by linarith only [hpos, h0])) hV

end Mathri.Sinh
