/-
The error of the scaled root (`Mathri.Complex.Sqrt.Scale`): `hF` is `c · hypot(x, y)` within a
little more than its rounding (`hF_near`), and `tF` the larger part of the root within `2U`
(`tF_near`).
-/
module

public import Mathri.Complex.Sqrt.Scale
import Mathri.F64.Scale
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val zero64)
open Hypot (norm)

/-- The range of `c · hypot(x, y)`. -/
theorem cn_range {X Y : Binary64} {s : Bool} (hX : Fin64 X) (hY : Fin64 Y)
    (hs : ScOk s |val X| |val Y|) (h0 : ¬ (val X = 0 ∧ val Y = 0)) :
    1 / 2 ^ 955 ≤ cR s * norm (val X) (val Y) ∧ cR s * norm (val X) (val Y) ≤ 2 ^ 964 := by
  have n1 := abs_le_norm (val X) (val Y)
  have n2 := abs_le_norm' (val X) (val Y)
  have n3 := norm_le_add (val X) (val Y)
  cases s
  · have hs' : 1 ≤ |val X| ∨ 1 ≤ |val Y| := hs
    have hN : 1 ≤ norm (val X) (val Y) := hs'.elim (fun h => h.trans n1) (fun h => h.trans n2)
    have b1 := val_lt hX
    have b2 := val_lt hY
    unfold cR
    rw [ite_eq_right (by decide)]
    constructor
    · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hN)
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    · rw [one_div, inv_mul_le_iff₀ (by positivity), ← pow_add, show 61 + 964 = 1024 + 1 from rfl,
        pow_succ]
      generalize (2 : ℝ) ^ 1024 = p at *
      linarith only [n3, b1, b2]
  · have hs' : |val X| < 1 ∧ |val Y| < 1 := hs
    have hN : 1 / 2 ^ 1074 ≤ norm (val X) (val Y) := by
      rw [show (1 : ℝ) / 2 ^ 1074 = 2 ^ (-1074 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
      by_cases hx : val X = 0
      · exact (val_ge hY fun h => h0 ⟨hx, h⟩).trans n2
      · exact (val_ge hX hx).trans n1
    unfold cR
    rw [ite_eq_left rfl]
    constructor
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hN (by positivity))
      rw [show 1074 = 119 + 955 from rfl, pow_add, mul_one_div, div_mul_cancel_left₀ (by positivity),
        one_div]
    · have h2 : norm (val X) (val Y) ≤ 2 := by linarith only [n3, hs'.1, hs'.2]
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)

private theorem tiny : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 2 ^ 100 * (1 / 2 ^ 955) := by
  rw [one_div_mul_one_div, ← pow_add, zpow_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  rw [show ((2 : ℝ) ^ (1074 : ℤ)) = 2 ^ 1074 from zpow_ofNat 2 1074]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

private theorem p1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := zpow_ofNat 2 1023

/-- A scaled part. -/
theorem sc_near {X : Binary64} (hX : Fin64 X) (s : Bool) (hb : cR s * |val X| ≤ 2 ^ 964) :
    Fin64 (X * cF s) ∧ |val (X * cF s) - cR s * val X| ≤ 2 ^ (-1074 : ℤ) ∧
      (s = true → val (X * cF s) = cR s * val X) := by
  obtain ⟨c1, c2⟩ := cF_spec s
  have hf : Fin64 (X * cF s) := by
    refine F64.mul_fin hX c1 ?_
    rw [c2, abs_mul, abs_of_pos (cR_pos s), mul_comm, p1023]
    exact hb.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hv := F64.mul_val hf
  have hr := rn_scale (F64.onGrid_val hX) (if s then 119 else -61)
  rw [← cR_zpow] at hr
  rw [c2] at hv
  rw [hv, mul_comm (cR s)]
  exact ⟨hf, hr.1, fun h => hr.2 (by rw [h]; norm_num)⟩

variable {h : Fn2D} {X Y : Binary64} {s : Bool}

/-- `hypot(cx, cy)`, with the scaled `x`. -/
theorem hF_near (hh : Hypot.HypotSpec64CR h.run) (hX : Fin64 X) (hY : Fin64 Y)
    (hs : ScOk s |val X| |val Y|) (h0 : ¬ (val X = 0 ∧ val Y = 0)) :
    Fin64 (hF h X Y s) ∧ |val (hF h X Y s) - cR s * norm (val X) (val Y)| ≤
      (1 / 2 ^ 53 + 1 / 2 ^ 90) * (cR s * norm (val X) (val Y)) := by
  obtain ⟨r1, r2⟩ := cn_range hX hY hs h0
  have hc := (cR_pos s).le
  obtain ⟨x1, x2, -⟩ := sc_near hX s
    ((mul_le_mul_of_nonneg_left (abs_le_norm (val X) (val Y)) hc).trans r2)
  obtain ⟨y1, y2, -⟩ := sc_near hY s
    ((mul_le_mul_of_nonneg_left (abs_le_norm' (val X) (val Y)) hc).trans r2)
  have hl := norm_lip (val (X * cF s)) (val (Y * cF s)) (cR s * val X) (cR s * val Y)
  rw [norm_scale hc] at hl
  have t := tiny
  have pu : (2 : ℝ) ^ 964 ≤ 2 ^ 970 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have pv : (2 : ℝ) ^ 970 * 4 ≤ 2 ^ 1023 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have e24 : (2 : ℝ) ^ 1024 = 2 ^ 1023 * 2 := pow_succ 2 1023
  have hr22 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 955 / 2 := by
    rw [div_div, ← pow_succ, zpow_neg, one_div]
    refine inv_anti₀ (by positivity) ?_
    rw [show ((2 : ℝ) ^ (1022 : ℤ)) = 2 ^ 1022 from zpow_ofNat 2 1022]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hd := abs_le.1 (hl.trans (add_le_add x2 y2))
  have hnn := norm_nonneg' (val (X * cF s)) (val (Y * cF s))
  have lp : (0 : ℝ) < 1 / 2 ^ 955 := by positivity
  have lq : (1 : ℝ) / 2 ^ 955 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have pq : (1 : ℝ) ≤ 2 ^ 970 := one_le_pow₀ (by norm_num)
  have ho : norm (val (X * cF s)) (val (Y * cF s)) < F64.ovf64 := by
    rw [F64.ovf64_def, e24]
    generalize (2 : ℝ) ^ 1023 = p at *
    generalize (2 : ℝ) ^ 970 = q at *
    generalize (2 : ℝ) ^ 964 = q' at *
    linarith only [pu, pv, hd.2, r1, r2, t, lq, pq]
  obtain ⟨f1, f2⟩ := hh.1 _ _ x1 y1 ho
  refine ⟨f1, ?_⟩
  have hn := rn_rel (v := norm (val (X * cF s)) (val (Y * cF s))) (by
    rw [abs_of_nonneg hnn]
    linarith only [hd.1, r1, t, hr22, lp])
  rw [← f2, abs_of_nonneg hnn, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hn
  change |val (h.run (X * cF s) (Y * cF s)) - _| ≤ _
  generalize val (h.run (X * cF s) (Y * cF s)) = w at *
  generalize norm (val (X * cF s)) (val (Y * cF s)) = m at *
  generalize cR s * norm (val X) (val Y) = N at *
  generalize (1 : ℝ) / 2 ^ 955 = l at *
  generalize (2 : ℝ) ^ (-1074 : ℤ) = e at *
  obtain ⟨h1, h2⟩ := abs_le.1 hn
  rw [abs_le]
  constructor <;> linarith only [h1, h2, hd.1, hd.2, r1, t, lp]

/-- The sum under the root. -/
theorem sF_near (hh : Hypot.HypotSpec64CR h.run) (hX : Fin64 X) (hY : Fin64 Y) (px : 0 ≤ val X)
    (hs : ScOk s |val X| |val Y|) (h0 : ¬ (val X = 0 ∧ val Y = 0)) :
    Nr 2 965 (hF h X Y s + X * cF s) (cR s * norm (val X) (val Y) + cR s * val X) := by
  obtain ⟨r1, r2⟩ := cn_range hX hY hs h0
  obtain ⟨f1, f2⟩ := hF_near hh hX hY hs h0
  have hc := (cR_pos s).le
  have hle := mul_le_mul_of_nonneg_left (abs_le_norm (val X) (val Y)) hc
  obtain ⟨x1, x2, -⟩ := sc_near hX s (hle.trans r2)
  rw [abs_of_nonneg px] at hle
  have hx0 := mul_nonneg hc px
  have t := tiny
  have hr : 0 ≤ cR s * norm (val X) (val Y) + cR s * val X :=
    add_nonneg (mul_nonneg hc (norm_nonneg' _ _)) hx0
  refine .of_rn (n := 1) (z := val (hF h X Y s) + val (X * cF s))
    (fun hz => ⟨F64.add_fin f1 x1 hz, F64.add_val (F64.add_fin f1 x1 hz)⟩) ?_ hr
    (.inr ⟨?_, ?_⟩) (by norm_num) (by norm_num)
  · rw [abs_of_nonneg hr]
    have hU : ((1 : ℕ) : ℝ) * U = 1 / 2 ^ 53 + 1 / 2 ^ 73 := by unfold U; norm_num
    rw [hU]
    generalize val (hF h X Y s) = w at *
    generalize val (X * cF s) = z at *
    generalize cR s * norm (val X) (val Y) = N at *
    generalize cR s * val X = x at *
    generalize (1 : ℝ) / 2 ^ 955 = l at *
    generalize (2 : ℝ) ^ (-1074 : ℤ) = e at *
    obtain ⟨h1, h2⟩ := abs_le.1 f2
    obtain ⟨h3, h4⟩ := abs_le.1 x2
    rw [abs_le]
    constructor <;> linarith only [h1, h2, h3, h4, r1, t, hx0]
  · rw [abs_of_nonneg hr]
    refine le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ 955 ≤ 2 ^ 965)) ?_
    linarith only [r1, hx0]
  · rw [abs_of_nonneg hr, show 965 = 964 + 1 from rfl, pow_succ]
    generalize (2 : ℝ) ^ 964 = q at *
    linarith only [r2, hle]

/-- `d √(c hypot(x, y) + cx)` is the larger part of the root. -/
theorem root_scale (s : Bool) {x y : ℝ} (hx : 0 ≤ x) :
    √(cR s * norm x y + cR s * x) * dR s = sqBig x y := by
  have e : (norm x y + |x|) / 2 = (cR s * norm x y + cR s * x) * dR s ^ 2 := by
    rw [abs_of_nonneg hx]
    linear_combination (-(norm x y + x) / 2) * cd_eq s
  unfold sqBig
  rw [e, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (dR_pos s).le]

/-- **The larger part of the root**, within `2U`. -/
theorem tF_near (hh : Hypot.HypotSpec64CR h.run) (hX : Fin64 X) (hY : Fin64 Y) (px : 0 ≤ val X)
    (hs : ScOk s |val X| |val Y|) (h0 : ¬ (val X = 0 ∧ val Y = 0)) :
    Rel (tF h X Y s) (sqBig (val X) (val Y)) (2 * U) := by
  have hS := sF_near hh hX hY px hs h0
  have hT := sqrt_half hS (by norm_num)
  obtain ⟨r1, r2⟩ := cn_range hX hY hs h0
  have hx0 := mul_nonneg (cR_pos s).le px
  have hle := mul_le_mul_of_nonneg_left (abs_le_norm (val X) (val Y)) (cR_pos s).le
  rw [abs_of_nonneg px] at hle
  obtain ⟨d1, d2⟩ := dF_spec s
  have hU : 2 * U ≤ 1 / 2 := by unfold U; norm_num
  have hU0 := U_pos
  -- the range of the root
  have l1 : (1 : ℝ) / 2 ^ 478 ≤ √(cR s * norm (val X) (val Y) + cR s * val X) := by
    refine Real.le_sqrt_of_sq_le ?_
    refine le_trans ?_ (r1.trans (le_add_of_nonneg_right hx0))
    rw [div_pow, one_pow, ← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have l2 : √(cR s * norm (val X) (val Y) + cR s * val X) ≤ 2 ^ 483 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [← pow_mul, show 483 * 2 = 964 + 2 from rfl, pow_add]
    generalize (2 : ℝ) ^ 964 = q at *
    linarith only [r2, hle, r1, hx0]
  have e := root_scale s (x := val X) (y := val Y) px
  rw [← e]
  generalize √(cR s * norm (val X) (val Y) + cR s * val X) = r at *
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) l1
  obtain ⟨t1, t2⟩ := hT
  rw [abs_of_pos hr0] at t2
  obtain ⟨t3, t4⟩ := abs_le.1 t2
  have hd := dR_pos s
  have hkr := mul_le_mul_of_nonneg_right hU hr0.le
  have w1 : r / 2 ≤ val (ExecFloat.Binary.sqrt (hF h X Y s + X * cF s)) := by
    linarith only [t3, hkr]
  have w2 : val (ExecFloat.Binary.sqrt (hF h X Y s + X * cF s)) ≤ 2 * r := by
    linarith only [t4, hkr, hr0]
  have hw0 : 0 < val (ExecFloat.Binary.sqrt (hF h X Y s + X * cF s)) := by linarith only [w1, hr0]
  have dl : (1 : ℝ) / 2 ^ 60 ≤ dR s := by cases s <;> unfold dR <;> norm_num
  have du : dR s ≤ 2 ^ 30 := by cases s <;> unfold dR <;> norm_num
  generalize hw : ExecFloat.Binary.sqrt (hF h X Y s + X * cF s) = w at *
  have hf : Fin64 (w * dF s) := by
    refine F64.mul_fin t1 d1 ?_
    rw [d2, abs_of_pos (mul_pos hw0 hd), p1023]
    calc val w * dR s ≤ (2 * 2 ^ 483) * 2 ^ 30 :=
          mul_le_mul (w2.trans (mul_le_mul_of_nonneg_left l2 (by norm_num))) du hd.le (by positivity)
      _ = 2 ^ 514 := by rw [← pow_succ', ← pow_add]
      _ ≤ 2 ^ 1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 539 := by
    rw [zpow_neg, one_div]
    refine inv_anti₀ (by positivity) ?_
    rw [show ((2 : ℝ) ^ (1022 : ℤ)) = 2 ^ 1022 from zpow_ofNat 2 1022]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hv : val (w * dF s) = val w * dR s := by
    have h1 := F64.mul_val hf
    rw [d2] at h1
    rw [h1, dR_zpow, F64.roundAt_mul_two_zpow _ ?_ ?_, F64.roundAt_of_onGrid (F64.onGrid_val t1)]
    · refine hn.trans ?_
      rw [abs_of_pos hw0]
      refine le_trans ?_ w1
      refine le_trans ?_ (div_le_div_of_nonneg_right l1 (by norm_num))
      rw [div_div, ← pow_succ]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    · refine hn.trans ?_
      rw [← dR_zpow, abs_of_pos (mul_pos hw0 hd)]
      calc (1 : ℝ) / 2 ^ 539 = (1 / 2 ^ 478 / 2) * (1 / 2 ^ 60) := by
            rw [div_div, ← pow_succ, one_div_mul_one_div, ← pow_add]
        _ ≤ val w * dR s := mul_le_mul
            ((div_le_div_of_nonneg_right l1 (by norm_num)).trans w1) dl (by positivity) hw0.le
  obtain ⟨a1, a2⟩ := abs64F_spec hf
  have et : tF h X Y s = abs64F (w * dF s) := by unfold tF; rw [hw]
  rw [et]
  refine ⟨a1, ?_⟩
  rw [a2, hv, abs_of_pos (mul_pos hw0 hd), abs_of_pos (mul_pos hr0 hd), ← sub_mul, abs_mul,
    abs_of_pos hd, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right t2 hd.le

end Mathri.Complex
