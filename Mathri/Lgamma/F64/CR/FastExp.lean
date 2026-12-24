/-
The exponential of the fast paths (`Mathri.Lgamma.expDD`): for a double-double `L = L.1 + L.2` with
`|L.1| ≤ 745`, `|L.2| ≤ 2^-40`, `((v1, v2), ie)` with `(v1 + v2)·2^ie` within `e^L·2^-78` of `e^L`
(`expDD_spec`).

`N = round(L.1·4096/log 2)`, `r = L - N·log 2/4096` as a double-double (`exp_red`), `e^r` to `r^7`
(`exp_ser`), times the two entries of the tables of `2^(j/64)` and `2^(j/4096)` of `exp2`.
-/
module

public import Mathri.Lgamma.F64.CR.FastHorn
public import Mathri.F64.Ops
import Mathri.Exp2.F64.Inst
import Mathri.Exp2.F64.SchRed
import Mathri.Exp2.F64.Table
import Mathri.F64.FastSum
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Lgamma.F64.CR.FastData
open Mathri.Exp2 (tabW)
open Mathri.Real (ln2Lo ln2Hi ln2_mem)

set_option exponentiation.threshold 2000

/-! ## The constants -/

private def expConstOK : Bool :=
  (match ExecFloat.Binary.toRat? (fw (fc.getD 5 0)) with
    | some c => decide (5909 ≤ c) && decide (c ≤ 5910) &&
        decide (|c * ln2Lo / 4096 - 1| ≤ 1 / 2 ^ 52) &&
        decide (|c * ln2Hi / 4096 - 1| ≤ 1 / 2 ^ 52)
    | none => false) &&
  (match ExecFloat.Binary.toRat? (fw (fc.getD 2 0)), ExecFloat.Binary.toRat? (fw (fc.getD 3 0)),
      ExecFloat.Binary.toRat? (fw (fc.getD 4 0)) with
    | some h, some l, some ll =>
      decide ((h * 2 ^ 41).den = 1) && decide (0 ≤ h) && decide (h * 2 ^ 41 ≤ 2 ^ 29) &&
      decide (h ≤ 17 / 100000) && decide (|l| ≤ 1 / 2 ^ 46) && decide (|ll| ≤ 1 / 2 ^ 98) &&
      decide (|h + l + ll - ln2Lo / 4096| ≤ 1 / 2 ^ 130) &&
      decide (|h + l + ll - ln2Hi / 4096| ≤ 1 / 2 ^ 130)
    | _, _, _ => false)

private theorem expConst_ok : expConstOK = true := by decide +kernel

private def expCoefOK (k : ℕ) (B : ℚ) : Bool :=
  match ExecFloat.Binary.toRat? (fw (fc.getD (35 + k) 0)) with
  | some c => decide (|c - 1 / (k + 2).factorial| ≤ 1 / 2 ^ 55) && decide (|c| ≤ B)
  | none => false

private theorem expCoefs_ok :
    (expCoefOK 0 (1 / 2) && expCoefOK 1 (17 / 100) && expCoefOK 2 (5 / 100) &&
      expCoefOK 3 (1 / 100) && expCoefOK 4 (2 / 1000) && expCoefOK 5 (3 / 10000)) = true := by
  decide +kernel

private theorem of_toRat {x : Binary64} {q : ℚ} (h : ExecFloat.Binary.toRat? x = some q) :
    Fin64 x ∧ val x = q :=
  ⟨FloatLib.Floats.Formats.BinaryInterchange.Model.Algebraic.isFinite_of_toRat?_eq_some
    (value := ExecFloat.Binary.toModel x) h, ExecFloat.Binary.toReal_of_toRat?_eq_some h⟩

private theorem expCoef {k : ℕ} {B : ℚ} (h : expCoefOK k B = true) :
    Fin64 (fw (fc.getD (35 + k) 0)) ∧
      |val (fw (fc.getD (35 + k) 0)) - 1 / (k + 2).factorial| ≤ 1 / 2 ^ 55 ∧
      |val (fw (fc.getD (35 + k) 0))| ≤ B := by
  unfold expCoefOK at h
  generalize hq : ExecFloat.Binary.toRat? (fw (fc.getD (35 + k) 0)) = o at h
  cases o with
  | none => simp at h
  | some c =>
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    obtain ⟨f, v⟩ := of_toRat hq
    refine ⟨f, ?_, ?_⟩
    · have := (Rat.cast_le (K := ℝ)).2 h.1
      push_cast at this
      rwa [v]
    · rw [v]; exact_mod_cast h.2

private theorem expConsts :
    let C := fw (fc.getD 5 0)
    let H := fw (fc.getD 2 0)
    let L := fw (fc.getD 3 0)
    let LL := fw (fc.getD 4 0)
    Fin64 C ∧ 5909 ≤ val C ∧ val C ≤ 5910 ∧ |val C * (Real.log 2 / 4096) - 1| ≤ 1 / 2 ^ 51 ∧
      Fin64 H ∧ (∃ m : ℤ, val H = m * 2 ^ (-41 : ℤ) ∧ 0 ≤ m ∧ m ≤ 2 ^ 29) ∧
      0 ≤ val H ∧ val H ≤ 17 / 100000 ∧ Fin64 L ∧ |val L| ≤ 1 / 2 ^ 46 ∧ Fin64 LL ∧
      |val LL| ≤ 1 / 2 ^ 98 ∧ |val H + val L + val LL - Real.log 2 / 4096| ≤ 1 / 2 ^ 129 := by
  intro C H L LL
  have ok := expConst_ok
  unfold expConstOK at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨o1, o2⟩ := ok
  generalize hc : ExecFloat.Binary.toRat? (fw (fc.getD 5 0)) = a at o1
  generalize hh : ExecFloat.Binary.toRat? (fw (fc.getD 2 0)) = b at o2
  generalize hl : ExecFloat.Binary.toRat? (fw (fc.getD 3 0)) = c at o2
  generalize hll : ExecFloat.Binary.toRat? (fw (fc.getD 4 0)) = d at o2
  cases a with
  | none => simp at o1
  | some cq =>
  cases b with
  | none => simp at o2
  | some hq =>
  cases c with
  | none => simp at o2
  | some lq =>
  cases d with
  | none => simp at o2
  | some llq =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at o1 o2
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := o1
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := o2
  obtain ⟨fC, vC⟩ := of_toRat hc
  obtain ⟨fH, vH⟩ := of_toRat hh
  obtain ⟨fL, vL⟩ := of_toRat hl
  obtain ⟨fLL, vLL⟩ := of_toRat hll
  obtain ⟨g1, g2⟩ := ln2_mem
  have rC1 : (5909 : ℝ) ≤ val C := by rw [vC]; exact_mod_cast c1
  have rC2 : val C ≤ 5910 := by rw [vC]; exact_mod_cast c2
  have r3 : |val C * ln2Lo / 4096 - 1| ≤ 1 / 2 ^ 52 := by
    have := (Rat.cast_le (K := ℝ)).2 c3
    push_cast at this; rwa [vC]
  have r4 : |val C * ln2Hi / 4096 - 1| ≤ 1 / 2 ^ 52 := by
    have := (Rat.cast_le (K := ℝ)).2 c4
    push_cast at this; rwa [vC]
  have r7 : |val H + val L + val LL - ln2Lo / 4096| ≤ 1 / 2 ^ 130 := by
    have := (Rat.cast_le (K := ℝ)).2 h7
    push_cast at this; rwa [vH, vL, vLL]
  have r8 : |val H + val L + val LL - ln2Hi / 4096| ≤ 1 / 2 ^ 130 := by
    have := (Rat.cast_le (K := ℝ)).2 h8
    push_cast at this; rwa [vH, vL, vLL]
  have C0 : 0 ≤ val C := by linarith only [rC1]
  have m1 := mul_le_mul_of_nonneg_left g1 C0
  have m2 := mul_le_mul_of_nonneg_left g2 C0
  refine ⟨fC, rC1, rC2, ?_, fH, ?_, ?_, ?_, fL, ?_, fLL, ?_, ?_⟩
  · have a3 := abs_le.1 r3
    have a4 := abs_le.1 r4
    have n : (1 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 51 := by norm_num
    have e : val C * (Real.log 2 / 4096) = val C * Real.log 2 / 4096 := by ring
    rw [e, abs_le]
    constructor <;> linarith only [a3.1, a3.2, a4.1, a4.2, m1, m2, n]
  · refine ⟨(hq * 2 ^ 41).num, ?_, ?_, ?_⟩
    · have e : ((hq * 2 ^ 41).num : ℚ) = hq * 2 ^ 41 := Rat.intCast_num_of_den_eq_one h1
      have : (((hq * 2 ^ 41).num : ℤ) : ℝ) = (hq : ℝ) * 2 ^ 41 := by
        have := congrArg (fun q : ℚ => (q : ℝ)) e
        push_cast at this ⊢; exact this
      rw [vH, this, zpow_neg, show (2 : ℝ) ^ (41 : ℤ) = 2 ^ (41 : ℕ) from zpow_natCast _ _]
      field_simp
    · exact Rat.num_nonneg.2 (mul_nonneg h2 (by positivity))
    · have e : ((hq * 2 ^ 41).num : ℚ) = hq * 2 ^ 41 := Rat.intCast_num_of_den_eq_one h1
      have : ((hq * 2 ^ 41).num : ℚ) ≤ 2 ^ 29 := e ▸ h3
      exact_mod_cast this
  · rw [vH]; exact_mod_cast h2
  · rw [vH]
    have := (Rat.cast_le (K := ℝ)).2 h4
    push_cast at this; exact this
  · rw [vL]
    have := (Rat.cast_le (K := ℝ)).2 h5
    push_cast at this; exact this
  · rw [vLL]
    have := (Rat.cast_le (K := ℝ)).2 h6
    push_cast at this; exact this
  · have a7 := abs_le.1 r7
    have a8 := abs_le.1 r8
    have n : (1 : ℝ) / 2 ^ 130 ≤ 1 / 2 ^ 129 := by norm_num
    have d1 := div_le_div_of_nonneg_right g1 (show (0 : ℝ) ≤ 4096 by norm_num)
    have d2 := div_le_div_of_nonneg_right g2 (show (0 : ℝ) ≤ 4096 by norm_num)
    rw [abs_le]
    constructor <;> linarith only [a7.1, a7.2, a8.1, a8.2, d1, d2, n]

/-! ## The reduction -/

/-- A product known to be exact, plus a term, FMA or not. -/
private theorem ma_exact (nf : Bool) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (fc : Fin64 c) (hab : |val a * val b| ≤ 2 ^ 900) (hc : |val c| ≤ 2 ^ 900)
    (hg : OnGrid (val a * val b)) (hs : OnGrid (val a * val b + val c)) :
    Fin64 (pdMA nf a b c) ∧ val (pdMA nf a b c) = val a * val b + val c := by
  obtain ⟨f, -⟩ := op_ma nf fa fb fc hab hc
  refine ⟨f, ?_⟩
  cases nf
  · have f' : Fin64 (ExecFloat.Binary.fma a b c) := f
    show val (ExecFloat.Binary.fma a b c) = _
    rw [fma_val f', roundAt_of_onGrid hs]
  · have fs : Fin64 (a * b + c) := f
    show val (a * b + c) = _
    have big : (2 : ℝ) ^ 900 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    obtain ⟨-, vp, -⟩ := op_mul fa fb (hab.trans big)
    rw [roundAt_of_onGrid hg] at vp
    rw [add_val fs, vp, roundAt_of_onGrid hs]

/-- The bound of the reduced argument. -/
private theorem red_bound {x C ec k L2 : ℝ} (hx : |x| ≤ 745) (hL2 : |L2| ≤ 1 / 2 ^ 40)
    (hCe : |C * ec - 1| ≤ 1 / 2 ^ 51) (hk : |k - x * C| ≤ 1 / 2 + 1 / 2 ^ 26)
    (hec0 : 0 ≤ ec) (hec : ec ≤ 16923 / 100000000) :
    |x - k * ec| ≤ 8462 / 100000000 ∧ |x + L2 - k * ec| ≤ 1 / 11800 := by
  have h1 : |x - k * ec| ≤ 8462 / 100000000 := by
    have e : x - k * ec = -((k - x * C) * ec) - x * (C * ec - 1) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hec0]
    have a := mul_le_mul hk hec hec0 (by positivity)
    have b := mul_le_mul hx hCe (abs_nonneg _) (by norm_num)
    have n : (1 / 2 + 1 / 2 ^ 26 : ℝ) * (16923 / 100000000) + 745 * (1 / 2 ^ 51) ≤
        8462 / 100000000 := by norm_num
    linarith only [a, b, n]
  refine ⟨h1, ?_⟩
  have e : x + L2 - k * ec = (x - k * ec) + L2 := by ring
  rw [e]
  have n : (8462 : ℝ) / 100000000 + 1 / 2 ^ 40 ≤ 1 / 11800 := by norm_num
  exact (abs_add_le _ _).trans ((add_le_add h1 hL2).trans n)

/-- `L.1 - k·ecH` is a grid point. -/
private theorem red_grid {x : Binary64} (fx : Fin64 x) {k m : ℤ} {H C ec : ℝ}
    (hH : H = m * 2 ^ (-41 : ℤ)) (hC : 5909 ≤ C) (hC2 : C ≤ 5910)
    (hk : |(k : ℝ) - val x * C| ≤ 1 / 2 + 1 / 2 ^ 26) (hk' : |(k : ℝ)| ≤ 4500000)
    (h1 : |val x - k * ec| ≤ 8462 / 100000000) (h2 : |H - ec| ≤ 1 / 2 ^ 45) :
    OnGrid (val x - k * H) := by
  by_cases hk0 : k = 0
  · rw [hk0, Int.cast_zero, zero_mul, sub_zero]; exact onGrid_val fx
  have k1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  have xl : (2 : ℝ) ^ (-14 : ℤ) ≤ |val x| := by
    have a := abs_sub_abs_le_abs_sub (k : ℝ) (val x * C)
    have b : |val x * C| ≤ |val x| * 5910 := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ C by linarith only [hC])]
      exact mul_le_mul_of_nonneg_left hC2 (abs_nonneg _)
    have n : (2 : ℝ) ^ (-14 : ℤ) * 5910 ≤ 1 - (1 / 2 + 1 / 2 ^ 26) := by norm_num
    rw [show (2 : ℝ) ^ (-14 : ℤ) = 1 / 16384 by norm_num] at n ⊢
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 5910 by norm_num)
    linarith only [a, b, n, k1, hk]
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) (-14) xl
  have hd : val x - k * H = ((n - k * m * 2 ^ 25 : ℤ) : ℝ) * 2 ^ (-66 : ℤ) := by
    rw [hn, hH, show (-14 : ℤ) - 52 = -66 by norm_num]
    have e : (2 : ℝ) ^ (-41 : ℤ) = 2 ^ (25 : ℕ) * 2 ^ (-66 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
    rw [e]; push_cast; ring
  refine ⟨n - k * m * 2 ^ 25, -66, hd, ?_, by norm_num⟩
  have b : |val x - k * H| ≤ 1 / 2 ^ 13 := by
    have e : val x - k * H = (val x - k * ec) - k * (H - ec) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have c := mul_le_mul hk' h2 (abs_nonneg _) (by norm_num)
    have n' : (8462 : ℝ) / 100000000 + 4500000 * (1 / 2 ^ 45) ≤ 1 / 2 ^ 13 := by norm_num
    linarith only [h1, c, n']
  have P := two_zpow_pos (-66)
  rw [hd, abs_mul, abs_of_pos P] at b
  have e : (1 : ℝ) / 2 ^ 13 = (2 ^ 53 : ℤ) * 2 ^ (-66 : ℤ) := by
    rw [show (-66 : ℤ) = -((66 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    norm_num
  rw [e] at b
  have c := le_of_mul_le_mul_right b P
  have d : |n - k * m * 2 ^ 25| ≤ 2 ^ 53 := by exact_mod_cast c
  refine lt_of_le_of_ne d fun h => ?_
  have e2 : |val x - k * H| = 1 / 2 ^ 13 := by
    rw [hd, abs_mul, abs_of_pos P, ← Int.cast_abs, h, e]
  have e' : val x - k * H = (val x - k * ec) - k * (H - ec) := by ring
  have f := abs_sub (val x - k * ec) (k * (H - ec))
  rw [← e', e2, abs_mul] at f
  have c' := mul_le_mul hk' h2 (abs_nonneg _) (by norm_num)
  have n' : (8462 : ℝ) / 100000000 + 4500000 * (1 / 2 ^ 45) < 1 / 2 ^ 13 := by norm_num
  linarith only [f, h1, c', n']

/-- **The reduction**: `r.1 + r.2 ≈ L.1 + L.2 - k·log 2/4096`. -/
private theorem exp_red (nf : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (hx : |val x| ≤ 745) (hy : |val y| ≤ 1 / 2 ^ 40) :
    let tN := x * fcw 5 + fw 0x4338000000000000
    let N := tN - fw 0x4338000000000000
    let rh := pdMA nf (-N) (fcw 2) x
    let pc := (N * fcw 3, pdTP nf N (fcw 3) (N * fcw 3))
    let r0 := t2s rh (-pc.1)
    let r := f2s r0.1 (r0.2 + ((y - pc.2) - N * fcw 4))
    ∃ k : ℤ, (ExecFloat.Binary.toNatBits tN % 2 ^ 52 : ℕ) - (2 ^ 51 : ℤ) = k ∧
      Fin64 r.1 ∧ Fin64 r.2 ∧ |val x + val y - k * (Real.log 2 / 4096)| ≤ 1 / 11800 ∧
      |val r.1 + val r.2 - (val x + val y - k * (Real.log 2 / 4096))| ≤ 1 / 2 ^ 85 ∧
      |val r.2| ≤ 1 / 2 ^ 62 := by
  intro tN N rh pc r0 r
  obtain ⟨fC, C1, C2, Ce, fH, ⟨m, hm, m0, m1⟩, H0, H1, fL, hL, fLL, hLL, hsum⟩ := expConsts
  change Fin64 (fcw 5) at fC
  change Fin64 (fcw 2) at fH
  change Fin64 (fcw 3) at fL
  change Fin64 (fcw 4) at fLL
  change 5909 ≤ val (fcw 5) at C1
  change val (fcw 5) ≤ 5910 at C2
  change |val (fcw 5) * _ - 1| ≤ _ at Ce
  change val (fcw 2) = _ at hm
  change 0 ≤ val (fcw 2) at H0
  change val (fcw 2) ≤ _ at H1
  change |val (fcw 3)| ≤ _ at hL
  change |val (fcw 4)| ≤ _ at hLL
  change |val (fcw 2) + val (fcw 3) + val (fcw 4) - _| ≤ _ at hsum
  set C := val (fcw 5) with hCd
  set H := val (fcw 2) with hHd
  set L := val (fcw 3) with hLd
  set LL := val (fcw 4) with hLLd
  set ec : ℝ := Real.log 2 / 4096 with hec
  have C0 : (0 : ℝ) ≤ C := by linarith only [C1]
  have xC : |val x * C| ≤ 4402950 := by
    rw [abs_mul, abs_of_nonneg C0]
    exact (mul_le_mul hx C2 C0 (by norm_num)).trans (by norm_num)
  obtain ⟨k, -, hk, fN, vN, hmod⟩ := Mathri.Exp2.sch64_s fx fC rfl hCd.symm
    (hx.trans (by norm_num)) (by rw [abs_of_nonneg C0]; exact C2.trans (by norm_num))
    (xC.trans (by norm_num))
  have SH : d64 Mathri.Exp2.wSchS = fw 0x4338000000000000 := rfl
  rw [SH] at fN vN hmod
  change Fin64 N at fN
  change val N = k at vN
  change (ExecFloat.Binary.toNatBits tN : ℤ) % _ = _ at hmod
  have hk' : |(k : ℝ)| ≤ 4500000 := by
    have a := abs_le_of_sub hk
    have n : (4402950 : ℝ) + (1 / 2 + 1 / 2 ^ 26) ≤ 4500000 := by norm_num
    linarith only [a, xC, n]
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have ec0 : 0 ≤ ec := by rw [hec]; exact div_nonneg (Real.log_nonneg one_le_two) (by norm_num)
  have ec1 : ec ≤ 16923 / 100000000 := by
    rw [hec, div_le_iff₀ (by norm_num : (0 : ℝ) < 4096)]
    have n : (0.6931471808 : ℝ) ≤ 16923 / 100000000 * 4096 := by norm_num
    exact l2.le.trans n
  obtain ⟨hx1, hrs⟩ := red_bound (L2 := val y) hx hy Ce hk ec0 ec1
  set rs := val x + val y - k * ec with hrsd
  have hHec : |H - ec| ≤ 1 / 2 ^ 45 := by
    have e : H - ec = (H + L + LL - ec) - L - LL := by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    have n : (1 : ℝ) / 2 ^ 129 + 1 / 2 ^ 46 + 1 / 2 ^ 98 ≤ 1 / 2 ^ 45 := by norm_num
    exact (add_le_add (add_le_add hsum hL) hLL).trans n
  have grid : OnGrid (val x - k * H) := red_grid fx hm C1 C2 hk hk' hx1 hHec
  have big : ∀ z : ℝ, z ≤ 2 ^ 60 → z ≤ 2 ^ 900 :=
    fun z h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big1 : ∀ z : ℝ, z ≤ 2 ^ 60 → z ≤ 2 ^ 1000 :=
    fun z h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  -- `rh`
  have vmN : val (-N) = -k := by rw [val_neg fN, vN]
  have hkH : |(k : ℝ) * H| ≤ 4500000 * (17 / 100000) := by
    rw [abs_mul, abs_of_nonneg H0]; exact mul_le_mul hk' H1 H0 (by norm_num)
  have gkH : OnGrid (-(k : ℝ) * H) := by
    refine ⟨-(k * m), -41, by rw [hm]; push_cast; ring, ?_, by norm_num⟩
    have a : |k| ≤ 4500000 := by exact_mod_cast hk'
    have b := mul_le_mul a (show |m| ≤ 2 ^ 29 by rwa [abs_of_nonneg m0]) (abs_nonneg _)
      (by norm_num)
    rw [abs_neg, abs_mul]
    exact b.trans_lt (by norm_num)
  obtain ⟨frh, vrh⟩ := ma_exact nf (neg_fin fN) fH fx
    (by rw [vmN, ← hHd, neg_mul, abs_neg]; exact big _ (hkH.trans (by norm_num)))
    (big _ (hx.trans (by norm_num))) (by rw [vmN, ← hHd]; exact gkH)
    (by
      rw [vmN, ← hHd, show -(k : ℝ) * H + val x = val x - k * H by ring]
      exact grid)
  change Fin64 rh at frh
  change val rh = _ at vrh
  rw [vmN, ← hHd, show -(k : ℝ) * H + val x = val x - k * H by ring] at vrh
  -- `pc`
  have hkL : |(k : ℝ) * L| ≤ 1 / 2 ^ 23 := by
    rw [abs_mul]
    exact (mul_le_mul hk' hL (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fp1, fp2, hp2⟩ := op_tp nf fN fL (a := N) (b := fcw 3)
    (by rw [vN]; exact hk'.trans (by norm_num)) (hL.trans (by norm_num))
  rw [vN, ← hLd] at hp2
  have vp1 := mul_val fp1
  rw [vN, ← hLd] at vp1
  have ep1 := rerr ((k : ℝ) * L)
  rw [← vp1] at ep1
  change Fin64 pc.1 at fp1
  change Fin64 pc.2 at fp2
  change |val pc.2 - (k * L - val pc.1)| ≤ _ at hp2
  change |val pc.1 - k * L| ≤ _ at ep1
  have ep1' : |val pc.1 - k * L| ≤ 1 / 2 ^ 75 := by
    refine ep1.trans ((add_le_add (mul_le_mul_of_nonneg_left hkL (by norm_num)) le_rfl).trans ?_)
    norm_num
  have p1b : |val pc.1| ≤ 1 / 2 ^ 22 := by
    have a := abs_le_of_sub ep1'
    have n : (1 : ℝ) / 2 ^ 23 + 1 / 2 ^ 75 ≤ 1 / 2 ^ 22 := by norm_num
    linarith only [a, hkL, n]
  have p2b : |val pc.2| ≤ 1 / 2 ^ 74 := by
    have a := abs_le_of_sub hp2
    rw [abs_sub_comm (k * L)] at a
    have n : (1 : ℝ) / 2 ^ 75 + 1 / 2 ^ 290 ≤ 1 / 2 ^ 74 := by norm_num
    linarith only [a, ep1', n]
  -- `r0`
  have hrh : |val rh - val pc.1| ≤ 1 / 11000 := by
    have e : val rh - val pc.1 = (val x - k * ec) - k * (H - ec) - val pc.1 := by rw [vrh]; ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    have b : |(k : ℝ) * (H - ec)| ≤ 4500000 * (1 / 2 ^ 45) := by
      rw [abs_mul]; exact mul_le_mul hk' hHec (abs_nonneg _) (by norm_num)
    have n : (8462 : ℝ) / 100000000 + 4500000 * (1 / 2 ^ 45) + 1 / 2 ^ 22 ≤ 1 / 11000 := by
      norm_num
    exact (add_le_add (add_le_add hx1 b) p1b).trans n
  have rhb : |val rh| ≤ 1 := by
    have a := abs_le_of_sub hrh
    have n : (1 : ℝ) / 11000 + 1 / 2 ^ 22 ≤ 1 := by norm_num
    linarith only [a, p1b, n]
  have fm1 : Fin64 (-pc.1) := neg_fin fp1
  have vm1 : val (-pc.1) = -val pc.1 := val_neg fp1
  obtain ⟨fs1, fs2, vs1, hs⟩ := t2s_spec frh fm1 (big _ (rhb.trans (by norm_num)))
    (by rw [vm1, abs_neg]; exact big _ (p1b.trans (by norm_num)))
  change Fin64 r0.1 at fs1
  change Fin64 r0.2 at fs2
  change val r0.1 = Model.roundAt fmt (val rh + val (-pc.1)) at vs1
  change val r0.1 + val r0.2 = val rh + val (-pc.1) at hs
  rw [vm1, ← sub_eq_add_neg] at vs1 hs
  have es1 := rerr (val rh - val pc.1)
  rw [← vs1] at es1
  have s1b : |val r0.1| ≤ 1 / 10900 := by
    have a := abs_le_of_sub es1
    have b := mul_le_mul_of_nonneg_left hrh (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 11000) + 1 / 2 ^ 1000 + 1 / 11000 ≤ 1 / 10900 := by
      norm_num
    linarith only [a, b, hrh, n]
  have s2b : |val r0.2| ≤ 1 / 2 ^ 65 := by
    have e : val r0.2 = -(val r0.1 - (val rh - val pc.1)) := by linear_combination hs
    rw [e, abs_neg]
    refine es1.trans ((add_le_add (mul_le_mul_of_nonneg_left hrh (by norm_num)) le_rfl).trans ?_)
    norm_num
  -- the tail
  have u1b : |val y - val pc.2| ≤ 1 / 2 ^ 39 := by
    refine (abs_sub _ _).trans ((add_le_add hy p2b).trans (by norm_num))
  obtain ⟨fu1, -, eu1⟩ := op_sub fy fp2 (u1b.trans (big1 _ (by norm_num)))
  have eu1' : |val (y - pc.2) - (val y - val pc.2)| ≤ 1 / 2 ^ 91 := by
    refine eu1.trans ((add_le_add (mul_le_mul_of_nonneg_left u1b (by norm_num)) le_rfl).trans ?_)
    norm_num
  have kLL : |(k : ℝ) * LL| ≤ 1 / 2 ^ 75 := by
    rw [abs_mul]
    exact (mul_le_mul hk' hLL (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fu2, -, eu2⟩ := op_mul fN fLL (by rw [vN, ← hLLd]; exact kLL.trans (big1 _ (by norm_num)))
  rw [vN, ← hLLd] at eu2
  have eu2' : |val (N * fcw 4) - k * LL| ≤ 1 / 2 ^ 126 := by
    refine eu2.trans ((add_le_add (mul_le_mul_of_nonneg_left kLL (by norm_num)) le_rfl).trans ?_)
    norm_num
  have u1v : |val (y - pc.2)| ≤ 1 / 2 ^ 39 * (1 + 1 / 2 ^ 50) := by
    have a := abs_le_of_sub eu1'
    have n : (1 : ℝ) / 2 ^ 91 + 1 / 2 ^ 39 ≤ 1 / 2 ^ 39 * (1 + 1 / 2 ^ 50) := by norm_num
    linarith only [a, u1b, n]
  have u2v : |val (N * fcw 4)| ≤ 1 / 2 ^ 74 := by
    have a := abs_le_of_sub eu2'
    have n : (1 : ℝ) / 2 ^ 126 + 1 / 2 ^ 75 ≤ 1 / 2 ^ 74 := by norm_num
    linarith only [a, kLL, n]
  have u3b : |val (y - pc.2) - val (N * fcw 4)| ≤ 1 / 2 ^ 38 := by
    refine (abs_sub _ _).trans ((add_le_add u1v u2v).trans (by norm_num))
  obtain ⟨fu3, -, eu3⟩ := op_sub fu1 fu2 (u3b.trans (big1 _ (by norm_num)))
  have eu3' : |val (y - pc.2 - N * fcw 4) - (val (y - pc.2) - val (N * fcw 4))| ≤ 1 / 2 ^ 90 := by
    refine eu3.trans ((add_le_add (mul_le_mul_of_nonneg_left u3b (by norm_num)) le_rfl).trans ?_)
    norm_num
  set u3 := y - pc.2 - N * fcw 4 with hu3
  have u3v : |val u3| ≤ 1 / 2 ^ 37 := by
    have a := abs_le_of_sub eu3'
    have n : (1 : ℝ) / 2 ^ 90 + 1 / 2 ^ 38 ≤ 1 / 2 ^ 37 := by norm_num
    linarith only [a, u3b, n]
  have cb : |val r0.2 + val u3| ≤ 1 / 2 ^ 36 := by
    refine (abs_add_le _ _).trans ((add_le_add s2b u3v).trans (by norm_num))
  obtain ⟨fc', -, ec'⟩ := op_add fs2 fu3 (cb.trans (big1 _ (by norm_num)))
  have ec'' : |val (r0.2 + u3) - (val r0.2 + val u3)| ≤ 1 / 2 ^ 88 := by
    refine ec'.trans ((add_le_add (mul_le_mul_of_nonneg_left cb (by norm_num)) le_rfl).trans ?_)
    norm_num
  set c := r0.2 + u3 with hcd
  have cv : |val c| ≤ 1 / 2 ^ 35 := by
    have a := abs_le_of_sub ec''
    have n : (1 : ℝ) / 2 ^ 88 + 1 / 2 ^ 36 ≤ 1 / 2 ^ 35 := by norm_num
    linarith only [a, cb, n]
  obtain ⟨fr1, fr2, -, er, r2b⟩ := f2s_err fs1 fc' (big _ (s1b.trans (by norm_num)))
    (big _ (cv.trans (by norm_num)))
  change Fin64 r.1 at fr1
  change Fin64 r.2 at fr2
  change |val r.1 + val r.2 - (val r0.1 + val c)| ≤ _ at er
  change |val r.2| ≤
    1 / 2 ^ 52 * |val r0.1 + val c| + 1 / 2 ^ 51 * |val c| + 1 / 2 ^ 990 at r2b
  have sc : |val r0.1 + val c| ≤ 1 / 10800 := by
    have n : (1 : ℝ) / 10900 + 1 / 2 ^ 35 ≤ 1 / 10800 := by norm_num
    exact (abs_add_le _ _).trans ((add_le_add s1b cv).trans n)
  refine ⟨k, by push_cast at hmod ⊢; omega, fr1, fr2, hrs, ?_, ?_⟩
  · have er' : |val r.1 + val r.2 - (val r0.1 + val c)| ≤ 1 / 2 ^ 86 := by
      refine er.trans ?_
      have a := mul_le_mul_of_nonneg_left cv (show (0 : ℝ) ≤ 1 / 2 ^ 52 by norm_num)
      have b := mul_le_mul_of_nonneg_left sc (show (0 : ℝ) ≤ 1 / 2 ^ 104 by norm_num)
      have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 35) + 1 / 2 ^ 104 * (1 / 10800) + 1 / 2 ^ 990 ≤
          1 / 2 ^ 86 := by norm_num
      linarith only [a, b, n]
    have kec : |(k : ℝ) * (ec - (H + L + LL))| ≤ 4500000 * (1 / 2 ^ 129) := by
      rw [abs_mul, abs_sub_comm]; exact mul_le_mul hk' hsum (abs_nonneg _) (by norm_num)
    have e : val r.1 + val r.2 - rs = (val r.1 + val r.2 - (val r0.1 + val c)) +
        (val c - (val r0.2 + val u3)) +
        (val u3 - (val (y - pc.2) - val (N * fcw 4))) +
        (val (y - pc.2) - (val y - val pc.2)) - (val (N * fcw 4) - k * LL) -
        (val pc.2 - (k * L - val pc.1)) + k * (ec - (H + L + LL)) := by
      rw [hrsd]; linear_combination hs + vrh
    have n : (1 : ℝ) / 2 ^ 86 + 1 / 2 ^ 88 + 1 / 2 ^ 90 + 1 / 2 ^ 91 + 1 / 2 ^ 126 +
        1 / 2 ^ 290 + 4500000 * (1 / 2 ^ 129) ≤ 1 / 2 ^ 85 := by norm_num
    rw [e]
    refine le_trans ?_ n
    refine (abs_add_le _ _).trans (add_le_add ?_ kec)
    refine (abs_sub _ _).trans (add_le_add ?_ hp2)
    refine (abs_sub _ _).trans (add_le_add ?_ eu2')
    refine (abs_add_le _ _).trans (add_le_add ?_ eu1')
    refine (abs_add_le _ _).trans (add_le_add ?_ eu3')
    exact (abs_add_le _ _).trans (add_le_add er' ec'')
  · refine r2b.trans ?_
    have a := mul_le_mul_of_nonneg_left sc (show (0 : ℝ) ≤ 1 / 2 ^ 52 by norm_num)
    have b := mul_le_mul_of_nonneg_left cv (show (0 : ℝ) ≤ 1 / 2 ^ 51 by norm_num)
    have n : (1 : ℝ) / 2 ^ 52 * (1 / 10800) + 1 / 2 ^ 51 * (1 / 2 ^ 35) + 1 / 2 ^ 990 ≤
        1 / 2 ^ 62 := by norm_num
    linarith only [a, b, n]

/-! ## `e^r` -/

private theorem val_one : Fin64 (fw 0x3ff0000000000000) ∧ val (fw 0x3ff0000000000000) = 1 := by
  have h : ExecFloat.Binary.toRat? (fw 0x3ff0000000000000) = some 1 := by decide +kernel
  obtain ⟨f, v⟩ := of_toRat h
  exact ⟨f, by rw [v, Rat.cast_one]⟩

private theorem val_half : Fin64 (fw 0x3fe0000000000000) ∧ val (fw 0x3fe0000000000000) = 1 / 2 := by
  have h : ExecFloat.Binary.toRat? (fw 0x3fe0000000000000) = some (1 / 2) := by decide +kernel
  obtain ⟨f, v⟩ := of_toRat h
  exact ⟨f, by rw [v]; push_cast; rfl⟩

/-- `q = 1/2 + r/6 + … + r^5/7!` as the program computes it. -/
private theorem exp_q (nf : Bool) {R : Binary64} (fR : Fin64 R) (hR : |val R| ≤ 1 / 11700) :
    let q := hornD nf R ((List.range 6).map fun k => fw (fc.getD (35 + k) 0))
    Fin64 q ∧ |val q| ≤ 50002 / 100000 ∧ |val q - 1 / 2| ≤ 1 / 2 ^ 15 ∧
      |val q - (1 / 2 + val R / 6 + val R ^ 2 / 24 + val R ^ 3 / 120 + val R ^ 4 / 720 +
        val R ^ 5 / 5040)| ≤ 1 / 2 ^ 51 * (6251 / 10000) + 1 / 2 ^ 80 := by
  intro q
  have ok := expCoefs_ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨o0, o1⟩, o2⟩, o3⟩, o4⟩, o5⟩ := ok
  obtain ⟨f0, d0, b0⟩ := expCoef o0
  obtain ⟨f1, d1, b1⟩ := expCoef o1
  obtain ⟨f2, d2, b2⟩ := expCoef o2
  obtain ⟨f3, d3, b3⟩ := expCoef o3
  obtain ⟨f4, d4, b4⟩ := expCoef o4
  obtain ⟨f5, d5, b5⟩ := expCoef o5
  push_cast at b0 b1 b2 b3 b4 b5
  set ws := (List.range 6).map fun k => fc.getD (35 + k) 0 with hws
  have eq : q = hornD nf R (ws.map fw) := by
    simp only [q, hws, List.map_map, Function.comp_def]
  have hB : WordsLe ws [1 / 2, 17 / 100, 5 / 100, 1 / 100, 2 / 1000, 3 / 10000] := by
    unfold WordsLe
    rw [hws]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil]
    exact .cons ⟨f0, b0⟩ (.cons ⟨f1, b1⟩ (.cons ⟨f2, b2⟩ (.cons ⟨f3, b3⟩
      (.cons ⟨f4, b4⟩ (.cons ⟨f5, b5⟩ .nil)))))
  have hS : ([1 / 2, 17 / 100, 5 / 100, 1 / 100, 2 / 1000, 3 / 10000] : List ℝ).sum ≤ 2 ^ 60 := by
    norm_num
  obtain ⟨fh, eh⟩ := hornD_spec nf fR (Z := 1 / 11700) hR (by norm_num) hB hS
    (by rw [hws]; simp)
  rw [← eq] at fh eh
  have hw : hornW (1 / 11700) [1 / 2, 17 / 100, 5 / 100, 1 / 100, 2 / 1000, 3 / 10000] ≤
      (5001 / 10000 : ℝ) := by
    norm_num [hornW, hornSum]
  have hlen : (ws.length : ℝ) = 6 := by rw [hws]; simp
  have eh' : |val q - rv (val R) (ws.map fun w => val (fw w))| ≤
      1 / 2 ^ 51 * (5001 / 10000) + 1 / 2 ^ 900 := by
    refine eh.trans ?_
    rw [hlen]
    exact add_le_add (mul_le_mul_of_nonneg_left hw (by norm_num)) (by norm_num)
  have ev : rv (val R) (ws.map fun w => val (fw w)) =
      val (fw (fc.getD 35 0)) + val R * (val (fw (fc.getD 36 0)) + val R *
        (val (fw (fc.getD 37 0)) + val R * (val (fw (fc.getD 38 0)) + val R *
          (val (fw (fc.getD 39 0)) + val R * val (fw (fc.getD 40 0)))))) := by
    simp only [hws, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, rv, mul_zero, add_zero]
  rw [ev] at eh'
  set x := val R with hx
  set c0 := val (fw (fc.getD 35 0))
  set c1 := val (fw (fc.getD 36 0))
  set c2 := val (fw (fc.getD 37 0))
  set c3 := val (fw (fc.getD 38 0))
  set c4 := val (fw (fc.getD 39 0))
  set c5 := val (fw (fc.getD 40 0))
  change |c0 - 1 / ((Nat.factorial 2 : ℕ) : ℝ)| ≤ _ at d0
  change |c1 - 1 / ((Nat.factorial 3 : ℕ) : ℝ)| ≤ _ at d1
  change |c2 - 1 / ((Nat.factorial 4 : ℕ) : ℝ)| ≤ _ at d2
  change |c3 - 1 / ((Nat.factorial 5 : ℕ) : ℝ)| ≤ _ at d3
  change |c4 - 1 / ((Nat.factorial 6 : ℕ) : ℝ)| ≤ _ at d4
  change |c5 - 1 / ((Nat.factorial 7 : ℕ) : ℝ)| ≤ _ at d5
  rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]] at d0
  rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at d1
  rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]] at d2
  rw [show ((Nat.factorial 5 : ℕ) : ℝ) = 120 by norm_num [Nat.factorial]] at d3
  rw [show ((Nat.factorial 6 : ℕ) : ℝ) = 720 by norm_num [Nat.factorial]] at d4
  rw [show ((Nat.factorial 7 : ℕ) : ℝ) = 5040 by norm_num [Nat.factorial]] at d5
  have hx1 : |x| ≤ 1 := hR.trans (by norm_num)
  have step : ∀ a b : ℝ, |a| ≤ 1 / 2 ^ 55 → |b| ≤ 1 / 2 ^ 54 → |a + x * b| ≤ 1 / 2 ^ 54 := by
    intro a b ha hb
    have h1 := mul_le_mul hR hb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 11700)
    rw [← abs_mul] at h1
    have n : (1 : ℝ) / 2 ^ 55 + 1 / 11700 * (1 / 2 ^ 54) ≤ 1 / 2 ^ 54 := by norm_num
    exact (abs_add_le _ _).trans ((add_le_add ha h1).trans n)
  have w : ∀ a : ℝ, |a| ≤ 1 / 2 ^ 55 → |a| ≤ 1 / 2 ^ 54 := fun a h => h.trans (by norm_num)
  have hd := step _ _ d0 (step _ _ d1 (step _ _ d2 (step _ _ d3 (step _ _ d4 (w _ d5)))))
  set Q := 1 / 2 + x / 6 + x ^ 2 / 24 + x ^ 3 / 120 + x ^ 4 / 720 + x ^ 5 / 5040 with hQ
  have hd' : |(c0 + x * (c1 + x * (c2 + x * (c3 + x * (c4 + x * c5))))) - Q| ≤ 1 / 2 ^ 54 := by
    have e : (c0 + x * (c1 + x * (c2 + x * (c3 + x * (c4 + x * c5))))) - Q =
        c0 - 1 / 2 + x * (c1 - 1 / 6 + x * (c2 - 1 / 24 + x * (c3 - 1 / 120 +
          x * (c4 - 1 / 720 + x * (c5 - 1 / 5040))))) := by rw [hQ]; ring
    rw [e]; exact hd
  have hq : |val q - Q| ≤ 1 / 2 ^ 51 * (5001 / 10000) + 1 / 2 ^ 80 + 1 / 2 ^ 54 := by
    have h1 := abs_sub_le (val q) (c0 + x * (c1 + x * (c2 + x * (c3 + x * (c4 + x * c5))))) Q
    have n : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 80 := by norm_num
    linarith only [h1, eh', hd', n]
  have pw : ∀ n : ℕ, |x ^ (n + 1)| ≤ (1 / 11700) ^ (n + 1) := by
    intro n; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hR _
  have Qb : |Q - 1 / 2| ≤ 1 / 70000 := by
    have a1 : |x| ≤ 1 / 11700 := hR
    have a2 := pw 1
    have a3 := pw 2
    have a4 := pw 3
    have a5 := pw 4
    have n : (1 : ℝ) / 11700 / 6 + (1 / 11700) ^ 2 / 24 + (1 / 11700) ^ 3 / 120 +
        (1 / 11700) ^ 4 / 720 + (1 / 11700) ^ 5 / 5040 ≤ 1 / 70000 := by norm_num
    have l1 := abs_le.1 a1
    have l2 := abs_le.1 a2
    have l3 := abs_le.1 a3
    have l4 := abs_le.1 a4
    have l5 := abs_le.1 a5
    rw [abs_le, hQ]
    constructor <;>
      linarith only [n, l1.1, l1.2, l2.1, l2.2, l3.1, l3.2, l4.1, l4.2, l5.1, l5.2]
  have qh : |val q - 1 / 2| ≤ 1 / 2 ^ 16 + 1 / 2 ^ 50 := by
    have h1 := abs_sub_le (val q) Q (1 / 2)
    have n : (1 : ℝ) / 2 ^ 51 * (5001 / 10000) + 1 / 2 ^ 80 + 1 / 2 ^ 54 + 1 / 70000 ≤
        1 / 2 ^ 16 + 1 / 2 ^ 50 := by norm_num
    linarith only [h1, hq, Qb, n]
  refine ⟨fh, ?_, qh.trans (by norm_num), ?_⟩
  · have h1 := abs_le_of_sub qh
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
    exact h1.trans (by norm_num)
  · have n : (1 : ℝ) / 2 ^ 51 * (5001 / 10000) + 1 / 2 ^ 80 + 1 / 2 ^ 54 =
        1 / 2 ^ 51 * (6251 / 10000) + 1 / 2 ^ 80 := by norm_num
    exact hq.trans n.le

/-- **The series**: `1 + r + t` against `e^(r + ρ)`. -/
private theorem exp_er (nf : Bool) {R ρ : Binary64} (fR : Fin64 R) (fρ : Fin64 ρ)
    (hR : |val R| ≤ 1 / 11700) (hρ : |val ρ| ≤ 1 / 2 ^ 62) :
    let q := hornD nf R ((List.range 6).map fun k => fw (fc.getD (35 + k) 0))
    let r2 := (R * R, pdTP nf R R (R * R))
    let t := pdMA nf r2.1 q (ρ + (R * ρ + fw 0x3fe0000000000000 * r2.2))
    let er := ddAddD (f2s (fw 0x3ff0000000000000) R) t
    Fin64 er.1 ∧ Fin64 er.2 ∧ |val er.1 + val er.2 - Real.exp (val R + val ρ)| ≤
      87 / 100 / 2 ^ 78 ∧ |val er.1| ≤ 10001 / 10000 ∧ |val er.2| ≤ 1 / 2 ^ 50 := by
  intro q r2 t er
  obtain ⟨fq, qb, qh, hq⟩ := exp_q nf fR hR
  change Fin64 q at fq
  change |val q| ≤ _ at qb
  change |val q - 1 / 2| ≤ _ at qh
  change |val q - _| ≤ _ at hq
  obtain ⟨f1, v1⟩ := val_one
  obtain ⟨fh, vh⟩ := val_half
  have big1 : ∀ z : ℝ, z ≤ 2 ^ 60 → z ≤ 2 ^ 1000 :=
    fun z h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big : ∀ z : ℝ, z ≤ 2 ^ 60 → z ≤ 2 ^ 900 :=
    fun z h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  set x := val R with hx
  set y := val ρ with hy
  set Z : ℝ := 1 / 11700 with hZ
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have hxx : |x * x| ≤ Z ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hR hR (abs_nonneg _) Z0
  -- `r²`
  obtain ⟨fs, vs, es⟩ := op_mul fR fR (hxx.trans (big1 _ (by rw [hZ]; norm_num)))
  obtain ⟨-, fe, he⟩ := op_tp nf fR fR (hR.trans (by rw [hZ]; norm_num))
    (hR.trans (by rw [hZ]; norm_num))
  set s := val (R * R) with hsd
  set e := val (pdTP nf R R (R * R)) with hed
  change |e - (x * x - s)| ≤ _ at he
  have es' : |s - x * x| ≤ 1 / 2 ^ 79 := by
    refine es.trans ((add_le_add (mul_le_mul_of_nonneg_left hxx (by norm_num)) le_rfl).trans ?_)
    rw [hZ]; norm_num
  have sb : |s| ≤ Z ^ 2 * (1 + 1 / 2 ^ 50) := by
    have h1 := abs_le_of_sub es'
    have n : Z ^ 2 + 1 / 2 ^ 79 ≤ Z ^ 2 * (1 + 1 / 2 ^ 50) := by rw [hZ]; norm_num
    exact h1.trans ((add_le_add hxx le_rfl).trans n)
  have eb : |e| ≤ 1 / 2 ^ 78 := by
    have h1 := abs_le_of_sub he
    rw [abs_sub_comm (x * x)] at h1
    have n : (1 : ℝ) / 2 ^ 290 + 1 / 2 ^ 79 ≤ 1 / 2 ^ 78 := by norm_num
    linarith only [h1, es', n]
  -- the low parts
  have hxy : |x * y| ≤ 1 / 2 ^ 75 := by
    rw [abs_mul]
    exact (mul_le_mul hR hρ (abs_nonneg _) Z0).trans (by rw [hZ]; norm_num)
  obtain ⟨fm1, -, e1⟩ := op_mul fR fρ (hxy.trans (big1 _ (by norm_num)))
  have e1' : |val (R * ρ) - x * y| ≤ 1 / 2 ^ 120 := by
    refine e1.trans ((add_le_add (mul_le_mul_of_nonneg_left hxy (by norm_num)) le_rfl).trans ?_)
    norm_num
  have hhe : |val (fw 0x3fe0000000000000) * e| ≤ 1 / 2 ^ 79 := by
    rw [vh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mul_le_mul_of_nonneg_left eb (by norm_num)).trans (by norm_num)
  obtain ⟨fm2, -, e2⟩ := op_mul fh fe (hhe.trans (big1 _ (by norm_num)))
  rw [← hed] at e2
  have e2' : |val (fw 0x3fe0000000000000 * pdTP nf R R (R * R)) - e / 2| ≤ 1 / 2 ^ 120 := by
    rw [show e / 2 = val (fw 0x3fe0000000000000) * e by rw [vh]; ring]
    refine e2.trans ((add_le_add (mul_le_mul_of_nonneg_left hhe (by norm_num)) le_rfl).trans ?_)
    norm_num
  set m1 := val (R * ρ) with hm1
  set m2 := val (fw 0x3fe0000000000000 * pdTP nf R R (R * R)) with hm2
  have m1b : |m1| ≤ 1 / 2 ^ 74 := by
    have h1 := abs_le_of_sub e1'
    have n : (1 : ℝ) / 2 ^ 120 + 1 / 2 ^ 75 ≤ 1 / 2 ^ 74 := by norm_num
    linarith only [h1, hxy, n]
  have m2b : |m2| ≤ 1 / 2 ^ 78 := by
    have h1 := abs_le_of_sub e2'
    rw [abs_div, abs_two] at h1
    have n : (1 : ℝ) / 2 ^ 120 + 1 / 2 ^ 78 / 2 ≤ 1 / 2 ^ 78 := by norm_num
    linarith only [h1, eb, n]
  have m12 : |m1 + m2| ≤ 1 / 2 ^ 73 :=
    (abs_add_le _ _).trans ((add_le_add m1b m2b).trans (by norm_num))
  obtain ⟨fm3, -, e3⟩ := op_add fm1 fm2 (m12.trans (big1 _ (by norm_num)))
  rw [← hm1, ← hm2] at e3
  have e3' : |val (R * ρ + fw 0x3fe0000000000000 * pdTP nf R R (R * R)) - (m1 + m2)| ≤
      1 / 2 ^ 120 := by
    refine e3.trans ((add_le_add (mul_le_mul_of_nonneg_left m12 (by norm_num)) le_rfl).trans ?_)
    norm_num
  set m3 := val (R * ρ + fw 0x3fe0000000000000 * pdTP nf R R (R * R)) with hm3
  have m3b : |m3| ≤ 1 / 2 ^ 72 := by
    have h1 := abs_le_of_sub e3'
    have n : (1 : ℝ) / 2 ^ 120 + 1 / 2 ^ 73 ≤ 1 / 2 ^ 72 := by norm_num
    linarith only [h1, m12, n]
  have ym : |y + m3| ≤ 1 / 2 ^ 61 :=
    (abs_add_le _ _).trans ((add_le_add hρ m3b).trans (by norm_num))
  obtain ⟨fcc, -, e4⟩ := op_add fρ fm3 (ym.trans (big1 _ (by norm_num)))
  rw [← hy, ← hm3] at e4
  have e4' : |val (ρ + (R * ρ + fw 0x3fe0000000000000 * pdTP nf R R (R * R))) - (y + m3)| ≤
      1 / 2 ^ 113 := by
    refine e4.trans ((add_le_add (mul_le_mul_of_nonneg_left ym (by norm_num)) le_rfl).trans ?_)
    norm_num
  set c := val (ρ + (R * ρ + fw 0x3fe0000000000000 * pdTP nf R R (R * R))) with hcd
  have ec : |c - (y + x * y + e / 2)| ≤ 1 / 2 ^ 110 := by
    have d : c - (y + x * y + e / 2) =
        (c - (y + m3)) + (m3 - (m1 + m2)) + (m1 - x * y) + (m2 - e / 2) := by ring
    rw [d]
    have n : (1 : ℝ) / 2 ^ 113 + 1 / 2 ^ 120 + 1 / 2 ^ 120 + 1 / 2 ^ 120 ≤ 1 / 2 ^ 110 := by
      norm_num
    refine le_trans ?_ n
    refine (abs_add_le _ _).trans (add_le_add ?_ e2')
    refine (abs_add_le _ _).trans (add_le_add ?_ e1')
    exact (abs_add_le _ _).trans (add_le_add e4' e3')
  have cb : |c| ≤ 1 / 2 ^ 60 := by
    have h1 := abs_le_of_sub e4'
    have n : (1 : ℝ) / 2 ^ 113 + 1 / 2 ^ 61 ≤ 1 / 2 ^ 60 := by norm_num
    linarith only [h1, ym, n]
  -- `t`
  have sq' : |s * val q| ≤ Z ^ 2 * (1 + 1 / 2 ^ 50) * (50002 / 100000) := by
    rw [abs_mul]; exact mul_le_mul sb qb (abs_nonneg _) (by positivity)
  obtain ⟨ft, et⟩ := op_ma' nf fs fq fcc (sq'.trans (big _ (by rw [hZ]; norm_num)))
    (cb.trans (big _ (by norm_num)))
  change Fin64 t at ft
  change |val t - (s * val q + c)| ≤
    1 / 2 ^ 53 * |s * val q + c| + 1 / 2 ^ 53 * (1 + 1 / 2 ^ 50) * |s * val q| + 1 / 2 ^ 998 at et
  have sqc : |s * val q + c| ≤ Z ^ 2 * (1 + 1 / 2 ^ 50) * (50002 / 100000) + 1 / 2 ^ 60 :=
    (abs_add_le _ _).trans (add_le_add sq' cb)
  have et' : |val t - (s * val q + c)| ≤ Z ^ 2 * (50003 / 100000) / 2 ^ 52 := by
    refine et.trans ?_
    have h1 := mul_le_mul_of_nonneg_left sqc (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left sq'
      (show (0 : ℝ) ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 50) by positivity)
    have n : 1 / 2 ^ 53 * (Z ^ 2 * (1 + 1 / 2 ^ 50) * (50002 / 100000) + 1 / 2 ^ 60) +
        1 / 2 ^ 53 * (1 + 1 / 2 ^ 50) * (Z ^ 2 * (1 + 1 / 2 ^ 50) * (50002 / 100000)) +
        1 / 2 ^ 998 ≤ Z ^ 2 * (50003 / 100000) / 2 ^ 52 := by rw [hZ]; norm_num
    linarith only [h1, h2, n]
  have tb : |val t| ≤ 1 / 2 ^ 27 := by
    have h1 := abs_le_of_sub et'
    have n : Z ^ 2 * (50003 / 100000) / 2 ^ 52 +
        (Z ^ 2 * (1 + 1 / 2 ^ 50) * (50002 / 100000) + 1 / 2 ^ 60) ≤ 1 / 2 ^ 27 := by
      rw [hZ]; norm_num
    linarith only [h1, sqc, n]
  set Q := 1 / 2 + x / 6 + x ^ 2 / 24 + x ^ 3 / 120 + x ^ 4 / 720 + x ^ 5 / 5040 with hQ
  have tX : |val t - (x ^ 2 * Q + y + x * y)| ≤ 86 / 100 / 2 ^ 78 := by
    have d : val t - (x ^ 2 * Q + y + x * y) = (val t - (s * val q + c)) +
        (c - (y + x * y + e / 2)) + (e - (x * x - s)) * val q + x ^ 2 * (val q - Q) +
        e * (1 / 2 - val q) := by ring
    have h1 : |(e - (x * x - s)) * val q| ≤ 1 / 2 ^ 290 * 1 := by
      rw [abs_mul]
      exact mul_le_mul he (qb.trans (by norm_num)) (abs_nonneg _) (by positivity)
    have h2 : |x ^ 2 * (val q - Q)| ≤
        Z ^ 2 * (1 / 2 ^ 51 * (6251 / 10000) + 1 / 2 ^ 80) := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hR 2) hq (abs_nonneg _) (by positivity)
    have h3 : |e * (1 / 2 - val q)| ≤ 1 / 2 ^ 78 * (1 / 2 ^ 15) := by
      rw [abs_mul, abs_sub_comm]; exact mul_le_mul eb qh (abs_nonneg _) (by positivity)
    have n : Z ^ 2 * (50003 / 100000) / 2 ^ 52 + 1 / 2 ^ 110 + 1 / 2 ^ 290 * 1 +
        Z ^ 2 * (1 / 2 ^ 51 * (6251 / 10000) + 1 / 2 ^ 80) + 1 / 2 ^ 78 * (1 / 2 ^ 15) ≤
        86 / 100 / 2 ^ 78 := by rw [hZ]; norm_num
    rw [d]
    refine le_trans ?_ n
    refine (abs_add_le _ _).trans (add_le_add ?_ h3)
    refine (abs_add_le _ _).trans (add_le_add ?_ h2)
    refine (abs_add_le _ _).trans (add_le_add ?_ h1)
    exact (abs_add_le _ _).trans (add_le_add et' ec)
  -- `1 + r`
  have x1 : |x| ≤ 1 := hR.trans (by rw [hZ]; norm_num)
  obtain ⟨g1, g2, v1s, hs⟩ := f2s_exact f1 fR (a := fw 0x3ff0000000000000)
    (by rw [v1, abs_one]; exact one_le_pow₀ (by norm_num)) (by rw [v1, abs_one]; exact x1)
    (by rw [v1, abs_one]; exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num)))
  rw [v1, ← hx] at v1s hs
  set u := f2s (fw 0x3ff0000000000000) R with hu
  have ev := rerr (1 + x)
  rw [← v1s] at ev
  have x1b : |1 + x| ≤ 1 + Z := by
    have := abs_add_le 1 x
    rw [abs_one] at this
    exact this.trans (add_le_add le_rfl hR)
  have u1b : |val u.1| ≤ 10001 / 10000 := by
    have h1 := abs_le_of_sub ev
    have h2 := mul_le_mul_of_nonneg_left x1b (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have n : 1 / 2 ^ 53 * (1 + Z) + 1 / 2 ^ 1000 + (1 + Z) ≤ 10001 / 10000 := by
      rw [hZ]; norm_num
    linarith only [h1, h2, x1b, n]
  have u2b : |val u.2| ≤ 1 / 2 ^ 52 := by
    have d : val u.2 = -(val u.1 - (1 + x)) := by linear_combination hs
    rw [d, abs_neg]
    refine ev.trans ((add_le_add (mul_le_mul_of_nonneg_left x1b (by norm_num)) le_rfl).trans ?_)
    rw [hZ]; norm_num
  have h400 : ∀ z : ℝ, z ≤ 2 → z ≤ 2 ^ 400 := fun z h =>
    h.trans (le_self_pow₀ one_le_two (by norm_num))
  obtain ⟨k1, k2, kerr, klo, khi⟩ := ddAddD_spec (a := u) (b := t)
    (A := 10001 / 10000) (α := 1 / 2 ^ 52) (B := 1 / 2 ^ 27) g1 g2 ft u1b u2b tb
    (h400 _ (by norm_num)) (h400 _ (by norm_num)) (h400 _ (by norm_num))
  change Fin64 er.1 at k1
  change Fin64 er.2 at k2
  change |val er.1 + val er.2 - (val u.1 + val u.2 + val t)| ≤ _ at kerr
  change |val er.2| ≤ _ at klo
  change |val er.1 - (val u.1 + val t)| ≤ _ at khi
  rw [hs] at kerr
  have kerr' : |val er.1 + val er.2 - (1 + x + val t)| ≤ 1 / 2 ^ 100 :=
    kerr.trans (by norm_num)
  -- the exponential
  set τ := Real.exp x - (1 + x + x ^ 2 * Q) with hτ
  have τb : |τ| ≤ 1 / 2 ^ 107 := by
    have h := Real.exp_bound x1 (n := 8) (by norm_num)
    have e8 : ∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ) = 1 + x + x ^ 2 * Q := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, hQ]
      push_cast; ring
    rw [e8] at h
    refine h.trans ?_
    have h1 : |x| ^ 8 ≤ Z ^ 8 := pow_le_pow_left₀ (abs_nonneg _) hR 8
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    rw [hZ]; norm_num [Nat.factorial]
  have y1 : |y| ≤ 1 := hρ.trans (by norm_num)
  have σ := Real.abs_exp_sub_one_sub_id_le y1
  have σb : |Real.exp y - 1 - y| ≤ 1 / 2 ^ 124 := by
    refine σ.trans ?_
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hρ 2).trans (by norm_num)
  have Ex : |Real.exp x| ≤ 2 := by
    rw [abs_of_pos (Real.exp_pos _)]
    have h := Real.abs_exp_sub_one_le x1
    have := le_abs_self (Real.exp x - 1)
    have hx2 : |x| ≤ 1 / 2 := hR.trans (by rw [hZ]; norm_num)
    linarith only [h, this, hx2]
  have Qb : |Q| ≤ 1 := by
    have d : |val q - Q| ≤ 1 / 4 := hq.trans (by norm_num)
    have h1 := abs_le_of_sub (x := Q) (y := val q) (a := 1 / 4) (by rwa [abs_sub_comm])
    linarith only [h1, qb]
  have exb : |Real.exp (x + y) - (1 + x + x ^ 2 * Q + y + x * y)| ≤ 1 / 2 ^ 89 := by
    have d : Real.exp (x + y) - (1 + x + x ^ 2 * Q + y + x * y) =
        Real.exp x * (Real.exp y - 1 - y) + τ * (1 + y) + x ^ 2 * Q * y := by
      rw [Real.exp_add, hτ]; ring
    have h1 : |Real.exp x * (Real.exp y - 1 - y)| ≤ 2 * (1 / 2 ^ 124) := by
      rw [abs_mul]; exact mul_le_mul Ex σb (abs_nonneg _) (by norm_num)
    have h2 : |τ * (1 + y)| ≤ 1 / 2 ^ 107 * 2 := by
      rw [abs_mul]
      have : |1 + y| ≤ 2 := by
        have := abs_add_le 1 y
        rw [abs_one] at this
        linarith only [this, y1]
      exact mul_le_mul τb this (abs_nonneg _) (by norm_num)
    have h3 : |x ^ 2 * Q * y| ≤ Z ^ 2 * 1 * (1 / 2 ^ 62) := by
      rw [abs_mul, abs_mul, abs_pow]
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hR 2) Qb (abs_nonneg _)
        (by positivity)) hρ (abs_nonneg _) (by positivity)
    have n : 2 * (1 / 2 ^ 124) + 1 / 2 ^ 107 * 2 + Z ^ 2 * 1 * (1 / 2 ^ 62) ≤ 1 / 2 ^ 89 := by
      rw [hZ]; norm_num
    rw [d]
    refine le_trans ?_ n
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
  refine ⟨k1, k2, ?_, ?_, klo.trans (by norm_num)⟩
  · have d : val er.1 + val er.2 - Real.exp (x + y) =
        (val er.1 + val er.2 - (1 + x + val t)) + (val t - (x ^ 2 * Q + y + x * y)) -
        (Real.exp (x + y) - (1 + x + x ^ 2 * Q + y + x * y)) := by ring
    have n : (1 : ℝ) / 2 ^ 100 + 86 / 100 / 2 ^ 78 + 1 / 2 ^ 89 ≤ 87 / 100 / 2 ^ 78 := by
      norm_num
    rw [d]
    refine le_trans ?_ n
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add kerr' tX)) exb)
  · have h1 := abs_le_of_sub ev
    have d : |val er.1 + val er.2 - (1 + x + val t)| ≤ 1 / 2 ^ 100 := kerr'
    have h2 := abs_le_of_sub khi
    have h3 := abs_add_le (val u.1) (val t)
    have h4 := mul_le_mul_of_nonneg_left x1b (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have n : 1 / 2 ^ 50 * (10001 / 10000 + 1 / 2 ^ 27) + 2 * (1 / 2 ^ 52) + 1 / 2 ^ 280 +
        (1 / 2 ^ 53 * (1 + Z) + 1 / 2 ^ 1000 + (1 + Z) + 1 / 2 ^ 27) ≤ 10001 / 10000 := by
      rw [hZ]; norm_num
    linarith only [h1, h2, h3, h4, x1b, tb, n]

/-- **The exponential of a double-double.** -/
theorem expDD_spec (nf : Bool) {L : Binary64 × Binary64} (fh : Fin64 L.1) (fl : Fin64 L.2)
    (hL : |val L.1| ≤ 745) (hl : |val L.2| ≤ 1 / 2 ^ 40) :
    Fin64 (expDD nf L).1.1 ∧ Fin64 (expDD nf L).1.2 ∧
      |(val (expDD nf L).1.1 + val (expDD nf L).1.2) * 2 ^ (expDD nf L).2 -
          Real.exp (val L.1 + val L.2)| ≤ Real.exp (val L.1 + val L.2) / 2 ^ 78 ∧
      99 / 100 ≤ val (expDD nf L).1.1 ∧ val (expDD nf L).1.1 ≤ 201 / 100 ∧
      |val (expDD nf L).1.2| ≤ 1 / 2 ^ 48 := by
  obtain ⟨k, hn, fr1, fr2, hrs, hr, r2b⟩ := exp_red nf fh fl hL hl
  set tN := L.1 * fcw 5 + fw 0x4338000000000000 with htN
  set N := tN - fw 0x4338000000000000 with hN
  set r0 := t2s (pdMA nf (-N) (fcw 2) L.1) (-(N * fcw 3)) with hr0
  set r := f2s r0.1 (r0.2 + ((L.2 - pdTP nf N (fcw 3) (N * fcw 3)) - N * fcw 4)) with hrd
  set rs := val L.1 + val L.2 - k * (Real.log 2 / 4096) with hrsd
  have Rb : |val r.1| ≤ 1 / 11700 := by
    have h1 := abs_le_of_sub hr
    have h2 := abs_add_le (val r.1 + val r.2) (-val r.2)
    rw [add_neg_cancel_right, abs_neg] at h2
    have n : (1 : ℝ) / 2 ^ 85 + 1 / 11800 + 1 / 2 ^ 62 ≤ 1 / 11700 := by norm_num
    linarith only [h1, h2, hrs, r2b, n]
  obtain ⟨g1, g2, gerr, g1b, g2b⟩ := exp_er nf fr1 fr2 Rb r2b
  set q := hornD nf r.1 ((List.range 6).map fun k => fw (fc.getD (35 + k) 0)) with hqd
  set er := ddAddD (f2s (fw 0x3ff0000000000000) r.1)
    (pdMA nf (r.1 * r.1) q (r.2 + (r.1 * r.2 + fw 0x3fe0000000000000 *
      pdTP nf r.1 r.1 (r.1 * r.1)))) with her
  change Fin64 er.1 at g1
  change Fin64 er.2 at g2
  change |val er.1 + val er.2 - _| ≤ _ at gerr
  change |val er.1| ≤ _ at g1b
  change |val er.2| ≤ _ at g2b
  set j := (k % 4096).toNat with hj
  set i0 := j / 64 with hi0d
  set i1 := j % 64 with hi1d
  have jlt : j < 4096 := by omega
  have hi0 : i0 < 64 := by omega
  have hi1 : i1 < 64 := Nat.mod_lt _ (by norm_num)
  obtain ⟨-, -, T0⟩ := Mathri.Exp2.e64Tab_spec (by norm_num) Mathri.Exp2.F64.Inst.inst.tab0
  obtain ⟨-, -, T1⟩ := Mathri.Exp2.e64Tab_spec (by norm_num) Mathri.Exp2.F64.Inst.inst.tab1
  obtain ⟨fa, fal, a1, a2, al, aT⟩ := T0 i0 hi0
  obtain ⟨fb, fbl, b1, b2, bl, bT⟩ := T1 i1 hi1
  push_cast at a2 b2 aT bT
  set W := Mathri.Exp2.F64.Data.W with hW
  set t0 := (tabW W.T0h i0, tabW W.T0l i0) with ht0
  set t1 := (tabW W.T1h i1, tabW W.T1l i1) with ht1
  set ie := (k - k % 4096) / 4096 with hie
  have eq : expDD nf L = (ddMul nf (ddMul nf t0 t1) er, ie) := by
    unfold expDD
    simp only [← htN, ← hN, hn, ← hr0, ← hrd, ← hqd, ← her, ← hj, ← hi0d, ← hi1d, ← hW, ← hie]
    rfl
  rw [eq]
  set A := val t0.1 with hAd
  set Al := val t0.2 with hAld
  set B := val t1.1 with hBd
  set Bl := val t1.2 with hBld
  change 1 ≤ A at a1
  change A ≤ _ at a2
  change |Al| ≤ A / _ at al
  change |A + Al - _| ≤ (A + Al) / _ at aT
  change 1 ≤ B at b1
  change B ≤ _ at b2
  change |Bl| ≤ B / _ at bl
  change |B + Bl - _| ≤ (B + Bl) / _ at bT
  have Ab : |A| ≤ 19785 / 10000 := by rwa [abs_of_nonneg (by linarith only [a1])]
  have Bb : |B| ≤ 101072 / 100000 := by rwa [abs_of_nonneg (by linarith only [b1])]
  have Alb : |Al| ≤ 1 / 2 ^ 52 :=
    al.trans ((div_le_div_of_nonneg_right a2 (by positivity)).trans (by norm_num))
  have Blb : |Bl| ≤ 1 / 2 ^ 52 :=
    bl.trans ((div_le_div_of_nonneg_right b2 (by positivity)).trans (by norm_num))
  have h64 : ∀ z : ℝ, z ≤ 4 → z ≤ 2 ^ 64 := fun z h => h.trans (by norm_num)
  obtain ⟨m1, m2, merr, mlo, mhi⟩ := ddMul_spec nf (a := t0) (b := t1)
    (A := 19785 / 10000) (α := 1 / 2 ^ 52) (B := 101072 / 100000) (β := 1 / 2 ^ 52)
    fa fal fb fbl Ab Alb Bb Blb (h64 _ (by norm_num)) (h64 _ (by norm_num))
    (h64 _ (by norm_num)) (h64 _ (by norm_num))
  rw [← hAd, ← hAld, ← hBd, ← hBld] at merr
  rw [← hAd, ← hBd] at mhi
  set T := ddMul nf t0 t1 with hT
  have Al' := abs_le.1 Alb
  have Bl' := abs_le.1 Blb
  have n52 : (1 : ℝ) / 2 ^ 52 ≤ 1 / 1000000 := by norm_num
  set P0 := (2 : ℝ) ^ ((i0 : ℝ) / 64) with hP0
  set P1 := (2 : ℝ) ^ ((i1 : ℝ) / 4096) with hP1
  have P01 : 1 ≤ P0 := Real.one_le_rpow one_le_two (by positivity)
  have P11 : 1 ≤ P1 := Real.one_le_rpow one_le_two (by positivity)
  have hTT := Mathri.Exp2.e64TT (A := A + Al) (B := B + Bl) (T0 := P0) (T1 := P1)
    (by linarith only [a1, Al'.1, n52]) (by linarith only [a2, Al'.2, n52])
    (by linarith only [b1, Bl'.1, n52]) (by linarith only [b2, Bl'.2, n52]) aT bT
  have merr' : |val T.1 + val T.2 - (A + Al) * (B + Bl)| ≤ 1 / 2 ^ 98 :=
    merr.trans (by norm_num)
  have Terr : |val T.1 + val T.2 - P0 * P1| ≤ 1 / 2 ^ 95 := by
    have h1 := abs_sub_le (val T.1 + val T.2) ((A + Al) * (B + Bl)) (P0 * P1)
    have n : (1 : ℝ) / 2 ^ 98 + 10 / 2 ^ 100 ≤ 1 / 2 ^ 95 := by norm_num
    linarith only [h1, merr', hTT, n]
  have T2b : |val T.2| ≤ 1 / 2 ^ 49 := mlo.trans (by norm_num)
  have ABb : |A * B| ≤ 2 := by
    rw [abs_mul]; exact (mul_le_mul Ab Bb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have T1b : |val T.1| ≤ 2001 / 1000 := by
    have h1 := abs_le_of_sub mhi
    have n : (1 : ℝ) / 2 ^ 50 * (19785 / 10000 * (101072 / 100000)) +
        2 * (19785 / 10000 * (1 / 2 ^ 52) + 1 / 2 ^ 52 * (101072 / 100000)) + 1 / 2 ^ 280 + 2 ≤
        2001 / 1000 := by norm_num
    linarith only [h1, ABb, n]
  have h64' : ∀ z : ℝ, z ≤ 4 → z ≤ 2 ^ 64 := h64
  obtain ⟨o1, o2, oerr, olo, ohi⟩ := ddMul_spec nf (a := T) (b := er)
    (A := 2001 / 1000) (α := 1 / 2 ^ 49) (B := 10001 / 10000) (β := 1 / 2 ^ 50)
    m1 m2 g1 g2 T1b T2b g1b g2b (h64 _ (by norm_num)) (h64 _ (by norm_num))
    (h64 _ (by norm_num)) (h64 _ (by norm_num))
  set v := ddMul nf T er with hv
  have oerr' : |val v.1 + val v.2 - (val T.1 + val T.2) * (val er.1 + val er.2)| ≤
      1 / 2 ^ 96 := oerr.trans (by norm_num)
  -- the true value
  have Ers : |Real.exp rs - 1| ≤ 1 / 5000 := by
    have h := Real.abs_exp_sub_one_le (show |rs| ≤ 1 from hrs.trans (by norm_num))
    have n : 2 * (1 / 11800 : ℝ) ≤ 1 / 5000 := by norm_num
    linarith only [h, hrs, n]
  have Ers' := abs_le.1 Ers
  have Eex : |val er.1 + val er.2 - Real.exp rs| ≤ 91 / 100 / 2 ^ 78 := by
    have h1 := abs_sub_le (val er.1 + val er.2) (Real.exp (val r.1 + val r.2)) (Real.exp rs)
    have d : |val r.1 + val r.2 - rs| ≤ 1 := hr.trans (by norm_num)
    have h2 : |Real.exp (val r.1 + val r.2) - Real.exp rs| ≤ 1 / 2 ^ 83 := by
      have e : Real.exp (val r.1 + val r.2) - Real.exp rs =
          Real.exp rs * (Real.exp (val r.1 + val r.2 - rs) - 1) := by
        rw [mul_sub, ← Real.exp_add, mul_one]; congr 2; ring
      rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h3 := Real.abs_exp_sub_one_le d
      have h4 := mul_le_mul (show Real.exp rs ≤ 2 by
          have n : (1 : ℝ) / 5000 + 1 ≤ 2 := by norm_num
          linarith only [Ers'.2, n]) (h3.trans (mul_le_mul_of_nonneg_left hr (by norm_num)))
        (abs_nonneg _) (by norm_num)
      exact h4.trans (by norm_num)
    have n : (87 : ℝ) / 100 / 2 ^ 78 + 1 / 2 ^ 83 ≤ 91 / 100 / 2 ^ 78 := by norm_num
    linarith only [h1, h2, gerr, n]
  have PP1 : 1 ≤ P0 * P1 := by
    have := mul_le_mul P01 P11 zero_le_one (by positivity)
    rwa [one_mul] at this
  have PP2 : P0 * P1 ≤ 2 := by
    rw [hP0, hP1, ← Real.rpow_add two_pos]
    have : (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 ≤ 1 := by
      have h : ((64 * i0 + i1 : ℕ) : ℝ) ≤ 4096 := by exact_mod_cast (by omega : 64 * i0 + i1 ≤ 4096)
      push_cast at h
      linarith only [h]
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two this).trans (by rw [Real.rpow_one])
  have main : |val v.1 + val v.2 - P0 * P1 * Real.exp rs| ≤
      P0 * P1 * Real.exp rs / 2 ^ 78 := by
    have d : val v.1 + val v.2 - P0 * P1 * Real.exp rs =
        (val v.1 + val v.2 - (val T.1 + val T.2) * (val er.1 + val er.2)) +
        (val T.1 + val T.2 - P0 * P1) * (val er.1 + val er.2) +
        P0 * P1 * (val er.1 + val er.2 - Real.exp rs) := by ring
    have erb : |val er.1 + val er.2| ≤ 2 :=
      (abs_add_le _ _).trans ((add_le_add g1b g2b).trans (by norm_num))
    have h2 : |(val T.1 + val T.2 - P0 * P1) * (val er.1 + val er.2)| ≤ 1 / 2 ^ 95 * 2 := by
      rw [abs_mul]; exact mul_le_mul Terr erb (abs_nonneg _) (by positivity)
    have h3 : |P0 * P1 * (val er.1 + val er.2 - Real.exp rs)| ≤
        P0 * P1 * (91 / 100 / 2 ^ 78) := by
      rw [abs_mul, abs_of_nonneg (by linarith only [PP1])]
      exact mul_le_mul_of_nonneg_left Eex (by linarith only [PP1])
    have h4 : |val v.1 + val v.2 - P0 * P1 * Real.exp rs| ≤
        1 / 2 ^ 96 + 1 / 2 ^ 95 * 2 + P0 * P1 * (91 / 100 / 2 ^ 78) := by
      rw [d]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add oerr' h2)) h3)
    refine h4.trans ?_
    have h5 := mul_le_mul_of_nonneg_left (show 1 - 1 / 5000 ≤ Real.exp rs by
      linarith only [Ers'.1]) (show 0 ≤ P0 * P1 by linarith only [PP1])
    have n : (1 : ℝ) / 2 ^ 96 + 1 / 2 ^ 95 * 2 ≤ (1 - 1 / 5000 - 91 / 100) / 2 ^ 78 := by
      norm_num
    have h6 := mul_le_mul_of_nonneg_right PP1
      (show (0 : ℝ) ≤ (1 - 1 / 5000 - 91 / 100) / 2 ^ 78 by norm_num)
    rw [one_mul] at h6
    have h7 := div_le_div_of_nonneg_right h5 (show (0 : ℝ) ≤ 2 ^ 78 by positivity)
    have e1 : P0 * P1 * (1 - 1 / 5000) / 2 ^ 78 =
        P0 * P1 * ((1 - 1 / 5000 - 91 / 100) / 2 ^ 78) + P0 * P1 * (91 / 100 / 2 ^ 78) := by
      ring
    linarith only [n, h6, h7, e1]
  -- the scale
  have split : (2 : ℝ) ^ ((k : ℝ) / 4096) = 2 ^ ie * (P0 * P1) := by
    have hk : (k : ℤ) = 4096 * ie + (64 * i0 + i1 : ℕ) := by
      push_cast; omega
    have e : (k : ℝ) / 4096 = (ie : ℝ) + ((i0 : ℝ) / 64 + (i1 : ℝ) / 4096) := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) hk
      push_cast at h
      rw [h]; ring
    rw [e, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_intCast]
  have eL : Real.exp (val L.1 + val L.2) = 2 ^ ie * (P0 * P1 * Real.exp rs) := by
    have e : val L.1 + val L.2 = Real.log 2 * ((k : ℝ) / 4096) + rs := by rw [hrsd]; ring
    rw [e, Real.exp_add, ← Real.rpow_def_of_pos two_pos, split]; ring
  have S0 : (0 : ℝ) < 2 ^ ie := zpow_pos two_pos _
  refine ⟨o1, o2, ?_, ?_⟩
  · rw [eL]
    have e : (val v.1 + val v.2) * 2 ^ ie - 2 ^ ie * (P0 * P1 * Real.exp rs) =
        2 ^ ie * (val v.1 + val v.2 - P0 * P1 * Real.exp rs) := by ring
    change |(val v.1 + val v.2) * 2 ^ ie - _| ≤ _
    rw [e, abs_mul, abs_of_pos S0, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left main S0.le
  · have v2b : |val v.2| ≤ 1 / 2 ^ 48 := olo.trans (by norm_num)
    have h1 := abs_le.1 v2b
    have h2 := abs_le.1 (show |val v.1 + val v.2 - P0 * P1 * Real.exp rs| ≤ 1 / 2 ^ 76 by
      refine main.trans ?_
      have h3 := mul_le_mul PP2 (show Real.exp rs ≤ 2 by
          have n : (1 : ℝ) / 5000 + 1 ≤ 2 := by norm_num
          linarith only [Ers'.2, n]) (Real.exp_pos _).le (by norm_num)
      exact (div_le_div_of_nonneg_right h3 (by positivity)).trans (by norm_num))
    have h4 := mul_le_mul PP1 (show 1 - 1 / 5000 ≤ Real.exp rs by linarith only [Ers'.1])
      (by norm_num) (by linarith only [PP1])
    rw [one_mul] at h4
    have m4 : P0 * P1 * Real.exp rs ≤ P0 * P1 * (1 + 1 / 5000) :=
      mul_le_mul_of_nonneg_left (by linarith only [Ers'.2]) (by linarith only [PP1])
    have n48 : (1 : ℝ) / 2 ^ 48 + 1 / 2 ^ 76 ≤ 1 / 2000 := by norm_num
    refine ⟨?_, ?_, v2b⟩
    · change 99 / 100 ≤ val v.1
      linarith only [h1.2, h2.1, h4, n48]
    · change val v.1 ≤ 201 / 100
      linarith only [h1.1, h2.2, m4, PP2, n48]

end Mathri.Lgamma
