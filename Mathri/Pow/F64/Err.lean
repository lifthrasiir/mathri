/-
The exponent of the binary64 powers: `th + tl` against `y·log2|x|`.

* `pd_renorm`: `hn = RN(h + l)` and `ln = (h - hn) + l` keep `h + l` exactly (Sterbenz for
  `h - hn`, and the rounding error of a sum is a binary64 value).
* `pd_tl`: `th = RN(y·hn)` and `tl = RN(RN(y·hn - th) + RN(y·ln))` are within `2^-90` of `y·hn + y·ln`,
  with `|tl| ≤ 3129·2^-53 < 2^-41`, for `|th| ≤ 1076` and `|y| ≤ 2^64`.
* `pd_t`: so `th + tl` is within `37·2^-69·|y·log2 a| + 2^-90` of `y·log2 a`, by the kernel of
  `log2_cr` (`Mathri.Log2.l64Main_spec`).
-/
import Mathri.Pow.F64.Fn
import Mathri.Log2.F64.Spec
import Mathri.Sin.F32.CR.Kernel

namespace Mathri.Pow

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **Renormalization**: `hn + ln = h + l`, for `|l| ≤ |h|/4` and `h` zero or not tiny. -/
theorem pd_renorm {h l : Binary64} (fh : Fin64 h) (fl : Fin64 l) (hl : |val l| ≤ |val h| / 4)
    (hh : val h = 0 ∨ 1 / 2 ^ 1000 ≤ |val h|) (hb : |val h| ≤ 2 ^ 20) :
    Fin64 (h + l) ∧ Fin64 ((h - (h + l)) + l) ∧
      val (h + l) + val ((h - (h + l)) + l) = val h + val l ∧
      val (h + l) = Model.roundAt fmt (val h + val l) := by
  have hs : |val h + val l| ≤ 2 ^ 21 := by
    have := abs_add_le (val h) (val l); linarith only [this, hl, hb, abs_nonneg (val h)]
  have fs : Fin64 (h + l) := add_fin fh fl (hs.trans (by norm_num))
  have vs := add_val fs
  set S := val (h + l)
  set A := val h
  -- `h - hn` is exact
  have hd : Model.roundAt fmt (A - S) = A - S := by
    rcases hh with h0 | ha
    · have hl0 : val l = 0 := by rw [h0, abs_zero] at hl; exact abs_nonpos_iff.1 (by linarith only [hl])
      have : S = 0 := by rw [vs, h0, hl0, add_zero, roundAt_of_onGrid onGrid_zero]
      rw [h0, this, sub_zero, roundAt_of_onGrid onGrid_zero]
    · have he : |S - (A + val l)| ≤ u * |A + val l| + η := by rw [vs]; exact roundAt_err _
      have hu := u_eq
      have hη : η ≤ 1 / 2 ^ 1075 := by
        rw [show (1 : ℝ) / 2 ^ 1075 = 2 ^ (-1075 : ℤ) by norm_num]
      have hsA : |S - A| ≤ |A| / 2 := by
        have h1 : |A + val l| ≤ |A| + |A| / 4 := (abs_add_le _ _).trans (by linarith only [hl])
        have h2 : |S - A| ≤ |S - (A + val l)| + |val l| := by
          have := abs_add_le (S - (A + val l)) (val l)
          rw [show S - (A + val l) + val l = S - A by ring] at this; exact this
        have : η ≤ |A| / 8 := by
          have : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 1000 / 8 := by norm_num
          linarith only [this, ha, hη]
        rw [hu] at he
        have h3 : 1 / 9007199254740992 * |A + val l| ≤ 1 / 9007199254740992 * (|A| + |A| / 4) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
        linarith only [h2, he, h3, this, hl, abs_nonneg A]
      have hsg : 0 ≤ A * S := by
        rcases le_or_gt 0 A with hA | hA
        · have : 0 ≤ S := by
            have := (abs_le.1 hsA).1; rw [abs_of_nonneg hA] at this; linarith only [this, hA]
          exact mul_nonneg hA this
        · have : S ≤ 0 := by
            have := (abs_le.1 hsA).2; rw [abs_of_neg hA] at this; linarith only [this, hA]
          exact mul_nonneg_of_nonpos_of_nonpos hA.le this
      have h1 : |A| ≤ 2 * |S| := by
        have := abs_sub_abs_le_abs_sub A S; rw [abs_sub_comm] at hsA; linarith only [this, hsA]
      have h2 : |S| ≤ 2 * |A| := by have := abs_le_of_sub hsA; linarith only [this, abs_nonneg A]
      exact Model.roundAt_sub_eq_of_sterbenz_of_same_sign fmt ((onGrid_iff _).2 (onGrid_val fh))
        ((onGrid_iff _).2 (onGrid_val fs)) hsg h1 h2
  have hS2 : |S| ≤ 2 ^ 22 := by
    have := abs_le_of_sub (weaken_η (show |S - (A + val l)| ≤ u * |A + val l| + η by
      rw [vs]; exact roundAt_err _))
    have h2 := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [this, hs, h2]
  have fd : Fin64 (h - (h + l)) := sub_fin fh fs (by
    have := abs_sub A S; linarith only [this, hS2, hb])
  have vd : val (h - (h + l)) = A - S := by rw [sub_val fd, hd]
  -- `(h - hn) + l = h + l - hn`, the rounding error of `h + l`
  have hg : OnGrid (A - S + val l) := by
    have := add_err_onGrid (onGrid_val fh) (onGrid_val fl)
    rw [← vs] at this
    rwa [show A + val l - S = A - S + val l by ring] at this
  have fe : Fin64 ((h - (h + l)) + l) := add_fin fd fl (by
    rw [vd]; have := abs_add_le (A - S) (val l); have := abs_sub A S
    linarith only [this, ‹|A - S + val l| ≤ |A - S| + |val l|›, hS2, hb, hl, abs_nonneg A])
  have ve : val ((h - (h + l)) + l) = A - S + val l := by
    rw [add_val fe, vd, roundAt_of_onGrid hg]
  refine ⟨fs, fe, ?_, vs⟩
  rw [ve]; ring

/-- **`th + tl`**: within `2^-90` of `y·hn + y·ln`, and `|tl| ≤ 3129·2^-53`, for `|th| ≤ 1076`,
`|y·ln| ≤ 2^-42` and `|y| ≤ 2^64`. -/
theorem pd_tl {y hn ln : Binary64} (fy : Fin64 y) (fhn : Fin64 hn) (fln : Fin64 ln)
    (hy : |val y| ≤ 2 ^ 64) (hlnb : |val ln| ≤ 1) (hyl : |val y * val ln| ≤ 1 / 2 ^ 42)
    (fth : Fin64 (y * hn)) (hth : |val (y * hn)| ≤ 1076) :
    Fin64 (ExecFloat.Binary.fma y hn (-(y * hn)) + y * ln) ∧
      |val (ExecFloat.Binary.fma y hn (-(y * hn)) + y * ln)| ≤ 3129 / 2 ^ 53 ∧
      |val (y * hn) + val (ExecFloat.Binary.fma y hn (-(y * hn)) + y * ln) -
        (val y * val hn + val y * val ln)| ≤ 1 / 2 ^ 90 := by
  have hu := u_eq
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  set Z := val y * val hn with hZd
  clear_value Z
  have eth : |val (y * hn) - Z| ≤ 1 / 9007199254740992 * |Z| + η := by
    rw [mul_val fth, ← hZd, ← hu]; exact roundAt_err _
  have hZ : |Z| ≤ 1077 := by
    have h3 : |Z| ≤ 1076 + 1 / 9007199254740992 * |Z| + η := by
      have := abs_sub_abs_le_abs_sub Z (val (y * hn)); rw [abs_sub_comm Z] at this
      linarith only [this, eth, hth]
    linarith only [h3, hη]
  have hd : |Z - val (y * hn)| ≤ 1078 / 2 ^ 53 := by
    rw [abs_sub_comm]
    have h2 : 1 / 9007199254740992 * |Z| ≤ 1077 / 2 ^ 53 := by
      have := mul_le_mul_of_nonneg_left hZ (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
      linarith only [this]
    linarith only [eth, h2, hη]
  -- `a = RN(y·hn - th)`
  have fnth := neg_fin fth
  have hza : val y * val hn + val (-(y * hn)) = Z - val (y * hn) := by rw [val_neg fth, hZd]; ring
  have fa : Fin64 (ExecFloat.Binary.fma y hn (-(y * hn))) := fma_fin fy fhn fnth (by
    rw [hza]; exact hd.trans (by norm_num))
  have ea : |val (ExecFloat.Binary.fma y hn (-(y * hn))) - (Z - val (y * hn))| ≤
      u * |Z - val (y * hn)| + η := by rw [fma_val fa, hza]; exact roundAt_err _
  set a := ExecFloat.Binary.fma y hn (-(y * hn))
  have ea' : |val a - (Z - val (y * hn))| ≤ 1 / 2 ^ 94 := by
    have := mul_le_mul_of_nonneg_left hd (show (0 : ℝ) ≤ u by rw [hu]; norm_num)
    rw [hu] at this ea; linarith only [this, ea, hη]
  have haa : |val a| ≤ 1079 / 2 ^ 53 := by
    have := abs_le_of_sub ea'; linarith only [this, hd]
  -- `b = RN(y·ln)`
  obtain ⟨fb, eb, -⟩ := rn_mul fy fln hy hlnb (by norm_num)
  set b := y * ln
  have eb' : |val b - val y * val ln| ≤ 1 / 2 ^ 94 := by
    have := mul_le_mul_of_nonneg_left hyl (show (0 : ℝ) ≤ u by rw [hu]; norm_num)
    rw [hu] at this eb; linarith only [this, eb, hη]
  have hba : |val b| ≤ 2049 / 2 ^ 53 := by
    have := abs_le_of_sub eb'; linarith only [this, hyl]
  -- `tl = RN(a + b)`
  obtain ⟨ft, et, -⟩ := rn_add fa fb haa hba (by norm_num)
  have hab : |val a + val b| ≤ 3128 / 2 ^ 53 := by
    have := abs_add_le (val a) (val b); linarith only [this, haa, hba]
  have et' : |val (a + b) - (val a + val b)| ≤ 1 / 2 ^ 92 := by
    have := mul_le_mul_of_nonneg_left hab (show (0 : ℝ) ≤ u by rw [hu]; norm_num)
    rw [hu] at this et; linarith only [this, et, hη]
  refine ⟨ft, ?_, ?_⟩
  · have := abs_le_of_sub et'; linarith only [this, hab]
  · have e : val (y * hn) + val (a + b) - (Z + val y * val ln) =
        (val (a + b) - (val a + val b)) + (val a - (Z - val (y * hn))) + (val b - val y * val ln) := by
      ring
    rw [e]
    have h1 := abs_add_le ((val (a + b) - (val a + val b)) + (val a - (Z - val (y * hn))))
      (val b - val y * val ln)
    have h2 := abs_add_le (val (a + b) - (val a + val b)) (val a - (Z - val (y * hn)))
    linarith only [h1, h2, et', ea', eb']

set_option maxRecDepth 10000 in
/-- **The logarithm, renormalized**: `hn + ln` within `37·2^-69` of `L = log2 a`, relatively, and
`|ln| ≤ u·|hn + ln| + η`. -/
theorem pd_hn {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {ax : BitVec 64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) :
    Fin64 (pdHn L ax) ∧ Fin64 (pdLn L ax) ∧
      |val (pdHn L ax) + val (pdLn L ax) - Real.logb 2 (val (ofW64 ax))| ≤
        37 / 2 ^ 69 * |Real.logb 2 (val (ofW64 ax))| ∧
      |val (pdLn L ax)| ≤ 1 / 9007199254740992 * |val (pdHn L ax) + val (pdLn L ax)| + η ∧
      |val (pdHn L ax) + val (pdLn L ax)| ≤ 1100 ∧ |val (pdLn L ax)| ≤ 1 ∧ |val (pdHn L ax)| ≤ 1101 := by
  obtain ⟨fh, fl, hK, hl, hL0⟩ := Mathri.Log2.l64Main_spec hI hx hpos
  have hLb := Mathri.Log2.abs_logb2_le64 hx hpos
  set Lg := Real.logb 2 (val (ofW64 ax)) with hLgd
  clear_value Lg
  set h := (pdLog L ax).1 with hhd
  set l := (pdLog L ax).2 with hld
  have hu := u_eq
  have hη := η_le
  -- `h` against `L`
  have hhL : |val h - Lg| ≤ |Lg| / 2 ^ 11 := by
    have e : val h - Lg = (val h + val l - Lg) - val l := by ring
    rw [e]
    have := abs_sub (val h + val l - Lg) (val l)
    have h37 : 37 / 2 ^ 69 * |Lg| ≤ |Lg| / 2 ^ 12 := by linarith only [abs_nonneg Lg]
    linarith only [this, hK, hl, h37]
  have hl4 : |val l| ≤ |val h| / 4 := by
    have := abs_sub_abs_le_abs_sub Lg (val h); rw [abs_sub_comm] at this
    linarith only [this, hhL, hl, abs_nonneg Lg]
  have hh0 : val h = 0 ∨ 1 / 2 ^ 1000 ≤ |val h| := by
    rcases hL0 with h0 | h0
    · left; rw [h0, abs_zero] at hhL hl
      have : val l = 0 := abs_nonpos_iff.1 (by linarith only [hl])
      have := abs_nonpos_iff.1 (by linarith only [hhL] : |val h - 0| ≤ 0)
      linarith only [this]
    · right
      have := abs_sub_abs_le_abs_sub Lg (val h); rw [abs_sub_comm] at this
      linarith only [this, hhL, h0]
  have hhb : |val h| ≤ 2 ^ 20 := by
    have := abs_le_of_sub hhL; linarith only [this, hLb]
  obtain ⟨fhn, fln, hsum, vhn⟩ := pd_renorm fh fl hl4 hh0 hhb
  have ehn : pdHn L ax = h + l := rfl
  have eln : pdLn L ax = (h - (h + l)) + l := rfl
  rw [ehn, eln, hsum]
  set H := val h + val l with hHd
  clear_value H
  have hln : |val ((h - (h + l)) + l)| ≤ 1 / 9007199254740992 * |H| + η := by
    have e : val ((h - (h + l)) + l) = -(val (h + l) - H) := by linarith only [hsum]
    rw [e, abs_neg, vhn, ← hu]; exact roundAt_err _
  have hHb : |H| ≤ 1100 := by
    have := abs_le_of_sub hK; linarith only [this, hLb]
  have hlnb : |val ((h - (h + l)) + l)| ≤ 1 := by linarith only [hln, hHb, hη, abs_nonneg H]
  have hhnb : |val (h + l)| ≤ 1101 := by
    have e : val (h + l) = H - val ((h - (h + l)) + l) := by linarith only [hsum]
    rw [e]; have := abs_sub H (val ((h - (h + l)) + l)); linarith only [this, hHb, hlnb]
  exact ⟨fhn, fln, hK, hln, hHb, hlnb, hhnb⟩

/-- `th = RN(y·hn)` is finite, for `|y| ≤ 2^64`. -/
theorem pd_th_fin {L : Mathri.Log2.L64Words} {ax : BitVec 64} {y : Binary64} (fy : Fin64 y)
    (hy : |val y| ≤ 2 ^ 64) (fhn : Fin64 (pdHn L ax)) (hhnb : |val (pdHn L ax)| ≤ 1101) :
    Fin64 (pdTh L ax y) := by
  have hp : |val y * val (pdHn L ax)| ≤ 2 ^ 64 * 1101 := by
    rw [abs_mul]; exact mul_le_mul hy hhnb (abs_nonneg _) (by positivity)
  exact mul_fin fy fhn (hp.trans (by norm_num))

set_option maxRecDepth 10000 in
/-- **The exponent, coarsely**: `th` within `2^-50·|th| + 2^-100` of `y·log2 a`, for any `th`. -/
theorem pd_crude {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hy : |val y| ≤ 2 ^ 64) :
    Fin64 (pdTh L ax y) ∧
      |val y * Real.logb 2 (val (ofW64 ax)) - val (pdTh L ax y)| ≤ 1 / 2 ^ 50 * |val (pdTh L ax y)| + 1 / 2 ^ 100 := by
  obtain ⟨fhn, fln, hK, hln, hHb, hlnb, hhnb⟩ := pd_hn hI hx hpos
  have fth := pd_th_fin fy hy fhn hhnb
  refine ⟨fth, ?_⟩
  have ethd : pdTh L ax y = y * pdHn L ax := rfl
  rw [ethd] at fth ⊢
  set Lg := Real.logb 2 (val (ofW64 ax))
  clear_value Lg
  set hn := pdHn L ax
  set ln := pdLn L ax
  set H := val hn + val ln with hHd
  clear_value H
  have hu := u_eq
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  set th := y * hn
  have eth : |val th - val y * val hn| ≤ 1 / 9007199254740992 * |val y * val hn| + η := by
    rw [mul_val fth, ← hu]; exact roundAt_err _
  -- `P = |y|·|H|`, `E = |y·L|`
  have hE : |val y * Lg| = |val y| * |Lg| := abs_mul _ _
  have hP : |val y| * |H| ≤ |val y * Lg| * (1 + 37 / 2 ^ 69) := by
    rw [hE]
    have h1 : |H| ≤ |Lg| * (1 + 37 / 2 ^ 69) := by
      have := abs_le_of_sub hK; linarith only [this]
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (val y)); linarith only [this]
  have hyl : |val y * val ln| ≤ 1 / 9007199254740992 * (|val y| * |H|) + 2 ^ 64 * (1 / 2 ^ 200) := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hln (abs_nonneg (val y))
    have h3 : |val y| * η ≤ 2 ^ 64 * (1 / 2 ^ 200) := mul_le_mul hy hη hη0 (by positivity)
    have h4 : |val y| * (1 / 9007199254740992 * |H| + η) =
        1 / 9007199254740992 * (|val y| * |H|) + |val y| * η := by ring
    rw [h4] at h1; linarith only [h1, h3]
  have hZ : |val y * val hn| ≤ |val y| * |H| + |val y * val ln| := by
    have e : val y * val hn = val y * H - val y * val ln := by rw [hHd]; ring
    rw [e]; have := abs_sub (val y * H) (val y * val ln); rw [abs_mul (val y) H] at this
    exact this
  have hyH : |val y * H - val y * Lg| ≤ 37 / 2 ^ 69 * |val y * Lg| := by
    rw [← mul_sub, abs_mul, hE, mul_comm (37 / 2 ^ 69 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact hK) (abs_nonneg _)
  -- `E - th = (E - yH) + (yH - y·hn) + (y·hn - th)`
  have e : val y * Lg - val th = (val y * Lg - val y * H) + val y * val ln + (val y * val hn - val th) := by
    rw [hHd]; ring
  have hD : |val y * Lg - val th| ≤ 37 / 2 ^ 69 * |val y * Lg| + |val y * val ln| +
      (1 / 9007199254740992 * |val y * val hn| + η) := by
    rw [e]
    have h1 := abs_add_le ((val y * Lg - val y * H) + val y * val ln) (val y * val hn - val th)
    have h2 := abs_add_le (val y * Lg - val y * H) (val y * val ln)
    rw [abs_sub_comm (val y * Lg)] at h2
    rw [abs_sub_comm (val y * val hn)] at h1
    linarith only [h1, h2, hyH, eth]
  have hEt : |val y * Lg| ≤ |val th| + |val y * Lg - val th| := by
    have := abs_sub_abs_le_abs_sub (val y * Lg) (val th); linarith only [this]
  linarith only [hD, hEt, hP, hyl, hZ, hη, abs_nonneg (val y * Lg)]

set_option maxRecDepth 10000 in
/-- **The exponent**: `th + tl` near `y·log2 a`, for `a = |x|` and `|th| ≤ 1076`. -/
theorem pd_t {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hy : |val y| ≤ 2 ^ 64)
    (hth : |val (pdTh L ax y)| ≤ 1076) :
    Fin64 (pdTh L ax y) ∧ Fin64 (pdTl L ax y) ∧ |val (pdTl L ax y)| ≤ 3129 / 2 ^ 53 ∧
      |val (pdTh L ax y) + val (pdTl L ax y) - val y * Real.logb 2 (val (ofW64 ax))| ≤
        37 / 2 ^ 69 * |val y * Real.logb 2 (val (ofW64 ax))| + 1 / 2 ^ 90 := by
  obtain ⟨fhn, fln, hK, hln, hHb, hlnb, hhnb⟩ := pd_hn hI hx hpos
  have fth := pd_th_fin fy hy fhn hhnb
  have ethd : pdTh L ax y = y * pdHn L ax := rfl
  have etld : pdTl L ax y = ExecFloat.Binary.fma y (pdHn L ax) (-(y * pdHn L ax)) + y * pdLn L ax := rfl
  rw [etld, ethd]
  rw [ethd] at hth fth
  set Lg := Real.logb 2 (val (ofW64 ax))
  clear_value Lg
  set hn := pdHn L ax
  set ln := pdLn L ax
  set H := val hn + val ln with hHd
  clear_value H
  have hu := u_eq
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  -- `|y·hn| ≤ 1077`
  have eth : |val (y * hn) - val y * val hn| ≤
      1 / 9007199254740992 * |val y * val hn| + η := by rw [mul_val fth, ← hu]; exact roundAt_err _
  have hZ : |val y * val hn| ≤ 1077 := by
    have := abs_sub_abs_le_abs_sub (val y * val hn) (val (y * hn))
    rw [abs_sub_comm (val y * val hn)] at this
    linarith only [this, eth, hth, hη]
  -- `|y·ln| ≤ 2^-42`
  have hyln : |val y * val ln| ≤ 1 / 2 ^ 42 := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hln (abs_nonneg (val y))
    have h2 : |val y| * |H| ≤ |val y| * |val hn| + |val y| * |val ln| := by
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [hHd]; exact abs_add_le _ _
    have h3 : |val y| * η ≤ 2 ^ 64 * (1 / 2 ^ 200) := mul_le_mul hy hη hη0 (by positivity)
    have hZ' : |val y| * |val hn| ≤ 1077 := by rw [← abs_mul]; exact hZ
    have h4 : |val y| * (1 / 9007199254740992 * |H| + η) =
        1 / 9007199254740992 * (|val y| * |H|) + |val y| * η := by ring
    rw [h4] at h1
    linarith only [h1, h2, h3, hZ']
  obtain ⟨ftl, htl, etl⟩ := pd_tl fy fhn fln hy hlnb hyln fth hth
  refine ⟨fth, ftl, htl, ?_⟩
  -- `y·(hn + ln) = y·H`, within `37·2^-69·|y·L|` of `y·L`
  have e : val (y * hn) + val (ExecFloat.Binary.fma y hn (-(y * hn)) + y * ln) -
      val y * Lg = (val (y * hn) + val (ExecFloat.Binary.fma y hn (-(y * hn)) + y * ln) -
        (val y * val hn + val y * val ln)) + val y * (H - Lg) := by
    rw [hHd]; ring
  rw [e]
  have h1 := abs_add_le (val (y * hn) + val (ExecFloat.Binary.fma y hn (-(y * hn)) + y * ln) -
        (val y * val hn + val y * val ln)) (val y * (H - Lg))
  have h2 : |val y * (H - Lg)| ≤ 37 / 2 ^ 69 * |val y * Lg| := by
    rw [abs_mul, abs_mul, ← mul_assoc, mul_comm (37 / 2 ^ 69 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left hK (abs_nonneg _)
  linarith only [h1, h2, etl]

end Mathri.Pow
