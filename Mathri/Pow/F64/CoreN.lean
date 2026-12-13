/-
The core of the binary64 `pown`: `pdMag`'s on the exponent `n = nh + nl` (`Mathri.Pow.pn_split`).
The low part `nl` (at most `2^-43·|nh|`) enters the head of the exponent, and its rounding error the
tail:

    th0, tl0 = nh·hn, fma(nh, hn, -th0) + nh·ln      (as `pdTh`, `pdTl` on `nh`)
    c        = nl·hn
    th       = th0 + c
    tl       = tl0 + ((th0 - th) + c)

so that `|tl| ≤ 4208·2^-53`, below the kernel's bound `2^-40`, and `th + tl` is within `37·2^-69·|X| + 2^-80` of
`X = n·log2 a` where `|th| ≤ 1075` (`pn_t`); elsewhere `th` is within `2^-40·|th|` of `X`
(`pn_crude`). The rest is `pdMag`'s (`pnMag_spec`), but for the overflow test, at `1024 + 2^-40`:
`|tl|` reaches `2^-41`.
-/
module

import Mathri.Pow.F64.Core
public import Mathri.Pow.F64.Split
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Sin Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words)

variable {nf : Bool}

set_option exponentiation.threshold 2000

/-- `1024 + 2^-40`: `pown`'s tail reaches `2^-41`. -/
def w1024q : Nat := 0x4090000000000004

set_option maxRecDepth 100000 in
private theorem w1024q_spec : Fin64 (d64 w1024q) ∧ val (d64 w1024q) = 1024 + 1 / 2 ^ 40 := by
  have := of_decodes (w := w1024q) (q := 1024 + 1 / 2 ^ 40) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `c = nl·hn`. -/
def pnC (nf : Bool) (L : L64Words) (ax : BitVec 64) (nl : Binary64) : Binary64 := nl * pdHn nf L ax

/-- `th = th0 + c`. -/
def pnTh (nf : Bool) (L : L64Words) (ax : BitVec 64) (nh nl : Binary64) : Binary64 :=
  pdTh nf L ax nh + pnC nf L ax nl

/-- `tl = tl0 + ((th0 - th) + c)`. -/
def pnTl (nf : Bool) (L : L64Words) (ax : BitVec 64) (nh nl : Binary64) : Binary64 :=
  pdTl nf L ax nh + ((pdTh nf L ax nh - pnTh nf L ax nh nl) + pnC nf L ax nl)

/-- **The core of `pown`**: `|x|^(nh + nl)`, for the magnitude word `ax` of a finite nonzero `x`. -/
def pnMag (nf : Bool) (L : L64Words) (E : E64Words) (ax : BitVec 64) (nh nl : Binary64) : Binary64 :=
  if decide (pnTh nf L ax nh nl < d64 w1024q) then
    (if decide (d64 wM1075 < pnTh nf L ax nh nl) then pdScale nf E (pnTh nf L ax nh nl) (pnTl nf L ax nh nl)
      else ofW64 0#64)
  else ofW64 0x7ff0000000000000#64

/-! ## The errors, on reals -/

/-- The head on reals, for `|th| ≤ 1075`: `|th0| ≤ 1076`, and `c`, `th0 - th`, `th - (th0 + c)` small. -/
private theorem pn_real_a {P Q th0 c th η : ℝ} (hη : η ≤ 1 / 2 ^ 200)
    (hQ : |Q| ≤ 1 / 2 ^ 43 * |P|)
    (e0 : |th0 - P| ≤ 1 / 9007199254740992 * |P| + η)
    (ec : |c - Q| ≤ 1 / 9007199254740992 * |Q| + η)
    (eth : |th - (th0 + c)| ≤ 1 / 9007199254740992 * |th0 + c| + η)
    (hth : |th| ≤ 1075) :
    |P| ≤ 1075 + 1 / 2 ^ 30 ∧ |th0| ≤ 1076 ∧ |Q| ≤ 1 / 2 ^ 32 ∧ |th0 - th| ≤ 1 / 2 ^ 30 ∧
      |th - (th0 + c)| ≤ 1076 / 2 ^ 53 := by
  have f1 := abs_sub_abs_le_abs_sub (th0 + c) th
  rw [abs_sub_comm (th0 + c) th] at f1
  have h1 : |th0 + c| ≤ 1075 + 1 / 2 ^ 40 := by linarith only [f1, eth, hth, hη]
  have f2 : |P + Q| ≤ |th0 + c| + |th0 - P| + |c - Q| := by
    have e : P + Q = (th0 + c) - (th0 - P) - (c - Q) := by ring
    rw [e]
    have g1 := abs_sub (th0 + c - (th0 - P)) (c - Q)
    have g2 := abs_sub (th0 + c) (th0 - P)
    linarith only [g1, g2]
  have f3 := abs_sub_abs_le_abs_sub P (-Q)
  rw [sub_neg_eq_add, abs_neg] at f3
  have hP : |P| ≤ 1075 + 1 / 2 ^ 30 := by
    linarith only [f2, f3, h1, e0, ec, hQ, hη, abs_nonneg Q]
  have hQb : |Q| ≤ 1 / 2 ^ 32 := by linarith only [hQ, hP]
  have f4 := abs_sub_abs_le_abs_sub th0 P
  have hth0 : |th0| ≤ 1076 := by linarith only [f4, e0, hP, hη]
  have f5 := abs_sub_abs_le_abs_sub c Q
  have hc : |c| ≤ 1 / 2 ^ 31 := by linarith only [f5, ec, hQb, hη]
  have f6 : |th0 - th| ≤ |c| + |th - (th0 + c)| := by
    have e : th0 - th = -(th - (th0 + c)) - c := by ring
    rw [e]
    have := abs_sub (-(th - (th0 + c))) c
    rw [abs_neg] at this
    linarith only [this]
  refine ⟨hP, hth0, hQb, by linarith only [f6, hc, eth, h1, hη], by linarith only [eth, h1, hη]⟩

/-- The tail on reals: `|tl| ≤ 4208·2^-53` and `th + tl` within `2^-82` of `th0 + tl0 + c`. -/
private theorem pn_real_b {th0 c th d e2 tl0 tl η : ℝ} (hη : η ≤ 1 / 2 ^ 200)
    (hd0 : |th0 - th| ≤ 1 / 2 ^ 30) (heth : |th - (th0 + c)| ≤ 1076 / 2 ^ 53)
    (ed : |d - (th0 - th)| ≤ 1 / 9007199254740992 * |th0 - th| + η)
    (ee : |e2 - (d + c)| ≤ 1 / 9007199254740992 * |d + c| + η)
    (htl0 : |tl0| ≤ 3129 / 2 ^ 53)
    (et : |tl - (tl0 + e2)| ≤ 1 / 9007199254740992 * |tl0 + e2| + η) :
    |tl| ≤ 4208 / 2 ^ 53 ∧ |th + tl - (th0 + tl0 + c)| ≤ 1 / 2 ^ 82 := by
  have edd : |d - (th0 - th)| ≤ 1 / 2 ^ 83 + 1 / 2 ^ 200 := by linarith only [ed, hd0, hη]
  have f7 : |d + c| ≤ |d - (th0 - th)| + |th - (th0 + c)| := by
    have e : d + c = (d - (th0 - th)) - (th - (th0 + c)) := by ring
    rw [e]; exact abs_sub _ _
  have hdc : |d + c| ≤ 1077 / 2 ^ 53 := by linarith only [f7, edd, heth]
  have eee : |e2 - (d + c)| ≤ 1 / 2 ^ 94 := by linarith only [ee, hdc, hη]
  have f8 := abs_sub_abs_le_abs_sub e2 (d + c)
  have he2 : |e2| ≤ 1078 / 2 ^ 53 := by linarith only [f8, eee, hdc]
  have f9 := abs_add_le tl0 e2
  have hte : |tl0 + e2| ≤ 4207 / 2 ^ 53 := by linarith only [f9, htl0, he2]
  have ett : |tl - (tl0 + e2)| ≤ 1 / 2 ^ 92 := by linarith only [et, hte, hη]
  have f10 := abs_sub_abs_le_abs_sub tl (tl0 + e2)
  refine ⟨by linarith only [f10, ett, hte], ?_⟩
  have e : th + tl - (th0 + tl0 + c) =
      (tl - (tl0 + e2)) + (e2 - (d + c)) + (d - (th0 - th)) := by ring
  rw [e]
  have g1 := abs_add_le ((tl - (tl0 + e2)) + (e2 - (d + c))) (d - (th0 - th))
  have g2 := abs_add_le (tl - (tl0 + e2)) (e2 - (d + c))
  linarith only [g1, g2, ett, eee, edd]

/-- `c` against `nl·L`, on reals: `c ≈ nl·hn` and `hn ≈ L`. -/
private theorem pn_real_c {c nl nh hn ln Lg η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2 ^ 200)
    (hnl : |nl| ≤ 2 ^ 10) (hrel : |nl| ≤ 1 / 2 ^ 43 * |nh|) (hX : |nh * Lg| ≤ 1078)
    (hK : |hn + ln - Lg| ≤ 37 / 2 ^ 69 * |Lg|)
    (hln : |ln| ≤ 1 / 9007199254740992 * |hn + ln| + η) (hQ : |nl * hn| ≤ 1 / 2 ^ 32)
    (ec : |c - nl * hn| ≤ 1 / 9007199254740992 * |nl * hn| + η) :
    |c - nl * Lg| ≤ 1 / 2 ^ 83 := by
  -- `|hn - L| ≤ 2^-52·|L| + 2η`
  have f1 : |hn + ln| ≤ |Lg| + 37 / 2 ^ 69 * |Lg| := by
    have := abs_sub_abs_le_abs_sub (hn + ln) Lg; linarith only [this, hK]
  have f2 : |hn - Lg| ≤ |hn + ln - Lg| + |ln| := by
    have e : hn - Lg = (hn + ln - Lg) - ln := by ring
    rw [e]; exact abs_sub _ _
  have hd : |hn - Lg| ≤ 1 / 2 ^ 52 * |Lg| + 2 * η := by
    linarith only [f2, hK, hln, f1, hη0, abs_nonneg Lg]
  -- `|nl·L| ≤ 2^-43·1078`
  have hnL : |nl| * |Lg| ≤ 1078 / 2 ^ 43 := by
    have h1 := mul_le_mul_of_nonneg_right hrel (abs_nonneg Lg)
    have e : 1 / 2 ^ 43 * |nh| * |Lg| = 1 / 2 ^ 43 * |nh * Lg| := by rw [abs_mul]; ring
    linarith only [h1, e, hX]
  have hm : |nl * (hn - Lg)| ≤ 1 / 2 ^ 84 := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hd (abs_nonneg nl)
    have h2 : |nl| * (2 * η) ≤ 2 ^ 10 * (2 * η) := mul_le_mul_of_nonneg_right hnl (by positivity)
    have e : |nl| * (1 / 2 ^ 52 * |Lg| + 2 * η) = 1 / 2 ^ 52 * (|nl| * |Lg|) + |nl| * (2 * η) := by ring
    rw [e] at h1
    linarith only [h1, h2, hnL, hη]
  have e : c - nl * Lg = (c - nl * hn) + nl * (hn - Lg) := by ring
  rw [e]
  have := abs_add_le (c - nl * hn) (nl * (hn - Lg))
  linarith only [this, ec, hQ, hm, hη]

/-- The head on reals, coarsely: `th` within `2^-40·|th|` of `X0 + X1`, for any `th`. -/
private theorem pn_real_crude {P Q th0 c th X0 X1 η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2 ^ 200)
    (hQ : |Q| ≤ 1 / 2 ^ 43 * |P|)
    (e0 : |th0 - P| ≤ 1 / 9007199254740992 * |P| + η)
    (ec : |c - Q| ≤ 1 / 9007199254740992 * |Q| + η)
    (eth : |th - (th0 + c)| ≤ 1 / 9007199254740992 * |th0 + c| + η)
    (h0 : |X0 - th0| ≤ 1 / 2 ^ 50 * |th0| + 1 / 2 ^ 100) (h1 : |X1| ≤ 1 / 2 ^ 43 * |X0|) :
    |X0 + X1 - th| ≤ 1 / 2 ^ 40 * |th| + 1 / 2 ^ 90 := by
  have t1 := abs_sub_abs_le_abs_sub P th0
  rw [abs_sub_comm P th0] at t1
  have t2 := abs_sub_abs_le_abs_sub c Q
  have t3 := abs_sub_abs_le_abs_sub X0 th0
  have t4 := abs_add_le th0 c
  have t5 : |th0| ≤ |th| + |c| + |th - (th0 + c)| := by
    have e : th0 = th - (th - (th0 + c)) - c := by ring
    have g1 := abs_sub (th - (th - (th0 + c))) c
    have g2 := abs_sub th (th - (th0 + c))
    rw [← e] at g1
    linarith only [g1, g2]
  have t6 : |X0 + X1 - th| ≤ |X0 - th0| + |X1| + |c| + |th - (th0 + c)| := by
    have e : X0 + X1 - th = (X0 - th0) + X1 - c - (th - (th0 + c)) := by ring
    rw [e]
    have g1 := abs_sub ((X0 - th0) + X1 - c) (th - (th0 + c))
    have g2 := abs_sub ((X0 - th0) + X1) c
    have g3 := abs_add_le (X0 - th0) X1
    linarith only [g1, g2, g3]
  -- `|P| ≤ (1 + 2^-52)·|th0| + 2η`, `|c| ≤ 2^-42·|th0| + 2η`
  have hP : |P| ≤ (1 + 1 / 2 ^ 52) * |th0| + 2 * η := by
    linarith only [t1, e0, hη0, abs_nonneg th0, abs_nonneg P]
  have hc : |c| ≤ 1 / 2 ^ 42 * |th0| + 2 * η := by
    linarith only [t2, ec, hQ, hP, hη0, abs_nonneg th0]
  have hth0 : |th0| ≤ (1 + 1 / 2 ^ 41) * |th| + 4 * η := by
    linarith only [t5, hc, eth, t4, hη0, abs_nonneg th0]
  linarith only [t6, h0, h1, t3, hc, eth, t4, hth0, hη, hη0, abs_nonneg th, abs_nonneg th0]

/-! ## The errors, in binary64 -/

section
variable {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
  (hI : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {ax : BitVec 64}
  (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) {nh nl : Binary64} (fh : Fin64 nh)
  (fl : Fin64 nl) (hnh : |val nh| ≤ 2 ^ 63) (hnl : |val nl| ≤ 2 ^ 10)
include hI hx hpos fh fl hnh hnl

/-- `th0`, `c` and `th` are finite, with their rounding errors. -/
private theorem pn_th :
    Fin64 (pdTh nf L ax nh) ∧ Fin64 (pnC nf L ax nl) ∧ Fin64 (pnTh nf L ax nh nl) ∧
      |val (pdTh nf L ax nh) - val nh * val (pdHn nf L ax)| ≤
        1 / 9007199254740992 * |val nh * val (pdHn nf L ax)| + η ∧
      |val (pnC nf L ax nl) - val nl * val (pdHn nf L ax)| ≤
        1 / 9007199254740992 * |val nl * val (pdHn nf L ax)| + η ∧
      |val (pnTh nf L ax nh nl) - (val (pdTh nf L ax nh) + val (pnC nf L ax nl))| ≤
        1 / 9007199254740992 * |val (pdTh nf L ax nh) + val (pnC nf L ax nl)| + η := by
  obtain ⟨fhn, -, -, -, -, -, hhnb⟩ := pd_hn hI hx hpos
  have hu := u_eq
  have hη := η_le
  have fth0 := pd_th_fin fh (hnh.trans (by norm_num)) fhn hhnb
  have hP : |val nh * val (pdHn nf L ax)| ≤ 2 ^ 63 * 1101 := by
    rw [abs_mul]; exact mul_le_mul hnh hhnb (abs_nonneg _) (by positivity)
  have hQ : |val nl * val (pdHn nf L ax)| ≤ 2 ^ 10 * 1101 := by
    rw [abs_mul]; exact mul_le_mul hnl hhnb (abs_nonneg _) (by positivity)
  have fc : Fin64 (pnC nf L ax nl) := mul_fin fl fhn (hQ.trans (by norm_num))
  have e0 : |val (pdTh nf L ax nh) - val nh * val (pdHn nf L ax)| ≤
      1 / 9007199254740992 * |val nh * val (pdHn nf L ax)| + η := by
    have := roundAt_err (val nh * val (pdHn nf L ax))
    rw [← mul_val (show Fin64 (nh * pdHn nf L ax) from fth0), hu] at this; exact this
  have ec : |val (pnC nf L ax nl) - val nl * val (pdHn nf L ax)| ≤
      1 / 9007199254740992 * |val nl * val (pdHn nf L ax)| + η := by
    have := roundAt_err (val nl * val (pdHn nf L ax))
    rw [← mul_val (show Fin64 (nl * pdHn nf L ax) from fc), hu] at this; exact this
  have b0 : |val (pdTh nf L ax nh)| ≤ 2 ^ 75 := by
    have := abs_sub_abs_le_abs_sub (val (pdTh nf L ax nh)) (val nh * val (pdHn nf L ax))
    linarith only [this, e0, hP, hη]
  have bc : |val (pnC nf L ax nl)| ≤ 2 ^ 22 := by
    have := abs_sub_abs_le_abs_sub (val (pnC nf L ax nl)) (val nl * val (pdHn nf L ax))
    linarith only [this, ec, hQ, hη]
  have fth : Fin64 (pnTh nf L ax nh nl) := add_fin fth0 fc (by
    have := abs_add_le (val (pdTh nf L ax nh)) (val (pnC nf L ax nl))
    exact this.trans (by linarith only [b0, bc]))
  refine ⟨fth0, fc, fth, e0, ec, ?_⟩
  have := roundAt_err (val (pdTh nf L ax nh) + val (pnC nf L ax nl))
  rw [← add_val (show Fin64 (pdTh nf L ax nh + pnC nf L ax nl) from fth), hu] at this; exact this

set_option maxRecDepth 10000 in
/-- **The exponent, coarsely**: `th` within `2^-40·|th| + 2^-90` of `n·log2 a`, for any `th`. -/
theorem pn_crude (hrel : |val nl| ≤ 1 / 2 ^ 43 * |val nh|) :
    Fin64 (pnTh nf L ax nh nl) ∧
      |(val nh + val nl) * Real.logb 2 (val (ofW64 ax)) - val (pnTh nf L ax nh nl)| ≤
        1 / 2 ^ 40 * |val (pnTh nf L ax nh nl)| + 1 / 2 ^ 90 := by
  obtain ⟨-, -, fth, e0, ec, eth⟩ := pn_th hI hx hpos fh fl hnh hnl
  obtain ⟨-, h0⟩ := pd_crude hI hx hpos fh (hnh.trans (by norm_num))
  refine ⟨fth, ?_⟩
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hQ : |val nl * val (pdHn nf L ax)| ≤ 1 / 2 ^ 43 * |val nh * val (pdHn nf L ax)| := by
    rw [abs_mul, abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hrel (abs_nonneg _)
  have h1 : |val nl * Real.logb 2 (val (ofW64 ax))| ≤
      1 / 2 ^ 43 * |val nh * Real.logb 2 (val (ofW64 ax))| := by
    rw [abs_mul, abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hrel (abs_nonneg _)
  rw [add_mul]
  exact pn_real_crude hη0 hη hQ e0 ec eth h0 h1

set_option maxRecDepth 10000 in
/-- **The exponent**: `th + tl` near `n·log2 a`, for `a = |x|` and `|th| ≤ 1075`. -/
theorem pn_t (hrel : |val nl| ≤ 1 / 2 ^ 43 * |val nh|) (hth : |val (pnTh nf L ax nh nl)| ≤ 1075) :
    Fin64 (pnTh nf L ax nh nl) ∧ Fin64 (pnTl nf L ax nh nl) ∧ |val (pnTl nf L ax nh nl)| ≤ 4208 / 2 ^ 53 ∧
      |val (pnTh nf L ax nh nl) + val (pnTl nf L ax nh nl) -
          (val nh + val nl) * Real.logb 2 (val (ofW64 ax))| ≤
        37 / 2 ^ 69 * |(val nh + val nl) * Real.logb 2 (val (ofW64 ax))| + 1 / 2 ^ 80 := by
  obtain ⟨fhn, fln, hK, hln, -, -, -⟩ := pd_hn hI hx hpos
  obtain ⟨fth0, fc, fth, e0, ec, eth⟩ := pn_th hI hx hpos fh fl hnh hnl
  have hu := u_eq
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hQ : |val nl * val (pdHn nf L ax)| ≤ 1 / 2 ^ 43 * |val nh * val (pdHn nf L ax)| := by
    rw [abs_mul, abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hrel (abs_nonneg _)
  obtain ⟨-, hth0, hQb, hd0, heth⟩ := pn_real_a hη hQ e0 ec eth hth
  obtain ⟨-, ftl0, htl0, het0⟩ := pd_t hI hx hpos fh (hnh.trans (by norm_num)) hth0
  -- `d = th0 - th`, `e2 = d + c`, `tl = tl0 + e2`
  have fd : Fin64 (pdTh nf L ax nh - pnTh nf L ax nh nl) := sub_fin fth0 fth (by
    have := abs_sub (val (pdTh nf L ax nh)) (val (pnTh nf L ax nh nl))
    exact this.trans (by linarith only [hth0, hth]))
  have ed : |val (pdTh nf L ax nh - pnTh nf L ax nh nl) - (val (pdTh nf L ax nh) - val (pnTh nf L ax nh nl))| ≤
      1 / 9007199254740992 * |val (pdTh nf L ax nh) - val (pnTh nf L ax nh nl)| + η := by
    rw [sub_val fd, ← hu]; exact roundAt_err _
  have bd : |val (pdTh nf L ax nh - pnTh nf L ax nh nl)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (pdTh nf L ax nh - pnTh nf L ax nh nl))
      (val (pdTh nf L ax nh) - val (pnTh nf L ax nh nl))
    linarith only [this, ed, hd0, hη]
  have bc : |val (pnC nf L ax nl)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (pnC nf L ax nl)) (val nl * val (pdHn nf L ax))
    linarith only [this, ec, hQb, hη]
  have fe : Fin64 ((pdTh nf L ax nh - pnTh nf L ax nh nl) + pnC nf L ax nl) := add_fin fd fc (by
    have := abs_add_le (val (pdTh nf L ax nh - pnTh nf L ax nh nl)) (val (pnC nf L ax nl))
    exact this.trans (by linarith only [bd, bc]))
  have ee : |val ((pdTh nf L ax nh - pnTh nf L ax nh nl) + pnC nf L ax nl) -
      (val (pdTh nf L ax nh - pnTh nf L ax nh nl) + val (pnC nf L ax nl))| ≤
      1 / 9007199254740992 * |val (pdTh nf L ax nh - pnTh nf L ax nh nl) + val (pnC nf L ax nl)| + η := by
    rw [add_val fe, ← hu]; exact roundAt_err _
  have be : |val ((pdTh nf L ax nh - pnTh nf L ax nh nl) + pnC nf L ax nl)| ≤ 3 := by
    have g1 := abs_sub_abs_le_abs_sub (val ((pdTh nf L ax nh - pnTh nf L ax nh nl) + pnC nf L ax nl))
      (val (pdTh nf L ax nh - pnTh nf L ax nh nl) + val (pnC nf L ax nl))
    have g2 := abs_add_le (val (pdTh nf L ax nh - pnTh nf L ax nh nl)) (val (pnC nf L ax nl))
    linarith only [g1, g2, ee, bd, bc, hη]
  have ftl : Fin64 (pnTl nf L ax nh nl) := add_fin ftl0 fe (by
    have := abs_add_le (val (pdTl nf L ax nh)) (val ((pdTh nf L ax nh - pnTh nf L ax nh nl) + pnC nf L ax nl))
    exact this.trans (by linarith only [htl0, be]))
  have et : |val (pnTl nf L ax nh nl) - (val (pdTl nf L ax nh) +
      val ((pdTh nf L ax nh - pnTh nf L ax nh nl) + pnC nf L ax nl))| ≤
      1 / 9007199254740992 * |val (pdTl nf L ax nh) +
        val ((pdTh nf L ax nh - pnTh nf L ax nh nl) + pnC nf L ax nl)| + η := by
    have := roundAt_err (val (pdTl nf L ax nh) + val ((pdTh nf L ax nh - pnTh nf L ax nh nl) + pnC nf L ax nl))
    rw [← add_val (show Fin64 (pdTl nf L ax nh + ((pdTh nf L ax nh - pnTh nf L ax nh nl) + pnC nf L ax nl))
      from ftl), hu] at this; exact this
  obtain ⟨htl, hsum⟩ := pn_real_b hη hd0 heth ed ee htl0 et
  refine ⟨fth, ftl, htl, ?_⟩
  -- `c` against `nl·L`, then the sum
  set Lg := Real.logb 2 (val (ofW64 ax))
  have hX0 : |val nh * Lg| ≤ 1078 := by
    have g1 := abs_sub_abs_le_abs_sub (val nh * Lg) (val (pdTh nf L ax nh) + val (pdTl nf L ax nh))
    rw [abs_sub_comm] at g1
    have g2 := abs_add_le (val (pdTh nf L ax nh)) (val (pdTl nf L ax nh))
    have g3 : 37 / 2 ^ 69 * |val nh * Lg| ≤ 1 / 2 ^ 50 * |val nh * Lg| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [g1, g2, g3, het0, hth0, htl0]
  have hc := pn_real_c hη0 hη hnl hrel hX0 hK hln hQb ec
  have h1 : |val nl * Lg| ≤ 1078 / 2 ^ 43 := by
    have g := mul_le_mul_of_nonneg_right hrel (abs_nonneg Lg)
    have e : 1 / 2 ^ 43 * |val nh| * |Lg| = 1 / 2 ^ 43 * |val nh * Lg| := by rw [abs_mul]; ring
    rw [← abs_mul] at g
    linarith only [g, e, hX0]
  have hXX : |val nh * Lg| ≤ |(val nh + val nl) * Lg| + |val nl * Lg| := by
    have e : val nh * Lg = (val nh + val nl) * Lg - val nl * Lg := by ring
    rw [e]; exact abs_sub _ _
  have e : val (pnTh nf L ax nh nl) + val (pnTl nf L ax nh nl) - (val nh + val nl) * Lg =
      (val (pnTh nf L ax nh nl) + val (pnTl nf L ax nh nl) -
        (val (pdTh nf L ax nh) + val (pdTl nf L ax nh) + val (pnC nf L ax nl))) +
      (val (pdTh nf L ax nh) + val (pdTl nf L ax nh) - val nh * Lg) + (val (pnC nf L ax nl) - val nl * Lg) := by
    ring
  rw [e]
  have g1 := abs_add_le ((val (pnTh nf L ax nh nl) + val (pnTl nf L ax nh nl) -
        (val (pdTh nf L ax nh) + val (pdTl nf L ax nh) + val (pnC nf L ax nl))) +
      (val (pdTh nf L ax nh) + val (pdTl nf L ax nh) - val nh * Lg)) (val (pnC nf L ax nl) - val nl * Lg)
  have g2 := abs_add_le (val (pnTh nf L ax nh nl) + val (pnTl nf L ax nh nl) -
        (val (pdTh nf L ax nh) + val (pdTl nf L ax nh) + val (pnC nf L ax nl)))
      (val (pdTh nf L ax nh) + val (pdTl nf L ax nh) - val nh * Lg)
  linarith only [g1, g2, hsum, het0, hc, hXX, h1]

end

set_option maxRecDepth 100000 in
/-- **The core of `pown`**: within one ulp of `a^(nh + nl)`, or `+∞` beyond the largest finite
value. -/
theorem pnMag_spec {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {ax : BitVec 64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) {nh nl : Binary64} (fh : Fin64 nh)
    (fl : Fin64 nl) (hnh : |val nh| ≤ 2 ^ 63) (hnl : |val nl| ≤ 2 ^ 10)
    (hrel : |val nl| ≤ 1 / 2 ^ 43 * |val nh|) :
    Close64 (pnMag nf L E ax nh nl) (val (ofW64 ax) ^ (val nh + val nl)) 0 := by
  rw [pd_rpow hpos]
  obtain ⟨fth, hcr⟩ := pn_crude hL hx hpos fh fl hnh hnl hrel
  set X := (val nh + val nl) * Real.logb 2 (val (ofW64 ax)) with hXd
  obtain ⟨fc, vc⟩ := w1024q_spec
  obtain ⟨fd, vd⟩ := wM1075_spec
  have hr0 := Mathri.Real.two_rpow_pos X
  unfold pnMag
  by_cases c1 : val (pnTh nf L ax nh nl) < 1024 + 1 / 2 ^ 40
  · rw [ite_eq_left ((lt_dec fth fc).2 (by rw [vc]; exact c1))]
    by_cases c2 : -1075 < val (pnTh nf L ax nh nl)
    · rw [ite_eq_left ((lt_dec fd fth).2 (by rw [vd]; exact c2))]
      obtain ⟨-, ftl, htl, het⟩ := pn_t hL hx hpos fh fl hnh hnl hrel (by rw [abs_le]; constructor <;> linarith only [c1, c2])
      rw [← hXd] at het
      have hXb : |X| ≤ 1077 := by
        have := abs_le_of_sub (show |X - (val (pnTh nf L ax nh nl) + val (pnTl nf L ax nh nl))| ≤
          37 / 2 ^ 69 * |X| + 1 / 2 ^ 80 by rwa [abs_sub_comm])
        have h2 : |val (pnTh nf L ax nh nl) + val (pnTl nf L ax nh nl)| ≤ 1076 := by
          rw [abs_le]; obtain ⟨a, b⟩ := abs_le.1 htl; constructor <;> linarith only [a, b, c1, c2]
        linarith only [this, h2]
      exact pd_main hE fth ftl c2 c1 (htl.trans (by norm_num)) (het.trans (by linarith only [hXb]))
    · rw [ite_eq_right (fun h => c2 (by have := (lt_dec fd fth).1 h; rwa [vd] at this))]
      -- `X < -1074`
      have hX : X ≤ -1074 := by
        have h1 : |val (pnTh nf L ax nh nl)| = -val (pnTh nf L ax nh nl) := abs_of_neg (by linarith only [c2])
        rw [h1] at hcr
        have := (abs_le.1 hcr).2
        linarith only [this, c2]
      have h0 : Fin64 (ofW64 0#64) ∧ val (ofW64 0#64) = 0 := zero64_spec
      refine Or.inl ⟨h0.1, ?_⟩
      rw [h0.2, zero_sub, abs_neg, abs_of_pos hr0, zpow_zero, one_mul]
      exact (two_rpow_zpow (k := -1074) (by exact_mod_cast hX)).trans (ulp64_ge_min _)
  · rw [ite_eq_right (fun h => c1 (by have := (lt_dec fth fc).1 h; rwa [vc] at this))]
    push Not at c1
    -- `X ≥ 1024`
    have hX : 1024 ≤ X := by
      by_cases c3 : 1025 ≤ val (pnTh nf L ax nh nl)
      · have h1 : |val (pnTh nf L ax nh nl)| = val (pnTh nf L ax nh nl) := abs_of_pos (by linarith only [c3])
        rw [h1] at hcr
        have := (abs_le.1 hcr).1
        linarith only [this, c3]
      · push Not at c3
        obtain ⟨-, -, htl, het⟩ := pn_t hL hx hpos fh fl hnh hnl hrel (by rw [abs_le]; constructor <;> linarith only [c1, c3])
        rw [← hXd] at het
        have hXb : |X| ≤ 1026 := by
          have := abs_le_of_sub (show |X - (val (pnTh nf L ax nh nl) + val (pnTl nf L ax nh nl))| ≤
            37 / 2 ^ 69 * |X| + 1 / 2 ^ 80 by rwa [abs_sub_comm])
          have h2 : |val (pnTh nf L ax nh nl) + val (pnTl nf L ax nh nl)| ≤ 1025.5 := by
            rw [abs_le]; obtain ⟨a, b⟩ := abs_le.1 htl; constructor <;> linarith only [a, b, c1, c3]
          linarith only [this, h2]
        obtain ⟨a, -⟩ := abs_le.1 htl
        obtain ⟨-, b⟩ := abs_le.1 het
        linarith only [a, b, c1, hXb]
    refine Or.inr ⟨?_, ?_⟩
    · unfold infOf64; rw [ite_eq_right (not_lt.2 hr0.le)]; rfl
    · rw [abs_of_pos hr0, zpow_zero, one_mul, max64_def]
      have := zpow_two_rpow (k := 1024) (by exact_mod_cast hX)
      have hu : 0 ≤ ulp ((2 : ℝ) ^ X) := le_trans (two_zpow_pos _).le (ulp64_ge_min _)
      have h2 : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 := by norm_cast
      have h3 : (0 : ℝ) < 2 ^ 971 := by positivity
      linarith only [this, hu, h2, h3]

end Mathri.Pow
