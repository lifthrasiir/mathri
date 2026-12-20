/-
The small arm of the binary64 `compoundn` (`Mathri.Compoundn.cnSm`), for `2^-450 ≤ |x| < 2^-25`:
`log2p1_cr`'s small arm (`Mathri.Log2p1.small_fast`), whose error is about `2^-74·|x|`, within
`2^-72·|log2(1 + x)|` (`cn_small`); renormalized, a pair for the core (`cn_small_pair`).
-/
module

public import Mathri.Compoundn.F64.Fn
public import Mathri.Compoundn.F64.Core
import Mathri.Log2p1.F64.CR.FastSmall
import Mathri.Log2p1.F64.P0.Err
import Mathri.Log2p1.F64.Consts
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64 Mathri.Log2p1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `rnB` with the absolute error `2^-1000`. -/
private theorem rnC {z Z : ℝ} (h : |z| ≤ Z) :
    |Model.roundAt fmt z - z| ≤ Z / 2 ^ 53 + 1 / 2 ^ 1000 ∧
      |Model.roundAt fmt z| ≤ Z + Z / 2 ^ 53 + 1 / 2 ^ 1000 := by
  have e := roundAt_err z
  have hu := u_eq
  have hη : η ≤ 1 / 2 ^ 1000 := by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [hu] at e
  have h2 : 1 / 9007199254740992 * |z| ≤ Z / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [this]
  have := abs_sub_abs_le_abs_sub (Model.roundAt fmt z) z
  constructor <;> linarith only [e, this, h, h2, hη]

/-- The products of `a ≤ 2^-25` in `cn_small`'s error. -/
private theorem small_prods {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2 ^ 25) :
    a * (a * (a * (1 / 2 ^ 54))) ≤ a * (1 / 2 ^ 104) ∧
    a * (a * (a * 1 / 2 ^ 53 + 1 / 2 ^ 1000)) ≤ a * (1 / 2 ^ 102) ∧
    a * (a * (2 / 2 ^ 53 + 1 / 2 ^ 1000)) ≤ a * (1 / 2 ^ 76) ∧
    a * (a * (1 / 2 ^ 56)) ≤ a * (1 / 2 ^ 81) ∧
    a * (a * 3 / 2 ^ 53 + 1 / 2 ^ 1000) ≤ a * (1 / 2 ^ 75) ∧
    a * ((1 / 2 ^ 55 + 4 * a) / 2 ^ 53 + 1 / 2 ^ 1000) ≤ a * (1 / 2 ^ 75) := by
  have m1 : a * a ≤ a * (1 / 2 ^ 25) := mul_le_mul_of_nonneg_left ha1 ha0
  -- the products of `a`
  have m2 : a * (a * a) ≤ a * (1 / 2 ^ 50) := by
    have := mul_le_mul_of_nonneg_left m1 ha0
    have e : a * (a * (1 / 2 ^ 25)) ≤ a * (1 / 2 ^ 50) := by
      have := mul_le_mul_of_nonneg_left ha1 ha0
      nlinarith only [this, ha0]
    linarith only [this, e]
  have m3 : a * (a * (a * (1 / 2 ^ 54))) ≤ a * (1 / 2 ^ 104) := by
    have e : a * (a * (a * (1 / 2 ^ 54))) = a * (a * a) * (1 / 2 ^ 54) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right m2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 54)
    linarith only [this]
  have m4 : a * (a * (a * 1 / 2 ^ 53 + 1 / 2 ^ 1000)) ≤ a * (1 / 2 ^ 102) := by
    have e : a * (a * (a * 1 / 2 ^ 53 + 1 / 2 ^ 1000)) =
        a * (a * a) / 2 ^ 53 + a * a * (1 / 2 ^ 1000) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right m1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 1000)
    have e2 : a * (1 / 2 ^ 25) * (1 / 2 ^ 1000) = a * (1 / 2 ^ 1025) := by ring
    linarith only [m2, this, e2, ha0]
  have m5 : a * (a * (2 / 2 ^ 53 + 1 / 2 ^ 1000)) ≤ a * (1 / 2 ^ 76) := by
    have e : a * (a * (2 / 2 ^ 53 + 1 / 2 ^ 1000)) = a * a * (2 / 2 ^ 53 + 1 / 2 ^ 1000) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right m1 (by norm_num : (0 : ℝ) ≤ 2 / 2 ^ 53 + 1 / 2 ^ 1000)
    have e2 : a * (1 / 2 ^ 25) * (2 / 2 ^ 53 + 1 / 2 ^ 1000) ≤ a * (1 / 2 ^ 76) := by
      have : a * (1 / 2 ^ 25) * (2 / 2 ^ 53 + 1 / 2 ^ 1000) =
          a * ((1 / 2 ^ 25) * (2 / 2 ^ 53 + 1 / 2 ^ 1000)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by norm_num) ha0
    linarith only [this, e2]
  have m6 : a * (a * (1 / 2 ^ 56)) ≤ a * (1 / 2 ^ 81) := by
    have e : a * (a * (1 / 2 ^ 56)) = a * a * (1 / 2 ^ 56) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right m1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 56)
    have e2 : a * (1 / 2 ^ 25) * (1 / 2 ^ 56) = a * (1 / 2 ^ 81) := by ring
    linarith only [this, e2]
  have m7 : a * (a * 3 / 2 ^ 53 + 1 / 2 ^ 1000) ≤ a * (1 / 2 ^ 75) := by
    have e : a * (a * 3 / 2 ^ 53 + 1 / 2 ^ 1000) = a * a * (3 / 2 ^ 53) + a * (1 / 2 ^ 1000) := by
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_right m1 (by norm_num : (0 : ℝ) ≤ 3 / 2 ^ 53)
    have e2 : a * (1 / 2 ^ 25) * (3 / 2 ^ 53) = a * (3 / 2 ^ 78) := by ring
    linarith only [this, e2, ha0]
  have m8 : a * ((1 / 2 ^ 55 + 4 * a) / 2 ^ 53 + 1 / 2 ^ 1000) ≤ a * (1 / 2 ^ 75) := by
    have e : a * ((1 / 2 ^ 55 + 4 * a) / 2 ^ 53 + 1 / 2 ^ 1000) =
        a * (1 / 2 ^ 108 + 1 / 2 ^ 1000) + a * a * (4 / 2 ^ 53) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right m1 (by norm_num : (0 : ℝ) ≤ 4 / 2 ^ 53)
    have e2 : a * (1 / 2 ^ 25) * (4 / 2 ^ 53) = a * (4 / 2 ^ 78) := by ring
    linarith only [this, e2, ha0]
  exact ⟨m3, m4, m5, m6, m7, m8⟩

set_option maxRecDepth 8000 in
/-- **The small arm**: `h + l` within `2^-72·|y|` of `y = log2(1 + x)`, `|l| ≤ 2^-11·|y|`, for
`2^-450 ≤ |x| < 2^-25` (`Mathri.Log2p1.small_fast`'s steps, from `2^-60` there). -/
theorem cn_small (nf : Bool) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 450 ≤ |val x|)
    (h1 : |val x| < 1 / 2 ^ 25) :
    Fin64 (x * d64 wKh) ∧
      Fin64 (fmsN nf x (d64 wKh) (x * d64 wKh) + x * (d64 wKl + x * (d64 wK2 + x * d64 wK3))) ∧
      |val (x * d64 wKh) +
          val (fmsN nf x (d64 wKh) (x * d64 wKh) + x * (d64 wKl + x * (d64 wK2 + x * d64 wK3))) -
        log2p1R (val x)| ≤ 1 / 2 ^ 72 * |log2p1R (val x)| ∧
      |val (fmsN nf x (d64 wKh) (x * d64 wKh) + x * (d64 wKl + x * (d64 wK2 + x * d64 wK3)))| ≤
        1 / 2 ^ 11 * |log2p1R (val x)| ∧
      1 / 2 ^ 451 ≤ |log2p1R (val x)| ∧ |log2p1R (val x)| ≤ 2048 := by
  obtain ⟨fK, vK, fKl, vKl, fK2, vK2, kA, kB, k1, k2⟩ := kConsts
  obtain ⟨fK3, vK3, kC⟩ := k3Const
  have hxl : -1 < val x := by have := abs_le.1 h1.le; linarith only [this.1]
  have ht := ser3 (w := val x) h1.le
  obtain ⟨lo1, lo2⟩ := lp_lower hxl
  set a := |val x| with had
  have ha0 : 0 ≤ a := abs_nonneg _
  have ha1 : a ≤ 1 / 2 ^ 25 := h1.le
  have hη : (1 : ℝ) / 2 ^ 1000 ≤ a * (1 / 2 ^ 540) := by
    have := mul_le_mul_of_nonneg_right h0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 540)
    linarith only [this]
  have cK : |val (d64 wKh)| ≤ 2 := by rw [vK, abs_le]; constructor <;> norm_num
  have cK2 : |val (d64 wK2)| ≤ 1 := by rw [vK2, abs_le]; constructor <;> norm_num
  have cK3 : |val (d64 wK3)| ≤ 1 := by rw [vK3, abs_le]; constructor <;> norm_num
  have cKl : |val (d64 wKl)| ≤ 1 / 2 ^ 55 := by rw [vKl, abs_le]; constructor <;> norm_num
  obtain ⟨fp, fe, ve⟩ := fmsN_spec nf hx fK
    (by refine le_trans ?_ h0; norm_num) (by refine le_trans h1.le ?_; norm_num)
    (by rw [vK, abs_of_pos (by norm_num)]; norm_num)
    (by rw [vK, abs_of_pos (by norm_num)]; norm_num)
    (by have := pmc (x := val x) rfl cK; linarith only [this, h1])
  have hp := rnC (pmc (x := val x) rfl cK)
  rw [← mul_val fp] at hp
  set p := x * d64 wKh
  set e := fmsN nf x (d64 wKh) p
  have be : |val e| ≤ a * (1 / 2 ^ 51) := by
    rw [ve, abs_sub_comm]; linarith only [hp.1, hη, ha0]
  -- `r1 = RN(x·K3)`
  have b1 : |val x * val (d64 wK3)| ≤ a * 1 := pmc rfl cK3
  obtain ⟨fr1, vr1⟩ := mul_ok hx fK3 (by linarith only [b1, h1])
  obtain ⟨er1, br1⟩ := rnC b1
  rw [← vr1] at er1 br1
  set r1 := val (x * d64 wK3)
  -- `r2 = RN(K2 + r1)`
  have b2 : |val (d64 wK2) + r1| ≤ 2 := by
    have := abs_add_le (val (d64 wK2)) r1; linarith only [this, cK2, br1, hη, ha0, ha1]
  obtain ⟨fr2, vr2⟩ := add_ok fK2 fr1 (by linarith only [b2])
  obtain ⟨er2, br2⟩ := rnC b2
  rw [← vr2] at er2 br2
  set r2 := val (d64 wK2 + x * d64 wK3)
  -- `r3 = RN(x·r2)`
  have br2' : |r2| ≤ 3 := by linarith only [br2]
  have b3 : |val x * r2| ≤ a * 3 := pmc rfl br2'
  obtain ⟨fr3, vr3⟩ := mul_ok hx fr2 (by linarith only [b3, ha1])
  obtain ⟨er3, br3⟩ := rnC b3
  rw [← vr3] at er3 br3
  set r3 := val (x * (d64 wK2 + x * d64 wK3))
  -- `r4 = RN(Kl + r3)`
  have b4 : |val (d64 wKl) + r3| ≤ 1 / 2 ^ 55 + 4 * a := by
    have := abs_add_le (val (d64 wKl)) r3; linarith only [this, cKl, br3, hη, ha0]
  obtain ⟨fr4, vr4⟩ := add_ok fKl fr3 (by linarith only [b4, ha1])
  obtain ⟨er4, br4⟩ := rnC b4
  rw [← vr4] at er4 br4
  set r4 := val (d64 wKl + x * (d64 wK2 + x * d64 wK3))
  -- `t = RN(x·r4)`
  have br4' : |r4| ≤ 1 / 2 ^ 22 := by linarith only [br4, ha1, ha0]
  have b5 : |val x * r4| ≤ a * (1 / 2 ^ 22) := pmc rfl br4'
  obtain ⟨ft, vt⟩ := mul_ok hx fr4 (by linarith only [b5, ha1, ha0])
  obtain ⟨et, bt⟩ := rnC b5
  rw [← vt] at et bt
  set t := val (x * (d64 wKl + x * (d64 wK2 + x * d64 wK3)))
  -- `l = RN(e + t)`
  have b6 : |val e + t| ≤ a * (1 / 2 ^ 21) := by
    have := abs_add_le (val e) t; linarith only [this, be, bt, hη, ha0]
  obtain ⟨fl, vl⟩ := add_ok fe ft (by linarith only [b6, ha1, ha0])
  obtain ⟨el, bl⟩ := rnC b6
  rw [← vl] at el bl
  set l := val (e + x * (d64 wKl + x * (d64 wK2 + x * d64 wK3)))
  have m1 : a * a ≤ a * (1 / 2 ^ 25) := mul_le_mul_of_nonneg_left ha1 ha0
  have hy : 1442 / 1000 * (a - a * a) ≤ |log2p1R (val x)| := by
    have e : a ^ 2 = a * a := sq a
    have := mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ 1442 / 1000)
    rw [e] at this; linarith only [this, lo2]
  have hyu : |log2p1R (val x)| ≤ 2048 := by
    have := Mathri.Real.abs_logb2_one_add_le (w := val x) (by linarith only [ha1])
    unfold log2p1R; linarith only [this, ha1]
  refine ⟨fp, fl, ?_, ?_, ?_, hyu⟩
  rotate_left
  · linarith only [bl, hy, m1, hη, ha0, ha1]
  · linarith only [hy, m1, h0]
  · set Lg := Real.log (1 + val x)
    have key : val p + l - log2p1R (val x) =
        (l - (val e + t)) + (t - val x * r4) + val x * (r4 - (val (d64 wKl) + r3)) +
          val x * (r3 - val x * r2) + val x * (val x * (r2 - (val (d64 wK2) + r1))) +
          val x * (val x * (r1 - val x * val (d64 wK3))) +
          val x * (6497320848556798 / 2 ^ 52 + 6605663993728292 / 2 ^ 108 - iL2) +
          val x * (val x * ((iL2 - 6497320848556798 / 2 ^ 52) / 2)) +
          val x * (val x * (val x * (8663094464742397 / 2 ^ 54 - iL2 / 3))) -
          iL2 * (Lg - (val x - val x ^ 2 / 2 + val x ^ 3 / 3)) := by
      rw [lp_eq, show val p = val x * val (d64 wKh) - val e by rw [ve]; ring, vK, vKl, vK2, vK3]
      ring
    rw [key]
    have u1 : |val x * (r4 - (val (d64 wKl) + r3))| ≤
        a * ((1 / 2 ^ 55 + 4 * a) / 2 ^ 53 + 1 / 2 ^ 1000) := pmc rfl er4
    have u2 : |val x * (r3 - val x * r2)| ≤ a * (a * 3 / 2 ^ 53 + 1 / 2 ^ 1000) := pmc rfl er3
    have u3 : |val x * (val x * (r2 - (val (d64 wK2) + r1)))| ≤
        a * (a * (2 / 2 ^ 53 + 1 / 2 ^ 1000)) := pmc rfl (pmc rfl er2)
    have u4 : |val x * (val x * (r1 - val x * val (d64 wK3)))| ≤
        a * (a * (a * 1 / 2 ^ 53 + 1 / 2 ^ 1000)) := pmc rfl (pmc rfl er1)
    have u5 : |val x * (6497320848556798 / 2 ^ 52 + 6605663993728292 / 2 ^ 108 - iL2)| ≤
        a * (1 / 2 ^ 106) := pmc rfl kA
    have kB' : |(iL2 - 6497320848556798 / 2 ^ 52) / 2| ≤ 1 / 2 ^ 56 := by
      rw [abs_div, abs_two, abs_sub_comm]; linarith only [kB]
    have u6 : |val x * (val x * ((iL2 - 6497320848556798 / 2 ^ 52) / 2))| ≤
        a * (a * (1 / 2 ^ 56)) := pmc rfl (pmc rfl kB')
    have u7 : |val x * (val x * (val x * (8663094464742397 / 2 ^ 54 - iL2 / 3)))| ≤
        a * (a * (a * (1 / 2 ^ 54))) := pmc rfl (pmc rfl (pmc rfl kC))
    have u8 : |iL2 * (Lg - (val x - val x ^ 2 / 2 + val x ^ 3 / 3))| ≤
        1443 / 1000 * (a * (1 / 2 ^ 74)) := by
      rw [abs_mul, abs_of_pos (by linarith only [k1])]
      exact mul_le_mul k2 ht (abs_nonneg _) (by norm_num)
    have q1 := abs_le.1 el
    have q2 := abs_le.1 et
    have q3 := abs_le.1 u1
    have q4 := abs_le.1 u2
    have q5 := abs_le.1 u3
    have q6 := abs_le.1 u4
    have q7 := abs_le.1 u5
    have q8 := abs_le.1 u6
    have q9 := abs_le.1 u7
    have q10 := abs_le.1 u8
    obtain ⟨m3, m4, m5, m6, m7, m8⟩ := small_prods ha0 ha1
    rw [abs_le]
    constructor <;>
      linarith only [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2,
        q7.1, q7.2, q8.1, q8.2, q9.1, q9.2, q10.1, q10.2, b6, b5, m1, m3, m4, m5, m6, m7, m8,
        hy, hη, ha0, ha1]


/-- **The small arm's pair**: `cnSm` renormalized, within `1185·2^-74·|y|` of `y = log2(1 + x)`. -/
theorem cn_small_pair (nf : Bool) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 450 ≤ |val x|)
    (h1 : |val x| < 1 / 2 ^ 25) :
    CnPair ((cnSm nf x).1 + (cnSm nf x).2) (((cnSm nf x).1 - ((cnSm nf x).1 + (cnSm nf x).2)) +
      (cnSm nf x).2) (log2p1R (val x)) := by
  obtain ⟨fh, fl, hK, hl, hy0, -⟩ := cn_small nf hx h0 h1
  dsimp only [cnSm]
  set h := x * d64 wKh
  set l := fmsN nf x (d64 wKh) h + x * (d64 wKl + x * (d64 wK2 + x * d64 wK3))
  set y := log2p1R (val x)
  have hK' : |val h + val l - y| ≤ 1185 / 2 ^ 74 * |y| :=
    hK.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  have hy1 : |y| ≤ 1 := by
    have := Mathri.Real.abs_logb2_one_add_le (w := val x) (by linarith only [h1])
    unfold y log2p1R; linarith only [this, h1]
  have t1 := abs_sub_abs_le_abs_sub y (val h)
  have g := abs_sub (val h + val l - y) (val l)
  rw [show val h + val l - y - val l = -(y - val h) by ring, abs_neg] at g
  refine cn_renorm fh fl hK' ?_ (Or.inr ?_) (by linarith only [hy1])
  · linarith only [t1, g, hK, hl, abs_nonneg y]
  · linarith only [t1, g, hK, hl, hy0, abs_nonneg y]

end Mathri.Compoundn
