/-
The small arms of the binary64 `log2p1_p0` (`Mathri.Log2p1.lp0Tiny`), each faithful, and the
facts the main arm shares (`lp_faith`, `rnB`, `pmc`, `lp_lower`, `ser2`, `rem_le`):

* `|x| < 2^-56`: `RN(x·K)`, within `|log2(1 + x)|/2^54` before its rounding (`tiny_spec`);
* `|x| < 2^-40`: `RN(p + RN(e + RN(x·RN(Kl + RN(x·K2)))))`, `p + e = x·K` exactly, within
  about `2^-79·|x|` before its last rounding (`small_spec`).
-/
module

public import Mathri.Log2p1.F64.P0.Fn
public import Mathri.Log2p1.Spec
import Mathri.Log2p1.F64.Consts
import Mathri.Log2p1.Real
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `RN(v)` within `|L|/2^54` of `L` is faithful. -/
theorem lp_faith {v L : ℝ} (h : |v - L| ≤ |L| / 2 ^ 54) :
    |Model.roundAt fmt v - L| ≤ ulp L := by
  refine faithful (h.trans ?_)
  have := ulp_ge L
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [this]

/-- A rounding, given a bound on its argument. -/
theorem rnB {z Z : ℝ} (h : |z| ≤ Z) :
    |Model.roundAt fmt z - z| ≤ Z / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |Model.roundAt fmt z| ≤ Z + Z / 2 ^ 53 + 1 / 2 ^ 200 := by
  have e := rn_err z
  have := abs_sub_abs_le_abs_sub (Model.roundAt fmt z) z
  constructor <;> linarith only [e, this, h]

/-- A product, given bounds on its factors. -/
theorem pmc {x c a C : ℝ} (hx : |x| = a) (hc : |c| ≤ C) : |x * c| ≤ a * C := by
  rw [abs_mul, hx]; exact mul_le_mul_of_nonneg_left hc (hx ▸ abs_nonneg x)

/-- `|log(1 + x)| ≥ a - a²` for `a = |x|`, and `|log2p1 x| ≥ 1.442·|log(1 + x)|`. -/
theorem lp_lower {x : ℝ} (hx : -1 < x) :
    |x| - |x| ^ 2 ≤ |Real.log (1 + x)| ∧ 1442 / 1000 * |Real.log (1 + x)| ≤ |log2p1R x| := by
  obtain ⟨-, -, -, -, -, -, -, -, k1, -⟩ := kConsts
  have h1 := abs_log_one_add_ge hx
  have ha0 := abs_nonneg x
  refine ⟨le_trans ?_ h1, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; nlinarith only [ha0, pow_nonneg ha0 3]
  · rw [lp_eq, abs_mul, abs_of_pos (by linarith only [k1] : (0 : ℝ) < iL2)]
    have := mul_le_mul_of_nonneg_right k1 (abs_nonneg (Real.log (1 + x)))
    linarith only [this]

/-- The series to degree 2 with its remainder below `a·r`, for `a = |x| ≤ 2^-40`. -/
theorem ser2 {x r : ℝ} (ha : |x| ≤ 1 / 2 ^ 40)
    (hr : |x| ^ 3 / 3 + |x| ^ 4 / (1 - |x|) ≤ |x| * r) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ |x| * r :=
  (log_one_add_taylor2 (by linarith only [ha])).trans hr

theorem rem_le {a : ℝ} {b : ℕ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2 ^ b) (hb : 40 ≤ b) :
    a ^ 3 / 3 + a ^ 4 / (1 - a) ≤ a * (1 / 2 ^ (2 * b - 1)) := by
  have hb1 : (1 : ℝ) / 2 ^ b ≤ 1 / 2 ^ 40 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb
  have h2 : a ^ 2 ≤ 1 / 2 ^ (2 * b) := by
    rw [pow_mul', show (1 : ℝ) / (2 ^ b) ^ 2 = (1 / 2 ^ b) ^ 2 by ring]
    exact pow_le_pow_left₀ ha0 ha 2
  have e2 : (1 : ℝ) / 2 ^ (2 * b) = 1 / 2 ^ (2 * b - 1) / 2 := by
    rw [div_div, ← pow_succ]; congr 2; omega
  have hd : 1 / 2 ≤ 1 - a := by linarith only [ha, hb1]
  have h4 : a ^ 4 / (1 - a) ≤ 2 * a ^ 4 := by
    rw [div_le_iff₀ (by linarith only [hd])]; nlinarith only [hd, pow_nonneg ha0 4]
  have h3 : a ^ 3 = a * a ^ 2 := by ring
  have h4' : a ^ 4 = a * (a * a ^ 2) := by ring
  have hA : a * a ^ 2 ≤ a * (1 / 2 ^ (2 * b)) := mul_le_mul_of_nonneg_left h2 ha0
  have hB : a * (a * a ^ 2) ≤ a * (1 / 2 ^ 40 * (1 / 2 ^ (2 * b))) := by
    refine mul_le_mul_of_nonneg_left ?_ ha0
    exact mul_le_mul (ha.trans hb1) h2 (sq_nonneg a) (by norm_num)
  have hc : (0 : ℝ) ≤ a * (1 / 2 ^ (2 * b)) := by positivity
  rw [e2] at hA hB hc
  have hq : (0 : ℝ) ≤ a * (1 / 2 ^ (2 * b - 1)) := by positivity
  nlinarith only [h4, h3, h4', hA, hB, hc, hq]

/-! ## Below `2^-56` -/

set_option maxRecDepth 8000 in
theorem tiny_spec {x : Binary64} (hx : Fin64 x) (h1 : |val x| ≤ 1 / 2 ^ 56) :
    Fin64 (x * d64 wKh) ∧ |val (x * d64 wKh) - log2p1R (val x)| ≤ ulp (log2p1R (val x)) := by
  obtain ⟨fK, vK, -, -, -, -, -, kB, k1, k2⟩ := kConsts
  have hxl : -1 < val x := by have := abs_le.1 h1; linarith only [this.1]
  have ht := ser2 (x := val x) (by linarith only [h1]) (rem_le (abs_nonneg _) h1 (by norm_num))
  obtain ⟨lo1, lo2⟩ := lp_lower hxl
  set a := |val x| with had
  have ha0 : 0 ≤ a := abs_nonneg _
  obtain ⟨fp, vp⟩ := mul_ok hx fK (by
    rw [abs_mul, vK, ← had, abs_of_pos (by norm_num)]; linarith only [h1])
  refine ⟨fp, ?_⟩
  rw [vp, vK]; apply lp_faith
  set Lg := Real.log (1 + val x)
  have hsq : val x ^ 2 = a ^ 2 := (sq_abs _).symm
  have ha2 : a ^ 2 ≤ a * (1 / 2 ^ 56) := by rw [sq]; exact mul_le_mul_of_nonneg_left h1 ha0
  have key : val x * (6497320848556798 / 2 ^ 52) - log2p1R (val x) =
      val x * (6497320848556798 / 2 ^ 52 - iL2) + val x ^ 2 / 2 * iL2 -
        iL2 * (Lg - (val x - val x ^ 2 / 2)) := by
    rw [lp_eq]; ring
  rw [key]
  have t1 : |val x * (6497320848556798 / 2 ^ 52 - iL2)| ≤ a * (1 / 2 ^ 55) := pmc rfl kB
  have t2 : |iL2 * (Lg - (val x - val x ^ 2 / 2))| ≤ 1443 / 1000 * (a * (1 / 2 ^ 111)) := by
    rw [abs_mul, abs_of_pos (by linarith only [k1])]
    exact mul_le_mul k2 ht (abs_nonneg _) (by norm_num)
  have t3 : |val x ^ 2 / 2 * iL2| ≤ a ^ 2 / 2 * (1443 / 1000) := by
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg _), hsq, abs_two,
      abs_of_pos (by linarith only [k1] : (0 : ℝ) < iL2)]
    exact mul_le_mul_of_nonneg_left k2 (by positivity)
  have k4 := abs_sub (val x * (6497320848556798 / 2 ^ 52 - iL2) + val x ^ 2 / 2 * iL2)
    (iL2 * (Lg - (val x - val x ^ 2 / 2)))
  have k5 := abs_add_le (val x * (6497320848556798 / 2 ^ 52 - iL2)) (val x ^ 2 / 2 * iL2)
  linarith only [t1, t2, t3, k4, k5, lo1, lo2, ha2, ha0]

/-! ## Below `2^-40` -/

set_option maxRecDepth 8000 in
theorem small_spec (nf : Bool) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 56 ≤ |val x|)
    (h1 : |val x| < 1 / 2 ^ 40) :
    Fin64 (lp0Small nf x) ∧
      |val (lp0Small nf x) - log2p1R (val x)| ≤ ulp (log2p1R (val x)) := by
  obtain ⟨fK, vK, fKl, vKl, fK2, vK2, kA, kB, k1, k2⟩ := kConsts
  have hxl : -1 < val x := by have := abs_le.1 h1.le; linarith only [this.1]
  have ht := ser2 (x := val x) h1.le (rem_le (abs_nonneg _) h1.le (by norm_num))
  obtain ⟨lo1, lo2⟩ := lp_lower hxl
  unfold lp0Small
  set a := |val x| with had
  have ha0 : 0 ≤ a := abs_nonneg _
  have hη : (1 : ℝ) / 2 ^ 200 ≤ a * (1 / 2 ^ 144) := by
    have := mul_le_mul_of_nonneg_right h0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 144)
    linarith only [this]
  have cK : |val (d64 wKh)| ≤ 2 := by rw [vK, abs_le]; constructor <;> norm_num
  have cK2 : |val (d64 wK2)| ≤ 1 := by rw [vK2, abs_le]; constructor <;> norm_num
  have cKl : |val (d64 wKl)| ≤ 1 / 2 ^ 55 := by rw [vKl, abs_le]; constructor <;> norm_num
  obtain ⟨fp, fe, ve⟩ := fmsN_spec nf hx fK
    (by refine le_trans ?_ h0; norm_num) (by refine le_trans h1.le ?_; norm_num)
    (by rw [vK, abs_of_pos (by norm_num)]; norm_num)
    (by rw [vK, abs_of_pos (by norm_num)]; norm_num)
    (by have := pmc (x := val x) rfl cK; linarith only [this, h1])
  have hp := rnB (pmc (x := val x) rfl cK)
  rw [← mul_val fp] at hp
  set p := x * d64 wKh
  set e := fmsN nf x (d64 wKh) p
  have be : |val e| ≤ a * (1 / 2 ^ 51) := by
    rw [ve, abs_sub_comm]; linarith only [hp.1, hη, ha0]
  -- `r1 = RN(x·K2)`
  have b1 : |val x * val (d64 wK2)| ≤ a * 1 := pmc rfl cK2
  obtain ⟨fr1, vr1⟩ := mul_ok hx fK2 (by linarith only [b1, h1])
  obtain ⟨er1, br1⟩ := rnB b1
  rw [← vr1] at er1 br1
  set r1 := val (x * d64 wK2)
  -- `r2 = RN(Kl + r1)`
  have b2 : |val (d64 wKl) + r1| ≤ 1 / 2 ^ 55 + 2 * a := by
    have := abs_add_le (val (d64 wKl)) r1; linarith only [this, cKl, br1, hη, ha0]
  obtain ⟨fr2, vr2⟩ := add_ok fKl fr1 (by linarith only [b2, h1])
  obtain ⟨er2, br2⟩ := rnB b2
  rw [← vr2] at er2 br2
  set r2 := val (d64 wKl + x * d64 wK2)
  -- `t = RN(x·r2)`
  have br2' : |r2| ≤ 1 / 2 ^ 38 := by linarith only [br2, h1, ha0]
  have b3 : |val x * r2| ≤ a * (1 / 2 ^ 38) := pmc rfl br2'
  obtain ⟨ft, vt⟩ := mul_ok hx fr2 (by linarith only [b3, h1, ha0])
  obtain ⟨et, bt⟩ := rnB b3
  rw [← vt] at et bt
  set t := val (x * (d64 wKl + x * d64 wK2))
  -- `s = RN(e + t)`
  have b4 : |val e + t| ≤ a * (1 / 2 ^ 37) := by
    have := abs_add_le (val e) t; linarith only [this, be, bt, hη, ha0]
  obtain ⟨fs, vs⟩ := add_ok fe ft (by linarith only [b4, h1, ha0])
  obtain ⟨es, bs⟩ := rnB b4
  rw [← vs] at es bs
  set s := val (e + x * (d64 wKl + x * d64 wK2))
  obtain ⟨fy, vy⟩ := add_ok fp fs (by
    have := abs_add_le (val p) s; linarith only [this, hp.2, bs, h1, ha0, hη])
  refine ⟨fy, ?_⟩
  rw [vy]; apply lp_faith
  set Lg := Real.log (1 + val x)
  have hsq : val x ^ 2 = a ^ 2 := (sq_abs _).symm
  have ha2 : a ^ 2 ≤ a * (1 / 2 ^ 40) := by rw [sq]; exact mul_le_mul_of_nonneg_left h1.le ha0
  have key : val p + s - log2p1R (val x) =
      (s - (val e + t)) + (t - val x * r2) +
        val x * (r2 - (val (d64 wKl) + r1)) +
        val x * (r1 - val x * val (d64 wK2)) +
        val x * (6497320848556798 / 2 ^ 52 + 6605663993728292 / 2 ^ 108 - iL2) +
        val x ^ 2 / 2 * (iL2 - 6497320848556798 / 2 ^ 52) -
        iL2 * (Lg - (val x - val x ^ 2 / 2)) := by
    rw [lp_eq, show val p = val x * val (d64 wKh) - val e by rw [ve]; ring, vK, vKl, vK2]; ring
  rw [key]
  have u1 : |val x * (r2 - (val (d64 wKl) + r1))| ≤
      a * ((1 / 2 ^ 55 + 2 * a) / 2 ^ 53 + 1 / 2 ^ 200) := pmc rfl er2
  have u2 : |val x * (r1 - val x * val (d64 wK2))| ≤ a * (a * 1 / 2 ^ 53 + 1 / 2 ^ 200) :=
    pmc rfl er1
  have u3 : |val x * (6497320848556798 / 2 ^ 52 + 6605663993728292 / 2 ^ 108 - iL2)| ≤
      a * (1 / 2 ^ 106) := pmc rfl kA
  have u4 : |val x ^ 2 / 2 * (iL2 - 6497320848556798 / 2 ^ 52)| ≤ a ^ 2 / 2 * (1 / 2 ^ 55) := by
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg _), hsq, abs_two, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left kB (by positivity)
  have u5 : |iL2 * (Lg - (val x - val x ^ 2 / 2))| ≤ 1443 / 1000 * (a * (1 / 2 ^ 79)) := by
    rw [abs_mul, abs_of_pos (by linarith only [k1])]
    exact mul_le_mul k2 ht (abs_nonneg _) (by norm_num)
  have ea : a * a ≤ a * (1 / 2 ^ 40) := mul_le_mul_of_nonneg_left h1.le ha0
  have q1 := abs_le.1 es
  have q2 := abs_le.1 et
  have q3 := abs_le.1 u1
  have q4 := abs_le.1 u2
  have q5 := abs_le.1 u3
  have q6 := abs_le.1 u4
  have q7 := abs_le.1 u5
  rw [abs_le]
  constructor <;>
    nlinarith only [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2, q7.1,
      q7.2, b4, b3, ea, ha2, hη, lo1, lo2, ha0, abs_nonneg (log2p1R (val x))]

end Mathri.Log2p1
