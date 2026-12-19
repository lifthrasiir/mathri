/-
The fast path of the binary64 `exp10_p1` (`Mathri.Exp10.e10P1Fast`) against `10^x`: within `2` ulp
on finite `|x| < 304` (`e10P1Fast_spec`), under the obligations of an instance (`E10P1Inst`):
`p0`'s (for the coefficients), the reduction's constants and `exp2_p1`'s table. As for `exp_p1`
(`Mathri.Exp.efP1Fast_spec`):

* `e10P1Q_round`: `p = RN(z·q)`, `q = fma(z, fma(z, fma(z, C4, C3), C2), C1)`, is within `2^-60`
  of `z·(c1 + c2·z + c3·z² + c4·z³)` (`e10P1Q_real`), that within `45·2^-60` of `10^z - 1`
  (`e10P1Approx`: the degree-5 Taylor term `(z·log 10)^5/120 ≤ 2^-54.5` dominates) and `10^z`
  within `2^-60` of `10^zt` for the exact reduced argument `zt = x - n·log10 2/256`: `p` is within
  `3·2^-56` of `10^zt - 1`.
* With `R = zt·log2 10`, `10^x = 2^(k + j/256 + R)` and `10^zt = 2^R`, `exp2_p1`'s last step
  (`Mathri.Exp2.p1Fin`) gives 2 ulp.
-/
module

public import Mathri.Exp10.F64.P1.Red
public import Mathri.Exp10.F64.Kernel
public import Mathri.Exp2.F64.P1.Kernel
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (wSH52)

set_option exponentiation.threshold 2000

/-- The obligations of an instance: `p0`'s (only its coefficients are read here), the reduction's
and the table's. -/
structure E10P1Inst (V : E10P1Words) (inv : ℚ) (M : ℕ) (l2l c1 c2 c3 c4 : ℚ) : Prop where
  p0 : ∃ inv0 : ℚ, ∃ M0 : ℕ, ∃ l2l0 : ℚ, E10Inst64 V.E inv0 M0 l2l0 c1 c2 c3 c4
  red : E10P1RedInst V inv M l2l
  tab : p1TabOK V.T = true

/-! ## The polynomial -/

/-- The rounding error of `p = z·q`, `q = fma(z, fma(z, fma(z, C4, C3), C2), C1)`, on real
numbers: each hypothesis is one operation. -/
private theorem e10P1Q_real {z c1 c2 c3 c4 a b q p : ℝ} (hz : |z| ≤ 58796 / 10 ^ 8)
    (h1 : |c1| ≤ 231 / 100) (h2 : |c2| ≤ 266 / 100) (h3 : |c3| ≤ 205 / 100) (h4 : |c4| ≤ 118 / 100)
    (ea : |a - (z * c4 + c3)| ≤ 1 / 9007199254740992 * |z * c4 + c3| + 1 / 2 ^ 200)
    (eb : |b - (z * a + c2)| ≤ 1 / 9007199254740992 * |z * a + c2| + 1 / 2 ^ 200)
    (eq : |q - (z * b + c1)| ≤ 1 / 9007199254740992 * |z * b + c1| + 1 / 2 ^ 200)
    (ep : |p - z * q| ≤ 1 / 9007199254740992 * |z * q| + 1 / 2 ^ 200) :
    |p - z * (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3)| ≤ 1 / 2 ^ 60 := by
  -- a
  have hA : |z * c4 + c3| ≤ 58796 / 10 ^ 8 * (118 / 100) + 205 / 100 :=
    (abs_add_le _ _).trans (add_le_add (pm hz h4) h3)
  have ea' : |a - (z * c4 + c3)| ≤ 1 / 2 ^ 51 := by
    have := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ea, this]
  have ha : |a| ≤ 2051 / 1000 := by have := abs_le_of_sub ea'; linarith only [this, hA]
  -- b
  have hB : |z * a + c2| ≤ 58796 / 10 ^ 8 * (2051 / 1000) + 266 / 100 :=
    (abs_add_le _ _).trans (add_le_add (pm hz ha) h2)
  have eb' : |b - (z * a + c2)| ≤ 1 / 2 ^ 51 := by
    have := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [eb, this]
  have hb : |b| ≤ 2662 / 1000 := by have := abs_le_of_sub eb'; linarith only [this, hB]
  -- q
  have hQ : |z * b + c1| ≤ 58796 / 10 ^ 8 * (2662 / 1000) + 231 / 100 :=
    (abs_add_le _ _).trans (add_le_add (pm hz hb) h1)
  have eq' : |q - (z * b + c1)| ≤ 1 / 2 ^ 51 := by
    have := mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [eq, this]
  have hq : |q| ≤ 2312 / 1000 := by have := abs_le_of_sub eq'; linarith only [this, hQ]
  -- p
  have hP : |z * q| ≤ 58796 / 10 ^ 8 * (2312 / 1000) := pm hz hq
  have ep' : |p - z * q| ≤ 14 / 10000 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ep, this]
  -- the chain
  have m1 := pm hz ea'
  have eB : |b - (z * (z * c4 + c3) + c2)| ≤ 1 / 2 ^ 51 + 58796 / 10 ^ 8 * (1 / 2 ^ 51) := by
    have e : b - (z * (z * c4 + c3) + c2) = (b - (z * a + c2)) + z * (a - (z * c4 + c3)) := by
      ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add eb' m1)
  have m2 := pm hz eB
  have eQ : |q - (z * (z * (z * c4 + c3) + c2) + c1)| ≤
      1 / 2 ^ 51 + 58796 / 10 ^ 8 * (1 / 2 ^ 51 + 58796 / 10 ^ 8 * (1 / 2 ^ 51)) := by
    have e : q - (z * (z * (z * c4 + c3) + c2) + c1) =
        (q - (z * b + c1)) + z * (b - (z * (z * c4 + c3) + c2)) := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add eq' m2)
  have m3 := pm hz eQ
  have e : p - z * (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) =
      (p - z * q) + z * (q - (z * (z * (z * c4 + c3) + c2) + c1)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hn : (14 : ℝ) / 10000 / 2 ^ 53 + 58796 / 10 ^ 8 *
      (1 / 2 ^ 51 + 58796 / 10 ^ 8 * (1 / 2 ^ 51 + 58796 / 10 ^ 8 * (1 / 2 ^ 51))) ≤
      1 / 2 ^ 60 := by norm_num
  linarith only [ep', m3, hn]

/-- **The approximation**: `z·(c1 + c2·z + c3·z² + c4·z³)` against `10^z - 1 = e^(z·L) - 1`,
`L = log 10`. -/
theorem e10P1Approx {z L c1 c2 c3 c4 : ℝ} (hz : |z| ≤ 58796 / 10 ^ 8) (hL0 : 0 ≤ L)
    (hL : L ≤ 2302586 / 10 ^ 6) (h1 : |c1 - L| ≤ 1 / 2 ^ 52) (h2 : |c2 - L ^ 2 / 2| ≤ 1 / 2 ^ 50)
    (h3 : |c3 - L ^ 3 / 6| ≤ 1 / 2 ^ 50) (h4 : |c4 - L ^ 4 / 24| ≤ 1 / 2 ^ 48) :
    |z * (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) - (Real.exp (z * L) - 1)| ≤ 45 / 2 ^ 60 := by
  set t := z * L with htd
  have ht : |t| ≤ 58796 / 10 ^ 8 * (2302586 / 10 ^ 6) := by
    rw [htd, abs_mul, abs_of_nonneg hL0]; exact mul_le_mul hz hL hL0 (by norm_num)
  have hT := Mathri.Real.exp_taylor5 (t := t) (ht.trans (by norm_num))
  have p1 : |z| ^ 1 ≤ (58796 / 10 ^ 8) ^ 1 := pow_le_pow_left₀ (abs_nonneg _) hz 1
  have p2 : |z| ^ 2 ≤ (58796 / 10 ^ 8) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz 2
  have p3 : |z| ^ 3 ≤ (58796 / 10 ^ 8) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hz 3
  have p4 : |z| ^ 4 ≤ (58796 / 10 ^ 8) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hz 4
  have q5 : |t| ^ 5 ≤ (58796 / 10 ^ 8 * (2302586 / 10 ^ 6)) ^ 5 :=
    pow_le_pow_left₀ (abs_nonneg _) ht 5
  have q6 : |t| ^ 6 ≤ (58796 / 10 ^ 8 * (2302586 / 10 ^ 6)) ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg _) ht 6
  have t1 : |z ^ 1 * (c1 - L)| ≤ (58796 / 10 ^ 8) ^ 1 * (1 / 2 ^ 52) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul p1 h1 (abs_nonneg _) (by positivity)
  have t2 : |z ^ 2 * (c2 - L ^ 2 / 2)| ≤ (58796 / 10 ^ 8) ^ 2 * (1 / 2 ^ 50) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul p2 h2 (abs_nonneg _) (by positivity)
  have t3 : |z ^ 3 * (c3 - L ^ 3 / 6)| ≤ (58796 / 10 ^ 8) ^ 3 * (1 / 2 ^ 50) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul p3 h3 (abs_nonneg _) (by positivity)
  have t4 : |z ^ 4 * (c4 - L ^ 4 / 24)| ≤ (58796 / 10 ^ 8) ^ 4 * (1 / 2 ^ 48) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul p4 h4 (abs_nonneg _) (by positivity)
  have t5 : |t ^ 5 / 120| ≤ (58796 / 10 ^ 8 * (2302586 / 10 ^ 6)) ^ 5 / 120 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 120)]; linarith only [q5]
  have t6 : |t| ^ 6 * (7 / 4320) ≤ (58796 / 10 ^ 8 * (2302586 / 10 ^ 6)) ^ 6 * (7 / 4320) := by
    linarith only [q6]
  have e : z * (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) - (Real.exp t - 1) =
      z ^ 1 * (c1 - L) + z ^ 2 * (c2 - L ^ 2 / 2) + z ^ 3 * (c3 - L ^ 3 / 6) +
        z ^ 4 * (c4 - L ^ 4 / 24) - t ^ 5 / 120 -
        (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)) := by
    rw [htd]; ring
  rw [e]
  have a1 := abs_sub (z ^ 1 * (c1 - L) + z ^ 2 * (c2 - L ^ 2 / 2) + z ^ 3 * (c3 - L ^ 3 / 6) +
    z ^ 4 * (c4 - L ^ 4 / 24) - t ^ 5 / 120)
    (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120))
  have a2 := abs_sub (z ^ 1 * (c1 - L) + z ^ 2 * (c2 - L ^ 2 / 2) + z ^ 3 * (c3 - L ^ 3 / 6) +
    z ^ 4 * (c4 - L ^ 4 / 24)) (t ^ 5 / 120)
  have a3 := abs_add_le (z ^ 1 * (c1 - L) + z ^ 2 * (c2 - L ^ 2 / 2) + z ^ 3 * (c3 - L ^ 3 / 6))
    (z ^ 4 * (c4 - L ^ 4 / 24))
  have a4 := abs_add_le (z ^ 1 * (c1 - L) + z ^ 2 * (c2 - L ^ 2 / 2)) (z ^ 3 * (c3 - L ^ 3 / 6))
  have a5 := abs_add_le (z ^ 1 * (c1 - L)) (z ^ 2 * (c2 - L ^ 2 / 2))
  have hn : (58796 / 10 ^ 8 : ℝ) ^ 1 * (1 / 2 ^ 52) + (58796 / 10 ^ 8) ^ 2 * (1 / 2 ^ 50) +
      (58796 / 10 ^ 8) ^ 3 * (1 / 2 ^ 50) + (58796 / 10 ^ 8) ^ 4 * (1 / 2 ^ 48) +
      (58796 / 10 ^ 8 * (2302586 / 10 ^ 6)) ^ 5 / 120 +
      (58796 / 10 ^ 8 * (2302586 / 10 ^ 6)) ^ 6 * (7 / 4320) ≤ 45 / 2 ^ 60 := by norm_num
  linarith only [a1, a2, a3, a4, a5, t1, t2, t3, t4, t5, t6, hT, hn]

/-- `10^z` against `10^zt` for `z` within `2^-64 + 2^-72` of a small `zt`. -/
theorem e10P1_exp_near {z zt : ℝ} (hzt : |zt| ≤ 58795 / 10 ^ 8)
    (hd : |z - zt| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 72) :
    |(10 : ℝ) ^ z - (10 : ℝ) ^ zt| ≤ 1 / 2 ^ 60 := by
  obtain ⟨-, hL⟩ := ln10_mem
  have hL0 := log10_pos
  have hLh : Real.log 10 ≤ 2302586 / 10 ^ 6 := by
    have : (ln10Hi : ℝ) ≤ 2302586 / 10 ^ 6 := by unfold ln10Hi; norm_num
    linarith only [this, hL]
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num)]
  have hs : |Real.log 10 * zt| ≤ 1 := by
    rw [abs_mul, abs_of_pos hL0]
    have := mul_le_mul hLh hzt (abs_nonneg _) (by norm_num)
    linarith only [this]
  have h1 := Real.abs_exp_sub_one_le hs
  have hE : Real.exp (Real.log 10 * zt) ≤ 2 := by
    have := (abs_le.1 h1).2
    have h2 : 2 * |Real.log 10 * zt| ≤ 1 := by
      rw [abs_mul, abs_of_pos hL0]
      have := mul_le_mul hLh hzt (abs_nonneg _) (by norm_num)
      linarith only [this]
    linarith only [this, h2]
  have hd' : |Real.log 10 * z - Real.log 10 * zt| ≤ 3 / 2 ^ 64 := by
    rw [← mul_sub, abs_mul, abs_of_pos hL0]
    have := mul_le_mul hLh hd (abs_nonneg _) (by norm_num)
    linarith only [this]
  have h2 := Real.abs_exp_sub_one_le (x := Real.log 10 * z - Real.log 10 * zt)
    (hd'.trans (by norm_num))
  have e : Real.exp (Real.log 10 * z) - Real.exp (Real.log 10 * zt) =
      Real.exp (Real.log 10 * zt) * (Real.exp (Real.log 10 * z - Real.log 10 * zt) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul hE h2 (abs_nonneg _) (by norm_num)
  linarith only [this, hd']

set_option maxHeartbeats 1000000 in
/-- **The polynomial**: `p = z·q` against `10^zt - 1`. -/
private theorem e10P1Q_round {E : E10Words} {inv0 : ℚ} {M0 : ℕ} {l2l0 c1 c2 c3 c4 : ℚ}
    (hI : E10Inst64 E inv0 M0 l2l0 c1 c2 c3 c4) {z : Binary64} (hzf : Fin64 z)
    (hz : |val z| ≤ 58796 / 10 ^ 8) {zt : ℝ} (hzt : |zt| ≤ 58795 / 10 ^ 8)
    (hd : |val z - zt| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97) :
    Fin64 (z * e10P1Q E z) ∧ |val (z * e10P1Q E z) - ((10 : ℝ) ^ zt - 1)| ≤ 3 / 2 ^ 56 := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨r1, r2, r3, r4⟩ := e10_coeffs hI.c1 hI.c2 hI.c3 hI.c4
  obtain ⟨hL1, hL⟩ := ln10_mem
  have hL0 := log10_pos
  have hLh : Real.log 10 ≤ 2302586 / 10 ^ 6 := by
    have : (ln10Hi : ℝ) ≤ 2302586 / 10 ^ 6 := by unfold ln10Hi; norm_num
    linarith only [this, hL]
  have hLl : 2302585 / 10 ^ 6 ≤ Real.log 10 := by
    have : 2302585 / 10 ^ 6 ≤ (ln10Lo : ℝ) := by unfold ln10Lo; norm_num
    linarith only [this, hL1]
  have hL2 : Real.log 10 ^ 2 ≤ (2302586 / 10 ^ 6) ^ 2 := pow_le_pow_left₀ hL0.le hLh 2
  have hL3 : Real.log 10 ^ 3 ≤ (2302586 / 10 ^ 6) ^ 3 := pow_le_pow_left₀ hL0.le hLh 3
  have hL4 : Real.log 10 ^ 4 ≤ (2302586 / 10 ^ 6) ^ 4 := pow_le_pow_left₀ hL0.le hLh 4
  have hL2' : 0 ≤ Real.log 10 ^ 2 := by positivity
  have hL3' : 0 ≤ Real.log 10 ^ 3 := by positivity
  have hL4' : 0 ≤ Real.log 10 ^ 4 := by positivity
  have a1 : |(c1 : ℝ)| ≤ 231 / 100 := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 r1).1, (abs_le.1 r1).2, hLh, hLl]
  have a2 : |(c2 : ℝ)| ≤ 266 / 100 := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 r2).1, (abs_le.1 r2).2, hL2, hL2']
  have a3 : |(c3 : ℝ)| ≤ 205 / 100 := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 r3).1, (abs_le.1 r3).2, hL3, hL3']
  have a4 : |(c4 : ℝ)| ≤ 118 / 100 := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 r4).1, (abs_le.1 r4).2, hL4, hL4']
  have b1 : |val (d64 E.wC1)| ≤ 231 / 100 := by rw [v1]; exact a1
  have b2 : |val (d64 E.wC2)| ≤ 266 / 100 := by rw [v2]; exact a2
  have b3 : |val (d64 E.wC3)| ≤ 205 / 100 := by rw [v3]; exact a3
  have b4 : |val (d64 E.wC4)| ≤ 118 / 100 := by rw [v4]; exact a4
  have hz1 : |val z| ≤ 1 := hz.trans (by norm_num)
  obtain ⟨ga, ea, aa⟩ := rn_fma hzf f4 f3 hz1 b4 b3 (by norm_num)
  obtain ⟨gb, eb, ab⟩ := rn_fma hzf ga f2 hz1 aa b2 (by norm_num)
  obtain ⟨gq, eq, aq⟩ := rn_fma hzf gb f1 hz1 ab b1 (by norm_num)
  obtain ⟨gp, ep, -⟩ := rn_mul hzf gq hz1 aq (by norm_num)
  rw [v4, v3] at ea; rw [v2] at eb; rw [v1] at eq
  have hR : |val (z * e10P1Q E z) -
      val z * (c1 + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3)| ≤ 1 / 2 ^ 60 :=
    e10P1Q_real hz a1 a2 a3 a4 (weaken_η ea) (weaken_η eb) (weaken_η eq) (weaken_η ep)
  have hA := e10P1Approx hz hL0.le hLh r1 r2 r3 r4
  have hN := e10P1_exp_near hzt (hd.trans (by norm_num))
  have e10 : (10 : ℝ) ^ val z = Real.exp (val z * Real.log 10) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  refine ⟨gp, ?_⟩
  have e : val (z * e10P1Q E z) - ((10 : ℝ) ^ zt - 1) =
      (val (z * e10P1Q E z) - val z * (c1 + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3)) +
        (val z * (c1 + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3) -
          (Real.exp (val z * Real.log 10) - 1)) +
        ((10 : ℝ) ^ val z - (10 : ℝ) ^ zt) := by rw [e10]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith only [hR, hA, hN]

/-! ## The fast path -/

set_option maxHeartbeats 1000000 in
/-- **The fast path** is within 2 ulp of `10^x` on finite `|x| < 304`. -/
theorem e10P1Fast_spec {V : E10P1Words} {inv : ℚ} {M : ℕ} {l2l c1 c2 c3 c4 : ℚ}
    (hI : E10P1Inst V inv M l2l c1 c2 c3 c4) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 304) :
    Fin64 (e10P1Fast V x) ∧
      |val (e10P1Fast V x) - (10 : ℝ) ^ val x| ≤ 2 * ulp ((10 : ℝ) ^ val x) := by
  obtain ⟨inv0, M0, l2l0, hI0⟩ := hI.p0
  obtain ⟨n, hn1, hn2, hzf, hzd, hzt, hmod⟩ := e10P1_red hI.red hx hxa
  set s := ExecFloat.Binary.fma x (d64 V.wInv) (d64 wSH52) with hsd
  obtain ⟨k, j, hj, hn, hk1, hk2, ft, vt, h1, h2, h0, hTj⟩ :=
    p1T_spec hI.tab _ (toNatBits_lt64 s) n hn1 hn2 hmod
  set z := e10P1Z V x s with hzd'
  set L := Real.log 2 / Real.log 10 with hLd
  obtain ⟨hL1, -⟩ := log10_2_mem
  obtain ⟨-, g2⟩ := log2_10_mem
  set zt := val x - n * L / 256 with hztd
  have hz : |val z| ≤ 58796 / 10 ^ 8 := by
    have := abs_le_of_sub hzd; linarith only [this, hzt]
  obtain ⟨fp, hp⟩ := e10P1Q_round hI0 hzf hz hzt hzd
  -- R = zt·log2 10
  set R := zt * (Real.log 10 / Real.log 2) with hRd
  have h2R : (2 : ℝ) ^ R = (10 : ℝ) ^ zt := by rw [hRd, exp10_eq_two_rpow]
  have hR : |R| ≤ 1 / 400 := by
    have hg : 0 < Real.log 10 / Real.log 2 := by linarith only [log2_10_mem.1]
    rw [hRd, abs_mul, abs_of_pos hg]
    have := mul_le_mul hzt g2.le hg.le (by norm_num)
    linarith only [this]
  rw [← h2R] at hp
  obtain ⟨fy, hy⟩ := p1Fin (by omega) (by omega) hj ft vt h1 h2 h0 hTj fp hR hp
  have hxe : (k : ℝ) + (j : ℝ) / 256 + R = val x * (Real.log 10 / Real.log 2) := by
    have : (n : ℝ) = 256 * k + j := by rw [hn]; push_cast; ring
    have h10 : Real.log 10 ≠ 0 := ne_of_gt log10_pos
    have h2 : Real.log 2 ≠ 0 := ne_of_gt Mathri.Real.log2_pos
    rw [hRd, hztd, hLd, this]; field_simp; ring
  rw [hxe, ← exp10_eq_two_rpow] at hy
  exact ⟨fy, hy⟩

end Mathri.Exp10
