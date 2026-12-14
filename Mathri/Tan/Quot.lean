/-
The quotient of two double-doubles, for `tan = sin / cos`: with `sh + sl ≈ S` and `ch + cl ≈ C`,
each within `37·2^-69` relative (the fast kernel's promise, `c64_fast_rel`), and `|sl|`, `|cl|` no
larger than `2^-12` of `|S|`, `|C|`,

    q  = sh / ch
    t  = fma(-q, ch, sh)          ≈ sh - q·ch, a few ulps of sh
    w  = t + sl
    t2 = fma(-q, cl, w)           ≈ T = (sh + sl) - q·(ch + cl)
    d  = ch + cl
    ql = t2 / d                   ≈ T / (ch + cl)

gives `q + ql` within `2^-61·|S/C|` of `S/C`, and `|ql| ≤ 2^-10·|S/C|` (`tq_real`, `tq_spec`).
`(sh + sl)/(ch + cl) = q + T/(ch + cl)` exactly; every rounding but the division's touches a
quantity of the order `2^-11·|S|`, so `t` need not be exact.

Without FMA (`tanQN true`, `tq_specN`), `t` is still `RN(sh - q·ch)` (`Mathri.F64.resN`: Dekker's
product and Sterbenz), and `t2 = w - RN(q·cl)` takes one more rounding. The bound holds for inputs
within `51·2^-69` relative, which the kernel without FMA meets.
-/
module

public import Mathri.Sin.F64.CR.Fast
public import Mathri.F64.FmaN

@[expose] public section

namespace Mathri.Tan

set_option exponentiation.threshold 2000

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The quotient as a binary64 program: `(q, ql)`. -/
def tanQ (sh sl ch cl : Binary64) : Binary64 × Binary64 :=
  let q := sh / ch
  let t := ExecFloat.Binary.fma (-q) ch sh
  let t2 := ExecFloat.Binary.fma (-q) cl (t + sl)
  (q, t2 / (ch + cl))

/-- The quotient with FMA, or without it (`nf`). With FMA it is `tanQ`. -/
def tanQN (nf : Bool) (sh sl ch cl : Binary64) : Binary64 × Binary64 :=
  let q := sh / ch
  let t := resN nf q ch sh
  let t2 := fnmaN nf q cl (t + sl)
  (q, t2 / (ch + cl))

theorem tanQN_false (sh sl ch cl : Binary64) : tanQN false sh sl ch cl = tanQ sh sl ch cl := rfl

/-- `|x| ≤ y·|a| + e` gives a bound on `|x|` from a bound on `|a|`. -/
private theorem tq_abs {x a A : ℝ} (hx : |x - a| ≤ 1 / 9007199254740992 * |a| + 1 / 2 ^ 200)
    (ha : |a| ≤ A) : |x| ≤ (1 + 1 / 9007199254740992) * A + 1 / 2 ^ 200 := by
  have := abs_sub_abs_le_abs_sub x a
  linarith only [hx, ha, this]

set_option maxHeartbeats 1000000 in
/-- **The quotient's error**, on real numbers: each rounding is within `u·|·| + 2^-200`. -/
private theorem tq_real {S C sh sl ch cl q t w P t2 d ql : ℝ}
    (hSlo : 1 / 2 ^ 61 ≤ |S|) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hs : |sh + sl - S| ≤ 51 / 2 ^ 69 * |S|) (hsl : |sl| ≤ 1 / 2 ^ 12 * |S|)
    (hc : |ch + cl - C| ≤ 51 / 2 ^ 69 * |C|) (hcl : |cl| ≤ 1 / 2 ^ 12 * |C|)
    (hq : |q - sh / ch| ≤ 1 / 9007199254740992 * |sh / ch| + 1 / 2 ^ 200)
    (ht : |t - (-q * ch + sh)| ≤ 1 / 9007199254740992 * |-q * ch + sh| + 1 / 2 ^ 200)
    (hw : |w - (t + sl)| ≤ 1 / 9007199254740992 * |t + sl| + 1 / 2 ^ 200)
    (hP : |P - q * cl| ≤ 1 / 9007199254740992 * |q * cl| + 1 / 2 ^ 200)
    (ht2 : |t2 - (w - P)| ≤ 1 / 9007199254740992 * |w - P| + 1 / 2 ^ 200)
    (hd : |d - (ch + cl)| ≤ 1 / 9007199254740992 * |ch + cl| + 1 / 2 ^ 200)
    (hql : |ql - t2 / d| ≤ 1 / 9007199254740992 * |t2 / d| + 1 / 2 ^ 200) :
    |q + ql - S / C| ≤ 1 / 2 ^ 61 * |S / C| ∧ |ql| ≤ 1 / 2 ^ 10 * |S / C| := by
  set a := |S| with ha
  set c := |C| with hcdef
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) hSlo
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hClo
  set R := |S / C| with hR
  have hRe : R = a / c := abs_div S C
  have hRc : R * c = a := by rw [hRe]; field_simp
  have hR0 : 0 < R := by rw [hRe]; positivity
  have hRlo : 1 / 2 ^ 61 ≤ R := by
    rw [hRe, le_div_iff₀ hc0]; linarith only [hSlo, hC1]
  have hη : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 130 * R := by linarith only [hRlo]
  have hηa : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 130 * a := by linarith only [hSlo]
  -- the leading parts
  have hshS : |sh - S| ≤ (51 / 2 ^ 69 + 1 / 2 ^ 12) * a := by
    have := abs_sub (sh + sl - S) sl
    rw [show sh + sl - S - sl = sh - S by ring] at this
    linarith only [hs, hsl, this]
  have hchC : |ch - C| ≤ (51 / 2 ^ 69 + 1 / 2 ^ 12) * c := by
    have := abs_sub (ch + cl - C) cl
    rw [show ch + cl - C - cl = ch - C by ring] at this
    linarith only [hc, hcl, this]
  have hsh1 : |sh| ≤ (1 + 1 / 2 ^ 11) * a := by
    have := abs_sub_abs_le_abs_sub sh S; linarith only [hηa, hshS, this]
  have hch1 : (1 - 1 / 2 ^ 11) * c ≤ |ch| := by
    have := abs_sub_abs_le_abs_sub C ch; rw [abs_sub_comm] at this; linarith only [hc0, hchC, this]
  have hch2 : |ch| ≤ (1 + 1 / 2 ^ 11) * c := by
    have := abs_sub_abs_le_abs_sub ch C; linarith only [hchC, hch1, this]
  have hch0 : 0 < |ch| := lt_of_lt_of_le (by positivity) hch1
  -- `Q = sh/ch`
  have hQ : |sh / ch| ≤ (1 + 1 / 2 ^ 9) * R := by
    rw [abs_div, div_le_iff₀ hch0]
    calc |sh| ≤ (1 + 1 / 2 ^ 11) * a := hsh1
      _ = (1 + 1 / 2 ^ 11) * (R * c) := by rw [hRc]
      _ ≤ (1 + 1 / 2 ^ 9) * R * ((1 - 1 / 2 ^ 11) * c) := by have := mul_pos hR0 hc0; linarith only [this]
      _ ≤ (1 + 1 / 2 ^ 9) * R * |ch| := by gcongr
  have hq1 : |q| ≤ (1 + 1 / 2 ^ 8) * R := by
    have := abs_sub_abs_le_abs_sub q (sh / ch); linarith only [hq, hη, hQ, this]
  -- `t' = sh - q·ch = ch·(Q - q)`
  have ht' : |-q * ch + sh| ≤ (1 / 9007199254740992 + 1 / 2 ^ 63) * a := by
    have e : -q * ch + sh = -(ch * (q - sh / ch)) := by
      field_simp [abs_pos.1 hch0]; ring
    rw [e, abs_neg, abs_mul]
    calc |ch| * |q - sh / ch| ≤ |ch| * (1 / 9007199254740992 * |sh / ch| + 1 / 2 ^ 200) := by
          gcongr
      _ = 1 / 9007199254740992 * |sh| + |ch| * (1 / 2 ^ 200) := by
          rw [abs_div, mul_add]; field_simp
      _ ≤ (1 / 9007199254740992 + 1 / 2 ^ 63) * a := by linarith only [hC1, hηa, hsh1, hch2]
  have htt : |t - (-q * ch + sh)| ≤ 1 / 2 ^ 104 * a := by linarith only [ht, hηa, ht']
  have ht1 : |t| ≤ 1 / 2 ^ 52 * a := by
    have := abs_sub_abs_le_abs_sub t (-q * ch + sh); linarith only [hηa, ht', htt, this]
  -- `w = t + sl`
  have hw1 : |t + sl| ≤ (1 / 2 ^ 12 + 1 / 2 ^ 52) * a := by
    have := abs_add_le t sl; linarith only [hsl, ht1, this]
  have hww : |w - (t + sl)| ≤ (1 / 2 ^ 65 + 1 / 2 ^ 100) * a := by linarith only [hw, hηa, hw1]
  have hw2 : |w| ≤ (1 / 2 ^ 12 + 1 / 2 ^ 50) * a := by
    have := abs_sub_abs_le_abs_sub w (t + sl); linarith only [hηa, hw1, hww, this]
  -- `t2 ≈ w - q·cl`
  have hqcl : |q * cl| ≤ (1 + 1 / 2 ^ 8) / 2 ^ 12 * a := by
    rw [abs_mul]
    calc |q| * |cl| ≤ (1 + 1 / 2 ^ 8) * R * (1 / 2 ^ 12 * c) := by gcongr
      _ = (1 + 1 / 2 ^ 8) / 2 ^ 12 * a := by rw [← hRc]; ring
  have hPq : |P - q * cl| ≤ (1 / 2 ^ 65 + 1 / 2 ^ 72) * a := by linarith only [hP, hqcl, hηa]
  have hwP : |w - P| ≤ (1 / 2 ^ 11 + 1 / 2 ^ 18) * a := by
    have h1 := abs_sub w P
    have h2 := abs_sub_abs_le_abs_sub P (q * cl)
    linarith only [hηa, hw2, hqcl, hPq, h1, h2]
  have ht2w : |t2 - (w - P)| ≤ (1 / 2 ^ 64 + 1 / 2 ^ 70) * a := by linarith only [ht2, hηa, hwP]
  -- `T = (sh + sl) - q·(ch + cl)` and the error of `t2`
  set T := sh + sl - q * (ch + cl) with hT
  have hT1 : |T| ≤ (1 / 2 ^ 11 + 1 / 2 ^ 18) * a := by
    have e : T = (-q * ch + sh) + sl - q * cl := by rw [hT]; ring
    rw [e]
    have := abs_sub ((-q * ch + sh) + sl) (q * cl)
    have := abs_add_le (-q * ch + sh) sl
    linarith
  have ht2T : |t2 - T| ≤ (1 / 2 ^ 63 + 1 / 2 ^ 69) * a := by
    have e : t2 - T = (t2 - (w - P)) + (w - (t + sl)) + (t - (-q * ch + sh)) + (q * cl - P) := by
      rw [hT]; ring
    rw [e]
    have h1 := abs_add_three (t2 - (w - P)) (w - (t + sl)) (t - (-q * ch + sh))
    have h2 := abs_add_le ((t2 - (w - P)) + (w - (t + sl)) + (t - (-q * ch + sh))) (q * cl - P)
    have h3 : |q * cl - P| = |P - q * cl| := abs_sub_comm _ _
    linarith only [hηa, htt, hww, ht2w, hPq, h1, h2, h3]
  -- the divisor
  set Cv := ch + cl with hCv
  have hCv1 : (1 - 1 / 2 ^ 62) * c ≤ |Cv| := by
    have := abs_sub_abs_le_abs_sub C Cv; rw [abs_sub_comm] at this; linarith only [hch2, hch0, hc, this]
  have hCv0 : 0 < |Cv| := lt_of_lt_of_le (by positivity) hCv1
  have hdd : |d - Cv| ≤ (1 / 9007199254740992 + 1 / 2 ^ 130) * |Cv| := by
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 130 * |Cv| := by linarith only [hClo, hCv1]
    linarith only [hd, this]
  have hd1 : (1 - 1 / 2 ^ 52) * |Cv| ≤ |d| := by
    have := abs_sub_abs_le_abs_sub Cv d; rw [abs_sub_comm] at this; linarith only [hCv0, hdd, this]
  have hd0 : 0 < |d| := lt_of_lt_of_le (by positivity) hd1
  have hdne : d ≠ 0 := abs_pos.1 hd0
  have hCvne : Cv ≠ 0 := abs_pos.1 hCv0
  -- `a ≤ R·|Cv|`, nearly
  have key : a ≤ (1 + 1 / 2 ^ 60) * (R * |Cv|) := by
    have h1 : R * ((1 - 1 / 2 ^ 62) * c) ≤ R * |Cv| := mul_le_mul_of_nonneg_left hCv1 hR0.le
    rw [show R * ((1 - 1 / 2 ^ 62) * c) = (1 - 1 / 2 ^ 62) * a by rw [← hRc]; ring] at h1
    linarith only [hηa, h1]
  -- `t2/d` against `T/Cv`
  have hTC : |T / Cv| ≤ (1 / 2 ^ 11 + 1 / 2 ^ 17) * R := by
    rw [abs_div, div_le_iff₀ hCv0]
    have := mul_le_mul_of_nonneg_left key (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 11 + 1 / 2 ^ 18)
    have := mul_nonneg hR0.le (abs_nonneg Cv)
    linarith
  have hdiv : |t2 / d - T / Cv| ≤ 13 / 2 ^ 66 * R := by
    have e : t2 / d - T / Cv = ((t2 - T) * Cv - T * (d - Cv)) / (d * Cv) := by
      field_simp; ring
    rw [e, abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have h1 := abs_sub ((t2 - T) * Cv) (T * (d - Cv))
    rw [abs_mul, abs_mul] at h1
    have h2 : |t2 - T| * |Cv| ≤ (1 / 2 ^ 63 + 1 / 2 ^ 69) * (a * |Cv|) := by
      have := mul_le_mul_of_nonneg_right ht2T (abs_nonneg Cv); linarith only [this]
    have h3 : |T| * |d - Cv| ≤
        (1 / 2 ^ 11 + 1 / 2 ^ 18) * (1 / 9007199254740992 + 1 / 2 ^ 130) * (a * |Cv|) := by
      have := mul_le_mul hT1 hdd (abs_nonneg _) (by positivity); linarith only [this]
    have f1 : a * |Cv| ≤ (1 + 1 / 2 ^ 60) * (R * |Cv| * |Cv|) := by
      have := mul_le_mul_of_nonneg_right key (abs_nonneg Cv); linarith only [this]
    have f2 : (1 - 1 / 2 ^ 52) * (R * |Cv| * |Cv|) ≤ R * (|d| * |Cv|) := by
      have := mul_le_mul_of_nonneg_right hd1 (mul_nonneg hR0.le (abs_nonneg Cv)); linarith only [this]
    have f0 : 0 ≤ R * |Cv| * |Cv| := by positivity
    linarith only [h1, h2, h3, f1, f2, f0]
  -- the last division
  have htd : |t2 / d| ≤ (1 / 2 ^ 11 + 1 / 2 ^ 16) * R := by
    have := abs_sub_abs_le_abs_sub (t2 / d) (T / Cv); linarith only [hη, hTC, hdiv, this]
  have hqlT : |ql - T / Cv| ≤ 9 / 2 ^ 65 * R := by
    have := abs_sub (ql - t2 / d) (T / Cv - t2 / d)
    rw [show ql - t2 / d - (T / Cv - t2 / d) = ql - T / Cv by ring, abs_sub_comm (T / Cv)] at this
    linarith only [hql, hη, hdiv, htd, this]
  -- the double-double against `S/C`
  have hSC : |(sh + sl) / Cv - S / C| ≤ 103 / 2 ^ 69 * R := by
    have hC0 : C ≠ 0 := abs_pos.1 hc0
    have e : (sh + sl) / Cv - S / C = ((sh + sl - S) * C - S * (Cv - C)) / (Cv * C) := by
      field_simp; ring
    rw [e, abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have h1 := abs_sub ((sh + sl - S) * C) (S * (Cv - C))
    rw [abs_mul, abs_mul] at h1
    have h2 : |sh + sl - S| * c ≤ 51 / 2 ^ 69 * (a * c) := by
      have := mul_le_mul_of_nonneg_right hs hc0.le; linarith only [this]
    have h3 : a * |Cv - C| ≤ 51 / 2 ^ 69 * (a * c) := by
      have := mul_le_mul_of_nonneg_left hc ha0.le; linarith only [this]
    have f1 : a * c ≤ (1 + 1 / 2 ^ 60) * (R * |Cv| * c) := by
      have := mul_le_mul_of_nonneg_right key hc0.le; linarith only [this]
    have f0 : 0 ≤ R * |Cv| * c := by positivity
    linarith only [h1, h2, h3, f1, f0]
  have eT : q + ql - S / C = (ql - T / Cv) + ((sh + sl) / Cv - S / C) := by
    rw [hT]; field_simp; ring
  constructor
  · rw [eT]
    have := abs_add_le (ql - T / Cv) ((sh + sl) / Cv - S / C)
    linarith only [hη, hqlT, hSC, this]
  · have := abs_sub_abs_le_abs_sub ql (T / Cv); linarith only [hη, hTC, hqlT, this]

/-- A rounding to binary64, with the constants `tq_real` reads. -/
theorem tq_rnd (z : ℝ) :
    |Model.roundAt fmt z - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200 := by
  have := roundAt_err z
  rw [u_eq] at this
  linarith [η_le]

/-- A crude bound on a rounded value. -/
theorem rb {x z B : ℝ} (h1 : |x - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200) (h2 : |z| ≤ B) :
    |x| ≤ 2 * B + 1 := by
  have := abs_sub_abs_le_abs_sub x z; linarith [abs_nonneg z]

set_option maxHeartbeats 1000000 in
/-- **The quotient's error**, for the binary64 program with FMA or without (`nf`). -/
theorem tq_specN (nf : Bool) {sh sl ch cl : Binary64} {S C : ℝ} (fsh : Fin64 sh) (fsl : Fin64 sl)
    (fch : Fin64 ch) (fcl : Fin64 cl)
    (hSlo : 1 / 2 ^ 61 ≤ |S|) (hS1 : |S| ≤ 1) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hs : |val sh + val sl - S| ≤ 51 / 2 ^ 69 * |S|) (hsl : |val sl| ≤ 1 / 2 ^ 12 * |S|)
    (hc : |val ch + val cl - C| ≤ 51 / 2 ^ 69 * |C|) (hcl : |val cl| ≤ 1 / 2 ^ 12 * |C|) :
    Fin64 (tanQN nf sh sl ch cl).1 ∧ Fin64 (tanQN nf sh sl ch cl).2 ∧
      |val (tanQN nf sh sl ch cl).1 + val (tanQN nf sh sl ch cl).2 - S / C| ≤
        1 / 2 ^ 61 * |S / C| ∧
      |val (tanQN nf sh sl ch cl).2| ≤ 1 / 2 ^ 10 * |S / C| := by
  have big : ∀ {v : ℝ}, |v| ≤ 2 ^ 200 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by norm_num)
  -- crude bounds, for finiteness
  have bsl : |val sl| ≤ 1 := by linarith only [hS1, hsl]
  have bcl : |val cl| ≤ 1 := by linarith only [hC1, hcl]
  have bsh : |val sh| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val sh + val sl) S
    have := abs_sub_abs_le_abs_sub (val sh) (-val sl)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  have bch : |val ch| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val ch + val cl) C
    have := abs_sub_abs_le_abs_sub (val ch) (-val cl)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  have bCv : 1 / 2 ^ 62 ≤ |val ch + val cl| := by
    have := abs_sub_abs_le_abs_sub C (val ch + val cl)
    rw [abs_sub_comm] at this
    linarith only [hClo, hc, this]
  have bch0 : 1 / 2 ^ 63 ≤ |val ch| := by
    have := abs_add_le (val ch) (val cl)
    have hc' := abs_sub_abs_le_abs_sub C (val ch + val cl)
    rw [abs_sub_comm] at hc'
    linarith only [hc, hcl, bCv, this, hc']
  have hch0 : val ch ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) bch0)
  have bQ : |val sh / val ch| ≤ 2 ^ 64 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) bch0)]
    calc |val sh| ≤ 2 := bsh
      _ = 2 ^ 64 * (1 / 2 ^ 63) := by norm_num
      _ ≤ 2 ^ 64 * |val ch| := by gcongr
  have bsh0 : 1 / 2 ^ 62 ≤ |val sh| := by
    have := abs_sub_abs_le_abs_sub S (val sh + val sl)
    rw [abs_sub_comm] at this
    have := abs_add_le (val sh) (val sl)
    linarith only [hSlo, hS1, hs, hsl, this, ‹|S| - |val sh + val sl| ≤ _›]
  unfold tanQN
  dsimp only
  -- `q`
  have fq : Fin64 (sh / ch) := div_fin fsh fch hch0 (big (bQ.trans (by norm_num)))
  have eq := tq_rnd (val sh / val ch)
  rw [← div_val fch fq] at eq
  have bq := rb eq bQ
  have vnq : val (-(sh / ch)) = -val (sh / ch) := val_neg fq
  have fnq : Fin64 (-(sh / ch)) := neg_fin fq
  -- `t`
  have bt0 : |-val (sh / ch) * val ch + val sh| ≤ 2 ^ 67 := by
    have := abs_add_le (-val (sh / ch) * val ch) (val sh)
    rw [abs_mul, abs_neg] at this
    have := mul_le_mul bq bch (abs_nonneg _) (by positivity)
    linarith
  have bqlo : 1 / 2 ^ 64 ≤ |val (sh / ch)| := by
    have h1 : 1 / 2 ^ 63 ≤ |val sh / val ch| := by
      rw [abs_div, le_div_iff₀ (lt_of_lt_of_le (by norm_num) bch0)]
      linarith only [bsh0, bch]
    have := abs_sub_abs_le_abs_sub (val sh / val ch) (val (sh / ch))
    rw [abs_sub_comm] at this
    linarith only [eq, h1, bQ, this]
  have hqch : |val (sh / ch) * val ch - val sh| ≤ |val sh| / 4 := by
    have e : val (sh / ch) * val ch - val sh = val ch * (val (sh / ch) - val sh / val ch) := by
      field_simp
    rw [e, abs_mul]
    have := mul_le_mul_of_nonneg_left eq (abs_nonneg (val ch))
    have e2 : |val ch| * (1 / 9007199254740992 * |val sh / val ch| + 1 / 2 ^ 200) =
        1 / 9007199254740992 * |val sh| + |val ch| * (1 / 2 ^ 200) := by
      rw [abs_div, mul_add]; field_simp
    linarith only [this, e2, bch, bsh0]
  have b484 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 64 := by norm_num
  have b500 : (2 : ℝ) * 2 ^ 64 + 1 ≤ 2 ^ (500 : ℤ) := by norm_num
  obtain ⟨ft, vt⟩ := resN_specS nf fq fch fsh (b484.trans bqlo) (bq.trans b500)
    (b484.trans (by linarith only [bch0])) (by linarith only [bch, b500])
    (by rw [abs_mul]; have := mul_le_mul bq bch (abs_nonneg _) (by positivity)
        have : (2 * 2 ^ 64 + 1) * 2 ≤ (2 : ℝ) ^ (1000 : ℤ) := by norm_num
        linarith)
    (by linarith only [bsh0]) hqch
  have et := tq_rnd (val sh - val (sh / ch) * val ch)
  rw [← vt, show val sh - val (sh / ch) * val ch = -val (sh / ch) * val ch + val sh by ring] at et
  have bt := rb et bt0
  -- `w`
  have bw0 : |val (resN nf (sh / ch) ch sh) + val sl| ≤ 2 ^ 69 := by
    have := abs_add_le (val (resN nf (sh / ch) ch sh)) (val sl); linarith only [bsl, bt, this]
  have fw : Fin64 (resN nf (sh / ch) ch sh + sl) := add_fin ft fsl (big (bw0.trans (by norm_num)))
  have ew := tq_rnd (val (resN nf (sh / ch) ch sh) + val sl)
  rw [← add_val fw] at ew
  have bw := rb ew bw0
  -- `t2`
  set w := resN nf (sh / ch) ch sh + sl with hw
  have bqcl : |val (sh / ch) * val cl| ≤ 2 * 2 ^ 64 + 1 := by
    rw [abs_mul]; have := mul_le_mul bq bcl (abs_nonneg _) (by positivity); linarith
  obtain ⟨ft2, P, eP, et2⟩ := fnmaN_spec nf fq fcl fw
    (bqcl.trans (by norm_num)) (bw.trans (by norm_num))
  have eP' := weaken_η eP
  have et2' := weaken_η et2
  have bt20 : |val w - P| ≤ 2 ^ 72 := by
    have h1 := abs_sub (val w) P
    have h2 := abs_le_of_sub eP'
    linarith only [h1, h2, bqcl, bw]
  have bt2 := rb et2' bt20
  -- `d`
  have bd0 : |val ch + val cl| ≤ 3 := by
    have := abs_add_le (val ch) (val cl); linarith only [bcl, bch, this]
  have fd : Fin64 (ch + cl) := add_fin fch fcl (big (bd0.trans (by norm_num)))
  have ed := tq_rnd (val ch + val cl)
  rw [← add_val fd] at ed
  have bd1 : 1 / 2 ^ 63 ≤ |val (ch + cl)| := by
    have := abs_sub_abs_le_abs_sub (val ch + val cl) (val (ch + cl))
    rw [abs_sub_comm] at this
    linarith only [bCv, ed, this]
  have hd0 : val (ch + cl) ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) bd1)
  -- `ql`
  set t2 := fnmaN nf (sh / ch) cl w with ht2d
  have bql0 : |val t2 / val (ch + cl)| ≤ 2 ^ 140 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) bd1)]
    calc |val t2| ≤ 2 * 2 ^ 72 + 1 := bt2
      _ ≤ 2 ^ 140 * (1 / 2 ^ 63) := by norm_num
      _ ≤ 2 ^ 140 * |val (ch + cl)| := by gcongr
  have fql : Fin64 (t2 / (ch + cl)) := div_fin ft2 fd hd0 (big (bql0.trans (by norm_num)))
  have eql := tq_rnd (val t2 / val (ch + cl))
  rw [← div_val fd fql] at eql
  obtain ⟨h1, h2⟩ := tq_real hSlo hClo hC1 hs hsl hc hcl eq et ew eP' et2' ed eql
  exact ⟨fq, fql, h1, h2⟩

/-- **The quotient's error**, for the binary64 program with FMA. -/
theorem tq_spec {sh sl ch cl : Binary64} {S C : ℝ} (fsh : Fin64 sh) (fsl : Fin64 sl)
    (fch : Fin64 ch) (fcl : Fin64 cl)
    (hSlo : 1 / 2 ^ 61 ≤ |S|) (hS1 : |S| ≤ 1) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hs : |val sh + val sl - S| ≤ 37 / 2 ^ 69 * |S|) (hsl : |val sl| ≤ 1 / 2 ^ 12 * |S|)
    (hc : |val ch + val cl - C| ≤ 37 / 2 ^ 69 * |C|) (hcl : |val cl| ≤ 1 / 2 ^ 12 * |C|) :
    Fin64 (tanQ sh sl ch cl).1 ∧ Fin64 (tanQ sh sl ch cl).2 ∧
      |val (tanQ sh sl ch cl).1 + val (tanQ sh sl ch cl).2 - S / C| ≤ 1 / 2 ^ 61 * |S / C| ∧
      |val (tanQ sh sl ch cl).2| ≤ 1 / 2 ^ 10 * |S / C| :=
  tq_specN false fsh fsl fch fcl hSlo hS1 hClo hC1
    (hs.trans (by have := abs_nonneg S; linarith)) hsl
    (hc.trans (by have := abs_nonneg C; linarith)) hcl

end Mathri.Tan
