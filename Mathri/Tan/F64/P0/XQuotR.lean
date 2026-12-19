/-
The quotient of two double-doubles for the faithful binary64 `tan` with FMA on the FMA-free pair
kernels (`Mathri.NoFma.nfCRKP`): as `Mathri.Tan.nfTanQ`, with the residual `sh - q·ch` from one FMA
in place of the split product. With `sh + sl ≈ S` and `ch + cl ≈ C`, each within `41·2^-64`
relative, and `|sl|`, `|cl|` no larger than `2^-10` of `|S|`, `|C|`,

    q   = sh / ch
    t   = fma(-q, ch, sh)            ≈ sh - q·ch
    t2  = (t + sl) - q·cl            ≈ T = (sh + sl) - q·(ch + cl)
    ql  = t2 / (ch + cl)

gives `q + ql` within `2^-56·|S/C|` of `S/C`: here on real numbers (`tqf_real`); the binary64
program is in `Mathri.Tan.F64.P0.XQuot`.
-/
module

public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Tan

set_option exponentiation.threshold 2000

open Mathri.F64 FloatLib.Floats

set_option maxHeartbeats 1000000 in
/-- **The numerator** `t2` of the quotient's correction against `T = (sh + sl) - q·(ch + cl)`. -/
theorem tqf_num {S C sh sl ch cl q t w m t2 : ℝ}
    (hSlo : 1 / 2 ^ 61 ≤ |S|) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hs : |sh + sl - S| ≤ 41 / 2 ^ 64 * |S|) (hsl : |sl| ≤ 1 / 2 ^ 10 * |S|)
    (hc : |ch + cl - C| ≤ 41 / 2 ^ 64 * |C|) (hcl : |cl| ≤ 1 / 2 ^ 10 * |C|)
    (hq : |q - sh / ch| ≤ 1 / 9007199254740992 * |sh / ch| + 1 / 2 ^ 200)
    (ht : |t - (-q * ch + sh)| ≤ 1 / 9007199254740992 * |-q * ch + sh| + 1 / 2 ^ 200)
    (hw : |w - (t + sl)| ≤ 1 / 9007199254740992 * |t + sl| + 1 / 2 ^ 200)
    (hm : |m - q * cl| ≤ 1 / 9007199254740992 * |q * cl| + 1 / 2 ^ 200)
    (ht2 : |t2 - (w - m)| ≤ 1 / 9007199254740992 * |w - m| + 1 / 2 ^ 200)
 :
    |t2 - (sh + sl - q * (ch + cl))| ≤ 1 / 2 ^ 58 * |S| ∧
      |sh + sl - q * (ch + cl)| ≤ 1 / 2 ^ 8 * |S| := by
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
  have hshS : |sh - S| ≤ (41 / 2 ^ 64 + 1 / 2 ^ 10) * a := by
    have := abs_sub (sh + sl - S) sl
    rw [show sh + sl - S - sl = sh - S by ring] at this
    linarith only [hs, hsl, this]
  have hchC : |ch - C| ≤ (41 / 2 ^ 64 + 1 / 2 ^ 10) * c := by
    have := abs_sub (ch + cl - C) cl
    rw [show ch + cl - C - cl = ch - C by ring] at this
    linarith only [hc, hcl, this]
  have hsh1 : |sh| ≤ (1 + 1 / 2 ^ 9) * a := by
    have := abs_sub_abs_le_abs_sub sh S; linarith only [hηa, hshS, this]
  have hch1 : (1 - 1 / 2 ^ 9) * c ≤ |ch| := by
    have := abs_sub_abs_le_abs_sub C ch; rw [abs_sub_comm] at this; linarith only [hc0, hchC, this]
  have hch2 : |ch| ≤ (1 + 1 / 2 ^ 9) * c := by
    have := abs_sub_abs_le_abs_sub ch C; linarith only [hchC, hch1, this]
  have hch0 : 0 < |ch| := lt_of_lt_of_le (by positivity) hch1
  -- `Q = sh/ch`
  have hQ : |sh / ch| ≤ (1 + 1 / 2 ^ 7) * R := by
    rw [abs_div, div_le_iff₀ hch0]
    calc |sh| ≤ (1 + 1 / 2 ^ 9) * a := hsh1
      _ = (1 + 1 / 2 ^ 9) * (R * c) := by rw [hRc]
      _ ≤ (1 + 1 / 2 ^ 7) * R * ((1 - 1 / 2 ^ 9) * c) := by have := mul_pos hR0 hc0; linarith only [this]
      _ ≤ (1 + 1 / 2 ^ 7) * R * |ch| := by gcongr
  have hq1 : |q| ≤ (1 + 1 / 2 ^ 6) * R := by
    have := abs_sub_abs_le_abs_sub q (sh / ch); linarith only [hq, hη, hQ, this]
  -- `|ch|·|q| ≤ 2a`
  have hP : |ch| * |q| ≤ 2 * a := by
    calc |ch| * |q| ≤ ((1 + 1 / 2 ^ 9) * c) * ((1 + 1 / 2 ^ 6) * R) := by gcongr
      _ = (1 + 1 / 2 ^ 9) * (1 + 1 / 2 ^ 6) * a := by rw [← hRc]; ring
      _ ≤ 2 * a := by linarith only [hηa]
  -- `sh - q·ch = -ch·(q - Q)`
  have ht' : |sh - ch * q| ≤ (1 / 9007199254740992 + 1 / 2 ^ 61) * a := by
    have e : sh - ch * q = -(ch * (q - sh / ch)) := by
      field_simp [abs_pos.1 hch0]; ring
    rw [e, abs_neg, abs_mul]
    calc |ch| * |q - sh / ch| ≤ |ch| * (1 / 9007199254740992 * |sh / ch| + 1 / 2 ^ 200) := by
          gcongr
      _ = 1 / 9007199254740992 * |sh| + |ch| * (1 / 2 ^ 200) := by
          rw [abs_div, mul_add]; field_simp
      _ ≤ (1 / 9007199254740992 + 1 / 2 ^ 61) * a := by linarith only [hC1, hηa, hsh1, hch2]
  -- `t = RN(sh - q·ch)`
  have htt : |t - (sh - ch * q)| ≤ 1 / 2 ^ 70 * a := by
    rw [show -q * ch + sh = sh - ch * q by ring] at ht
    linarith only [ht, ht', hηa]
  have ht1 : |t| ≤ 1 / 2 ^ 51 * a := by
    have := abs_sub_abs_le_abs_sub t (sh - ch * q); linarith only [hηa, ht', htt, this]
  -- `w = t + sl`
  have hw1 : |t + sl| ≤ (1 / 2 ^ 10 + 1 / 2 ^ 51) * a := by
    have := abs_add_le t sl; linarith only [hsl, ht1, this]
  have hww : |w - (t + sl)| ≤ 1 / 2 ^ 62 * a := by linarith only [hw, hηa, hw1]
  have hw2 : |w| ≤ (1 / 2 ^ 10 + 1 / 2 ^ 50) * a := by
    have := abs_sub_abs_le_abs_sub w (t + sl); linarith only [hηa, hw1, hww, this]
  -- `m = q·cl`
  have hqcl : |q * cl| ≤ (1 + 1 / 2 ^ 6) / 2 ^ 10 * a := by
    rw [abs_mul]
    calc |q| * |cl| ≤ (1 + 1 / 2 ^ 6) * R * (1 / 2 ^ 10 * c) := by gcongr
      _ = (1 + 1 / 2 ^ 6) / 2 ^ 10 * a := by rw [← hRc]; ring
  have hmm : |m - q * cl| ≤ 1 / 2 ^ 62 * a := by linarith only [hm, hηa, hqcl]
  have hm1 : |m| ≤ (1 / 2 ^ 10 + 1 / 2 ^ 15) * a := by
    have := abs_sub_abs_le_abs_sub m (q * cl); linarith only [hηa, hqcl, hmm, this]
  have hwm : |w - m| ≤ 1 / 2 ^ 8 * a := by
    have := abs_sub w m; linarith only [hηa, hw2, hm1, this]
  have ht2w : |t2 - (w - m)| ≤ 1 / 2 ^ 60 * a := by linarith only [ht2, hηa, hwm]
  -- `T = (sh + sl) - q·(ch + cl)` and the error of `t2`
  set T := sh + sl - q * (ch + cl) with hT
  have hT1 : |T| ≤ 1 / 2 ^ 8 * a := by
    have e : T = (sh - ch * q) + sl - q * cl := by rw [hT]; ring
    rw [e]
    have := abs_sub ((sh - ch * q) + sl) (q * cl)
    have := abs_add_le (sh - ch * q) sl
    linarith
  have ht2T : |t2 - T| ≤ 1 / 2 ^ 58 * a := by
    have e : t2 - T = (t2 - (w - m)) + (w - (t + sl)) - (m - q * cl) + (t - (sh - ch * q)) := by
      rw [hT]; ring
    rw [e]
    have := abs_add_le ((t2 - (w - m)) + (w - (t + sl)) - (m - q * cl)) (t - (sh - ch * q))
    have := abs_sub ((t2 - (w - m)) + (w - (t + sl))) (m - q * cl)
    have := abs_add_le (t2 - (w - m)) (w - (t + sl))
    linarith
  exact ⟨ht2T, hT1⟩

set_option maxHeartbeats 1000000 in
/-- **The quotient's error with FMA**, on real numbers, from the numerator (`tqf_num`). -/
theorem tqf_real {S C sh sl ch cl q t2 d ql : ℝ}
    (hSlo : 1 / 2 ^ 61 ≤ |S|) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hs : |sh + sl - S| ≤ 41 / 2 ^ 64 * |S|) (hsl : |sl| ≤ 1 / 2 ^ 10 * |S|)
    (hc : |ch + cl - C| ≤ 41 / 2 ^ 64 * |C|) (hcl : |cl| ≤ 1 / 2 ^ 10 * |C|)
    (ht2T : |t2 - (sh + sl - q * (ch + cl))| ≤ 1 / 2 ^ 58 * |S|)
    (hT1 : |sh + sl - q * (ch + cl)| ≤ 1 / 2 ^ 8 * |S|)
    (hd : |d - (ch + cl)| ≤ 1 / 9007199254740992 * |ch + cl| + 1 / 2 ^ 200)
    (hql : |ql - t2 / d| ≤ 1 / 9007199254740992 * |t2 / d| + 1 / 2 ^ 200) :
    |q + ql - S / C| ≤ 1 / 2 ^ 56 * |S / C| := by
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
  have hshS : |sh - S| ≤ (41 / 2 ^ 64 + 1 / 2 ^ 10) * a := by
    have := abs_sub (sh + sl - S) sl
    rw [show sh + sl - S - sl = sh - S by ring] at this
    linarith only [hs, hsl, this]
  have hchC : |ch - C| ≤ (41 / 2 ^ 64 + 1 / 2 ^ 10) * c := by
    have := abs_sub (ch + cl - C) cl
    rw [show ch + cl - C - cl = ch - C by ring] at this
    linarith only [hc, hcl, this]
  have hsh1 : |sh| ≤ (1 + 1 / 2 ^ 9) * a := by
    have := abs_sub_abs_le_abs_sub sh S; linarith only [hηa, hshS, this]
  have hch1 : (1 - 1 / 2 ^ 9) * c ≤ |ch| := by
    have := abs_sub_abs_le_abs_sub C ch; rw [abs_sub_comm] at this; linarith only [hc0, hchC, this]
  have hch2 : |ch| ≤ (1 + 1 / 2 ^ 9) * c := by
    have := abs_sub_abs_le_abs_sub ch C; linarith only [hchC, hch1, this]
  have hch0 : 0 < |ch| := lt_of_lt_of_le (by positivity) hch1
  set T := sh + sl - q * (ch + cl) with hT
  -- the divisor
  set Cv := ch + cl with hCv
  have hCv1 : (1 - 1 / 2 ^ 58) * c ≤ |Cv| := by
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
  have key : a ≤ (1 + 1 / 2 ^ 56) * (R * |Cv|) := by
    have h1 : R * ((1 - 1 / 2 ^ 58) * c) ≤ R * |Cv| := mul_le_mul_of_nonneg_left hCv1 hR0.le
    rw [show R * ((1 - 1 / 2 ^ 58) * c) = (1 - 1 / 2 ^ 58) * a by rw [← hRc]; ring] at h1
    linarith only [hηa, h1]
  -- `t2/d` against `T/Cv`
  have hTC : |T / Cv| ≤ 1 / 2 ^ 7 * R := by
    rw [abs_div, div_le_iff₀ hCv0]
    have := mul_le_mul_of_nonneg_left key (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 8)
    have := mul_nonneg hR0.le (abs_nonneg Cv)
    linarith
  have hdiv : |t2 / d - T / Cv| ≤ 5 / 2 ^ 60 * R := by
    have e : t2 / d - T / Cv = ((t2 - T) * Cv - T * (d - Cv)) / (d * Cv) := by
      field_simp; ring
    rw [e, abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have h1 := abs_sub ((t2 - T) * Cv) (T * (d - Cv))
    rw [abs_mul, abs_mul] at h1
    have h2 : |t2 - T| * |Cv| ≤ 1 / 2 ^ 58 * (a * |Cv|) := by
      have := mul_le_mul_of_nonneg_right ht2T (abs_nonneg Cv); linarith only [this]
    have h3 : |T| * |d - Cv| ≤
        1 / 2 ^ 8 * (1 / 9007199254740992 + 1 / 2 ^ 130) * (a * |Cv|) := by
      have := mul_le_mul hT1 hdd (abs_nonneg _) (by positivity); linarith only [this]
    have f1 : a * |Cv| ≤ (1 + 1 / 2 ^ 56) * (R * |Cv| * |Cv|) := by
      have := mul_le_mul_of_nonneg_right key (abs_nonneg Cv); linarith only [this]
    have f2 : (1 - 1 / 2 ^ 52) * (R * |Cv| * |Cv|) ≤ R * (|d| * |Cv|) := by
      have := mul_le_mul_of_nonneg_right hd1 (mul_nonneg hR0.le (abs_nonneg Cv)); linarith only [this]
    have f0 : 0 ≤ R * |Cv| * |Cv| := by positivity
    linarith only [h1, h2, h3, f1, f2, f0]
  -- the last division
  have htd : |t2 / d| ≤ 1 / 2 ^ 6 * R := by
    have := abs_sub_abs_le_abs_sub (t2 / d) (T / Cv); linarith only [hη, hTC, hdiv, this]
  have hqlT : |ql - T / Cv| ≤ 8 / 2 ^ 60 * R := by
    have := abs_sub (ql - t2 / d) (T / Cv - t2 / d)
    rw [show ql - t2 / d - (T / Cv - t2 / d) = ql - T / Cv by ring, abs_sub_comm (T / Cv)] at this
    linarith only [hql, hη, hdiv, htd, this]
  -- the double-double against `S/C`
  have hSC : |(sh + sl) / Cv - S / C| ≤ 6 / 2 ^ 60 * R := by
    have hC0 : C ≠ 0 := abs_pos.1 hc0
    have e : (sh + sl) / Cv - S / C = ((sh + sl - S) * C - S * (Cv - C)) / (Cv * C) := by
      field_simp; ring
    rw [e, abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have h1 := abs_sub ((sh + sl - S) * C) (S * (Cv - C))
    rw [abs_mul, abs_mul] at h1
    have h2 : |sh + sl - S| * c ≤ 41 / 2 ^ 64 * (a * c) := by
      have := mul_le_mul_of_nonneg_right hs hc0.le; linarith only [this]
    have h3 : a * |Cv - C| ≤ 41 / 2 ^ 64 * (a * c) := by
      have := mul_le_mul_of_nonneg_left hc ha0.le; linarith only [this]
    have f1 : a * c ≤ (1 + 1 / 2 ^ 56) * (R * |Cv| * c) := by
      have := mul_le_mul_of_nonneg_right key hc0.le; linarith only [this]
    have f0 : 0 ≤ R * |Cv| * c := by positivity
    linarith only [h1, h2, h3, f1, f0]
  have eT : q + ql - S / C = (ql - T / Cv) + ((sh + sl) / Cv - S / C) := by
    rw [hT]; field_simp; ring
  rw [eT]
  have := abs_add_le (ql - T / Cv) ((sh + sl) / Cv - S / C)
  linarith only [hη, hqlT, hSC, this]

/-! ## The binary64 program -/

end Mathri.Tan
