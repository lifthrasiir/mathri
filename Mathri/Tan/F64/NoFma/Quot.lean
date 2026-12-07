/-
The quotient of two double-doubles without FMA, for `tan = sin / cos` on targets without FMA
(`Mathri.Tan.Quot` with FMA). With `sh + sl ≈ S` and `ch + cl ≈ C`, each within `41·2^-64`
relative (the FMA-free kernel's promise, `Mathri.NoFma.nf_cr_rel`), and `|sl|`, `|cl|` no larger
than `2^-10` of `|S|`, `|C|`,

    q   = sh / ch
    chh = ch with 27 bits cleared;  qh = q with 26 bits cleared
    p   = chh·qh                     exact
    pe  = chh·(q - qh) + (ch - chh)·q      ≈ ch·q - p
    t   = (sh - p) - pe              ≈ sh - q·ch
    t2  = (t + sl) - q·cl            ≈ T = (sh + sl) - q·(ch + cl)
    ql  = t2 / (ch + cl)

gives `q + ql` within `2^-56·|S/C|` of `S/C` (`tqn_real`, `tqn_spec`): enough for a faithful
`RN(q + ql)`. The split product is `Mathri.NoFma.nf_prod`'s, for any two factors (`nf_prod2`).
-/
import Mathri.Tan.Quot
import Mathri.Sin.F64.NoFma.Kernel

namespace Mathri.Tan

set_option exponentiation.threshold 2000

open Mathri.Sin Mathri.NoFma Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxHeartbeats 1000000 in
/-- **The quotient's error without FMA**, on real numbers: each rounding is within
`u·|·| + 2^-200`, the split product `p` and its error `pe` as `nf_prod2` gives them. -/
theorem tqn_real {S C sh sl ch cl q p pe t0 t w m t2 d ql : ℝ}
    (hSlo : 1 / 2 ^ 61 ≤ |S|) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hs : |sh + sl - S| ≤ 41 / 2 ^ 64 * |S|) (hsl : |sl| ≤ 1 / 2 ^ 10 * |S|)
    (hc : |ch + cl - C| ≤ 41 / 2 ^ 64 * |C|) (hcl : |cl| ≤ 1 / 2 ^ 10 * |C|)
    (hq : |q - sh / ch| ≤ 1 / 9007199254740992 * |sh / ch| + 1 / 2 ^ 200)
    (hp : |ch * q - p| ≤ 1 / 2 ^ 23 * (|ch| * |q|))
    (hpe : |pe - (ch * q - p)| ≤ 1 / 2 ^ 73 * (|ch| * |q|) + 1 / 2 ^ 190)
    (ht0 : |t0 - (sh - p)| ≤ 1 / 9007199254740992 * |sh - p| + 1 / 2 ^ 200)
    (ht : |t - (t0 - pe)| ≤ 1 / 9007199254740992 * |t0 - pe| + 1 / 2 ^ 200)
    (hw : |w - (t + sl)| ≤ 1 / 9007199254740992 * |t + sl| + 1 / 2 ^ 200)
    (hm : |m - q * cl| ≤ 1 / 9007199254740992 * |q * cl| + 1 / 2 ^ 200)
    (ht2 : |t2 - (w - m)| ≤ 1 / 9007199254740992 * |w - m| + 1 / 2 ^ 200)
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
  -- `t0 = sh - p`, `t = t0 - pe`
  have hshp : |sh - p| ≤ 1 / 2 ^ 21 * a := by
    have e : sh - p = (sh - ch * q) + (ch * q - p) := by ring
    rw [e]; have := abs_add_le (sh - ch * q) (ch * q - p); linarith only [hp, hηa, hP, ht', this]
  have ht0' : |t0 - (sh - p)| ≤ 1 / 2 ^ 73 * a := by linarith only [ht0, hηa, hshp]
  have hpe1 : |pe| ≤ 1 / 2 ^ 21 * a := by
    have := abs_sub_abs_le_abs_sub pe (ch * q - p); linarith only [hp, hpe, hηa, hP, this]
  have ht0pe : |t0 - pe| ≤ 1 / 2 ^ 19 * a := by
    have := abs_sub t0 pe
    have := abs_sub_abs_le_abs_sub t0 (sh - p)
    linarith
  have htt : |t - (sh - ch * q)| ≤ 1 / 2 ^ 70 * a := by
    have e : t - (sh - ch * q) = (t - (t0 - pe)) + (t0 - (sh - p)) - (pe - (ch * q - p)) := by ring
    rw [e]
    have := abs_sub ((t - (t0 - pe)) + (t0 - (sh - p))) (pe - (ch * q - p))
    have := abs_add_le (t - (t0 - pe)) (t0 - (sh - p))
    linarith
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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **The split product**, as `nf_prod` for any two factors `a`, `b` with `2^-64 ≤ |a| ≤ 2` and
`2^-64 ≤ |b| ≤ 2^64`: `p = hi(a, 27)·hi(b, 26)` is exact, within `2^-23·|a|·|b|` of `a·b`, and
`pe = hi(a, 27)·(b - hi(b, 26)) + (a - hi(a, 27))·b` is within `2^-73·|a|·|b| + 2^-190` of
`a·b - p`. -/
theorem nf_prod2 {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha0 : 1 / 2 ^ 64 ≤ |val a|)
    (ha1 : |val a| ≤ 2) (hb0 : 1 / 2 ^ 64 ≤ |val b|) (hb1 : |val b| ≤ 2 ^ 64) :
    Fin64 (hi a 27 * hi b 26) ∧ Fin64 (hi a 27 * (b - hi b 26) + (a - hi a 27) * b) ∧
      |val a * val b - val (hi a 27 * hi b 26)| ≤ 1 / 2 ^ 23 * (|val a| * |val b|) ∧
      |val (hi a 27 * (b - hi b 26) + (a - hi a 27) * b) -
        (val a * val b - val (hi a 27 * hi b 26))| ≤
        1 / 2 ^ 73 * (|val a| * |val b|) + 1 / 2 ^ 190 := by
  have big : ∀ {v : ℝ}, |v| ≤ 2 ^ 200 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by norm_num)
  have nrm : ∀ {v : ℝ}, 1 / 2 ^ 64 ≤ |v| → v = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := fun h => by
    right
    refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -64)).trans ?_
    rw [show (2 : ℝ) ^ (-64 : ℤ) = 1 / 2 ^ 64 by norm_num]; exact h
  obtain ⟨fah, ⟨M1, e1, hM1e, hM1, -⟩, ga, hal, hab⟩ := hi_spec fa (nrm ha0) 27 (Or.inr rfl)
  obtain ⟨fbh, ⟨M2, e2, hM2e, hM2, -⟩, gb, hbl, hbb⟩ := hi_spec fb (nrm hb0) 26 (Or.inl rfl)
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at hal
  rw [show (2 : ℝ) ^ (((26 : ℕ) : ℤ) - 52) = 1 / 2 ^ 26 by norm_num] at hbl
  generalize hi a 27 = ah at fah hM1e ga hal hab ⊢
  generalize hi b 26 = bh at fbh hM2e gb hbl hbb ⊢
  set P := |val a| * |val b| with hP
  have hA0 := abs_nonneg (val a)
  have hB0 := abs_nonneg (val b)
  have hP0 : 1 / 2 ^ 128 ≤ P := by
    calc (1 : ℝ) / 2 ^ 128 = 1 / 2 ^ 64 * (1 / 2 ^ 64) := by norm_num
      _ ≤ P := mul_le_mul ha0 hb0 (by norm_num) hA0
  have hP1 : P ≤ 2 ^ 65 := by
    calc P ≤ 2 * 2 ^ 64 := mul_le_mul ha1 hb1 hB0 (by norm_num)
      _ = 2 ^ 65 := by norm_num
  -- `p = ah·bh`, exact
  have hpb : |val ah * val bh| ≤ P := by
    rw [abs_mul]; exact mul_le_mul hab hbb (abs_nonneg _) hA0
  have fp : Fin64 (ah * bh) := mul_fin fah fbh (big (by linarith only [hpb, hP1]))
  have hpv : val (ah * bh) = val ah * val bh := by
    refine mul_exact fp ?_
    rw [mul_comm]
    refine onGrid_mul_split hM2e hM1e (by simpa using hM2) (by simpa using hM1) ?_ ?_
    · refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -66)).trans ?_
      rw [show (2 : ℝ) ^ (-66 : ℤ) = 1 / 2 ^ 66 by norm_num]
      have : |val b| ≤ |val bh| + |val b - val bh| := by
        have := abs_add_le (val bh) (val b - val bh); rwa [add_sub_cancel] at this
      linarith only [this, hbl, hb0]
    · refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -66)).trans ?_
      rw [show (2 : ℝ) ^ (-66 : ℤ) = 1 / 2 ^ 66 by norm_num]
      have : |val a| ≤ |val ah| + |val a - val ah| := by
        have := abs_add_le (val ah) (val a - val ah); rwa [add_sub_cancel] at this
      linarith only [this, hal, ha0]
  -- the remainders
  have fbl : Fin64 (b - bh) := sub_fin fb fbh (big (by
    have := abs_sub (val b) (val bh); linarith only [this, hbb, hb1]))
  have hblv : val (b - bh) = val b - val bh := sub_exact fbl gb
  have fal : Fin64 (a - ah) := sub_fin fa fah (big (by
    have := abs_sub (val a) (val ah); linarith only [this, hab, ha1]))
  have halv : val (a - ah) = val a - val ah := sub_exact fal ga
  -- `q1 = RN(ah·(b - bh))`, `q2 = RN((a - ah)·b)`
  have t1 : |val ah * val (b - bh)| ≤ 1 / 2 ^ 26 * P := by
    rw [hblv, abs_mul]
    calc |val ah| * |val b - val bh| ≤ |val a| * (1 / 2 ^ 26 * |val b|) :=
          mul_le_mul hab hbl (abs_nonneg _) hA0
      _ = _ := by rw [hP]; ring
  have t2 : |val (a - ah) * val b| ≤ 1 / 2 ^ 25 * P := by
    rw [halv, abs_mul]
    calc |val a - val ah| * |val b| ≤ (1 / 2 ^ 25 * |val a|) * |val b| :=
          mul_le_mul_of_nonneg_right hal hB0
      _ = _ := by rw [hP]; ring
  have fq1 : Fin64 (ah * (b - bh)) := mul_fin fah fbl (big (by linarith only [t1, hP1]))
  have eq1 := tq_rnd (val ah * val (b - bh))
  rw [← mul_val fq1] at eq1
  have fq2 : Fin64 ((a - ah) * b) := mul_fin fal fb (big (by linarith only [t2, hP1]))
  have eq2 := tq_rnd (val (a - ah) * val b)
  rw [← mul_val fq2] at eq2
  have bq1 : |val (ah * (b - bh))| ≤ 1 / 2 ^ 25 * P + 1 / 2 ^ 200 := by
    have := abs_sub_abs_le_abs_sub (val (ah * (b - bh))) (val ah * val (b - bh))
    linarith only [this, eq1, t1, hP0]
  have bq2 : |val ((a - ah) * b)| ≤ 1 / 2 ^ 24 * P + 1 / 2 ^ 200 := by
    have := abs_sub_abs_le_abs_sub (val ((a - ah) * b)) (val (a - ah) * val b)
    linarith only [this, eq2, t2, hP0]
  have tq : |val (ah * (b - bh)) + val ((a - ah) * b)| ≤ 1 / 2 ^ 23 * P + 2 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [bq1, bq2, hP0])
  have fpe : Fin64 (ah * (b - bh) + (a - ah) * b) := add_fin fq1 fq2 (big (by
    linarith only [tq, hP1]))
  have epe := tq_rnd (val (ah * (b - bh)) + val ((a - ah) * b))
  rw [← add_val fpe] at epe
  have ept : val a * val b - val (ah * bh) = val ah * val (b - bh) + val (a - ah) * val b := by
    rw [hpv, hblv, halv]; ring
  refine ⟨fp, fpe, ?_, ?_⟩
  · rw [ept]; exact (abs_add_le _ _).trans (by linarith only [t1, t2, hP0])
  · rw [ept]
    have e : val (ah * (b - bh) + (a - ah) * b) - (val ah * val (b - bh) + val (a - ah) * val b) =
        (val (ah * (b - bh) + (a - ah) * b) - (val (ah * (b - bh)) + val ((a - ah) * b))) +
          (val (ah * (b - bh)) - val ah * val (b - bh)) +
          (val ((a - ah) * b) - val (a - ah) * val b) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add epe eq1)) eq2)
      |>.trans ?_
    linarith only [tq, t1, t2, hP0]

/-- The quotient without FMA as a binary64 program: `(q, ql)`. -/
def nfTanQ (sh sl ch cl : Binary64) : Binary64 × Binary64 :=
  let q := sh / ch
  let p := hi ch 27 * hi q 26
  let pe := hi ch 27 * (q - hi q 26) + (ch - hi ch 27) * q
  let t := (sh - p) - pe
  let t2 := (t + sl) - q * cl
  (q, t2 / (ch + cl))

set_option maxHeartbeats 1000000 in
/-- **The quotient's error without FMA**, for the binary64 program. -/
theorem tqn_spec {sh sl ch cl : Binary64} {S C : ℝ} (fsh : Fin64 sh) (fsl : Fin64 sl)
    (fch : Fin64 ch) (fcl : Fin64 cl)
    (hSlo : 1 / 2 ^ 61 ≤ |S|) (hS1 : |S| ≤ 1) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hs : |val sh + val sl - S| ≤ 41 / 2 ^ 64 * |S|) (hsl : |val sl| ≤ 1 / 2 ^ 10 * |S|)
    (hc : |val ch + val cl - C| ≤ 41 / 2 ^ 64 * |C|) (hcl : |val cl| ≤ 1 / 2 ^ 10 * |C|) :
    Fin64 (nfTanQ sh sl ch cl).1 ∧ Fin64 (nfTanQ sh sl ch cl).2 ∧
      |val (nfTanQ sh sl ch cl).1 + val (nfTanQ sh sl ch cl).2 - S / C| ≤
        1 / 2 ^ 56 * |S / C| := by
  have big : ∀ {v : ℝ}, |v| ≤ 2 ^ 200 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by norm_num)
  -- crude bounds, for finiteness
  have bsl : |val sl| ≤ 1 := by linarith only [hS1, hsl]
  have bcl : |val cl| ≤ 1 := by linarith only [hC1, hcl]
  have bsh : |val sh| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val sh + val sl) S
    have := abs_sub_abs_le_abs_sub (val sh) (-val sl)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  have bsh0 : 1 / 2 ^ 62 ≤ |val sh| := by
    have := abs_sub_abs_le_abs_sub S (val sh + val sl)
    rw [abs_sub_comm] at this
    have := abs_add_le (val sh) (val sl)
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
  have bch0 : 1 / 2 ^ 62 ≤ |val ch| := by
    have := abs_sub_abs_le_abs_sub C (val ch + val cl)
    rw [abs_sub_comm] at this
    have := abs_add_le (val ch) (val cl)
    linarith
  have hch0 : val ch ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) bch0)
  have bQ : |val sh / val ch| ≤ 2 ^ 63 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) bch0)]
    calc |val sh| ≤ 2 := bsh
      _ = 2 ^ 63 * (1 / 2 ^ 62) := by norm_num
      _ ≤ 2 ^ 63 * |val ch| := by gcongr
  have bQ0 : 1 / 2 ^ 63 ≤ |val sh / val ch| := by
    rw [abs_div, le_div_iff₀ (lt_of_lt_of_le (by norm_num) bch0)]
    linarith only [bsh0, bch]
  unfold nfTanQ
  dsimp only
  -- `q`
  have fq : Fin64 (sh / ch) := div_fin fsh fch hch0 (big (bQ.trans (by norm_num)))
  have eq := tq_rnd (val sh / val ch)
  rw [← div_val fch fq] at eq
  have bq1 : |val (sh / ch)| ≤ 2 ^ 64 := by
    have := abs_sub_abs_le_abs_sub (val (sh / ch)) (val sh / val ch); linarith only [bQ, eq, this]
  have bq0 : 1 / 2 ^ 64 ≤ |val (sh / ch)| := by
    have := abs_sub_abs_le_abs_sub (val sh / val ch) (val (sh / ch))
    rw [abs_sub_comm] at this
    linarith only [bQ0, eq, this]
  set q := sh / ch with hqd
  -- `p`, `pe`
  obtain ⟨fp, fpe, hp, hpe⟩ := nf_prod2 fch fq (by linarith only [bch0]) bch bq0 bq1
  set p := hi ch 27 * hi q 26 with hpd
  set pe := hi ch 27 * (q - hi q 26) + (ch - hi ch 27) * q with hped
  have bP : |val ch| * |val q| ≤ 2 ^ 65 := by
    calc |val ch| * |val q| ≤ 2 * 2 ^ 64 := mul_le_mul bch bq1 (abs_nonneg _) (by norm_num)
      _ = 2 ^ 65 := by norm_num
  have bchq : |val ch * val q| ≤ 2 ^ 65 := by rw [abs_mul]; exact bP
  have bp : |val p| ≤ 2 ^ 66 := by
    have := abs_sub_abs_le_abs_sub (val p) (val ch * val q)
    rw [abs_sub_comm] at this; linarith only [hp, bP, bchq, this]
  have bpe : |val pe| ≤ 2 ^ 66 := by
    have := abs_sub_abs_le_abs_sub (val pe) (val ch * val q - val p)
    have := abs_sub (val ch * val q) (val p)
    linarith
  -- `t0 = sh - p`
  have bt00 : |val sh - val p| ≤ 2 ^ 67 := by have := abs_sub (val sh) (val p); linarith only [bsh, bp, this]
  have ft0 : Fin64 (sh - p) := sub_fin fsh fp (big (bt00.trans (by norm_num)))
  have et0 := tq_rnd (val sh - val p)
  rw [← sub_val ft0] at et0
  have bt0 := rb et0 bt00
  -- `t = t0 - pe`
  have bt1 : |val (sh - p) - val pe| ≤ 2 ^ 69 := by have := abs_sub (val (sh - p)) (val pe); linarith only [bpe, bt0, this]
  have ft : Fin64 (sh - p - pe) := sub_fin ft0 fpe (big (bt1.trans (by norm_num)))
  have et := tq_rnd (val (sh - p) - val pe)
  rw [← sub_val ft] at et
  have bt := rb et bt1
  -- `w = t + sl`
  have bw0 : |val (sh - p - pe) + val sl| ≤ 2 ^ 71 := by
    have := abs_add_le (val (sh - p - pe)) (val sl); linarith only [bsl, bt, this]
  have fw : Fin64 (sh - p - pe + sl) := add_fin ft fsl (big (bw0.trans (by norm_num)))
  have ew := tq_rnd (val (sh - p - pe) + val sl)
  rw [← add_val fw] at ew
  have bw := rb ew bw0
  -- `m = q·cl`
  have bm0 : |val q * val cl| ≤ 2 ^ 64 := by
    rw [abs_mul]
    calc |val q| * |val cl| ≤ 2 ^ 64 * 1 := mul_le_mul bq1 bcl (abs_nonneg _) (by norm_num)
      _ = 2 ^ 64 := by norm_num
  have fm : Fin64 (q * cl) := mul_fin fq fcl (big (bm0.trans (by norm_num)))
  have em := tq_rnd (val q * val cl)
  rw [← mul_val fm] at em
  have bm := rb em bm0
  -- `t2 = w - m`
  have bt20 : |val (sh - p - pe + sl) - val (q * cl)| ≤ 2 ^ 74 := by
    have := abs_sub (val (sh - p - pe + sl)) (val (q * cl)); linarith only [bw, bm, this]
  have ft2 : Fin64 (sh - p - pe + sl - q * cl) := sub_fin fw fm (big (bt20.trans (by norm_num)))
  have et2 := tq_rnd (val (sh - p - pe + sl) - val (q * cl))
  rw [← sub_val ft2] at et2
  have bt2 := rb et2 bt20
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
  set t2 := sh - p - pe + sl - q * cl with ht2d
  have bql0 : |val t2 / val (ch + cl)| ≤ 2 ^ 140 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) bd1)]
    calc |val t2| ≤ 2 * 2 ^ 74 + 1 := bt2
      _ ≤ 2 ^ 140 * (1 / 2 ^ 63) := by norm_num
      _ ≤ 2 ^ 140 * |val (ch + cl)| := by gcongr
  have fql : Fin64 (t2 / (ch + cl)) := div_fin ft2 fd hd0 (big (bql0.trans (by norm_num)))
  have eql := tq_rnd (val t2 / val (ch + cl))
  rw [← div_val fd fql] at eql
  exact ⟨fq, fql, tqn_real hSlo hClo hC1 hs hsl hc hcl eq hp hpe et0 et ew em et2 ed eql⟩

end Mathri.Tan
