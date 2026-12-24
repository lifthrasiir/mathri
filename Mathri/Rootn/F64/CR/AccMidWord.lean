/-
**The words of `rootn`'s double-double mid path** (`Mathri.Rootn.AccMid`): where it decides,
`rtMidW` is `RN(x^(1/n))` (`rtMid_spec`) and `rtMidInW` encloses it (`rtMidIn_spec`).

`rtMidX_spec` bounds the last steps: `ddLog2`'s error (`Mathri.Log2.ddLog2_spec`), the double-double
division by `|n|` (`rt_div`), and the Fast2Sum and width (`mid_core`); `Mathri.Exp2.ddRound_spec`
does the rest.
-/
module

public import Mathri.Rootn.F64.CR.AccMid
public import Mathri.Log2.F64.CR.AccSpec
import Mathri.Log2.F64.Spec
import Mathri.Log2.F64.Red
import Mathri.F64.EFT
import Mathri.Pow.F64.P0.Spec
import Mathri.Log2.F64.Dd.Spec

@[expose] public section

namespace Mathri.Rootn

open Mathri.Pow Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Log2 (L64Words L64Inst l64AccW l64AccW_eq l64Pre l64Pre_spec w1024 w1076 l2TabOKG
  DdWords ddLog2 ddLog2_spec ddQOK)
open Mathri.Exp2 (E64Words E64Inst absF ddRoundInW ddRoundIn_spec ddRoundW ddRound_range
  ddRound_spec)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- The double-double division of `(Lh, Ll)` by `N`: the two quotient words. -/
private theorem rt_div {Lh Ll nd : Binary64} (fh : Fin64 Lh) (fl : Fin64 Ll) (fn : Fin64 nd)
    {N : ℝ} (hn : val nd = N) (hN1 : 1 ≤ N) (hN2 : N ≤ 2 ^ 63) (hh : |val Lh| ≤ 2000)
    (hl : |val Ll| ≤ |val Lh| / 2 ^ 52) :
    let q := Lh / nd
    let l := (ExecFloat.Binary.fma (-q) nd Lh + Ll) / nd
    Fin64 q ∧ Fin64 l ∧ |val q - val Lh / N| ≤ u * |val Lh / N| + η ∧
      |val l| ≤ |val Lh / N| / 2 ^ 50 + 8 * η ∧
      |val q + val l - (val Lh + val Ll) / N| ≤ |val Lh / N| / 2 ^ 103 + 8 * η := by
  intro q l
  obtain ⟨E, hEq⟩ : ∃ E : ℝ, E = η := ⟨_, rfl⟩
  have rerr : ∀ z : ℝ, |Model.roundAt fmt z - z| ≤ u * |z| + E := fun z => by
    rw [hEq]; exact roundAt_err z
  have hη0 : (0 : ℝ) < η := two_zpow_pos _
  have hE0 : 0 < E := by rw [hEq]; exact hη0
  have hE1 : E ≤ 1 / 2 ^ 300 := by
    rw [hEq]; unfold η
    refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show (-1075 : ℤ) ≤ -300 by norm_num)) ?_
    norm_num
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = u := ⟨_, rfl⟩
  have hu : U = 1 / 2 ^ 53 := by rw [hU]; unfold u; norm_num
  have rerr' : ∀ z : ℝ, |Model.roundAt fmt z - z| ≤ U * |z| + E := fun z => by
    rw [hU]; exact rerr z
  rw [← hEq, ← hU]
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN1
  have big : ∀ {v : ℝ}, |v| ≤ 2 ^ 80 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have div1 : ∀ v : ℝ, |v / N| ≤ |v| := fun v => by
    rw [abs_div, abs_of_pos hN0]; exact div_le_self (abs_nonneg v) hN1
  set Z := val Lh / N with hZ
  have hLh : val Lh = Z * N := by rw [hZ]; field_simp
  have hZb : |Z| ≤ 2000 := (div1 _).trans hh
  have hnd0 : val nd ≠ 0 := by rw [hn]; exact hN0.ne'
  have fq : Fin64 q := div_fin fh fn hnd0 (big (by
    rw [hn]; exact hZb.trans (by norm_num)))
  have vq : val q = Model.roundAt fmt Z := by rw [div_val fn fq, hn]
  have eq1 : |val q - Z| ≤ U * |Z| + E := by rw [vq]; exact rerr' Z
  have hqb : |val q| ≤ 4000 := by
    have := abs_sub_abs_le_abs_sub (val q) Z
    have h1 := mul_le_mul_of_nonneg_left hZb (show 0 ≤ U by rw [hu]; positivity)
    have h2 : U * 2000 ≤ 1 := by rw [hu]; norm_num
    linarith only [this, eq1, h1, h2, hE1, hZb]
  have hR : val (-q) * val nd + val Lh = (Z - val q) * N := by
    rw [val_neg fq, hn, hLh]; ring
  have hR1 : |Z - val q| ≤ U * |Z| + E := by rw [abs_sub_comm]; exact eq1
  have hRb : |(Z - val q) * N| ≤ 2 ^ 70 := by
    rw [abs_mul, abs_of_pos hN0]
    have h1 := mul_le_mul_of_nonneg_left hZb (show 0 ≤ U by rw [hu]; positivity)
    have h2 : U * 2000 ≤ 1 := by rw [hu]; norm_num
    have h3 : |Z - val q| ≤ 2 := by linarith only [hR1, h1, h2, hE1]
    exact (mul_le_mul h3 hN2 hN0.le (by norm_num)).trans (by norm_num)
  have fr : Fin64 (ExecFloat.Binary.fma (-q) nd Lh) :=
    fma_fin (neg_fin fq) fn fh (big (by rw [hR]; exact hRb.trans (by norm_num)))
  set r := ExecFloat.Binary.fma (-q) nd Lh with hr
  have vr : val r = Model.roundAt fmt ((Z - val q) * N) := by rw [hr, fma_val fr, hR]
  -- `e2`, the rounding of the remainder, per `N`
  have e2 : |val r / N - (Z - val q)| ≤ U * (U * |Z| + E) + E := by
    have h := rerr' ((Z - val q) * N)
    rw [← vr] at h
    have h' : |val r / N - (Z - val q)| = |val r - (Z - val q) * N| / N := by
      rw [← abs_of_pos hN0, ← abs_div, abs_of_pos hN0]
      congr 1; field_simp
    rw [h', div_le_iff₀ hN0]
    refine h.trans ?_
    rw [abs_mul (Z - val q), abs_of_pos hN0]
    have h1 := mul_le_mul_of_nonneg_right hR1 hN0.le
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ U by rw [hu]; positivity)
    have h3 : E ≤ E * N := le_mul_of_one_le_right hE0.le hN1
    have e : (U * (U * |Z| + E) + E) * N = U * ((U * |Z| + E) * N) + E * N := by ring
    linarith only [h2, h3, e]
  have hLl : |val Ll / N| ≤ |Z| / 2 ^ 52 := by
    have e : |Z| = |val Lh| / N := by rw [hZ, abs_div, abs_of_pos hN0]
    rw [abs_div, abs_of_pos hN0, e, div_le_iff₀ hN0]
    refine hl.trans (le_of_eq ?_)
    field_simp
  set t := (val r + val Ll) / N with ht
  have et : t = val r / N + val Ll / N := by rw [ht, add_div]
  have htb : |t| ≤ 31 / 10 * U * |Z| + 4 * E := by
    have h1 := abs_add_le (val r / N) (val Ll / N)
    rw [← et] at h1
    have h2 := abs_sub_abs_le_abs_sub (val r / N) (Z - val q)
    have h3 : U * (U * |Z| + E) ≤ U * |Z| / 10 + E := by
      have h4 := mul_le_mul_of_nonneg_left (show U * |Z| + E ≤ |Z| / 10 + E by
        have := mul_le_mul_of_nonneg_right (show U ≤ 1 / 10 by rw [hu]; norm_num) (abs_nonneg Z)
        linarith only [this]) (show 0 ≤ U by rw [hu]; positivity)
      have h5 := mul_le_mul_of_nonneg_right (show U ≤ 1 by rw [hu]; norm_num) hE0.le
      linarith only [h4, h5]
    have hu2 : |Z| / 2 ^ 52 = 2 * U * |Z| := by rw [hu]; ring
    have h0 : 0 ≤ U * |Z| := mul_nonneg (by rw [hu]; positivity) (abs_nonneg Z)
    linarith only [h1, h2, h3, e2, hR1, hLl, hu2, h0, hE0]
  have htb1 : |t| ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hZb (show 0 ≤ 4 * U by rw [hu]; positivity)
    have h2 : 4 * U * 2000 ≤ 1 / 2 := by rw [hu]; norm_num
    linarith only [htb, h1, h2, hE1]
  have hrb : |val r + val Ll| ≤ 2 ^ 70 := by
    have e : val r + val Ll = t * N := by rw [ht]; field_simp
    rw [e, abs_mul, abs_of_pos hN0]
    exact (mul_le_mul htb1 hN2 hN0.le (by norm_num)).trans (by norm_num)
  have fs : Fin64 (r + Ll) := add_fin fr fl (big (hrb.trans (by norm_num)))
  have vs : val (r + Ll) = Model.roundAt fmt (val r + val Ll) := add_val fs
  have es : |val (r + Ll) / N - t| ≤ U * |t| + E := by
    have h := rerr' (val r + val Ll)
    rw [← vs] at h
    have h' : |val (r + Ll) / N - t| = |val (r + Ll) - (val r + val Ll)| / N := by
      rw [← abs_of_pos hN0, ← abs_div, abs_of_pos hN0]
      congr 1; rw [ht]; field_simp
    have e : |val r + val Ll| = |t| * N := by
      rw [ht, abs_div, abs_of_pos hN0]; field_simp
    rw [h', div_le_iff₀ hN0]
    refine h.trans ?_
    rw [e]
    have h3 : E ≤ E * N := le_mul_of_one_le_right hE0.le hN1
    have e' : (U * |t| + E) * N = U * (|t| * N) + E * N := by ring
    linarith only [h3, e']
  have hsb : |val (r + Ll) / N| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (r + Ll) / N) t
    have h1 := mul_le_mul_of_nonneg_left htb1 (show 0 ≤ U by rw [hu]; positivity)
    have h2 : U * 1 ≤ 1 / 2 := by rw [hu]; norm_num
    linarith only [this, es, h1, h2, htb1, hE1]
  have fl' : Fin64 l := div_fin fs fn hnd0 (big (by
    rw [hn]; exact hsb.trans (by norm_num)))
  have vl : val l = Model.roundAt fmt (val (r + Ll) / N) := by
    show val ((r + Ll) / nd) = _
    rw [div_val fn fl', hn]
  have el : |val l - val (r + Ll) / N| ≤ U * |val (r + Ll) / N| + E := by
    rw [vl]; exact rerr' _
  have hs : |val (r + Ll) / N| ≤ |t| * (1 + U) + E := by
    have := abs_sub_abs_le_abs_sub (val (r + Ll) / N) t
    have e : |t| * (1 + U) = |t| + U * |t| := by ring
    linarith only [this, es, e]
  have h0 : 0 ≤ U * |Z| := mul_nonneg (by rw [hu]; positivity) (abs_nonneg Z)
  have hut : U * |t| ≤ U * (31 / 10 * U * |Z| + 4 * E) :=
    mul_le_mul_of_nonneg_left htb (by rw [hu]; positivity)
  have hus : U * |val (r + Ll) / N| ≤ U * ((31 / 10 * U * |Z| + 4 * E) * (1 + U) + E) := by
    refine mul_le_mul_of_nonneg_left (hs.trans (add_le_add_left ?_ _)) (by rw [hu]; positivity)
    exact mul_le_mul_of_nonneg_right htb (by rw [hu]; positivity)
  have z0 := abs_nonneg Z
  refine ⟨fq, fl', eq1, ?_, ?_⟩
  · have h1 := abs_sub_abs_le_abs_sub (val l) (val (r + Ll) / N)
    have h2 : (31 / 10 * U * |Z| + 4 * E) * (1 + U) + E ≤ 5 * U * |Z| + 6 * E := by
      have h3 : U * |Z| * U ≤ U * |Z| / 4 := by
        have := mul_le_mul_of_nonneg_left (show U ≤ 1 / 4 by rw [hu]; norm_num) h0
        linarith only [this]
      have h4 := mul_le_mul_of_nonneg_left (show U ≤ 1 / 4 by rw [hu]; norm_num) hE0.le
      have e : (31 / 10 * U * |Z| + 4 * E) * (1 + U) =
          31 / 10 * (U * |Z|) + 31 / 10 * (U * |Z| * U) + 4 * E + 4 * (E * U) := by ring
      linarith only [h3, h4, e, h0, hE0]
    have h5 : U * |val (r + Ll) / N| ≤ U * (5 * U * |Z| + 6 * E + E) := by
      refine hus.trans (mul_le_mul_of_nonneg_left ?_ (by rw [hu]; positivity))
      linarith only [h2, hE0]
    have hs' := hs.trans (add_le_add_left (mul_le_mul_of_nonneg_right htb
      (show 0 ≤ 1 + U by rw [hu]; positivity)) E)
    rw [hu] at h5 hs' h2 el
    linarith only [h1, el, h5, hs', h2, hE0, z0]
  · have e : val q + val l - (val Lh + val Ll) / N =
        (val r / N - (Z - val q)) + (val (r + Ll) / N - t) + (val l - val (r + Ll) / N) := by
      rw [ht, add_div (val Lh), ← hZ, add_div (val r)]; ring
    rw [e]
    have h1 := abs_add_le (val r / N - (Z - val q) + (val (r + Ll) / N - t))
      (val l - val (r + Ll) / N)
    have h2 := abs_add_le (val r / N - (Z - val q)) (val (r + Ll) / N - t)
    have a1 := e2
    have a2 := es.trans (add_le_add_left hut E)
    have a3 := el.trans (add_le_add_left hus E)
    rw [hu] at a1 a2 a3
    linarith only [h1, h2, a1, a2, a3, hE0, z0]

/-- **`X = log2(x)/n` of the mid path**: within a `dX` whose width `w` covers, once
`|Xh| ≤ 1100`. -/
theorem rtMidX_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {Q : DdWords} (hQ : ddQOK Q = true) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x)
    {n dw : BitVec 64} (hn0 : n.toInt ≠ 0) (hdw : dw.toNat < w2p53.toNat)
    (hdv : val (ofW64 dw) = |(n.toInt : ℝ)|) :
    let X := rtMidX L Q (ow (l64AccW x)) n dw
    Fin64 X.1 ∧ Fin64 X.2.1 ∧ Fin64 X.2.2 ∧ |val X.2.1| ≤ |val X.1| / 2 ^ 52 ∧
      (|val X.1| ≤ 1100 → ∃ dX : ℝ, dX ≤ 1 / 2 ^ 80 ∧
        |val X.1 + val X.2.1 - Real.logb 2 (val x) / n.toInt| ≤ dX ∧
        Real.log 2 * dX * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 93 ≤ val X.2.2) := by
  intro X
  -- the word of `x'`
  obtain ⟨sc, hsc, hW, hy⟩ := l64AccW_eq hx hpos
  have hw63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign x hx).2.1 (by omega)
    linarith only [this, hpos]
  obtain ⟨fx', hx'lo, -, hcase⟩ := l64Pre_spec hx hpos hw63
  set x' := (l64Pre x).1 with hx'
  have hx'0 : 0 < val x' := lt_of_lt_of_le (two_zpow_pos _) hx'lo
  have hbits : ExecFloat.Binary.toNatBits x' < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign x' fx').2.1 (by omega)
    linarith only [this, hx'0]
  have hWlt : l64AccW x < 2 ^ 64 := by omega
  have hWn : (ow (l64AccW x)).toNat = l64AccW x := ow_toNat hWlt
  have hmask : (ow (l64AccW x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x' := by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hWn, hW]
    omega
  have hah : ofW64 (ow (l64AccW x) &&& 0x7fffffffffffffff#64) = x' := by
    unfold ofW64
    rw [hmask, ExecFloat.Binary.ofNatBits_toNatBits]
  obtain ⟨f1024, v1024⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  obtain ⟨f1076, v1076⟩ := of_decodes (w := w1076) (q := 1076) (by decide +kernel)
  obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at v1024 v1076 v0
  set a := if decide ((0x7fffffffffffffff#64).toNat < (ow (l64AccW x)).toNat) then d64 w1076
    else d64 w1024 with ha
  have haw : a = if sc = 1 then d64 w1076 else d64 w1024 := by
    rw [ha, hWn, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, hW]
    by_cases h : sc = 1
    · rw [ite_eq_left h, ite_eq_left]; simp only [decide_eq_true_eq]; omega
    · rw [ite_eq_right h, ite_eq_right]; simp only [decide_eq_true_eq]; omega
  have fa : Fin64 a := by
    rw [haw]; split_ifs
    · exact f1076
    · exact f1024
  have va : val a = 1024 + 52 * sc := by
    rw [haw]; split_ifs with h
    · rw [h]; refine v1076.trans ?_; norm_num
    · have : sc = 0 := by omega
      rw [this]; refine v1024.trans ?_; norm_num
  have ha' : a = d64 w1024 ∨ a = d64 w1076 := by
    rw [haw]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hal : |val (d64 0)| ≤ val x' / 2 ^ 53 := by
    have : val (d64 0) = 0 := v0
    rw [this, abs_zero]; exact div_nonneg hx'0.le (by positivity)
  have hnorm : (2 : ℝ)⁻¹ ^ 1022 ≤ val x' := by
    have e : (2 : ℝ)⁻¹ ^ 1022 = 2 ^ (-1022 : ℤ) := by
      rw [zpow_neg, inv_pow]; norm_cast
    rw [e]; exact hx'lo
  have hlg := ddLog2_spec hI htab hQ fx' f0 hnorm hal ha'
  have ey : Real.logb 2 (val x' + val (d64 0)) + 1024 - val a = Real.logb 2 (val x) := by
    have : val (d64 0) = 0 := v0
    rw [this, add_zero, va, hy]; ring
  simp only [ey] at hlg
  obtain ⟨fg1, fg2, hg21, hge⟩ := hlg
  set Lg := ddLog2 L Q x' (d64 0) a with hLg
  set y := Real.logb 2 (val x) with hydef
  have hyb : |y| ≤ 1074 := Mathri.Log2.abs_logb2_le64 hx hpos
  -- the sign of `n`
  set neg := decide ((0x7fffffffffffffff#64).toNat < n.toNat) with hneg
  set σ : ℝ := if neg then -1 else 1 with hσ
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  set N : ℝ := |(n.toInt : ℝ)| with hN
  have hnσ : (n.toInt : ℝ) = σ * N := by
    have h64 := n.isLt
    have e1 : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
    have e2 : n.toInt = if 2 * n.toNat < 2 ^ 64 then (n.toNat : ℤ) else (n.toNat : ℤ) - 2 ^ 64 :=
      BitVec.toInt_eq_toNat_cond n
    by_cases h : 2 ^ 63 - 1 < n.toNat
    · have hb : neg = true := by rw [hneg, e1]; exact decide_eq_true h
      have hlt : n.toInt < 0 := by rw [e2, ite_eq_right (by omega)]; omega
      have hr : (n.toInt : ℝ) < 0 := by exact_mod_cast hlt
      rw [hσ, hb, ite_eq_left rfl, hN, abs_of_neg hr]; ring
    · have hb : neg = false := by rw [hneg, e1]; exact decide_eq_false h
      have hlt : 0 ≤ n.toInt := by rw [e2, ite_eq_left (by omega)]; omega
      have hr : (0 : ℝ) ≤ n.toInt := by exact_mod_cast hlt
      rw [hσ, hb, hN, abs_of_nonneg hr]; simp
  have hN1 : 1 ≤ N := by
    rw [hN, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
  have hN2 : N ≤ 2 ^ 63 := by
    have h1 := BitVec.le_toInt n
    have h2 := BitVec.toInt_lt (x := n)
    rw [hN, ← Int.cast_abs]
    have : |n.toInt| ≤ 2 ^ 63 := abs_le.2 ⟨by simpa using h1, le_of_lt (by simpa using h2)⟩
    exact_mod_cast this
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN1
  -- the words
  set Lh := if neg then -Lg.1 else Lg.1 with hLhd
  set Ll := if neg then -Lg.2 else Lg.2 with hLld
  have fLh : Fin64 Lh := by rw [hLhd]; split_ifs; exacts [neg_fin fg1, fg1]
  have fLl : Fin64 Ll := by rw [hLld]; split_ifs; exacts [neg_fin fg2, fg2]
  have vLh : val Lh = σ * val Lg.1 := by
    rw [hLhd, hσ]; split_ifs
    · rw [val_neg fg1]; ring
    · ring
  have vLl : val Ll = σ * val Lg.2 := by
    rw [hLld, hσ]; split_ifs
    · rw [val_neg fg2]; ring
    · ring
  have aLh : |val Lh| = |val Lg.1| := by rw [vLh, abs_mul, hσ1, one_mul]
  have aLl : |val Ll| = |val Lg.2| := by rw [vLl, abs_mul, hσ1, one_mul]
  have hlh : |val Lh| ≤ |val Ll| + |val Lg.1 + val Lg.2| := by
    rw [aLh, aLl]
    have := abs_sub (val Lg.1 + val Lg.2) (val Lg.2)
    rw [add_sub_cancel_right] at this
    linarith only [this]
  have hll : |val Ll| ≤ |val Lh| / 2 ^ 52 := by rw [aLh, aLl]; exact hg21
  have hsum : |val Lg.1 + val Lg.2| ≤ |y| + (|y| / 2 ^ 100 + 1 / 2 ^ 94) := by
    have := abs_sub_abs_le_abs_sub (val Lg.1 + val Lg.2) y
    linarith only [this, hge]
  have hLh2 : |val Lh| ≤ 2000 := by
    have h1 : |y| / 2 ^ 100 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hyb.trans (by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 94 ≤ 1 := by norm_num
    linarith only [hlh, hll, hsum, hyb, h1, h2, abs_nonneg (val Lh)]
  have vnd : val (ofW64 dw) = N := hdv
  have fnd : Fin64 (ofW64 dw) := by
    have : dw.toNat < 0x4340000000000000 := hdw
    show ExecFloat.Binary.isFinite _ = true
    rw [fin_iff_word64, Mathri.Pow.toNatBits_ofW64]; omega
  obtain ⟨fq, fl, eq1, el, ee⟩ := rt_div fLh fLl fnd vnd hN1 hN2 hLh2 hll
  set Z := val Lh / N with hZd
  have hZb : |Z| ≤ 2 ^ 50 := by
    rw [hZd, abs_div, abs_of_pos hN0]
    exact (div_le_self (abs_nonneg _) hN1).trans (hLh2.trans (by norm_num))
  set T := d64 w2m94 / ofW64 dw with hTd
  obtain ⟨f94, v94⟩ := of_decodes (w := w2m94) (q := 1 / 2 ^ 94) (by decide +kernel)
  have v94' : val (d64 w2m94) = 1 / 2 ^ 94 := v94.trans (by push_cast; ring)
  have f94' : Fin64 (d64 w2m94) := f94
  set c : ℝ := 1 / 2 ^ 94 / N with hcd
  have hc1 : c ≤ 1 / 2 ^ 81 := by
    rw [hcd]; exact (div_le_self (by positivity) hN1).trans (by norm_num)
  have hc0 : 1 / 2 ^ 160 ≤ c := by
    rw [hcd]
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hN0 hN2)
    norm_num
  have fT : Fin64 T := div_fin f94' fnd (by rw [vnd]; exact hN0.ne') (by
    rw [v94', vnd, ← hcd, abs_of_nonneg (le_trans (by positivity) hc0)]
    exact hc1.trans (le_trans (by norm_num : (1 : ℝ) / 2 ^ 81 ≤ 1)
      (one_le_zpow₀ (by norm_num) (by norm_num))))
  have hT : |val T - c| ≤ u * c + η := by
    have hcpos : 0 ≤ c := le_trans (by positivity) hc0
    have h := roundAt_err c
    rw [abs_of_nonneg hcpos] at h
    rw [div_val fnd fT, v94', vnd, ← hcd]
    exact h
  -- `X` and its errors
  set Xr : ℝ := y / n.toInt with hXr
  have hXr' : Xr = σ * y / N := by
    have hσσ : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
    have hσ0 : σ ≠ 0 := by intro h; rw [h, mul_zero] at hσσ; exact zero_ne_one hσσ
    rw [hXr, hnσ, div_eq_div_iff (mul_ne_zero hσ0 hN0.ne') hN0.ne']
    linear_combination (-(y * N)) * hσσ
  have aXr : |Xr| = |y| / N := by rw [hXr', abs_div, abs_mul, hσ1, one_mul, abs_of_pos hN0]
  have hd : |(val Lh + val Ll) / N - Xr| ≤ |Xr| / 2 ^ 100 + c := by
    have e : (val Lh + val Ll) / N - Xr = σ * (val Lg.1 + val Lg.2 - y) / N := by
      rw [vLh, vLl, hXr']; ring
    rw [e, abs_div, abs_mul, hσ1, one_mul, abs_of_pos hN0, aXr, hcd,
      show |y| / N / 2 ^ 100 + 1 / 2 ^ 94 / N = (|y| / 2 ^ 100 + 1 / 2 ^ 94) / N by ring]
    exact div_le_div_of_nonneg_right hge hN0.le
  have hX : |val (Lh / ofW64 dw) + val ((ExecFloat.Binary.fma (-(Lh / ofW64 dw)) (ofW64 dw) Lh +
      Ll) / ofW64 dw) - Xr| ≤ |Xr| / 2 ^ 100 + c + |Z| / 2 ^ 103 + 8 * η := by
    have := abs_sub_le (val (Lh / ofW64 dw) + val ((ExecFloat.Binary.fma (-(Lh / ofW64 dw))
      (ofW64 dw) Lh + Ll) / ofW64 dw)) ((val Lh + val Ll) / N) Xr
    linarith only [this, ee, hd]
  have hXZ : |Xr| ≤ |Z| * (1 + 1 / 2 ^ 40) + 2 * c := by
    have h1 : |(val Lh + val Ll) / N| ≤ |Z| * (1 + 1 / 2 ^ 52) := by
      have e : |Z| = |val Lh| / N := by rw [hZd, abs_div, abs_of_pos hN0]
      rw [abs_div, abs_of_pos hN0, e, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hN0.le
      have := abs_add_le (val Lh) (val Ll)
      linarith only [this, hll]
    have h2 := abs_sub_abs_le_abs_sub Xr ((val Lh + val Ll) / N)
    rw [abs_sub_comm] at h2
    have h3 : |Xr| / 2 ^ 100 ≤ |Xr| / 2 ^ 60 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by norm_num)
    have z0 := abs_nonneg Z
    have hcpos : 0 ≤ c := le_trans (by positivity) hc0
    linarith only [h1, h2, h3, hd, z0, hcpos]
  have := mid_core fq fl fT hZb eq1 el hX hXZ hc0 hc1 hT
  have eX : X = (Lh / ofW64 dw + (ExecFloat.Binary.fma (-(Lh / ofW64 dw)) (ofW64 dw) Lh + Ll) /
        ofW64 dw,
      (ExecFloat.Binary.fma (-(Lh / ofW64 dw)) (ofW64 dw) Lh + Ll) / ofW64 dw -
        (Lh / ofW64 dw + (ExecFloat.Binary.fma (-(Lh / ofW64 dw)) (ofW64 dw) Lh + Ll) /
          ofW64 dw - Lh / ofW64 dw),
      ExecFloat.Binary.fma (absF (Lh / ofW64 dw + (ExecFloat.Binary.fma (-(Lh / ofW64 dw))
          (ofW64 dw) Lh + Ll) / ofW64 dw)) (d64 w2m98) T * d64 wLn2u + d64 w2m93) := by
    show rtMidX L Q (ow (l64AccW x)) n dw = _
    unfold rtMidX
    simp only [← ha, ← hneg, hah, ← hLg, ← hLhd, ← hLld, hTd]
  rw [eX]
  exact this

private theorem rpow_logb_div {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (2 : ℝ) ^ (Real.logb 2 x / y) = x ^ (1 / y) := by
  rw [show Real.logb 2 x / y = Real.logb 2 x * (1 / y) by ring,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx]

/-- **`rootn_mid` is correctly rounded** where it decides, on the accurate path's `W` for `x`. -/
theorem rtMid_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n dw : BitVec 64}
    (hn0 : n.toInt ≠ 0) (hdw : dw.toNat < w2p53.toNat → val (ofW64 dw) = |(n.toInt : ℝ)|)
    (hne : rtMidW L E Q (ow (l64AccW x)) n dw ≠ wUnd) :
    RN64 (ofW64 (rtMidW L E Q (ow (l64AccW x)) n dw)) (val x ^ ((1 : ℝ) / n.toInt)) := by
  unfold rtMidW at hne ⊢
  by_cases hc : dw.toNat < w2p53.toNat
  case neg => rw [ite_eq_right (by simpa using hc)] at hne; exact absurd rfl hne
  case pos =>
    rw [ite_eq_left (by simpa using hc)] at hne ⊢
    obtain ⟨f1, f2, f3, h21, hb⟩ := rtMidX_spec hI htab hQ hx hpos hn0 hc (hdw hc)
    set X := rtMidX L Q (ow (l64AccW x)) n dw
    dsimp only at hne ⊢
    have hr : |val X.1| ≤ 1100 := by
      suffices h : -1021 < val X.1 ∧ val X.1 < 1022 by
        rw [abs_le]; constructor <;> linarith only [h.1, h.2]
      refine ddRound_range f1 ?_
      by_contra h
      unfold ddRoundW at hne
      rw [ite_eq_right h] at hne
      exact hne rfl
    obtain ⟨dX, hdX, hXe, hw⟩ := hb hr
    have h := ddRound_spec hE hQ f1 f2 f3 h21 hdX hXe hw hne
    rwa [rpow_logb_div hpos] at h

/-- **`rootn_mid_in` encloses** where it decides. -/
theorem rtMidIn_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n dw : BitVec 64}
    (hn0 : n.toInt ≠ 0) (hdw : dw.toNat < w2p53.toNat → val (ofW64 dw) = |(n.toInt : ℝ)|)
    (hne : rtMidInW L E Q (ow (l64AccW x)) n dw ≠ wUnd) :
    (rtMidInW L E Q (ow (l64AccW x)) n dw).toNat < 2 ^ 63 ∧
      Mathri.F64.InN64 (rtMidInW L E Q (ow (l64AccW x)) n dw).toNat
        (val x ^ ((1 : ℝ) / n.toInt)) := by
  unfold rtMidInW at hne ⊢
  by_cases hc : dw.toNat < w2p53.toNat
  case neg => rw [ite_eq_right (by simpa using hc)] at hne; exact absurd rfl hne
  case pos =>
    rw [ite_eq_left (by simpa using hc)] at hne ⊢
    obtain ⟨f1, f2, f3, h21, hb⟩ := rtMidX_spec hI htab hQ hx hpos hn0 hc (hdw hc)
    set X := rtMidX L Q (ow (l64AccW x)) n dw
    dsimp only at hne ⊢
    have hr : |val X.1| ≤ 1100 := by
      suffices h : -1021 < val X.1 ∧ val X.1 < 1022 by
        rw [abs_le]; constructor <;> linarith only [h.1, h.2]
      refine ddRound_range f1 ?_
      by_contra h
      unfold ddRoundInW at hne
      rw [ite_eq_right h] at hne
      exact hne rfl
    obtain ⟨dX, hdX, hXe, hw⟩ := hb hr
    have h := ddRoundIn_spec hE hQ f1 f2 f3 h21 hdX hXe hw hne
    rwa [rpow_logb_div hpos] at h

end Mathri.Rootn
