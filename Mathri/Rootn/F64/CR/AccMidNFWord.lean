/-
**The words of `rootn`'s FMA-free mid path** (`Mathri.Rootn.AccMidNF`): `Mathri.Rootn.AccMidWord`'s
statements for `rtMidXN`, `rtMidWN`, `rtMidInWN`. The proofs are `AccMidWord`'s with
`Mathri.Log2.ddLog2N_spec`, `ddRoundN_spec`, `ddRoundInN_spec`, the remainder by `dkP`
(`(Lh - RN(qh·|n|)) - dkP(…)` equals `fma(-qh, |n|, Lh)` in value) and the width's product
rounded once more (`Mathri.Rootn.mid_coreN`). At `x = 1` the remainder's head `Lh` is zero
(`ddLog2N_zero`); elsewhere `|Lh| ≥ 2^-60`, within `resN_specS`.
-/
module

public import Mathri.Rootn.F64.CR.AccMidNF
public import Mathri.Rootn.F64.CR.AccMidWord
import Mathri.Rootn.F64.CR.AccMidNFErr
import Mathri.Rootn.F64.CR.AccMidNFZero
import Mathri.Log2.F64.Spec
import Mathri.Log2.F64.Red
import Mathri.F64.EFT
import Mathri.Pow.F64.P0.Spec
import Mathri.Log2.F64.Dd.NoFma.Spec
import Mathri.Exp2.F64.Dd.NoFma.Spec

@[expose] public section

namespace Mathri.Rootn

open Mathri.Pow Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Log2 (L64Words L64Inst l64AccW l64AccW_eq l64Pre l64Pre_spec w1024 w1076 l2TabOKG
  DdWords ddLog2N ddLog2N_spec ddQOK)
open Mathri.Exp2 (E64Words E64Inst absF ddRoundInN_spec ddRoundInWN ddRoundN_spec ddRoundWN
  ddRound_range wDd1022)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

private theorem rpow_logb_div {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (2 : ℝ) ^ (Real.logb 2 x / y) = x ^ (1 / y) := by
  rw [show Real.logb 2 x / y = Real.logb 2 x * (1 / y) by ring,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx]

/-- **`X = log2(x)/n` of the FMA-free mid path**: `rtMidX_spec` for `rtMidXN`. -/
theorem rtMidXN_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {Q : DdWords} (hQ : ddQOK Q = true) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x)
    {n dw : BitVec 64} (hn0 : n.toInt ≠ 0) (hdw : dw.toNat < w2p53.toNat)
    (hdv : val (ofW64 dw) = |(n.toInt : ℝ)|) :
    let X := rtMidXN L Q (ow (l64AccW x)) n dw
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
  have hlg := ddLog2N_spec hI htab hQ fx' f0 hnorm hal ha'
  have ey : Real.logb 2 (val x' + val (d64 0)) + 1024 - val a = Real.logb 2 (val x) := by
    have : val (d64 0) = 0 := v0
    rw [this, add_zero, va, hy]; ring
  simp only [ey] at hlg
  obtain ⟨fg1, fg2, hg21, hge⟩ := hlg
  set Lg := ddLog2N L Q x' (d64 0) a with hLg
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
  have hLh0 : val Lh = 0 ∨ 1 / 2 ^ 60 ≤ |val Lh| := by
    by_cases h1 : val x = 1
    · left
      have y0 : y = 0 := by rw [hydef, h1, Real.logb_one]
      have hn' : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x' := by
        rw [show (2 : ℝ) ^ (-1022 : ℤ) = 2⁻¹ ^ 1022 by norm_num]; exact hnorm
      have h0 := ddLog2N_zero htab hQ fx' hn' ha' (by
        have v00 : val (d64 0) = 0 := v0
        rw [v00, add_zero] at ey
        rw [ey, y0])
      rw [vLh, hLg, h0, mul_zero]
    · right
      have h2 := abs_logb2_ne_one hx hpos h1
      rw [← hydef] at h2
      have h3 := abs_sub_abs_le_abs_sub y (val Lg.1 + val Lg.2)
      rw [abs_sub_comm] at h3
      have h4 := abs_add_le (val Lg.1) (val Lg.2)
      have h5 : |y| / 2 ^ 100 ≤ |y| / 4 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)
      have h6 : |val Lg.2| ≤ |val Lg.1| :=
        hg21.trans (div_le_self (abs_nonneg _) (by norm_num))
      rw [aLh]
      linarith only [h2, h3, h4, h5, h6, hge]
  obtain ⟨fr, vr⟩ := rem_spec fLh fnd vnd hN1 hN2 hLh2 hLh0
  set rem := (Lh - Lh / ofW64 dw * ofW64 dw) -
    dkP (Lh / ofW64 dw) (ofW64 dw) (Lh / ofW64 dw * ofW64 dw) with hrem
  obtain ⟨fq, fl, eq1, el, ee⟩ := rt_divN fLh fLl fnd vnd hN1 hN2 hLh2 hll fr vr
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
  have hX : |val (Lh / ofW64 dw) + val ((rem +
      Ll) / ofW64 dw) - Xr| ≤ |Xr| / 2 ^ 100 + c + |Z| / 2 ^ 103 + 8 * η := by
    have := abs_sub_le (val (Lh / ofW64 dw) + val ((rem + Ll) / ofW64 dw)) ((val Lh + val Ll) /
      N) Xr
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
  have := mid_coreN fq fl fT hZb eq1 el hX hXZ hc0 hc1 hT
  have eX : X = (Lh / ofW64 dw + (rem + Ll) / ofW64 dw,
      (rem + Ll) / ofW64 dw - (Lh / ofW64 dw + (rem + Ll) / ofW64 dw - Lh / ofW64 dw),
      (absF (Lh / ofW64 dw + (rem + Ll) / ofW64 dw) * d64 w2m98 + T) * d64 wLn2u +
        d64 w2m93) := by
    show rtMidXN L Q (ow (l64AccW x)) n dw = _
    unfold rtMidXN
    simp only [← ha, ← hneg, hah, ← hLg, ← hLhd, ← hLld, hTd, ← hrem]
  rw [eX]
  exact this

/-- **`rootn_mid` without FMA is correctly rounded** where it decides. -/
theorem rtMidN_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n dw : BitVec 64}
    (hn0 : n.toInt ≠ 0) (hdw : dw.toNat < w2p53.toNat → val (ofW64 dw) = |(n.toInt : ℝ)|)
    (hne : rtMidWN L E Q (ow (l64AccW x)) n dw ≠ wUnd) :
    RN64 (ofW64 (rtMidWN L E Q (ow (l64AccW x)) n dw)) (val x ^ ((1 : ℝ) / n.toInt)) := by
  unfold rtMidWN at hne ⊢
  by_cases hc : dw.toNat < w2p53.toNat
  case neg => rw [ite_eq_right (by simpa using hc)] at hne; exact absurd rfl hne
  case pos =>
    rw [ite_eq_left (by simpa using hc)] at hne ⊢
    obtain ⟨f1, f2, f3, h21, hb⟩ := rtMidXN_spec hI htab hQ hx hpos hn0 hc (hdw hc)
    set X := rtMidXN L Q (ow (l64AccW x)) n dw
    dsimp only at hne ⊢
    have hr : |val X.1| ≤ 1100 := by
      suffices h : -1021 < val X.1 ∧ val X.1 < 1022 by
        rw [abs_le]; constructor <;> linarith only [h.1, h.2]
      unfold ddRoundWN at hne
      by_cases h1 : d64 wM1021 < X.1
      case neg =>
        simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hne
        exact absurd rfl hne
      by_cases h2 : X.1 < d64 wDd1022
      case neg =>
        simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hne
        exact absurd rfl hne
      exact ddRound_range f1 (by simp only [h1, h2, decide_true, Bool.and_self])
    obtain ⟨dX, hdX, hXe, hw⟩ := hb hr
    have h := ddRoundN_spec hE hQ f1 f2 f3 h21 hdX hXe hw hne
    rwa [rpow_logb_div hpos] at h

/-- **`rootn_mid_in` without FMA encloses** where it decides. -/
theorem rtMidInN_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n dw : BitVec 64}
    (hn0 : n.toInt ≠ 0) (hdw : dw.toNat < w2p53.toNat → val (ofW64 dw) = |(n.toInt : ℝ)|)
    (hne : rtMidInWN L E Q (ow (l64AccW x)) n dw ≠ wUnd) :
    (rtMidInWN L E Q (ow (l64AccW x)) n dw).toNat < 2 ^ 63 ∧
      Mathri.F64.InN64 (rtMidInWN L E Q (ow (l64AccW x)) n dw).toNat
        (val x ^ ((1 : ℝ) / n.toInt)) := by
  unfold rtMidInWN at hne ⊢
  by_cases hc : dw.toNat < w2p53.toNat
  case neg => rw [ite_eq_right (by simpa using hc)] at hne; exact absurd rfl hne
  case pos =>
    rw [ite_eq_left (by simpa using hc)] at hne ⊢
    obtain ⟨f1, f2, f3, h21, hb⟩ := rtMidXN_spec hI htab hQ hx hpos hn0 hc (hdw hc)
    set X := rtMidXN L Q (ow (l64AccW x)) n dw
    dsimp only at hne ⊢
    have hr : |val X.1| ≤ 1100 := by
      suffices h : -1021 < val X.1 ∧ val X.1 < 1022 by
        rw [abs_le]; constructor <;> linarith only [h.1, h.2]
      unfold ddRoundInWN at hne
      by_cases h1 : d64 wM1021 < X.1
      case neg =>
        simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hne
        exact absurd rfl hne
      by_cases h2 : X.1 < d64 wDd1022
      case neg =>
        simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hne
        exact absurd rfl hne
      exact ddRound_range f1 (by simp only [h1, h2, decide_true, Bool.and_self])
    obtain ⟨dX, hdX, hXe, hw⟩ := hb hr
    have h := ddRoundInN_spec hE hQ f1 f2 f3 h21 hdX hXe hw hne
    rwa [rpow_logb_div hpos] at h

end Mathri.Rootn
