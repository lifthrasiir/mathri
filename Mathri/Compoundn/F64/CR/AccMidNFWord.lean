/-
**The words of `compoundn`'s FMA-free mid path** (`Mathri.Compoundn.AccMidNF`):
`Mathri.Compoundn.AccMidWord`'s statements for `cnMidXN`, `cnMidWN`, `cnMidInWN`. The proofs are
`AccMidWord`'s with `Mathri.Log2.ddLog2N_spec`, `ddRoundN_spec`, `ddRoundInN_spec`, the product's
error by `dkP` (`Mathri.F64.ddMulN_spec`), exact for the integer factor `n` however small `Lh`
(`dkP_int`), `pl2` rounded once more, and the width's product rounded once more
(`Mathri.Rootn.mid_coreN`).
-/
module

public import Mathri.Compoundn.F64.CR.AccMidNF
public import Mathri.Compoundn.F64.CR.AccMidWord
import all Mathri.Compoundn.F64.CR.AccMidWord
import Mathri.Compoundn.F64.CR.AccMidNFMul
import Mathri.F64.Dd.Mul
import Mathri.Rootn.F64.CR.AccMidNFErr
import Mathri.Log2.F64.Spec
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.Pow.F64.P0.Spec
import Mathri.Log2.F64.Dd.NoFma.Spec
import Mathri.Exp2.F64.Dd.NoFma.Spec

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Pow Mathri.Rootn Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words L64Inst w1024 w1076 l2TabOKG DdWords ddLog2N ddLog2N_spec ddQOK)
open Mathri.Exp2 (E64Words E64Inst absF ddRoundInN_spec ddRoundInWN ddRoundN_spec ddRoundWN
  ddRound_range wDd1022)
open Mathri.Log1p (log1pT)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- **`X = n·log2(1 + x)` of the FMA-free mid path**: `cnMidX_spec` for `cnMidXN`. -/
theorem cnMidXN_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {Q : DdWords} (hQ : ddQOK Q = true) {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    {n : BitVec 64} (hn0 : n.toInt ≠ 0) (hc : (cnN n).toNat < 2 ^ 13) :
    let X := cnMidXN L Q (word64 (log1pT x).1) (word64 (log1pT x).2) n
    Fin64 X.1 ∧ Fin64 X.2.1 ∧ Fin64 X.2.2 ∧ |val X.2.1| ≤ |val X.1| / 2 ^ 52 ∧
      (|val X.1| ≤ 1100 → ∃ dX : ℝ, dX ≤ 1 / 2 ^ 80 ∧
        |val X.1 + val X.2.1 - n.toInt * Real.logb 2 (1 + val x)| ≤ dX ∧
        Real.log 2 * dX * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 93 ≤ val X.2.2) := by
  intro X
  obtain ⟨fX, fT, hsum, hX54, hT53⟩ := cn_xt hx h1
  set Xw := (log1pT x).1 with hXw
  set Tw := (log1pT x).2 with hTw
  obtain ⟨f1024, v1024⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  push_cast at v1024
  have hXpos : 0 < val Xw := lt_of_lt_of_le (by positivity) hX54
  have hnorm : (2 : ℝ)⁻¹ ^ 1022 ≤ val Xw := by
    have e : (2 : ℝ)⁻¹ ^ 1022 = 2 ^ (-1022 : ℤ) := by
      rw [zpow_neg, inv_pow]; norm_cast
    rw [e]
    refine le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show (-1022 : ℤ) ≤ -54 by norm_num)) ?_) hX54
    norm_num
  have hlg := ddLog2N_spec hI htab hQ fX fT hnorm hT53 (Or.inl rfl : d64 w1024 = d64 w1024 ∨
    d64 w1024 = d64 w1076)
  have ey : Real.logb 2 (val Xw + val Tw) + 1024 - val (d64 w1024) =
      Real.logb 2 (1 + val x) := by
    have : val (d64 w1024) = 1024 := v1024
    rw [hsum, this]; ring
  simp only [ey] at hlg
  obtain ⟨fg1, fg2, hg21, hge⟩ := hlg
  set Lg := ddLog2N L Q Xw Tw (d64 w1024) with hLg
  set y := Real.logb 2 (1 + val x) with hydef
  have hx1 : 1 / 2 ^ 55 ≤ 1 + val x := by
    have h54 : |val Tw| ≤ val Xw / 2 ^ 53 := hT53
    have := (abs_le.1 h54).1
    linarith only [this, hsum, hX54, hXpos]
  have hyb : |y| ≤ 1100 := by
    have hpos : 0 < 1 + val x := lt_of_lt_of_le (by positivity) hx1
    have hup : 1 + val x ≤ 2 ^ (1025 : ℕ) := by
      have h2 := Mathri.Log2.abs_logb2_le64 hx
      have hxle : val x ≤ 2 ^ (1024 : ℕ) := by
        have := (word_cmp hx (c := 2047 * 2 ^ 52) (by norm_num)).1 (sp64_fin_lt hx)
        have e : wordAbs (2047 * 2 ^ 52) = 2 ^ (1024 : ℤ) := by unfold wordAbs; norm_num
        rw [e] at this
        exact (le_abs_self _).trans (this.le.trans (by norm_num))
      have : (1 : ℝ) ≤ 2 ^ (1024 : ℕ) := one_le_pow₀ (by norm_num)
      have e : (2 : ℝ) ^ (1025 : ℕ) = 2 ^ (1024 : ℕ) + 2 ^ (1024 : ℕ) := by
        rw [pow_succ]; ring
      linarith only [hxle, this, e]
    rw [abs_le]
    constructor
    · have h3 : Real.logb 2 ((2 : ℝ) ^ (-55 : ℤ)) ≤ y := by
        refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
        refine le_trans ?_ hx1
        norm_num
      rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)] at h3
      push_cast at h3
      linarith only [h3]
    · have h3 : y ≤ Real.logb 2 ((2 : ℝ) ^ (1025 : ℕ)) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hup
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h3
      push_cast at h3
      linarith only [h3]
  -- `ns = ±N`
  have hN := cnN_toNat n
  set N : ℝ := ((cnN n).toNat : ℝ) with hNd
  have hNabs : N = |(n.toInt : ℝ)| := by
    rw [hNd, ← Int.cast_abs, ← hN, Int.cast_natCast]
  have hN1 : 1 ≤ N := by
    rw [hNabs, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
  have hN2 : N ≤ 2 ^ 13 := by rw [hNd]; exact_mod_cast hc.le
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN1
  obtain ⟨fnd, vnd⟩ := cvt64_spec (cnN n)
  have htoI : (cnN n).toInt = (cnN n).toNat := by
    rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
  set nd := cvt64F (cnN n) with hndd
  have vnd' : val nd = N := by
    rw [vnd, htoI, hNd]
    refine roundAt_of_onGrid ?_
    have := onGrid_of_int ((cnN n).toNat : ℤ) 0 (by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast lt_trans hc (by norm_num)) (by norm_num)
    simpa using this
  set neg := decide ((0x7fffffffffffffff#64).toNat < n.toNat) with hneg
  set σ : ℝ := if neg then -1 else 1 with hσ
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  have hnσ : (n.toInt : ℝ) = σ * N := by
    have h64 := n.isLt
    have e1 : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
    have e2 : n.toInt = if 2 * n.toNat < 2 ^ 64 then (n.toNat : ℤ) else (n.toNat : ℤ) - 2 ^ 64 :=
      BitVec.toInt_eq_toNat_cond n
    by_cases h : 2 ^ 63 - 1 < n.toNat
    · have hb : neg = true := by rw [hneg, e1]; exact decide_eq_true h
      have hlt : n.toInt < 0 := by rw [e2, ite_eq_right (by omega)]; omega
      have hr : (n.toInt : ℝ) < 0 := by exact_mod_cast hlt
      rw [hσ, hb, ite_eq_left rfl, hNabs, abs_of_neg hr]; ring
    · have hb : neg = false := by rw [hneg, e1]; exact decide_eq_false h
      have hlt : 0 ≤ n.toInt := by rw [e2, ite_eq_left (by omega)]; omega
      have hr : (0 : ℝ) ≤ n.toInt := by exact_mod_cast hlt
      rw [hσ, hb, hNabs, abs_of_nonneg hr]; simp
  set ns := if neg then -nd else nd with hns
  have fns : Fin64 ns := by rw [hns]; split_ifs; exacts [neg_fin fnd, fnd]
  have vns : val ns = σ * N := by
    rw [hns, hσ]; split_ifs
    · rw [val_neg fnd, vnd']; ring
    · rw [vnd']; ring
  have ans : |val ns| = N := by rw [vns, abs_mul, hσ1, one_mul, abs_of_pos hN0]
  have hlh : |val Lg.1| ≤ |val Lg.2| + |val Lg.1 + val Lg.2| := by
    have := abs_sub (val Lg.1 + val Lg.2) (val Lg.2)
    rw [add_sub_cancel_right] at this
    linarith only [this]
  have hsm : |val Lg.1 + val Lg.2| ≤ |y| + (|y| / 2 ^ 100 + 1 / 2 ^ 94) := by
    have := abs_sub_abs_le_abs_sub (val Lg.1 + val Lg.2) y
    linarith only [this, hge]
  have hLh2 : |val Lg.1| ≤ 2000 := by
    have h2 : |y| / 2 ^ 100 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hyb.trans (by norm_num)
    have h3 : (1 : ℝ) / 2 ^ 94 ≤ 1 := by norm_num
    linarith only [hlh, hg21, hsm, hyb, h2, h3, abs_nonneg (val Lg.1)]
  have hk : val ns = n.toInt := by rw [vns, hnσ]
  have hk13 : |n.toInt| ≤ 2 ^ 13 := by
    rw [← hN]; exact_mod_cast hc.le
  obtain ⟨fq, fl, eq1, el, ee⟩ := ddMulN_spec fg1 fg2 fns (fun hb =>
    (dkP_int fns fg1 hk hn0 hk13 hb).2) ans hN2 hLh2 hg21
  set Z := val ns * val Lg.1 with hZd
  have aZ : |Z| = N * |val Lg.1| := by rw [hZd, abs_mul, ans]
  have hZb : |Z| ≤ 2 ^ 50 := by
    rw [aZ]
    exact (mul_le_mul hN2 hLh2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  set T := d64 w2m94 * nd with hTd
  obtain ⟨f94, v94⟩ := of_decodes (w := w2m94) (q := 1 / 2 ^ 94) (by decide +kernel)
  have v94' : val (d64 w2m94) = 1 / 2 ^ 94 := v94.trans (by push_cast; ring)
  have f94' : Fin64 (d64 w2m94) := f94
  set c : ℝ := N / 2 ^ 94 with hcd
  have hc1 : c ≤ 1 / 2 ^ 81 := by
    rw [hcd]; exact (div_le_div_of_nonneg_right hN2 (by positivity)).trans (by norm_num)
  have hc0 : 1 / 2 ^ 160 ≤ c := by
    rw [hcd]
    refine le_trans ?_ (div_le_div_of_nonneg_right hN1 (by positivity))
    norm_num
  have hprod : val (d64 w2m94) * val nd = c := by rw [v94', vnd', hcd]; ring
  have hcpos : 0 ≤ c := le_trans (by positivity) hc0
  have fTm : Fin64 T := mul_fin f94' fnd (by
    rw [hprod, abs_of_nonneg hcpos]; exact hc1.trans (le_trans (by norm_num : (1 : ℝ) / 2 ^ 81 ≤ 1)
      (one_le_zpow₀ (by norm_num) (by norm_num))))
  have hT : |val T - c| ≤ u * c + η := by
    have h := roundAt_err c
    rw [abs_of_nonneg hcpos] at h
    rw [mul_val fTm, hprod]
    exact h
  -- `X` and its errors
  set Xr : ℝ := n.toInt * y with hXr
  have aXr : |Xr| = N * |y| := by rw [hXr, abs_mul, hNabs]
  have hd : |val ns * (val Lg.1 + val Lg.2) - Xr| ≤ |Xr| / 2 ^ 100 + c := by
    have e : val ns * (val Lg.1 + val Lg.2) - Xr = σ * N * (val Lg.1 + val Lg.2 - y) := by
      rw [vns, hXr, hnσ]; ring
    have e' : |Xr| / 2 ^ 100 + c = N * (|y| / 2 ^ 100 + 1 / 2 ^ 94) := by
      rw [aXr, hcd]; ring
    rw [e, e', abs_mul, abs_mul, hσ1, one_mul, abs_of_pos hN0]
    exact mul_le_mul_of_nonneg_left hge hN0.le
  obtain ⟨pl2, hpl2⟩ : ∃ p : Binary64, p = ns * Lg.2 + dkP ns Lg.1 (ns * Lg.1) := ⟨_, rfl⟩
  rw [← hpl2] at fl el ee
  have hX : |val (ns * Lg.1) + val pl2 - Xr| ≤ |Xr| / 2 ^ 100 + c + |Z| / 2 ^ 103 + 8 * η := by
    have := abs_sub_le (val (ns * Lg.1) + val pl2) (val ns * (val Lg.1 + val Lg.2)) Xr
    linarith only [this, ee, hd]
  have hXZ : |Xr| ≤ |Z| * (1 + 1 / 2 ^ 40) + 2 * c := by
    have h2 : |val ns * (val Lg.1 + val Lg.2)| ≤ |Z| * (1 + 1 / 2 ^ 52) := by
      rw [abs_mul, ans, aZ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hN0.le
      have := abs_add_le (val Lg.1) (val Lg.2)
      linarith only [this, hg21]
    have h3 := abs_sub_abs_le_abs_sub Xr (val ns * (val Lg.1 + val Lg.2))
    rw [abs_sub_comm] at h3
    have h4 : |Xr| / 2 ^ 100 ≤ |Xr| / 2 ^ 60 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by norm_num)
    have z0 := abs_nonneg Z
    linarith only [h2, h3, h4, hd, z0, hcpos]
  have := mid_coreN fq fl fTm hZb eq1 el hX hXZ hc0 hc1 hT
  have eX : X = (ns * Lg.1 + pl2, pl2 - (ns * Lg.1 + pl2 - ns * Lg.1),
      (absF (ns * Lg.1 + pl2) * d64 w2m98 + T) * d64 wLn2u + d64 w2m93) := by
    show cnMidXN L Q (word64 Xw) (word64 Tw) n = _
    unfold cnMidXN
    simp only [ofW64_word64, ← hLg, ← hndd, ← hneg, ← hns, hTd, ← hpl2]
  rw [eX]
  exact this

/-- **`compoundn_mid` without FMA is correctly rounded** where it decides, and its word is below
`2^63`. -/
theorem cnMidN_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) {n : BitVec 64}
    (hn0 : n.toInt ≠ 0)
    (hne : cnMidWN L E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n ≠ wUnd) :
    RN64 (ofW64 (cnMidWN L E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n))
        ((1 + val x) ^ n.toInt) ∧
      (cnMidWN L E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n).toNat < 2 ^ 63 := by
  unfold cnMidWN at hne ⊢
  have e13 : (0x2000#64).toNat = 2 ^ 13 := rfl
  by_cases hc : (cnN n).toNat < 2 ^ 13
  case neg => rw [ite_eq_right (by rw [e13]; simpa using hc)] at hne; exact absurd rfl hne
  case pos =>
    rw [ite_eq_left (by rw [e13]; simpa using hc)] at hne ⊢
    obtain ⟨f1, f2, f3, h21, hb⟩ := cnMidXN_spec hI htab hQ hx h1 hn0 hc
    set X := cnMidXN L Q (word64 (log1pT x).1) (word64 (log1pT x).2) n
    dsimp only at hne ⊢
    have hr : -1021 < val X.1 ∧ val X.1 < 1022 := by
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
    have hr' : |val X.1| ≤ 1100 := by
      rw [abs_le]; constructor <;> linarith only [hr.1, hr.2]
    obtain ⟨dX, hdX, hXe, hw⟩ := hb hr'
    have h := ddRoundN_spec hE hQ f1 f2 f3 h21 hdX hXe hw hne
    have h1x : 0 < 1 + val x := by linarith only [h1]
    rw [two_rpow_zpow h1x] at h
    refine ⟨h, ?_⟩
    have hXr : -1022 ≤ n.toInt * Real.logb 2 (1 + val x) ∧
        n.toInt * Real.logb 2 (1 + val x) ≤ 1023 := by
      have h2 := (abs_le.1 (hXe.trans hdX))
      have h3 : |val X.2.1| ≤ 1100 / 2 ^ 52 :=
        h21.trans (div_le_div_of_nonneg_right hr' (by positivity))
      have h4 := abs_le.1 h3
      have h5 : (1100 : ℝ) / 2 ^ 52 + 1 / 2 ^ 80 ≤ 1 / 2 := by norm_num
      constructor <;> linarith only [h2.1, h2.2, h4.1, h4.2, h5, hr.1, hr.2]
    rw [← two_rpow_zpow h1x] at h
    refine rn_pos_word h ?_ ?_
    · rw [← Real.rpow_intCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; exact hXr.1
    · rw [← Real.rpow_intCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; exact hXr.2

/-- **`compoundn_mid_in` without FMA encloses** where it decides. -/
theorem cnMidInN_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) {n : BitVec 64}
    (hn0 : n.toInt ≠ 0)
    (hne : cnMidInWN L E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n ≠ wUnd) :
    (cnMidInWN L E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n).toNat < 2 ^ 63 ∧
      InN64 (cnMidInWN L E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n).toNat
        ((1 + val x) ^ n.toInt) := by
  unfold cnMidInWN at hne ⊢
  have e13 : (0x2000#64).toNat = 2 ^ 13 := rfl
  by_cases hc : (cnN n).toNat < 2 ^ 13
  case neg => rw [ite_eq_right (by rw [e13]; simpa using hc)] at hne; exact absurd rfl hne
  case pos =>
    rw [ite_eq_left (by rw [e13]; simpa using hc)] at hne ⊢
    obtain ⟨f1, f2, f3, h21, hb⟩ := cnMidXN_spec hI htab hQ hx h1 hn0 hc
    set X := cnMidXN L Q (word64 (log1pT x).1) (word64 (log1pT x).2) n
    dsimp only at hne ⊢
    have hr : -1021 < val X.1 ∧ val X.1 < 1022 := by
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
    have hr' : |val X.1| ≤ 1100 := by
      rw [abs_le]; constructor <;> linarith only [hr.1, hr.2]
    obtain ⟨dX, hdX, hXe, hw⟩ := hb hr'
    have h := ddRoundInN_spec hE hQ f1 f2 f3 h21 hdX hXe hw hne
    have h1x : 0 < 1 + val x := by linarith only [h1]
    rwa [two_rpow_zpow h1x] at h

end Mathri.Compoundn
