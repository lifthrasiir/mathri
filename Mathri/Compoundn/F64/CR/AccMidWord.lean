/-
**The words of `compoundn`'s double-double mid path** (`Mathri.Compoundn.AccMid`): where it
decides, `cnMidW` is `RN((1 + x)^n)` (`cnMid_spec`) and `cnMidInW` encloses it (`cnMidIn_spec`),
and `cnMidW`'s word is below `2^63` (`cnMid_lt`), as the core's branch on the top bit needs.

`cnMidX_spec` bounds the last steps: `log1pT`'s exact sum, `ddLog2`'s error
(`Mathri.Log2.ddLog2_spec`), the double-double product by `n`
(`Mathri.F64.ddMul_spec`), and the Fast2Sum and width
(`Mathri.Rootn.mid_core`); `Mathri.Exp2.ddRound_spec` does the rest.
-/
module

public import Mathri.Compoundn.F64.CR.AccMid
public import Mathri.Log2.F64.CR.AccSpec
import Mathri.Compoundn.F64.CR.Mid
import Mathri.F64.Dd.Mul
import Mathri.Compoundn.F64.Shell
import Mathri.Log2p1.F64.Shell
import Mathri.Log1p.F64.P0.Red
import Mathri.Log2.F64.Spec
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Word
import Mathri.Pow.F64.P0.Spec
import Mathri.Log2.F64.Dd.Spec

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Pow Mathri.Rootn Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words L64Inst w1024 w1076 l2TabOKG DdWords ddLog2 ddLog2_spec ddQOK)
open Mathri.Exp2 (E64Words E64Inst absF ddRoundInW ddRoundIn_spec ddRoundW ddRound_range
  ddRound_spec)
open Mathri.Log1p (log1pT)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- `X + T = 1 + x` with `X` positive normal and `|T| ≤ X·2^-53`. -/
private theorem cn_xt {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) :
    Fin64 (log1pT x).1 ∧ Fin64 (log1pT x).2 ∧ val (log1pT x).1 + val (log1pT x).2 = 1 + val x ∧
      1 / 2 ^ 54 ≤ val (log1pT x).1 ∧ |val (log1pT x).2| ≤ val (log1pT x).1 / 2 ^ 53 := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  by_cases hq : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fd0000000000000
  · have ha : |val x| < 1 / 4 := by
      have := (word_cmp hx (c := 0x3fd0000000000000) (by norm_num)).1 hq
      have e : wordAbs 0x3fd0000000000000 = 1 / 4 := by unfold wordAbs; norm_num
      rwa [e] at this
    obtain ⟨a1, a2⟩ := abs_lt.1 ha
    have f1' : Fin64 (d64 wOne64) := f1
    have v1' : val (d64 wOne64) = 1 := v1
    have h1f : |val (d64 wOne64)| ≤ 2 ^ 60 := by rw [v1', abs_one]; norm_num
    have h2f : |val x| ≤ 2 ^ 60 := ha.le.trans (by norm_num)
    have h3f : |val x| ≤ |val (d64 wOne64)| / 4 := by rw [v1', abs_one]; exact ha.le
    obtain ⟨fX, fT, hs, hT⟩ := mid_f2s f1' hx h1f h2f (Or.inl h3f)
    have e : log1pT x = (d64 wOne64 + x, x - (d64 wOne64 + x - d64 wOne64)) := by
      unfold log1pT
      dsimp only
      rw [sp64_absW]
      have c1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by omega
      have c2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4340000000000000 := by omega
      rw [ite_eq_left c1, ite_eq_left c1, ite_eq_left c2, ite_eq_left c2]
    rw [e]
    dsimp only
    have vX : val (d64 wOne64 + x) = Model.roundAt fmt (1 + val x) := by rw [add_val fX, v1']
    have h34 : (1 : ℝ) / 2 ≤ val (d64 wOne64 + x) := by
      rw [vX]
      have g : OnGrid ((1 : ℝ) / 2) := by
        have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num)
        norm_num at this ⊢; exact this
      have := Model.roundAt_mono fmt (show (1 : ℝ) / 2 ≤ 1 + val x by linarith only [a1])
      rwa [roundAt_of_onGrid g] at this
    refine ⟨fX, fT, by rw [hs, v1'], le_trans (by norm_num) h34, ?_⟩
    rwa [abs_of_nonneg (le_trans (by norm_num) h34)] at hT
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fX, fT, hs, hX⟩ := xt_spec hx h1 hn
    have hX54 : 1 / 2 ^ 54 ≤ val (log1pT x).1 := le_trans (by norm_num) hX
    refine ⟨fX, fT, hs, hX54, ?_⟩
    have hx2 : 1 / 2 ^ 53 ≤ 1 + val x := by
      have := (Mathri.Log2p1.lp64_dom_of_word (x := x) ?_ ?_).2
      · linarith only [this]
      · have hb := (cn_dom_iff x).1 ⟨hx, h1⟩
        omega
      · have hb := (cn_dom_iff x).1 ⟨hx, h1⟩
        exact (by omega)
    by_cases hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4340000000000000
    · have e : (log1pT x).1 = (if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000
          then d64 wOne64 else x) +
          (if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 then x
          else d64 wOne64) := by
        unfold log1pT
        dsimp only
        rw [sp64_absW, ite_eq_left hb]
      have f1' : Fin64 (d64 wOne64) := f1
      have v1' : val (d64 wOne64) = 1 := v1
      have vX : val (log1pT x).1 = Model.roundAt fmt (1 + val x) := by
        rw [e] at fX ⊢
        rw [add_val fX]
        congr 1
        split_ifs <;> rw [v1']; ring
      have e2 : val (log1pT x).2 = (1 + val x) - Model.roundAt fmt (1 + val x) := by
        rw [← vX]; linarith only [hs]
      have h21 : (2 : ℝ) ^ (-1021 : ℤ) ≤ |1 + val x| := by
        rw [abs_of_pos (lt_of_lt_of_le (by positivity) hx2)]
        refine le_trans ?_ hx2
        refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (show (-1021 : ℤ) ≤ -53 by norm_num)) ?_
        norm_num
      have h := rn_rel h21
      have h0 : 0 ≤ Model.roundAt fmt (1 + val x) := by
        rw [← vX]; exact le_trans (by positivity) hX54
      rw [abs_of_nonneg h0, ← vX] at h
      rw [e2, abs_sub_comm, ← vX]
      exact h
    · have e : log1pT x = (x, d64 wOne64) := by
        unfold log1pT
        dsimp only
        rw [sp64_absW, ite_eq_right hb, ite_eq_right hb]
      rw [e]
      dsimp only
      have hbig : (2 : ℝ) ^ 53 ≤ |val x| := by
        have e' : wordAbs 0x4340000000000000 = 2 ^ 53 := by unfold wordAbs; norm_num
        have h2 := word_cmp hx (c := 0x4340000000000000) (by norm_num)
        rw [e'] at h2
        rcases eq_or_lt_of_le (not_lt.1 hb) with k | k
        · exact (h2.2.1 k.symm).ge
        · exact (h2.2.2 k).le
      have hx0 : 2 ^ 53 ≤ val x := by
        rcases le_or_gt 0 (val x) with c | c
        · rwa [abs_of_nonneg c] at hbig
        · rw [abs_of_neg c] at hbig
          linarith only [hbig, h1]
      have v1' : val (d64 wOne64) = 1 := v1
      rw [v1', abs_one, le_div_iff₀ (by positivity), one_mul]
      exact hx0

/-- `cnN n` is `|n|`. -/
private theorem cnN_toNat (n : BitVec 64) : ((cnN n).toNat : ℤ) = |n.toInt| := by
  have h64 := n.isLt
  have e1 : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  have e2 : n.toInt = if 2 * n.toNat < 2 ^ 64 then (n.toNat : ℤ) else (n.toNat : ℤ) - 2 ^ 64 :=
    BitVec.toInt_eq_toNat_cond n
  unfold cnN
  by_cases h : 2 ^ 63 - 1 < n.toNat
  · rw [ite_eq_left (by rw [e1]; exact decide_eq_true h)]
    have hy : (0#64 - n).toNat = 2 ^ 64 - n.toNat := by
      rw [BitVec.toNat_sub, show (0#64).toNat = 0 from rfl, Nat.add_zero,
        Nat.mod_eq_of_lt (by omega)]
    rw [hy, e2, ite_eq_right (by omega), abs_of_neg (by omega)]
    omega
  · rw [ite_eq_right (by rw [e1]; simpa using h), e2,
      ite_eq_left (by omega), abs_of_nonneg (by omega)]

/-- **`X = n·log2(1 + x)` of the mid path**: within a `dX` whose width `w` covers, once
`|Xh| ≤ 1100`. -/
theorem cnMidX_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {Q : DdWords} (hQ : ddQOK Q = true) {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    {n : BitVec 64} (hn0 : n.toInt ≠ 0) (hc : (cnN n).toNat < 2 ^ 13) :
    let X := cnMidX L Q (word64 (log1pT x).1) (word64 (log1pT x).2) n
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
  have hlg := ddLog2_spec hI htab hQ fX fT hnorm hT53 (Or.inl rfl : d64 w1024 = d64 w1024 ∨
    d64 w1024 = d64 w1076)
  have ey : Real.logb 2 (val Xw + val Tw) + 1024 - val (d64 w1024) =
      Real.logb 2 (1 + val x) := by
    have : val (d64 w1024) = 1024 := v1024
    rw [hsum, this]; ring
  simp only [ey] at hlg
  obtain ⟨fg1, fg2, hg21, hge⟩ := hlg
  set Lg := ddLog2 L Q Xw Tw (d64 w1024) with hLg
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
  obtain ⟨fq, fl, eq1, el, ee⟩ := ddMul_spec fg1 fg2 fns ans hN2 hLh2 hg21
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
  have hX : |val (ns * Lg.1) + val (ExecFloat.Binary.fma ns Lg.2 (ExecFloat.Binary.fma ns Lg.1
      (-(ns * Lg.1)))) - Xr| ≤ |Xr| / 2 ^ 100 + c + |Z| / 2 ^ 103 + 8 * η := by
    have := abs_sub_le (val (ns * Lg.1) + val (ExecFloat.Binary.fma ns Lg.2
      (ExecFloat.Binary.fma ns Lg.1 (-(ns * Lg.1))))) (val ns * (val Lg.1 + val Lg.2)) Xr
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
  have := mid_core fq fl fTm hZb eq1 el hX hXZ hc0 hc1 hT
  have eX : X = (ns * Lg.1 + ExecFloat.Binary.fma ns Lg.2 (ExecFloat.Binary.fma ns Lg.1
        (-(ns * Lg.1))),
      ExecFloat.Binary.fma ns Lg.2 (ExecFloat.Binary.fma ns Lg.1 (-(ns * Lg.1))) -
        (ns * Lg.1 + ExecFloat.Binary.fma ns Lg.2 (ExecFloat.Binary.fma ns Lg.1
          (-(ns * Lg.1))) - ns * Lg.1),
      ExecFloat.Binary.fma (absF (ns * Lg.1 + ExecFloat.Binary.fma ns Lg.2
          (ExecFloat.Binary.fma ns Lg.1 (-(ns * Lg.1))))) (d64 w2m98) T * d64 wLn2u +
        d64 w2m93) := by
    show cnMidX L Q (word64 Xw) (word64 Tw) n = _
    unfold cnMidX
    simp only [ofW64_word64, ← hLg, ← hndd, ← hneg, ← hns, hTd]
  rw [eX]
  exact this

private theorem two_rpow_zpow {y : ℝ} (hy : 0 < y) (n : ℤ) :
    (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 y) = y ^ n := by
  rw [show (n : ℝ) * Real.logb 2 y = Real.logb 2 y * n by ring,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hy,
    Real.rpow_intCast]

/-- A rounded positive normal value has its top bit clear. -/
private theorem rn_pos_word {w : BitVec 64} {r : ℝ} (hr : RN64 (ofW64 w) r)
    (h1 : 2 ^ (-1022 : ℤ) ≤ r) (h2 : r ≤ 2 ^ (1023 : ℤ)) : w.toNat < 2 ^ 63 := by
  have hr0 : 0 < r := lt_of_lt_of_le (two_zpow_pos _) h1
  have hov : |r| < ovf64 := by
    rw [abs_of_pos hr0]
    refine lt_of_le_of_lt h2 ?_
    rw [ovf64_def, show (1023 : ℤ) = ((970 + 53 : ℕ) : ℤ) from rfl, zpow_natCast,
      show (1024 : ℕ) = 970 + 54 from rfl, pow_add, pow_add]
    have t0 : (0 : ℝ) < 2 ^ (970 : ℕ) := pow_pos two_pos _
    generalize (2 : ℝ) ^ (970 : ℕ) = T at t0 ⊢
    have e1 : (2 : ℝ) ^ 53 = 9007199254740992 := by norm_num
    have e2 : (2 : ℝ) ^ 54 = 18014398509481984 := by norm_num
    rw [e1, e2]
    linarith only [t0]
  obtain ⟨f, v⟩ := hr.1 hov
  have hv : 0 < val (ofW64 w) := by
    rw [v]
    have g : OnGrid ((2 : ℝ) ^ (-1022 : ℤ)) := by
      have := onGrid_of_int 1 (-1022) (by norm_num) (by norm_num)
      rwa [Int.cast_one, one_mul] at this
    have := Model.roundAt_mono fmt h1
    rw [roundAt_of_onGrid g] at this
    exact lt_of_lt_of_le (two_zpow_pos _) this
  by_contra h
  have := (val_word_sign (ofW64 w) f).2.1 (by rw [Mathri.Pow.toNatBits_ofW64]; omega)
  linarith only [this, hv]

/-- **`compoundn_mid` is correctly rounded** where it decides, on `log1pT x`'s words, and its word
is below `2^63`. -/
theorem cnMid_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) {n : BitVec 64}
    (hn0 : n.toInt ≠ 0)
    (hne : cnMidW L E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n ≠ wUnd) :
    RN64 (ofW64 (cnMidW L E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n))
        ((1 + val x) ^ n.toInt) ∧
      (cnMidW L E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n).toNat < 2 ^ 63 := by
  unfold cnMidW at hne ⊢
  have e13 : (0x2000#64).toNat = 2 ^ 13 := rfl
  by_cases hc : (cnN n).toNat < 2 ^ 13
  case neg => rw [ite_eq_right (by rw [e13]; simpa using hc)] at hne; exact absurd rfl hne
  case pos =>
    rw [ite_eq_left (by rw [e13]; simpa using hc)] at hne ⊢
    obtain ⟨f1, f2, f3, h21, hb⟩ := cnMidX_spec hI htab hQ hx h1 hn0 hc
    set X := cnMidX L Q (word64 (log1pT x).1) (word64 (log1pT x).2) n
    dsimp only at hne ⊢
    have hr : -1021 < val X.1 ∧ val X.1 < 1022 := by
      refine ddRound_range f1 ?_
      by_contra h
      unfold ddRoundW at hne
      rw [ite_eq_right h] at hne
      exact hne rfl
    have hr' : |val X.1| ≤ 1100 := by
      rw [abs_le]; constructor <;> linarith only [hr.1, hr.2]
    obtain ⟨dX, hdX, hXe, hw⟩ := hb hr'
    have h := ddRound_spec hE hQ f1 f2 f3 h21 hdX hXe hw hne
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

/-- **`compoundn_mid_in` encloses** where it decides. -/
theorem cnMidIn_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) {n : BitVec 64}
    (hn0 : n.toInt ≠ 0)
    (hne : cnMidInW L E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n ≠ wUnd) :
    (cnMidInW L E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n).toNat < 2 ^ 63 ∧
      InN64 (cnMidInW L E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n).toNat
        ((1 + val x) ^ n.toInt) := by
  unfold cnMidInW at hne ⊢
  have e13 : (0x2000#64).toNat = 2 ^ 13 := rfl
  by_cases hc : (cnN n).toNat < 2 ^ 13
  case neg => rw [ite_eq_right (by rw [e13]; simpa using hc)] at hne; exact absurd rfl hne
  case pos =>
    rw [ite_eq_left (by rw [e13]; simpa using hc)] at hne ⊢
    obtain ⟨f1, f2, f3, h21, hb⟩ := cnMidX_spec hI htab hQ hx h1 hn0 hc
    set X := cnMidX L Q (word64 (log1pT x).1) (word64 (log1pT x).2) n
    dsimp only at hne ⊢
    have hr : -1021 < val X.1 ∧ val X.1 < 1022 := by
      refine ddRound_range f1 ?_
      by_contra h
      unfold ddRoundInW at hne
      rw [ite_eq_right h] at hne
      exact hne rfl
    have hr' : |val X.1| ≤ 1100 := by
      rw [abs_le]; constructor <;> linarith only [hr.1, hr.2]
    obtain ⟨dX, hdX, hXe, hw⟩ := hb hr'
    have h := ddRoundIn_spec hE hQ f1 f2 f3 h21 hdX hXe hw hne
    have h1x : 0 < 1 + val x := by linarith only [h1]
    rwa [two_rpow_zpow h1x] at h

end Mathri.Compoundn
