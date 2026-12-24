/-
`compoundn_cr` with `pow_tmd`: where `1 + x` is a binary64 `X` (`log1pT`'s `T = 0`), `(1 + x)^n`
is `pown(X, n)`, and for `-180 ≤ n ≤ 13113` the axiom `Mathri.TMD.pow_tmd` keeps it from every
midpoint unless it is one (`cn_tmd_mid`; the exponents `-3 ≤ n ≤ 4` by `Mathri.Pow.zpow_far54`).
Then the accurate path's midpoint is `X^n` itself, which the exact path (`T = 0` and
`pow_eq(X, n, G)`) takes: the core never fails there (`cncMag_nfT`).

The exact path is part of `Mathri.Compoundn.cncAccBodyIR`. `Mathri.Compoundn.CompoundnNF64`
includes this region (`CnTmdN`), which is why `compoundn_cr` depends on `pow_tmd`.
-/
module

public import Mathri.Compoundn.Spec
public import Mathri.Compoundn.F64.CR.Fn
public import Mathri.Compoundn.F64.CR.LinAcc
public import Mathri.Pow.F64.CR.TMD
public import Mathri.Compoundn.F64.CR.Core
import all Mathri.Compoundn.F64.CR.Core
import Mathri.Compoundn.F64.CR.Mid
import all Mathri.Compoundn.F64.CR.Mid
import Mathri.Pow.F64.ZpowFar
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Compoundn

variable {nf : Bool}

open Mathri.Pow Mathri.Rootn Mathri.IR Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Log2 (L64Words L64Inst L64AccData L64AccOK)
open Mathri.Exp2 (E64Words)

set_option exponentiation.threshold 2000

set_option maxRecDepth 100000 in
/-- Binary64 values from `2^53` up are even integers. -/
private theorem even_of_big {v : ℝ} (hv : OnGrid v) (hb : (2 : ℝ) ^ 53 ≤ v) :
    ∃ z : ℤ, v = 2 * z := by
  obtain ⟨mv, ev, rfl, hmv, -⟩ := hv
  have hev : 1 ≤ ev := by
    by_contra hc
    have p1 : (2 : ℝ) ^ ev ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have p2 : (mv : ℝ) < 2 ^ 53 := by
      have : mv < 2 ^ 53 := lt_of_le_of_lt (le_abs_self _) hmv
      exact_mod_cast this
    have p0 : (0 : ℝ) < 2 ^ ev := zpow_pos (by norm_num) _
    have p3 : (0 : ℝ) < mv :=
      pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hb) p0.le
    have p4 := mul_le_of_le_one_right p3.le p1
    linarith only [p4, p2, hb]
  refine ⟨mv * 2 ^ (ev - 1).toNat, ?_⟩
  have q : (2 : ℝ) ^ ev = 2 * 2 ^ (ev - 1).toNat := by
    rw [← zpow_natCast, ← zpow_one_add₀ (by norm_num)]; congr 1; omega
  rw [q]; push_cast; ring

/-- A binary64 value within `2^-53` of `1` is `1`. -/
private theorem eq_one_of_near {v : ℝ} (hv : OnGrid v) (h : |v - 1| < 1 / 2 ^ 53) : v = 1 := by
  obtain ⟨m, e, rfl, hm, -⟩ := hv
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have he : -53 ≤ e := by
    by_contra hc
    have p1 : (2 : ℝ) ^ e ≤ 1 / 2 ^ 54 :=
      (zpow_le_zpow_right₀ (by norm_num) (show e ≤ -54 by omega)).trans_eq (by norm_num)
    have p2 : (m : ℝ) < 2 ^ 53 := by
      have : m < 2 ^ 53 := lt_of_le_of_lt (le_abs_self _) hm
      exact_mod_cast this
    have p0 : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) _
    have p3 : (m : ℝ) * 2 ^ e ≤ 2 ^ 53 * (1 / 2 ^ 54) :=
      mul_le_mul p2.le p1 p0.le (by norm_num)
    have p5 : (2 : ℝ) ^ 53 * (1 / 2 ^ 54) ≤ 1 / 2 := by norm_num
    have p6 : (1 : ℝ) / 2 ^ 53 ≤ 1 / 4 := by norm_num
    linarith only [p3, p5, p6, h1]
  set k : ℤ := m * 2 ^ (e + 53).toNat - 2 ^ 53 with hk
  have ek : (m : ℝ) * 2 ^ e - 1 = (k : ℝ) * (1 / 2 ^ 53) := by
    have a : (2 : ℝ) ^ e = 2 ^ (e + 53).toNat * (1 / 2 ^ 53) := by
      rw [← zpow_natCast, show (((e + 53).toNat : ℕ) : ℤ) = e + 53 by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 by norm_num]
      field_simp
    rw [hk, a]; push_cast; ring
  have hk0 : k = 0 := by
    by_contra hc
    have p1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hc
    rw [ek, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 53)] at h
    have p2 := mul_le_mul_of_nonneg_right p1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [p2, h]
  rw [hk0] at ek
  push_cast at ek
  linarith only [ek]

set_option maxRecDepth 100000 in
/-- **`log1pT` is exact where `1 + x` is a binary64**: `T = ±0` and `X = 1 + x`. -/
theorem cn_T0 {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) (hE : CnExact x) :
    (word64 (Mathri.Log1p.log1pT x).2 &&& 0x7fffffffffffffff#64) = 0#64 ∧
      val (Mathri.Log1p.log1pT x).1 = 1 + val x := by
  obtain ⟨Y, fY, hY⟩ := hE
  have hg : OnGrid (1 + val x) := hY ▸ onGrid_val fY
  by_cases hx52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
  · obtain ⟨fX, fT, hsum, -⟩ := xt_spec hx h1 hx52
    have hsm : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4340000000000000 := by
      by_contra hc
      have a : (2 : ℝ) ^ 53 ≤ |val x| := by
        have hw : wordAbs 0x4340000000000000 = 2 ^ 53 := by unfold wordAbs; norm_num
        have c := word_cmp hx (c := 0x4340000000000000) (by norm_num)
        rw [hw] at c
        rcases Nat.lt_or_ge 0x4340000000000000 (ExecFloat.Binary.toNatBits x % 2 ^ 63) with d | d
        · exact (c.2.2 d).le
        · exact (c.2.1 (le_antisymm d (not_lt.1 hc))).ge
      have b : (2 : ℝ) ^ 53 ≤ val x := by
        rcases le_abs.1 a with a | a
        · exact a
        · have : (1 : ℝ) < 2 ^ 53 := by norm_num
          linarith only [a, h1, this]
      obtain ⟨z1, e1⟩ := even_of_big (onGrid_val hx) b
      obtain ⟨z2, e2⟩ := even_of_big hg (by linarith only [b])
      have : (1 : ℤ) = 2 * z2 - 2 * z1 := by
        have : (1 : ℝ) = 2 * z2 - 2 * z1 := by linarith only [e1, e2]
        exact_mod_cast this
      omega
    have hXr : val (Mathri.Log1p.log1pT x).1 = Model.roundAt fmt (1 + val x) := by
      obtain ⟨f1, v1⟩ := wOne64_spec
      revert fX
      unfold Mathri.Log1p.log1pT
      dsimp only
      rw [sp64_absW]
      by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000
      · simp only [hs, hsm, ↓reduceIte]
        intro fX
        rw [add_val fX, v1]
      · simp only [hs, hsm, ↓reduceIte]
        intro fX
        rw [add_val fX, v1, add_comm]
    rw [roundAt_of_onGrid hg] at hXr
    have hT0 : val (Mathri.Log1p.log1pT x).2 = 0 := by linarith only [hsum, hXr]
    refine ⟨?_, hXr⟩
    apply BitVec.eq_of_toNat_eq
    rw [ax_toNatD]
    show _ = 0
    by_contra hc
    exact (val_word_sign _ fT).2.2.1 hc hT0
  · have hsmall : |val x| < 1 / 2 ^ 53 := by
      have hw : wordAbs (2 ^ 52) = 1 / 2 ^ 1022 := by unfold wordAbs; norm_num
      have c := (word_cmp hx (c := 2 ^ 52) (by norm_num)).1 (not_le.1 hx52)
      rw [hw] at c
      exact c.trans_le (by norm_num)
    have h0 : val x = 0 := by
      have := eq_one_of_near hg (by simpa using hsmall)
      linarith only [this]
    have hw0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
      by_contra hc
      exact (val_word_sign x hx).2.2.1 hc h0
    have hlt := toNatBits_lt64 x
    have hb : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63 := by
      omega
    have key : ∀ b : ℕ, b = 0 ∨ b = 2 ^ 63 →
        (word64 (Mathri.Log1p.log1pT (ExecFloat.Binary.ofNatBits b)).2 &&&
            0x7fffffffffffffff#64) = 0#64 ∧
          word64 (Mathri.Log1p.log1pT (ExecFloat.Binary.ofNatBits b)).1 =
            0x3ff0000000000000#64 := by
      rintro b (rfl | rfl) <;> decide +kernel
    have ex : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) :=
      (ofW64_word64 x).symm.trans (by
        rw [ofW64, word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt])
    have k := key _ hb
    rw [← ex] at k
    refine ⟨k.1, ?_⟩
    have e1 : (Mathri.Log1p.log1pT x).1 = ofW64 0x3ff0000000000000#64 := by
      rw [← k.2, ofW64_word64]
    have e2 : ofW64 0x3ff0000000000000#64 = d64 0x3ff0000000000000 := rfl
    rw [e1, e2, h0, add_zero]
    exact wOne64_spec.2

set_option linter.unusedVariables false in
set_option maxRecDepth 100000 in
/-- **The midpoints near `(1 + x)^n`**, for `1 + x` a binary64 and `-180 ≤ n ≤ 13113`,
`n ≠ 0`: `pow_tmd` (`n ≤ -3`, `4 ≤ n`) or `zpow_far54` (`-3 ≤ n ≤ 4`). -/
theorem cn_tmd_mid {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) (hE : CnExact x) {n : ℤ}
    (hn0 : n ≠ 0) (hn1 : -180 ≤ n) (hn2 : n ≤ 13113)
    (hb : |(n : ℝ) * Real.logb 2 (1 + val x)| ≤ 1100) {m : ℝ} (hm : IsMid64 m)
    (hc : |(1 + val x) ^ n - m| < (1 + val x) ^ n / 2 ^ 248) : (1 + val x) ^ n = m := by
  have hpos : 0 < 1 + val x := by linarith only [h1]
  obtain ⟨X, fX, hX⟩ := hE
  rw [← hX] at hpos hb hc ⊢
  by_cases hs : -3 ≤ n ∧ n ≤ 4
  · obtain ⟨P, eb, hP, -, -, rfl⟩ := hm
    have h := zpow_far54 (onGrid_val fX) hpos hs.1 hs.2 (Q := ((2 * P + 1 : ℕ) : ℤ))
      (f := (eb : ℤ) - 1075)
      (by rw [Nat.abs_cast]; exact_mod_cast (show 2 * P + 1 < 2 ^ 54 by omega))
      (by rw [Int.cast_natCast]; exact hc)
    rwa [Int.cast_natCast] at h
  · exact Mathri.TMD.pow_tmd X fX hpos n (by omega) hb m hm hc

section
variable (pool : ℕ → Binary32)

set_option maxRecDepth 100000 in
/-- **The core of `compoundn_cr` never fails on `CnTmdN`'s inputs**, by `pow_tmd`. -/
theorem cncMag_nfT {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (E : E64Words)
    {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64} (hacc : CnAccCR pool acc)
    {x : Binary64} {n : BitVec 64} (hd : CompoundnDom64 x n) (hn : CnTmdN x n.toInt) :
    cncMagFails nf L E (cncAcFails pool acc (powEqIR _)) x n = false := by
  obtain ⟨hx, h1, hx0, hnz⟩ := hd
  have hE : CnExact x := hn.1
  unfold cncMagFails
  by_cases ht : (word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126
  · rw [ite_eq_left (decide_eq_true ht)]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact ht)]
  by_cases hn1 : n = 1#64
  · rw [ite_eq_left (decide_eq_true hn1)]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hn1)]
  obtain ⟨hbig, hx52⟩ := big_of_word hx ht
  have htiny : ¬ (absW x).toNat < wTiny := by
    have h2 : (absW x).toNat = (word64 x &&& 0x7fffffffffffffff#64).toNat := rfl
    have h3 : wTiny < wTiny126 := by unfold wTiny wTiny126; norm_num
    omega
  have hP := Mathri.Compoundn.cnHL_pair hL nf hx h1 htiny
  obtain ⟨fh, fl, hs, hnl, hrel, hnh⟩ := pn_split n
  obtain ⟨fth, hcr⟩ := gcrude hP fh fl (by rw [abs_le] at hnh ⊢; exact hnh) hnl hrel
  rw [hs] at hcr
  have eth : cnTh nf L x (cvt64F n) (pnNl n) =
      gTh (cnHL nf L x).1 (cvt64F n) (pnNl n) := rfl
  rw [eth]
  refine pcBodyFails_false fth fun a b => ?_
  have hX : |(n.toInt : ℝ) * Real.logb 2 (1 + val x)| ≤ 1100 := by
    rw [Mathri.Log2p1.log2p1R] at hcr
    set th := val (gTh (cnHL nf L x).1 (cvt64F n) (pnNl n))
    have h3 : |th| ≤ 1076 := abs_le.2 ⟨by linarith only [a], by linarith only [b]⟩
    obtain ⟨h5, h6⟩ := abs_le.1 hcr
    have h7 : (1 : ℝ) / 2 ^ 90 ≤ 1 := by norm_num
    have h4 : 1 / 2 ^ 40 * |th| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 40)
      have h8 : (1 : ℝ) / 2 ^ 40 * 1076 ≤ 1 := by norm_num
      linarith only [this, h8]
    rw [abs_le]; constructor <;> linarith only [a, b, h4, h5, h6, h7]
  have hp : CnPre x n := ⟨hx, h1, hbig, hnz, hX⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (cncAccF pool acc x n).toNat := ⟨_, rfl⟩
  have hA : cncAccF pool acc x n = ow w := by
    rw [hw]; exact (BitVec.eq_of_toNat_eq (ow_toNat (BitVec.isLt _))).symm
  have hspec := (hacc x n hp hx52).2
  rw [← hw] at hspec
  obtain ⟨fX, -, -, hXlo⟩ := xt_spec hx h1 hx52
  unfold cncAcFails
  rw [hA]
  set R : ℝ := (1 + val x) ^ n.toInt with hR
  have hw64 : w < 2 ^ 64 := by rw [hw]; exact BitVec.isLt _
  have how : (ow w).toNat = w := ow_toNat hw64
  have htop : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  dsimp only
  by_cases hlt : w < 2 ^ 63
  · rw [show decide ((0x7fffffffffffffff#64).toNat < (ow w).toNat) = false by
      rw [how, htop, decide_eq_false_iff_not]; omega, Bool.false_and, Bool.false_and]
  obtain ⟨g1, g2, g3⟩ := hspec (not_lt.1 hlt)
  set m := w - 2 ^ 63 with hm
  have hm1 : 1 ≤ m := by omega
  have hu : (ow w &&& 0x7fffffffffffffff#64).toNat = m := by
    rw [BitVec.toNat_and, how, htop, Nat.and_two_pow_sub_one_eq_mod]; omega
  obtain ⟨P, eb, hP53, heb, hPn, -, hg⟩ := cell_repr (v := m - 1) (by omega)
  have hmid : |R - g54 (2 * (m - 1) + 1)| < R / 2 ^ 248 := by
    have e1 : w - 2 ^ 63 - 1 = m - 1 := by rw [hm]
    rw [e1, (val_nat_word (w := m - 1) (by omega)).2] at g3
    have e2 : (if m = 0x7ff0000000000000 then (2 : ℝ) ^ (1024 : ℤ)
        else val (ExecFloat.Binary.ofNatBits m : Binary64)) = wordVal m := by
      split_ifs with h
      · rw [h, wordVal_inf]
      · exact (val_nat_word (w := m) (by omega)).2
    rw [e2, ← g54_mid hm1 g2] at g3
    exact g3
  set u := ow w &&& 0x7fffffffffffffff#64 with hudef
  have g1' := hg 1 (by norm_num)
  have hM : Mathri.Pow.IsMid64 (g54 (2 * (m - 1) + 1)) := ⟨P, eb, hP53, heb, hPn, g1'⟩
  have hn0 : n.toInt ≠ 0 := fun h => hnz (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hRG : R = g54 (2 * (m - 1) + 1) := cn_tmd_mid hx h1 hE hn0 hn.2.1 hn.2.2 hX hM hmid
  obtain ⟨hTw, hXv⟩ := cn_T0 hx h1 hE
  have hXpos : 0 < val (Mathri.Log1p.log1pT x).1 := lt_of_lt_of_le (by positivity) hXlo
  have hEq := (cnEqMid_iff pool fX hXpos (u := u) hnz (by omega) (by omega)).2
    (by rw [hXv, ← hR, hu, ← g54_mid hm1 g2, hRG])
  rw [hEq, decide_eq_true hTw]
  simp

end

end Mathri.Compoundn
