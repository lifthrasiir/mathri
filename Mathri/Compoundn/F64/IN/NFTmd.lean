/-
`compoundn_in` with `pow_in_tmd`: where `1 + x` is a binary64 `X` and `-180 ≤ n ≤ 13113`, no
binary64 lies within `2^-248·(1 + x)^n` of `(1 + x)^n` unless it is `(1 + x)^n`
(`cn_in_tmd_z`: `Mathri.TMD.pow_in_tmd`, or `Mathri.Pow.zpow_far54` for `-3 ≤ n ≤ 4`), which the
exact rule (`T = 0` and `pow_eq(X, n, z)`) takes: the core never fails there
(`cniMag_nfT`). No program changes.
-/
module

public import Mathri.Compoundn.F64.CR.NFTmd
public import Mathri.Compoundn.F64.IN.Fn
public import Mathri.Pow.F64.IN.TMD
public import Mathri.Compoundn.F64.IN.Core
import all Mathri.Compoundn.F64.IN.Core
import Mathri.Compoundn.F64.CR.Mid
import Mathri.Pow.F64.ZpowFar

@[expose] public section

namespace Mathri.Compoundn

variable {nf : Bool}

open Mathri.Pow Mathri.Rootn Mathri.IR Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Log2 (L64Words L64Inst L64AccData L64AccOK)
open Mathri.Exp2 (E64Words)

set_option exponentiation.threshold 2000

set_option linter.unusedVariables false in
set_option maxRecDepth 100000 in
/-- **The binary64 numbers near `(1 + x)^n`**, for `1 + x` a binary64 and `-180 ≤ n ≤ 13113`,
`n ≠ 0`. -/
theorem cn_in_tmd_z {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) (hE : CnExact x) {n : ℤ}
    (hn0 : n ≠ 0) (hn1 : -180 ≤ n) (hn2 : n ≤ 13113)
    (hb : |(n : ℝ) * Real.logb 2 (1 + val x)| ≤ 1100) {z : Binary64} (hz : Fin64 z)
    (hc : |(1 + val x) ^ n - val z| < (1 + val x) ^ n / 2 ^ 248) : (1 + val x) ^ n = val z := by
  have hpos : 0 < 1 + val x := by linarith only [h1]
  obtain ⟨X, fX, hX⟩ := hE
  rw [← hX] at hpos hb hc ⊢
  by_cases hs : -3 ≤ n ∧ n ≤ 4
  · obtain ⟨M, e, hz', hM, -⟩ := onGrid_val hz
    rw [hz'] at hc ⊢
    exact zpow_far54 (onGrid_val fX) hpos hs.1 hs.2 (lt_trans hM (by norm_num)) hc
  · exact Mathri.TMD.pow_in_tmd X fX hpos n (by omega) hb z hz hc

section
variable (pool : ℕ → Binary32)

set_option maxRecDepth 100000 in
/-- **The core of `compoundn_in` never fails on `CnTmdN`'s inputs**, by `pow_in_tmd`. -/
theorem cniMag_nfT {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (E : E64Words)
    {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64} (hacc : CnAccIN pool acc)
    {x : Binary64} {n : BitVec 64} (hd : CompoundnDom64 x n) (hn : CnTmdN x n.toInt) :
    cniMagFails nf L E (cniAcFails pool acc (powEqIR _)) x n = false := by
  obtain ⟨hx, h1, hx0, hnz⟩ := hd
  have hE : CnExact x := hn.1
  unfold cniMagFails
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
  refine pcBodyInFails_false fth fun a b => ?_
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
  obtain ⟨w, hA, how, -, s2⟩ := cniAc_facts pool hacc hp hx52
  obtain ⟨fX, -, -, hXlo⟩ := xt_spec hx h1 hx52
  unfold cniAcFails
  rw [hA]
  dsimp only
  set R : ℝ := (1 + val x) ^ n.toInt with hR
  have hR0 : 0 < R := zpow_pos (by linarith only [h1]) _
  have htop : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  by_cases hlt : w < 2 ^ 63
  · rw [show decide ((0x7fffffffffffffff#64).toNat < (ow w).toNat) = false by
      rw [how, htop, decide_eq_false_iff_not]; omega, Bool.false_and, Bool.false_and]
  obtain ⟨g1, g2⟩ := s2 (not_lt.1 hlt)
  set m := w - 2 ^ 63 with hm
  have hv0 : 0 < wordVal m := by
    by_contra hc
    have h2 := (abs_lt.1 g2).2
    have h3 : R / 2 ^ 248 ≤ R / 2 :=
      div_le_div_of_nonneg_left hR0.le (by norm_num) (by norm_num)
    linarith only [h2, h3, hR0, not_lt.1 hc]
  have hm1 : 1 ≤ m := by
    by_contra hc
    have : m = 0 := by omega
    rw [this] at hv0
    have : wordVal 0 = 0 := by unfold wordVal; norm_num
    linarith only [hv0, this]
  have hu : (ow w &&& 0x7fffffffffffffff#64).toNat = m := by
    rw [BitVec.toNat_and, how, htop, Nat.and_two_pow_sub_one_eq_mod]; omega
  set z := ow w &&& 0x7fffffffffffffff#64 with hzdef
  have hn0 : n.toInt ≠ 0 := fun h => hnz (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  obtain ⟨fz, vz⟩ := val_nat_word g1
  have hRz : R = wordVal m := by
    rw [← vz]
    exact cn_in_tmd_z hx h1 hE hn0 hn.2.1 hn.2.2 hX fz (by rw [vz]; exact g2)
  obtain ⟨hTw, hXv⟩ := cn_T0 hx h1 hE
  have hXpos : 0 < val (Mathri.Log1p.log1pT x).1 := lt_of_lt_of_le (by positivity) hXlo
  have hEq := (eqZ_iff pool fX hXpos (z := z) hnz (by omega) (by omega)).2.2
    (by rw [hXv, ← hR, hu]; exact hRz)
  rw [hEq, decide_eq_true hTw]
  simp

end

end Mathri.Compoundn
