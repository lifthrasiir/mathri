/-
The core of the correctly rounded binary64 `compoundn` (`cncMagW`): it rounds `(1 + x)^n` to
nearest unless it fails (`cncMagW_cr`), and it does not fail on Liouville's ranges (`cncMag_nfL`).
-/
module

public import Mathri.Compoundn.Spec
public import Mathri.Compoundn.F64.CR.Fn
public import Mathri.Compoundn.F64.CR.LinAcc
public import Mathri.Compoundn.F64.CR.Far
public import Mathri.Pow.F64.CR.ShellN
public import Mathri.Compoundn.F64.CR.Mid
import Mathri.Compoundn.F64.Core
import Mathri.Compoundn.F64.P0.Spec
import Mathri.Log1p.F64.P0.Red
import Mathri.Pow.F64.P0.Spec
import Mathri.Pow.F64.CR.CoreB
import Mathri.Pow.F64.CR.Edge
import Mathri.Pow.F64.CR.ExactRound
import Mathri.Pow.F64.Split
import Mathri.Rootn.F64.IN.PowEq
import Mathri.F64.Cell
import Mathri.F64.Interval
import Mathri.F64.Sign
import Mathri.F64.Class
import Mathri.F64.Ovf
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Compoundn

variable {nf : Bool}

open Mathri.Pow Mathri.Rootn Mathri.IR Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Log2 (L64Words L64Inst L64AccData L64AccOK l64AccW l64AccRed l64W l64Pre
  l64AccLin_pre)
open Mathri.Exp2 (E64Words E64Inst)

set_option exponentiation.threshold 2000

/-- A word comparison on `th` with a failure flag. -/
private theorem pcBodyFails_false {E : E64Words} {acF : Bool} {th tl : Binary64} (fth : Fin64 th)
    (h : -1076 < val th → val th < 1025 → acF = false) :
    pcBodyFails nf E acF th tl = false := by
  obtain ⟨⟨fa, va⟩, ⟨fb, vb⟩, -, -⟩ := pcConst_spec
  unfold pcBodyFails
  by_cases c1 : decide (th < d64 w1025) = true
  · by_cases c2 : decide (d64 wM1076 < th) = true
    · have a1 : val th < 1025 := by
        have := (lt_dec fth fa).1 c1; rwa [va] at this
      have a2 : -1076 < val th := by
        have := (lt_dec fb fth).1 c2; rwa [vb] at this
      rw [h a2 a1]
      simp
    · simp [c2]
  · simp [c1]

/-! ## The accurate path -/

section
variable (pool : ℕ → Binary32)

/-- The accurate path and the exact check of `compoundn_cr`. -/
def cnAccP (D : PAccData) : Exp [.u64, .u64, .u64, .u64, .u64] .u64 := cnAccIR D _

/-- The accurate word program computes `cnAccW`. -/
theorem cncAccF_eq {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {x : Binary64} {n : BitVec 64} (hp : CnPre x n)
    (hx52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    cncAccF pool (cnAccP D) x n =
      ow (cnAccW D (ExecFloat.Binary.toNatBits x)
        (word64 (Mathri.Log1p.log1pT x).1).toNat (word64 (Mathri.Log1p.log1pT x).2).toNat
        (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)).toNat n.toNat) := by
  have hx := hp.1
  have h1 := hp.2.1
  set X := (Mathri.Log1p.log1pT x).1 with hXdef
  have hP := cn_log_pre hI hDL hRn hx h1 hx52
  rw [← hXdef] at hP
  have h := cnAccIR_eval (pool := pool) (D := D) (hL := hLin) (hD := hD)
    (hI := hI) (hDL := hDL) (hRn := hRn)
    (Γ := [.u64, .u64, .u64, .u64, .u64])
    (ρ := .cons (word64 x) (.cons (word64 X) (.cons (word64 (Mathri.Log1p.log1pT x).2)
      (.cons (word64 (cnQ0 X)) (.cons n .nil)))))
    (h0 := Lin.word_cons_zero _ _) (h1 := by rw [Lin.word_cons_succ, Lin.word_cons_zero])
    (h2 := by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero])
    (h3 := by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero])
    (h4 := by
      rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_succ,
        Lin.word_cons_zero])
    (hp := hp) (hw := cn_words hx h1) (hP := hP)
  exact h

/-- What the core needs of the accurate word program of `compoundn_cr`: `cnAcc_spec`'s two
cases, for its word. -/
def CnAccCR (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64) : Prop :=
  ∀ (x : Binary64) (n : BitVec 64), CnPre x n → 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
    let w := (cncAccF pool acc x n).toNat
    (w < 2 ^ 63 → RN64 (ExecFloat.Binary.ofNatBits w) ((1 + val x) ^ n.toInt)) ∧
      (2 ^ 63 ≤ w → 2 ^ 63 + 1 ≤ w ∧ w - 2 ^ 63 ≤ 0x7ff0000000000000 ∧
        |(1 + val x) ^ n.toInt - (val (ExecFloat.Binary.ofNatBits (w - 2 ^ 63 - 1) : Binary64) +
            (if w - 2 ^ 63 = 0x7ff0000000000000 then (2 : ℝ) ^ (1024 : ℤ)
              else val (ExecFloat.Binary.ofNatBits (w - 2 ^ 63) : Binary64))) / 2| <
          (1 + val x) ^ n.toInt / 2 ^ 248)

/-- **The accurate path rounds `(1 + x)^n`** where it does not fail. -/
private theorem cncAc_ok {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64}
    (hacc : CnAccCR pool acc) {x : Binary64} {n : BitVec 64} (hp : CnPre x n)
    (hx52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (hf : cncAcFails pool acc (powEqIR _) x n = false) :
    RN64 (ofW64 (cncAcW pool acc (powEqIR _) x n)) ((1 + val x) ^ n.toInt) := by
  obtain ⟨w, hw⟩ : ∃ w, w = (cncAccF pool acc x n).toNat := ⟨_, rfl⟩
  have hA : cncAccF pool acc x n = ow w := by
    rw [hw]; exact (BitVec.eq_of_toNat_eq (ow_toNat (BitVec.isLt _))).symm
  have hspec : w < 2 ^ 63 → RN64 (ExecFloat.Binary.ofNatBits w) ((1 + val x) ^ n.toInt) := by
    rw [hw]; exact (hacc x n hp hx52).1
  have hspec2 := (hacc x n hp hx52).2
  rw [← hw] at hspec2
  have hx := hp.1
  have h1 := hp.2.1
  obtain ⟨fX, fT, hsum, hX⟩ := xt_spec hx h1 hx52
  unfold cncAcFails at hf
  unfold cncAcW
  rw [hA] at hf ⊢
  dsimp only at hf ⊢
  set R : ℝ := (1 + val x) ^ n.toInt with hR
  have hw64 : w < 2 ^ 64 := by rw [hw]; exact BitVec.isLt _
  have how : (ow w).toNat = w := ow_toNat hw64
  have htop : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  by_cases hlt : w < 2 ^ 63
  · rw [ite_eq_right (by rw [how, htop, decide_eq_true_iff]; omega)]
    show RN64 (ExecFloat.Binary.ofNatBits (ow w).toNat) R
    rw [how]; exact hspec hlt
  have hge := not_lt.1 hlt
  obtain ⟨g1, g2, g3⟩ := hspec2 hge
  set m := w - 2 ^ 63 with hm
  have hm1 : 1 ≤ m := by omega
  have hu : (ow w &&& 0x7fffffffffffffff#64).toNat = m := by
    rw [BitVec.toNat_and, how, htop, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hmid : |R - g54 (2 * (m - 1) + 1)| < R / 2 ^ 248 := by
    rw [(val_nat_word (w := m - 1) (by omega)).2] at g3
    have e2 : (if m = 0x7ff0000000000000 then (2 : ℝ) ^ (1024 : ℤ)
        else val (ExecFloat.Binary.ofNatBits m : Binary64)) = wordVal m := by
      split_ifs with h
      · rw [h, wordVal_inf]
      · exact (val_nat_word (w := m) (by omega)).2
    rw [e2, ← g54_mid hm1 g2] at g3
    exact g3
  set u := ow w &&& 0x7fffffffffffffff#64 with hudef
  rw [ite_eq_left (by rw [how, htop, decide_eq_true_iff]; omega)]
  by_cases hT : (word64 (Mathri.Log1p.log1pT x).2 &&& 0x7fffffffffffffff#64) = 0#64 ∧
      cnEqMid pool (powEqIR _) (word64 (Mathri.Log1p.log1pT x).1) n u = true
  · rw [ite_eq_left ⟨decide_eq_true hT.1, hT.2⟩]
    have hT0 : val (Mathri.Log1p.log1pT x).2 = 0 := by
      have h0 : ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).2 % 2 ^ 63 = 0 := by
        rw [← ax_toNatD, hT.1]; rfl
      exact (val_word_sign _ fT).2.2.2 h0
    have hXv : val (Mathri.Log1p.log1pT x).1 = 1 + val x := by
      linarith only [hsum, hT0]
    have hXpos : 0 < val (Mathri.Log1p.log1pT x).1 := lt_of_lt_of_le (by positivity) hX
    have hG := (cnEqMid_iff pool fX hXpos hp.2.2.2.1 (by omega) (by omega)).1 hT.2
    rw [hXv, ← hR, hu, ← g54_mid hm1 g2] at hG
    have hev : (if decide ((u &&& 1#64) = 0#64) = true then u else u - 1#64).toNat =
        if m % 2 = 0 then m else m - 1 := by
      have h2 : (u &&& 1#64).toNat = m % 2 := by
        rw [BitVec.toNat_and, hu, show (1#64).toNat = 2 ^ 1 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, pow_one]
      have h3 : ((u &&& 1#64) = 0#64) ↔ m % 2 = 0 := by
        rw [← h2]
        exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
      simp only [decide_eq_true_eq, h3]
      split_ifs
      · exact hu
      · rw [BitVec.toNat_sub, hu, show (1#64).toNat = 1 from rfl]; omega
    show RN64 (ExecFloat.Binary.ofNatBits (BitVec.toNat _)) R
    rw [hev, hG]
    exact rn_tie hm1 g2
  rw [ite_eq_right (by
    intro h; exact hT ⟨of_decide_eq_true h.1, h.2⟩)]
  have hTF : (decide ((word64 (Mathri.Log1p.log1pT x).2 &&& 0x7fffffffffffffff#64) = 0#64) &&
      cnEqMid pool (powEqIR _) (word64 (Mathri.Log1p.log1pT x).1) n u) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [Bool.and_eq_true, decide_eq_true_iff] at h
    exact hT h
  have hxF : (decide ((word64 x).toNat < (0x8000000000000000#64).toNat) &&
      cnEqMid pool (powEqIR _) (word64 x) n u) = true := by
    have htop' : decide ((0x7fffffffffffffff#64).toNat < (ow w).toNat) = true := by
      rw [how, htop, decide_eq_true_iff]; omega
    rw [htop', hTF, Bool.not_false, Bool.true_and, Bool.true_and, Bool.not_eq_false'] at hf
    exact hf
  rw [Bool.and_eq_true, decide_eq_true_iff] at hxF
  obtain ⟨hxs, hxe⟩ := hxF
  rw [ite_eq_left ⟨decide_eq_true hxs, hxe⟩]
  have hxw : (word64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have hxpos : 0 < val x := by
    have h0 := (val_word_sign x hx).1 (by rw [← hxw]; exact hxs)
    have h2 := (val_word_sign x hx).2.2.1 (by omega)
    exact lt_of_le_of_ne h0 (Ne.symm h2)
  have hG := (cnEqMid_iff pool hx hxpos hp.2.2.2.1 (by omega) (by omega)).1 hxe
  rw [hu, ← g54_mid hm1 g2] at hG
  have hn0 : n.toInt ≠ 0 := fun h => hp.2.2.2.1 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hside := cn_side hxpos hn0
  have hsgn : n.toNat < (0x8000000000000000#64).toNat ↔ 0 < n.toInt := by
    have h8 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
    have := n.isLt
    rw [h8]
    rw [BitVec.toInt_eq_toNat_cond] at hn0 ⊢
    split_ifs at hn0 ⊢ <;> omega
  show RN64 (ExecFloat.Binary.ofNatBits (BitVec.toNat _)) R
  by_cases hs : n.toNat < (0x8000000000000000#64).toNat
  · rw [ite_eq_left (decide_eq_true hs), hu]
    have h2 := hside.1 (hsgn.1 hs)
    rw [hG] at h2
    exact rn_up hm1 g2 h2 hmid
  · rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hs)]
    have h3 : n.toInt < 0 := lt_of_le_of_ne (not_lt.1 fun h => hs (hsgn.2 h)) hn0
    have h2 := hside.2 h3
    rw [hG] at h2
    have e : (u - 1#64).toNat = m - 1 := by
      rw [BitVec.toNat_sub, hu, show (1#64).toNat = 1 from rfl]; omega
    rw [e]
    exact rn_down hm1 g2 h2 hmid

/-! ## The core -/

/-- **The core's word rounds `(1 + x)^n` to nearest** unless it fails, below `2^63`. -/
theorem cncMagW_cr {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64} (hacc : CnAccCR pool acc)
    {x : Binary64} {n : BitVec 64} (hd : CompoundnDom64 x n)
    (hf : cncMagFails nf L E (cncAcFails pool acc (powEqIR _)) x n = false) :
    (cncMagW nf L E (cncAcW pool acc (powEqIR _)) x n).toNat < 2 ^ 63 ∧
      RN64 (ofW64 (cncMagW nf L E (cncAcW pool acc (powEqIR _)) x n))
        ((1 + val x) ^ n.toInt) := by
  obtain ⟨hx, h1, hx0, hn⟩ := hd
  have hx1 : 0 < 1 + val x := by linarith only [h1]
  have hr0 : 0 < (1 + val x) ^ n.toInt := zpow_pos hx1 _
  have hNat : |(n.toInt : ℝ)| ≤ 2 ^ 63 := by
    have a := BitVec.toInt_lt (x := n)
    have b := BitVec.le_toInt n
    have : |n.toInt| ≤ 2 ^ 63 := by rw [abs_le]; constructor <;> norm_num at * <;> omega
    rw [← Int.cast_abs]; exact_mod_cast this
  have er : (2 : ℝ) ^ ((n.toInt : ℝ) * Mathri.Log2p1.log2p1R (val x)) = (1 + val x) ^ n.toInt := by
    rw [Mathri.Log2p1.log2p1R, ← pd_rpow hx1, Real.rpow_intCast]
  unfold cncMagW
  unfold cncMagFails at hf
  by_cases ht : (word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126
  · rw [ite_eq_left (decide_eq_true ht)]
    have hxs := small_of_word hx ht
    have hX : |(n.toInt : ℝ) * Real.logb 2 (1 + val x)| < 1 / 2 ^ 56 := by
      have hlg := Mathri.Real.abs_logb2_one_add_le (w := val x)
        (hxs.le.trans (by norm_num))
      rw [abs_mul]
      have h2 := mul_le_mul hNat (hlg.trans (mul_le_mul_of_nonneg_left hxs.le (by norm_num)))
        (abs_nonneg _) (by positivity)
      have h3 : (2 : ℝ) ^ 63 * (1449 / 1000 * (1 / 2 ^ 126)) < 1 / 2 ^ 56 := by norm_num
      linarith only [h2, h3]
    have h2 := Mathri.Exp2.roundAt_two_rpow_tiny64 hX
    rw [Mathri.Log2p1.log2p1R] at er
    rw [er] at h2
    obtain ⟨f1, v1⟩ := wOne64_spec
    have hov : (1 + val x) ^ n.toInt < ovf64 := by
      have h3 : (1 + val x) ^ n.toInt ≤ 2 := by
        rw [← er]
        have h4 := (abs_lt.1 hX).2
        have h5 : (1 : ℝ) / 2 ^ 56 ≤ 1 := by norm_num
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith only [h4, h5] : _ ≤ (1 : ℝ))).trans (by rw [Real.rpow_one])
      have h6 : (2 : ℝ) < ovf64 := by rw [ovf64_def]; norm_num
      linarith only [h3, h6]
    refine ⟨by decide, ?_⟩
    exact rn64_fin hr0.le hov f1 (by rw [h2]; exact v1)
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact ht)]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact ht)] at hf
  by_cases hn1 : n = 1#64
  · rw [ite_eq_left (decide_eq_true hn1)]
    have e1 : n.toInt = 1 := by rw [hn1]; rfl
    rw [e1, zpow_one, ofW64_word64]
    obtain ⟨f, v⟩ := one_add_spec hx h1
    have hvx : val x < ovf64 - 1 := by
      have a := abs_val_le_max hx
      rw [posMax_eq] at a
      have b : (9007199254740991 : ℝ) * 2 ^ 971 < ovf64 - 1 := by rw [ovf64_def]; norm_num
      linarith only [le_abs_self (val x), a, b]
    have hs : ExecFloat.Binary.toNatBits (d64 0x3ff0000000000000 + x) < 2 ^ 63 := by
      by_contra hc
      have h2 := (val_word_sign _ f).2.1 (not_lt.1 hc)
      rw [v] at h2
      have h3 : (2 : ℝ) ^ (-53 : ℤ) ≤ Model.roundAt fmt (1 + val x) := by
        have h4 := (cn_dom_iff x).1 ⟨hx, h1⟩
        have h5 := (Mathri.Log2p1.lp64_dom_of_word (x := x) (by omega) (word_fin hx)).2
        have g : OnGrid ((2 : ℝ) ^ (-53 : ℤ)) := by
          simpa using onGrid_of_int 1 (-53) (by norm_num) (by norm_num)
        have h6 := Model.roundAt_mono fmt (x := (2 : ℝ) ^ (-53 : ℤ)) (y := 1 + val x)
          (by rw [zpow_neg]; norm_num; linarith only [h5])
        rwa [roundAt_of_onGrid g] at h6
      have h7 : (0 : ℝ) < 2 ^ (-53 : ℤ) := zpow_pos (by norm_num) _
      linarith only [h2, h3, h7]
    have hw : (word64 (d64 0x3ff0000000000000 + x)).toNat < 2 ^ 63 := by
      rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]; exact hs
    refine ⟨hw, ?_⟩
    have hov : 1 + val x < ovf64 := by linarith only [hvx]
    refine ⟨fun _ => ⟨f, v⟩, fun h => ?_⟩
    rw [abs_of_pos hx1] at h
    exact absurd h (not_le.2 hov)
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hn1)]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hn1)] at hf
  obtain ⟨hbig, hx52⟩ := big_of_word hx ht
  have htiny : ¬ (absW x).toNat < wTiny := by
    have h2 : (absW x).toNat = (word64 x &&& 0x7fffffffffffffff#64).toNat := rfl
    have h3 : wTiny < wTiny126 := by unfold wTiny wTiny126; norm_num
    omega
  have hP := Mathri.Compoundn.cnHL_pair hL nf hx h1 htiny
  obtain ⟨fh, fl, hs, hnl, hrel, hnh⟩ := pn_split n
  obtain ⟨fth, hcr⟩ := gcrude hP fh fl (by rw [abs_le] at hnh ⊢; exact hnh) hnl hrel
  rw [hs] at hcr
  have hmr : 0 < (1 + val x) ^ n.toInt := hr0
  refine ⟨by rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by decide), ?_⟩
  apply rn64_mask hmr
  rw [← er]
  have eth : cnTh nf L x (cvt64F n) (pnNl n) =
      gTh (cnHL nf L x).1 (cvt64F n) (pnNl n) := rfl
  have etl : cnTl nf L x (cvt64F n) (pnNl n) =
      gTl nf (cnHL nf L x).1 (cnHL nf L x).2 (cvt64F n) (pnNl n) := rfl
  rw [eth, etl] at hf ⊢
  refine pcBody_crB hE fth hcr (fun hth => ?_) (fun a b hF => ?_) hf
  · obtain ⟨-, ftl, htl, het⟩ := gt (nf := nf) hP fh fl (by rw [abs_le] at hnh ⊢; exact hnh) hnl
      hrel (hth.trans (by norm_num))
    rw [hs] at het
    exact ⟨ftl, htl.trans (by norm_num), het.trans (by
      have : (1 : ℝ) / 2 ^ 80 ≤ 1 / 2 ^ 76 := by norm_num
      linarith only [this])⟩
  · have hX : |(n.toInt : ℝ) * Real.logb 2 (1 + val x)| ≤ 1100 := by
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
    have hp : CnPre x n := ⟨hx, h1, hbig, hn, hX⟩
    rw [er]
    exact cncAc_ok pool hacc hp hx52 hF

/-- **The core never fails on `CompoundnNF64`'s inputs.** -/
theorem cncMag_nfL {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (E : E64Words)
    {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64} (hacc : CnAccCR pool acc) {x : Binary64} {n :
        BitVec 64} (hd : CompoundnDom64 x n)
    (hn : n.toInt = 1 ∨ CnFarN (val x) n.toInt ∨ |val x| < 1 / 2 ^ 126) :
    cncMagFails nf L E (cncAcFails pool acc (powEqIR _)) x n = false := by
  obtain ⟨hx, h1, hx0, hnz⟩ := hd
  unfold cncMagFails
  by_cases ht : (word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126
  · rw [ite_eq_left (decide_eq_true ht)]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact ht)]
  by_cases hn1 : n = 1#64
  · rw [ite_eq_left (decide_eq_true hn1)]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hn1)]
  obtain ⟨hbig, hx52⟩ := big_of_word hx ht
  have hfar : CnFarN (val x) n.toInt := by
    rcases hn with h | h | h
    · exact absurd (BitVec.eq_of_toInt_eq (y := 1#64) (by rw [h]; rfl)) hn1
    · exact h
    · exact absurd h (not_lt.2 hbig)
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
  obtain ⟨fX, fT, hsum, hXlo⟩ := xt_spec hx h1 hx52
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
  obtain ⟨P, eb, hP53, -, -, -, hg⟩ := cell_repr (v := m - 1) (by omega)
  have hmid : |R - g54 (2 * (m - 1) + 1)| < R / 2 ^ 248 := by
    rw [(val_nat_word (w := m - 1) (by omega)).2] at g3
    have e2 : (if m = 0x7ff0000000000000 then (2 : ℝ) ^ (1024 : ℤ)
        else val (ExecFloat.Binary.ofNatBits m : Binary64)) = wordVal m := by
      split_ifs with h
      · rw [h, wordVal_inf]
      · exact (val_nat_word (w := m) (by omega)).2
    rw [e2, ← g54_mid hm1 g2] at g3
    exact g3
  set u := ow w &&& 0x7fffffffffffffff#64 with hudef
  have g1' := hg 1 (by norm_num)
  have hfar' := cn_far (onGrid_val hx) h1 hbig hfar (Q := ((2 * P + 1 : ℕ) : ℤ))
    (f := (eb : ℤ) - 1075) (by rw [Nat.abs_cast]; exact_mod_cast (show 2 * P + 1 < 2 ^ 54 by omega))
    (by rw [Int.cast_natCast, ← g1']; exact hmid)
  rw [Int.cast_natCast, ← g1'] at hfar'
  have hmid' := g54_mid hm1 g2
  rcases hfar' with h | ⟨hxpos, h⟩
  · have hn3 : n.toInt = -1 ∨ n.toInt = 2 ∨ n.toInt = -2 := by
      rcases hfar with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h.1)
    have hT0 := cn_exact_T0 hx h1 hx52 hn3 hP53 (f := (eb : ℤ) - 1075) (by rw [h, g1'])
    have hTw : (word64 (Mathri.Log1p.log1pT x).2 &&& 0x7fffffffffffffff#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [ax_toNatD]
      show _ = 0
      by_contra hc
      exact (val_word_sign _ fT).2.2.1 hc hT0
    have hXv : val (Mathri.Log1p.log1pT x).1 = 1 + val x := by linarith only [hsum, hT0]
    have hXpos : 0 < val (Mathri.Log1p.log1pT x).1 := lt_of_lt_of_le (by positivity) hXlo
    have hE := (cnEqMid_iff pool fX hXpos (u := u) hnz (by omega) (by omega)).2
      (by rw [hXv, hu, ← hmid']; exact h)
    rw [hE, decide_eq_true hTw]
    simp
  · have hxs : (word64 x).toNat < (0x8000000000000000#64).toNat := by
      have h8 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
      rw [h8, word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
      by_contra hc
      have := (val_word_sign x hx).2.1 (not_lt.1 hc)
      linarith only [this, hxpos]
    have hE := (cnEqMid_iff pool hx hxpos (u := u) hnz (by omega) (by omega)).2
      (by rw [hu, ← hmid']; exact h)
    rw [hE, decide_eq_true hxs]
    simp

end

end Mathri.Compoundn
