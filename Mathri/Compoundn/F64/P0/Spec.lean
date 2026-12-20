/-
The binary64 `compoundn` within an ulp. Below `|x| = 2^-450` the core returns `1`, within `2^-385`
of `(1 + x)^n` (`tiny_close`). From there its pair `(hn, ln)` is a `CnPair` for
`L = log2(1 + x)` (`cnHL_pair`: `cn_small_pair` below `2^-25`, `cn_main_pair` from there), and the
generic core (`gMag_spec`) on the split of `n` (`Mathri.Pow.pn_split`) is within an ulp of
`2^(n·L) = (1 + x)^n`, or `+∞` beyond the largest finite value (`cnMagW_p0`). The shell then keeps
`compoundn`'s promise (`compoundn_p0f`). With or without FMA (`nf`).
-/
module

public import Mathri.Compoundn.F64.Shell
public import Mathri.Compoundn.F64.Core
public import Mathri.Log2.F64.Spec
import Mathri.Compoundn.F64.Small
import Mathri.Compoundn.F64.Main
import Mathri.Pow.F64.P0.Spec
import Mathri.Pow.F64.Split
import Mathri.Pow.F64.Kernel
import Mathri.Pow.F64.Core
import Mathri.F64.Exact
import Mathri.Log2p1.F64.Shell
import Mathri.Real.Log2
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Pow
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (E64Words E64Inst)
open Mathri.Log2 (L64Words L64Inst)

variable {nf : Bool}

set_option exponentiation.threshold 2000

/-! ## The words are the models -/

set_option maxRecDepth 100000 in
private theorem cnHLWord_eq (L : L64Words) (x : Binary64) : cnHLWord nf L x = cnHL nf L x := by
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ofW64 (word64 (Mathri.Log1p.log1pT x).1))) =
      word64 (Mathri.Log1p.log1pT x).1 := word64_ofW64 _
  unfold cnHLWord cnHL cnHL0 cnSm cnMn cnC pdLn pdHn pdLog Mathri.Log2.l64Pre
  simp only [hw]
  by_cases hs : (absW x).toNat < wSmall
  · have hs' : (absW x).toNat < (BitVec.ofNat 64 wSmall).toNat := hs
    simp only [hs, hs', decide_true, ite_true]
  · have hs' : ¬ (absW x).toNat < (BitVec.ofNat 64 wSmall).toNat := hs
    have h7 : (0x7fd0000000000000#64).toNat = 0x7fd0000000000000 := rfl
    simp only [hs, hs', h7, decide_false, ite_false, Bool.false_eq_true, decide_eq_true_eq]
    split_ifs <;> dsimp only

set_option maxRecDepth 100000 in
/-- The word model is the core's, from `2^-450`. -/
private theorem cnMagWord_eq (L : L64Words) (E : E64Words) (x : Binary64) (n : BitVec 64)
    (ht : ¬ (absW x).toNat < wTiny) :
    ofW64 (cnMagWord nf L E x n) =
      gMag nf E (cnHL nf L x).1 (cnHL nf L x).2 (cvt64F n) (pnNl n) := by
  have ht' : ¬ (absW x).toNat < (BitVec.ofNat 64 wTiny).toNat := ht
  unfold cnMagWord gMag gTl gTl0 gTh gTh0 gC pdScale pdW pdY pdFl
  rw [cnHLWord_eq]
  simp only [ht', decide_false, Bool.false_eq_true, ite_false]
  split_ifs <;> (try rw [ofW64_word64]) <;> simp only [F64.d64]

/-! ## The pair -/

set_option maxRecDepth 8000 in
/-- **The pair** of a finite `x > -1`, `|x| ≥ 2^-450`: a `CnPair` for `log2(1 + x)`. -/
theorem cnHL_pair {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (nf : Bool) {x : Binary64} (hx : Fin64 x)
    (hl : -1 < val x) (ht : ¬ (absW x).toNat < wTiny) :
    CnPair (cnHL nf L x).1 (cnHL nf L x).2 (Mathri.Log2p1.log2p1R (val x)) := by
  rw [sp64_absW] at ht
  have h0 : 1 / 2 ^ 450 ≤ |val x| := by
    have k := word_cmp hx (c := wTiny) (by unfold wTiny; norm_num)
    have hw : wordAbs wTiny = 1 / 2 ^ 450 := by unfold wordAbs wTiny; norm_num
    rw [hw] at k
    rcases Nat.lt_or_ge wTiny (ExecFloat.Binary.toNatBits x % 2 ^ 63) with c | c
    · exact (k.2.2 c).le
    · exact (k.2.1 (by omega)).ge
  unfold cnHL cnHL0
  by_cases hs : (absW x).toNat < wSmall
  · simp only [hs, ↓reduceIte]
    rw [sp64_absW] at hs
    have h1 : |val x| < 1 / 2 ^ 25 := by
      have k := (word_cmp hx (c := wSmall) (by unfold wSmall; norm_num)).1 hs
      have hw : wordAbs wSmall = 1 / 2 ^ 25 := by unfold wordAbs wSmall; norm_num
      rwa [hw] at k
    exact cn_small_pair nf hx h0 h1
  · simp only [hs, ↓reduceIte]
    rw [sp64_absW] at hs
    have h25 : 1 / 2 ^ 25 ≤ |val x| := by
      have k := word_cmp hx (c := wSmall) (by unfold wSmall; norm_num)
      have hw : wordAbs wSmall = 1 / 2 ^ 25 := by unfold wordAbs wSmall; norm_num
      rw [hw] at k
      rcases Nat.lt_or_ge wSmall (ExecFloat.Binary.toNatBits x % 2 ^ 63) with c | c
      · exact (k.2.2 c).le
      · exact (k.2.1 (by omega)).ge
    have hd := (cn_dom_iff x).1 ⟨hx, hl⟩
    have h1 := (Mathri.Log2p1.lp64_dom_of_word (x := x) (by omega) (word_fin hx)).2
    exact cn_main_pair hI nf hx h1 h25 (by unfold wSmall at hs; omega)

/-! ## The core -/

/-- `(1 + x)^n` is within `2^-385` of `1` for `|x| < 2^-450`. -/
private theorem tiny_close {x : ℝ} {N : ℤ} (hx : |x| ≤ 1 / 2 ^ 450) (hN : |(N : ℝ)| ≤ 2 ^ 63) :
    |(1 + x) ^ N - 1| ≤ 1 / 2 ^ 385 := by
  have hx1 : 0 < 1 + x := by have := (abs_le.1 hx).1; linarith only [this]
  rw [← Real.rpow_intCast, pd_rpow hx1]
  have hL := Mathri.Real.abs_logb2_one_add_le (w := x) (by linarith only [hx])
  set a := (N : ℝ) * Real.logb 2 (1 + x)
  have ha : |a| ≤ 1 / 2 ^ 386 := by
    unfold a; rw [abs_mul]
    have := mul_le_mul hN hL (abs_nonneg _) (by positivity)
    have h2 : (2 : ℝ) ^ 63 * (1449 / 1000 * |x|) ≤ 2 ^ 63 * (1449 / 1000 * (1 / 2 ^ 450)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by norm_num)) (by positivity)
    linarith only [this, h2]
  have hs := Mathri.Pow.two_rpow_small (a := a) (ha.trans (by norm_num))
  have hL2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith only [this]
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : |a * Real.log 2| ≤ 1 / 2 ^ 386 := by
    rw [abs_mul, abs_of_pos hL0]
    have := mul_le_mul ha hL2.le hL0.le (by positivity); linarith only [this]
  have h2 : (a * Real.log 2) ^ 2 ≤ 1 / 2 ^ 386 := by
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have : (1 / 2 ^ 386 : ℝ) ^ 2 ≤ 1 / 2 ^ 386 := by norm_num
    linarith only [this, ‹|a * Real.log 2| ^ 2 ≤ (1 / 2 ^ 386) ^ 2›]
  have e : (2 : ℝ) ^ a - 1 = ((2 : ℝ) ^ a - (1 + a * Real.log 2)) + a * Real.log 2 := by ring
  rw [e]
  have := abs_add_le ((2 : ℝ) ^ a - (1 + a * Real.log 2)) (a * Real.log 2)
  linarith only [this, hs, h1, h2]

set_option maxRecDepth 100000 in
/-- **The core's word**: below `2^63` and within an ulp of `(1 + x)^n`, or `+∞` past the largest
finite value. -/
theorem cnMagW_p0 {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {x : Binary64} {n : BitVec 64}
    (hd : CompoundnDom64 x n) :
    (cnMagW nf L E x n).toNat < 2 ^ 63 ∧
      Close64 (ofW64 (cnMagW nf L E x n)) ((1 + val x) ^ n.toInt) 0 := by
  obtain ⟨hx, hl, -, hn⟩ := hd
  have hx1 : 0 < 1 + val x := by linarith only [hl]
  have hr0 : 0 < (1 + val x) ^ n.toInt := zpow_pos hx1 _
  refine ⟨?_, ?_⟩
  · unfold cnMagW
    rw [BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  obtain ⟨fh, fl, hs, hnl, hrel, hnh⟩ := pn_split n
  by_cases ht : (absW x).toNat < wTiny
  · -- the tiny arm: `1`
    have e : cnMagW nf L E x n = 0x3ff0000000000000#64 := by
      have ht' : (absW x).toNat < (BitVec.ofNat 64 wTiny).toNat := ht
      unfold cnMagW cnMagWord
      simp only [ht', decide_true, ite_true]
      decide
    rw [e]
    have hv : Fin64 (ofW64 0x3ff0000000000000#64) ∧ val (ofW64 0x3ff0000000000000#64) = 1 := by
      have := wOne64_spec
      exact this
    rw [sp64_absW] at ht
    have hxa : |val x| ≤ 1 / 2 ^ 450 := by
      have k := (word_cmp hx (c := wTiny) (by unfold wTiny; norm_num)).1 ht
      have hw : wordAbs wTiny = 1 / 2 ^ 450 := by unfold wordAbs wTiny; norm_num
      rw [hw] at k; exact k.le
    have hN : |(n.toInt : ℝ)| ≤ 2 ^ 63 := by
      have h1 := BitVec.toInt_lt (x := n)
      have h2 := BitVec.le_toInt n
      have : |n.toInt| ≤ 2 ^ 63 := by rw [abs_le]; constructor <;> norm_num at * <;> omega
      rw [← Int.cast_abs]; exact_mod_cast this
    have hc := tiny_close hxa hN
    refine Or.inl ⟨hv.1, ?_⟩
    rw [hv.2, zpow_zero, one_mul, abs_sub_comm]
    refine hc.trans ?_
    refine le_trans ?_ (ulp_ge _)
    have : 1 / 2 ≤ |(1 + val x) ^ n.toInt| := by
      rw [abs_of_pos hr0]; have := (abs_le.1 hc).1; linarith only [this]
    have h2 : (2 : ℝ) ^ (-53 : ℤ) * (1 / 2) ≤ 2 ^ (-53 : ℤ) * |(1 + val x) ^ n.toInt| :=
      mul_le_mul_of_nonneg_left this (by positivity)
    have h3 : (1 : ℝ) / 2 ^ 385 ≤ 2 ^ (-53 : ℤ) * (1 / 2) := by norm_num
    linarith only [h2, h3]
  · -- the arms
    have hP := cnHL_pair hL nf hx hl ht
    have hc := gMag_spec (nf := nf) hE hP fh fl (by rw [abs_le] at hnh ⊢; exact hnh) hnl hrel
    rw [hs] at hc
    have er : (2 : ℝ) ^ ((n.toInt : ℝ) * Mathri.Log2p1.log2p1R (val x)) = (1 + val x) ^ n.toInt := by
      rw [Mathri.Log2p1.log2p1R, ← pd_rpow hx1, Real.rpow_intCast]
    rw [er, ← cnMagWord_eq L E x n ht] at hc
    have hc' := close64_abs hr0 hc
    rw [word64_ofW64] at hc'
    exact hc'

/-- **`compoundn` within an ulp**, with no axiom. -/
theorem compoundn_p0f {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) :
    CompoundnSpec64 (compoundnG (cnMagW nf L E)) 0 := by
  refine ⟨fun x n hd => ?_, compoundnG_ends _⟩
  rw [compoundnG_dom _ hd]
  exact (cnMagW_p0 hL hE hd).2

end Mathri.Compoundn
