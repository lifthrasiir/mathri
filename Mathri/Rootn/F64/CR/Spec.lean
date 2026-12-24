/-
The promise of the correctly rounded binary64 `rootn` and its proof outline.

`rootn_cr` may fail (`Mathri.IR.Exp.fail`): no search of the hardest cases of `x^(1/n)` exists, so
no TMD axiom backs it. `RootnSpec64CR` says that a run that does not fail is correctly rounded (with
no axiom), and that no run with `n ∈ {-4, …, 4}` fails (`RootnNF64`: the side test of `n = -4`,
Liouville's bound `Mathri.Rootn.rt_far54`, and `n = 1` exact).

The definitions `RootnNF64`, `RootnSpec64CR`, `CertifiedRootnCR` belong with `Mathri.Rootn.Spec`;
they live here until the family's promise takes them (phase 2).

Steps:

    rtcMagW_cr    the core's word rounds |x|^(1/n) unless it fails: n = 1 exact; the fast path
                  (`Mathri.Pow.pcBody_crB` on `Mathri.Rootn.rt_t`); the accurate path
                  (`Mathri.Rootn.rtAcc4_spec` through `rtAcc4IR_eval`)
    rtcMag_nf     the core never fails for n ∈ {-4, …, 4}: `rtAcc4_und` excludes n = -4, `rtAcc_und`
                  puts a midpoint within 2^-248, `rt_far54` makes it the root, `rt_noMid`
                  excludes that
    rootnCR_exact, rootnCR_noFail: the shell (`rootnIR`, `rootnGF`)
-/
module

public import Mathri.Rootn.F64.CR.AccMidNFSpec
public import Mathri.Rootn.Spec
public import Mathri.Rootn.F64.CR.Fn
public import Mathri.Rootn.F64.CR.LinAcc
public import Mathri.Rootn.F64.CR.Far
public import Mathri.Rootn.F64.CR.Acc4
public import Mathri.Pow.F64.CR.ShellN
import Mathri.Rootn.F64.CR.Words
public import Mathri.Rootn.F64.CR.AccMidSpec
import Mathri.F64.Ovf
import Mathri.F64.Sign
import Mathri.Rootn.F64.Core
import Mathri.Pow.F64.CR.AccCall
import Mathri.Pow.F64.CR.CoreB
import Mathri.Pow.F64.CR.Edge
import Mathri.Pow.F64.CR.AccOut
import Mathri.Pow.F64.P0.Spec
import Mathri.Rootn.F64.Shell
import Mathri.F64.Bits
import Mathri.IR.LinWord
import Mathri.IR.LinNoFail
import Mathri.Pow.F64.CR.Spec

@[expose] public section

namespace Mathri.Rootn

open Mathri.Log2 (DdWords ddQOK l2TabOKG L64Words L64Inst L64AccData L64AccOK l64AccW l64AccLin_pre)

variable {nf : Bool}

open Mathri.Pow Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (E64Words E64Inst)

/-! ## The shell's failures -/

/-- Where `rootnG`'s run fails, around the core's failures: only in the core's branch. -/
def rootnGF (magF : BitVec 64 → BitVec 64 → Bool) (x : Binary64) (n : BitVec 64) : Bool :=
  let ux := word64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if decide (n = 0#64) then false
  else if decide ((0x7ff0000000000000#64).toNat < ax.toNat) then false
  else if decide (ax.toNat < (1#64).toNat) then false
  else if decide (ax = 0x7ff0000000000000#64) then false
  else if decide ((n &&& 1#64) = 1#64) then magF ax n
  else if decide ((ux &&& 0x8000000000000000#64) = 0x8000000000000000#64) then false
  else magF ax n

/-- **`rootn`'s run fails only where the core does, in its branch.** -/
theorem rootnIR_fails {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64}
    {magFl : BitVec 64 → BitVec 64 → Bool} (hf : PnMagFOK mag magFl) (x : Binary64)
        (n : BitVec 64) :
    (rootnIR mag).failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      rootnGF magFl x n := by
  simp only [rootnIR, rootnRestIR, Exp.failsP, Exp.evalP, Env.get, hf, Bool.false_or,
    Bool.or_false, ite_self]
  simp only [rootnGF, word64]
  split_ifs <;> rfl

/-! ## The core -/

/-! ## The words of the accurate path -/

/-- **The words of `rootn_accurate`**: `RN(|n|)` and `q0 = 2/m` are `RtWords` for `|n| ≥ 2`. -/
theorem rt_words {n : BitVec 64} (hn : 2 ≤ |n.toInt|) :
    RtWords (rtN n.toNat) (word64 (rtDN n)).toNat (word64 (rtQ0 n)).toNat :=
  rt_words1 (by omega)

section
variable (pool : ℕ → Binary32)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `n ≠ 0` has `|n| ≥ 1`. -/
theorem rt_one_le {n : BitVec 64} (hn : n ≠ 0) : 1 ≤ |n.toInt| :=
  Int.one_le_abs fun h => hn (BitVec.eq_of_toInt_eq (by rw [h]; rfl))

/-- What `rtAcc4IR` and `rtAcc4_spec` need of the words. -/
theorem rt_pre {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {ax n : BitVec 64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (hn : n ≠ 0) :
    RtWords (rtN n.toNat) (word64 (rtDN n)).toNat (word64 (rtQ0 n)).toNat ∧
      RtPre D (pcWW ax).toNat ∧
      rtT (paLog D (pcWW ax).toNat).1 (paLog D (pcWW ax).toNat).2 (rtN n.toNat)
        (word64 (rtDN n)).toNat (word64 (rtQ0 n)).toNat < 2 ^ 267 := by
  have hw := rt_words1 (rt_one_le hn)
  rw [pcWW_toNat]
  refine ⟨hw, ?_, ?_⟩
  · unfold RtPre
    rw [hRn]; exact (l64AccLin_pre hL hDL hx hpos).1
  · have hb := (Mathri.Log2.abs_logb2_le64 hx hpos).trans (show (1074 : ℝ) ≤ 1075 by norm_num)
    exact (rtToff_err (nneg := false) hw hb (paLog_err hL hDL hD hRn hx hpos)).2

/-- A word is the word of its number. -/
theorem rt_ow_toNat (w : BitVec 64) : ow w.toNat = w :=
  BitVec.eq_of_toNat_eq (ow_toNat w.isLt)

/-- The accurate word program computes `rtAcc4W`. -/
private theorem rtAccF_eq (pool : ℕ → Binary32) {L : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ax n : BitVec 64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax))
    (hn : n ≠ 0) :
    rtAccF pool (rtAcc4IR D side4IR) (pcWW ax) n =
      rtAcc4W pool side4IR D (ow (l64AccW (ofW64 ax))) n (word64 (rtDN n)) (word64 (rtQ0 n)) := by
  obtain ⟨hw, hP, hT⟩ := rt_pre hL hDL hD hRn hx hpos hn
  have e : pcWW ax = ow (l64AccW (ofW64 ax)) := by
    rw [← pcWW_toNat]; exact (rt_ow_toNat _).symm
  unfold rtAccF
  rw [← e]
  exact rtAcc4IR_eval pool hLin side4IR hP hw hT

/-! ### The accurate word programs -/

/-- What the core needs of the accurate word program of `rootn_cr`: a word other than `wUnd` is
`RN(|x|^(1/n))`, and `wUnd` comes from `rtAcc`, for `n ≠ -4`. -/
def RtAccCR (D : PAccData) (acc : Exp [.u64, .u64, .u64, .u64] .u64) : Prop :=
  ∀ ax n : BitVec 64, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → n ≠ 0 →
    (rtAccF pool acc (pcWW ax) n ≠ wUnd →
      RN64 (ExecFloat.Binary.ofNatBits (rtAccF pool acc (pcWW ax) n).toNat)
        (val (ofW64 ax) ^ ((1 : ℝ) / n.toInt))) ∧
    (rtAccF pool acc (pcWW ax) n = wUnd →
      rtAcc D (l64AccW (ofW64 ax)) n.toNat (word64 (rtDN n)).toNat (word64 (rtQ0 n)).toNat =
        paUnd ∧ n.toInt ≠ -4)

/-- The mid path in front of `rtAcc4IR` (the FMA ladder). -/
theorem rtAccCR_mid {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData} (hDL : L64AccOK L DL = true) {D : PAccData}
    (hD : PAccOK D) (hRn : D.Rn = DL.Rn) (hLin : paLinOK D = true) (nm na : String) :
    RtAccCR pool D (rtAccMIR nm na (rtMidIR L E Q) (rtAcc4IR D side4IR)) := by
  intro ax n hx hpos hn
  have e4 := rtAccF_eq pool hL hDL hD hRn hLin hx hpos hn
  have hw := rt_words1 (rt_one_le hn)
  have ew : pcWW ax = ow (l64AccW (ofW64 ax)) := by
    rw [← pcWW_toNat]; exact (rt_ow_toNat _).symm
  have e : rtAccF pool (rtAccMIR nm na (rtMidIR L E Q) (rtAcc4IR D side4IR)) (pcWW ax) n =
      rtAccM4W pool L E Q D (ow (l64AccW (ofW64 ax))) n (word64 (rtDN n)) (word64 (rtQ0 n)) := by
    rw [ew] at e4 ⊢
    exact rtAccM4IR_eval pool nm na L E Q D _ _ _ _ e4
  rw [e]
  exact ⟨fun hne => rtAccM4_spec pool hL htab hE hQ hDL hD hRn hx hpos hw rtDN_mid hne,
    fun h => rtAccM4_und pool hL hDL hD hRn hx hpos hw h⟩

/-- The FMA-free mid path in front of the accurate program (the FMA-free ladder). -/
theorem rtAccCR_midN {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData} (hDL : L64AccOK L DL = true) {D : PAccData}
    (hD : PAccOK D) (hRn : D.Rn = DL.Rn) (hLin : paLinOK D = true) (nm na : String) :
    RtAccCR pool D (rtAccMIR nm na (rtMidNIR L E Q) (rtAcc4IR D side4IR)) := by
  intro ax n hx hpos hn
  have e4 := rtAccF_eq pool hL hDL hD hRn hLin hx hpos hn
  have hw := rt_words1 (rt_one_le hn)
  have ew : pcWW ax = ow (l64AccW (ofW64 ax)) := by
    rw [← pcWW_toNat]; exact (rt_ow_toNat _).symm
  have e : rtAccF pool (rtAccMIR nm na (rtMidNIR L E Q) (rtAcc4IR D side4IR)) (pcWW ax) n =
      rtAccMN4W pool L E Q D (ow (l64AccW (ofW64 ax))) n (word64 (rtDN n)) (word64 (rtQ0 n)) := by
    rw [ew] at e4 ⊢
    exact rtAccMN4IR_eval pool nm na L E Q D _ _ _ _ e4
  rw [e]
  exact ⟨fun hne => rtAccMN4_spec pool hL htab hE hQ hDL hD hRn hx hpos hw rtDN_mid hne,
    fun h => rtAccMN4_und pool hL hDL hD hRn hx hpos hw h⟩

/-- **The accurate word program of `rootn_cr`**: the mid path (FMA-free without FMA) in
front of `rtAcc4IR`. -/
def rtAccP (nf : Bool) (D : PAccData) (L : L64Words) (E : E64Words) (Q : DdWords) :
    Exp [.u64, .u64, .u64, .u64] .u64 :=
  if nf then
    rtAccMIR "rootn_mid_nofma" "rootn_accurate_int" (rtMidNIR L E Q) (rtAcc4IR D side4IR)
  else rtAccMIR "rootn_mid" "rootn_accurate_int" (rtMidIR L E Q) (rtAcc4IR D side4IR)

theorem rtAccP_ok {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData} (hDL : L64AccOK L DL = true) {D : PAccData}
    (hD : PAccOK D) (hRn : D.Rn = DL.Rn) (hLin : paLinOK D = true) (nf : Bool) :
    RtAccCR pool D (rtAccP nf D L E Q) := by
  cases nf
  · exact rtAccCR_mid pool hL htab hE hQ hDL hD hRn hLin _ _
  · exact rtAccCR_midN pool hL htab hE hQ hDL hD hRn hLin _ _

/-- **The core's word rounds `|x|^(1/n)` to nearest** unless it fails, below `2^63`. -/
theorem rtcMagW_cr {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {D : PAccData}
    {acc : Exp [.u64, .u64, .u64, .u64] .u64} (hacc : RtAccCR pool D acc)
    {ax n : BitVec 64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (hn : n ≠ 0)
    (hf : rtcMagFails nf L E (rtAcFails pool acc) ax n = false) :
    (rtcMagW nf L E (rtAcW pool acc) ax n).toNat < 2 ^ 63 ∧
      RN64 (ofW64 (rtcMagW nf L E (rtAcW pool acc) ax n))
        (val (ofW64 ax) ^ ((1 : ℝ) / n.toInt)) := by
  unfold rtcMagW
  unfold rtcMagFails at hf
  by_cases h1 : n = 1#64
  · rw [ite_eq_left (decide_eq_true h1)]
    have hbits : ExecFloat.Binary.toNatBits (ofW64 ax) = ax.toNat := toNatBits_ofW64 ax
    have hax : ax.toNat < 2 ^ 63 := by
      by_contra h
      have := ((val_word_sign (ofW64 ax) hx).2.1) (by omega)
      linarith only [this, hpos]
    have e : val (ofW64 ax) ^ ((1 : ℝ) / n.toInt) = val (ofW64 ax) := by
      rw [h1, show (1#64).toInt = 1 from rfl, Int.cast_one, one_div_one, Real.rpow_one]
    rw [e]
    have hlt : val (ofW64 ax) < ovf64 := by
      have h := (le_abs_self _).trans (abs_val_le_max hx)
      rw [posMax_eq] at h
      refine lt_of_le_of_lt h ?_
      rw [ovf64_def]
      norm_num
    exact ⟨hax, rn64_fin hpos.le hlt hx (roundAt_of_onGrid (onGrid_val hx)).symm⟩
  rw [ite_eq_right (fun h => h1 (of_decide_eq_true h))] at hf ⊢
  have hn0 : n.toInt ≠ 0 := fun h => hn (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hN0 : (n.toInt : ℝ) ≠ 0 := by exact_mod_cast hn0
  obtain ⟨fh, fl, hs, -, hrel, hnh⟩ := pn_split n
  have hnh1 := rt_nh_half hs hn0 hrel
  have hN : val (cvt64F n) + val (pnNl n) ≠ 0 := by rw [hs]; exact hN0
  obtain ⟨fth, ftl, htl, het⟩ := rt_t (nf := nf) hL hx hpos fh fl hnh hnh1 hrel (pnNl_cases n) hN
  have hcr := rt_crude (nf := nf) hL hx hpos fh fth hnh1 hrel hN
  rw [hs] at het hcr
  have hr0 : 0 < (2 : ℝ) ^ (Real.logb 2 (val (ofW64 ax)) / n.toInt) := Mathri.Real.two_rpow_pos _
  rw [rt_rpow hpos _ hn0]
  refine ⟨by rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by decide), ?_⟩
  apply rn64_mask hr0
  refine pcBody_crB hE fth hcr (fun _ => ⟨ftl, htl, ?_⟩) (fun _ _ hF => ?_) hf
  · have h0 := abs_nonneg (Real.logb 2 (val (ofW64 ax)) / n.toInt)
    have h2 : (1 : ℝ) / 2 ^ 78 ≤ 1 / 2 ^ 76 := by norm_num
    have h3 : (37 : ℝ) / 2 ^ 69 ≤ 1185 / 2 ^ 74 := by norm_num
    exact het.trans (add_le_add (mul_le_mul_of_nonneg_right h3 h0) h2)
  · unfold rtAcFails at hF
    have hne := of_decide_eq_false hF
    unfold rtAcW
    rw [ite_eq_right (fun h => hne (of_decide_eq_true h))]
    have h := (hacc ax n hx hpos hn).1 hne
    rw [rt_rpow hpos _ hn0] at h
    exact h

/-- **The core never fails for `-4 ≤ n ≤ 4`.** -/
theorem rtcMag_nf {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (E : E64Words) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {acc : Exp [.u64, .u64, .u64, .u64] .u64} (hacc : RtAccCR pool D acc)
    {ax n : BitVec 64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax))
    (hn0 : n ≠ 0) (hn1 : -4 ≤ n.toInt) (hn2 : n.toInt ≤ 4) :
    rtcMagFails nf L E (rtAcFails pool acc) ax n = false := by
  unfold rtcMagFails
  by_cases h1 : n = 1#64
  · rw [ite_eq_left (decide_eq_true h1)]
  rw [ite_eq_right (fun h => h1 (of_decide_eq_true h))]
  have hF : rtAcFails pool acc (pcWW ax) n = false := by
    unfold rtAcFails
    refine decide_eq_false fun h => ?_
    have hw := rt_words1 (rt_one_le hn0)
    obtain ⟨hu, hm4⟩ := (hacc ax n hx hpos hn0).2 h
    obtain ⟨m, hm, hd⟩ := rtAcc_und hL hDL hD hRn hx hpos hw hu
    have hni0 : n.toInt ≠ 0 := fun h => hn0 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
    have hni1 : n.toInt ≠ 1 := fun h => h1 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
    have hfar : RtFarN n.toInt := by unfold RtFarN; omega
    have hm' := hm
    obtain ⟨P, eb, hP, -, -, hPm⟩ := hm'
    have hQ : |((2 * P + 1 : ℕ) : ℤ)| < 2 ^ 54 := by
      rw [Nat.abs_cast]
      have : 2 * P + 1 < 2 ^ 54 := by
        have e : (2 : ℕ) ^ 54 = 2 * 2 ^ 53 := by rw [← pow_succ']
        omega
      exact_mod_cast this
    have hmQ : (((2 * P + 1 : ℕ) : ℤ) : ℝ) * 2 ^ ((eb : ℤ) - 1075) = m := by
      rw [hPm, Int.cast_natCast]
    have := rt_far54 (onGrid_val hx) hpos hfar (Q := ((2 * P + 1 : ℕ) : ℤ))
      (f := (eb : ℤ) - 1075) hQ (by rw [hmQ]; exact hd)
    exact rt_noMid_ne hx hpos hni0 hni1 hm (this.trans hmQ)
  rw [hF]
  unfold pcBodyFails
  split_ifs <;> rfl

end

/-! ## The program -/

/-- The accurate word program never fails. -/
theorem rtAccP_nf (nf : Bool) (D : PAccData) (L : L64Words) (E : E64Words) (Q : DdWords)
    (ρ : Env [.u64, .u64, .u64, .u64]) :
    (rtAccP nf D L E Q).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false := by
  cases nf
  · exact rtAccM4_nf _ _ _ L E Q D ρ
  · exact rtAccMN4_nf _ _ _ L E Q D ρ

/-- A positive finite value has one word: the case of a normal second word. -/
private theorem rt_word_inj' {a b : BitVec 64} (ha : Fin64 (ofW64 a)) (hb : Fin64 (ofW64 b))
    (ha0 : 0 < val (ofW64 a)) (hb0 : 0 < val (ofW64 b)) (h : val (ofW64 a) = val (ofW64 b))
    (hn : 2 ^ 52 ≤ b.toNat) (ha63 : a.toNat < 2 ^ 63) (hb63 : b.toNat < 2 ^ 63) : a = b := by
  have h1 := (word_cmp ha (c := b.toNat) hn).1
  have h3 := (word_cmp ha (c := b.toNat) hn).2.2
  have e := (word_cmp hb (c := b.toNat) hn).2.1
    (by rw [toNatBits_ofW64, Nat.mod_eq_of_lt hb63])
  rw [toNatBits_ofW64, Nat.mod_eq_of_lt ha63, abs_of_pos ha0, h, ← abs_of_pos hb0, e] at h1 h3
  refine BitVec.eq_of_toNat_eq ?_
  rcases lt_trichotomy a.toNat b.toNat with c | c | c
  · exact absurd (h1 c) (lt_irrefl _)
  · exact c
  · exact absurd (h3 c) (lt_irrefl _)

/-- A positive finite value has one word. -/
private theorem rt_word_inj {a b : BitVec 64} (ha : Fin64 (ofW64 a)) (hb : Fin64 (ofW64 b))
    (ha0 : 0 < val (ofW64 a)) (hb0 : 0 < val (ofW64 b)) (h : val (ofW64 a) = val (ofW64 b)) :
    a = b := by
  have hlt : ∀ c : BitVec 64, Fin64 (ofW64 c) → 0 < val (ofW64 c) → c.toNat < 2 ^ 63 := by
    intro c hc hc0
    by_contra hge
    have := (val_word_sign (ofW64 c) hc).2.1 (by rw [toNatBits_ofW64]; omega)
    linarith only [this, hc0]
  have ha63 := hlt a ha ha0
  have hb63 := hlt b hb hb0
  by_cases hbn : 2 ^ 52 ≤ b.toNat
  · exact rt_word_inj' ha hb ha0 hb0 h hbn ha63 hb63
  by_cases han : 2 ^ 52 ≤ a.toNat
  · exact (rt_word_inj' hb ha hb0 ha0 h.symm han hb63 ha63).symm
  have key : ∀ c : BitVec 64, c.toNat < 2 ^ 52 →
      val (ofW64 c) = (c.toNat : ℝ) * 2 ^ (-1074 : ℤ) := by
    intro c hc
    have h0 := val_of_word_sub (ofW64 c) (by rw [toNatBits_ofW64]; omega)
    rw [toNatBits_ofW64, ite_eq_right (by omega), one_mul, Nat.mod_eq_of_lt hc] at h0
    exact h0
  rw [key a (by omega), key b (by omega)] at h
  have := mul_right_cancel₀ (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne' h
  exact BitVec.eq_of_toNat_eq (by exact_mod_cast this)

/-- **The core's branch**: on a finite `x ≠ 0` of the domain, a run that does not fail has the core
not fail on `(|x|, n)`. -/
theorem rootnGF_mag {magFl : BitVec 64 → BitVec 64 → Bool} {x : Binary64} {n : BitVec 64}
    (hf : rootnGF magFl x n = false) (hd : RootnDom64 x n) :
    magFl (word64 x &&& 0x7fffffffffffffff#64) n = false := by
  obtain ⟨hxf, hx0, hn, hpo⟩ := hd
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx0
  have hax : (word64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    ax_toNatD x
  have c1 : ¬ (0x7ff0000000000000#64).toNat < (word64 x &&& 0x7fffffffffffffff#64).toNat := by
    rw [hax, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega
  have c2 : ¬ (word64 x &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat := by
    rw [hax, show (1#64).toNat = 1 from rfl]; omega
  have c3 : ¬ word64 x &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64 := fun e => by
    have := congrArg BitVec.toNat e
    rw [hax, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this
    omega
  unfold rootnGF at hf
  simp only [decide_eq_true_eq] at hf
  rw [ite_eq_right (show ¬ n = 0#64 from hn), ite_eq_right c1, ite_eq_right c2,
    ite_eq_right c3] at hf
  by_cases ho : n &&& 1#64 = 1#64
  · rwa [ite_eq_left ho] at hf
  rw [ite_eq_right ho, ite_eq_right] at hf
  · exact hf
  intro hs
  have hxp : 0 < val x := by
    rcases hpo with h | h
    · exact h
    · refine absurd ?_ ho
      apply BitVec.eq_of_toNat_eq
      have h2 : n.toNat % 2 = 1 := by
        unfold OddN at h
        rw [BitVec.toInt_eq_toNat_cond] at h
        split_ifs at h <;> omega
      rw [BitVec.toNat_and, show (1#64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, pow_one, h2]
  have hb : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hge
    have := (val_word_sign x hxf).2.1 (by omega)
    linarith only [this, hxp]
  have h2 := congrArg BitVec.toNat hs
  rw [sx_toNatD, ite_eq_left hb,
    show (0x8000000000000000#64).toNat = 0x8000000000000000 from rfl] at h2
  exact absurd h2 (by norm_num)

/-- **The shell does not fail** where the core does not on finite `x > 0`. -/
theorem rootnGF_nf {magF : BitVec 64 → BitVec 64 → Bool} {n : BitVec 64}
    (h : n ≠ 0 → ∀ ax, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → magF ax n = false)
    (x : Binary64) : rootnGF magF x n = false := by
  have hax : (word64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    ax_toNatD x
  have key : n ≠ 0 →
      ¬ (0x7ff0000000000000#64).toNat < (word64 x &&& 0x7fffffffffffffff#64).toNat →
      ¬ (word64 x &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat →
      ¬ word64 x &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64 →
      magF (word64 x &&& 0x7fffffffffffffff#64) n = false := by
    intro hn c1 c2 c3
    rw [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at c1
    rw [show (1#64).toNat = 1 from rfl] at c2
    have hlt : (word64 x &&& 0x7fffffffffffffff#64).toNat < 0x7ff0000000000000 := by
      have : ¬ (word64 x &&& 0x7fffffffffffffff#64).toNat = 0x7ff0000000000000 :=
        fun e => c3 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      omega
    have hw : ExecFloat.Binary.toNatBits (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) =
        (word64 x &&& 0x7fffffffffffffff#64).toNat := toNatBits_ofW64 _
    have hfx : Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) :=
      fin_of_magword (by rw [hw, Nat.mod_eq_of_lt (by omega)]; exact hlt)
    obtain ⟨hs1, -, hs3, -⟩ := val_word_sign _ hfx
    refine h hn _ hfx (lt_of_le_of_ne (hs1 (by rw [hw]; omega)) (Ne.symm (hs3 ?_)))
    rw [hw]; omega
  unfold rootnGF
  simp only [decide_eq_true_eq]
  split_ifs <;> first | rfl | exact key ‹_› ‹_› ‹_› ‹_›

/-- The program's value is `rootnG` around `rtcMagW`, and it fails as `rootnGF`, for any accurate
word program that does not fail. -/
private theorem rtc_run (name : String) (acc : Exp [.u64, .u64, .u64, .u64] .u64)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false) (L : L64Words)
    (E : E64Words) :
    Fn2ND.run ⟨"mathri_rootn_cr", rootnIR fun ax n => rtcCallIR nf name acc L E ax n⟩ =
        rootnG (rtcMagW nf L E (rtAcW (fun w => ExecFloat.Binary.ofNatBits w) acc)) ∧
      Fn2ND.fails ⟨"mathri_rootn_cr", rootnIR fun ax n => rtcCallIR nf name acc L E ax n⟩ =
        rootnGF (rtcMagFails nf L E (rtAcFails (fun w => ExecFloat.Binary.ofNatBits w) acc)) := by
  have hok : PnMagOK (fun ax n => rtcCallIR nf name acc L E ax n)
      (rtcMagW nf L E (rtAcW (fun w => ExecFloat.Binary.ofNatBits w) acc)) := by
    intro Γ' ax n ρ
    unfold rtcCallIR
    exact rtcMagWIR_eval _ _ L E _ _
  have hfok : PnMagFOK (fun ax n => rtcCallIR nf name acc L E ax n)
      (rtcMagFails nf L E (rtAcFails (fun w => ExecFloat.Binary.ofNatBits w) acc)) := by
    intro Γ' ax n ρ
    unfold rtcCallIR
    rw [pnCall_fails, rtcMagWIR_fails _ hacc]
  refine ⟨?_, ?_⟩
  · funext x n
    exact rootnIR_eval hok x n
  · funext x n
    exact rootnIR_fails hfok x n

/-- The program of `rootn_cr`: `rootn_p0`'s shell around the core's call `name`. -/
def rootnCRIR (nf : Bool) (name : String) (D : PAccData) (L : L64Words) (E : E64Words)
    (Q : DdWords) : Exp [.u64, .f64] .f64 :=
  rootnIR fun ax n => rtcCallIR nf name (rtAccP nf D L E Q) L E ax n

/-- **`rootn_cr` keeps its promise**, with no axiom. -/
theorem rootnCR_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true) {Q : DdWords}
    (hQ : ddQOK Q = true) (name : String) :
    RootnSpec64CR (Fn2ND.run ⟨"mathri_rootn_cr", rootnCRIR nf name D L E Q⟩)
      (Fn2ND.fails ⟨"mathri_rootn_cr", rootnCRIR nf name D L E Q⟩) := by
  obtain ⟨hrun, hfail⟩ := rtc_run (nf := nf) name (rtAccP nf D L E Q) (rtAccP_nf nf D L E Q) L E
  unfold rootnCRIR
  rw [hrun, hfail]
  refine ⟨fun x n hd hf => ?_, rootnG_ends _, fun x n h1 h2 => ?_⟩
  swap
  · exact rootnGF_nf (fun hn ax hx hpos => rtcMag_nf _ hI E hDL hD hRn
      (rtAccP_ok _ hI htab hE hQ hDL hD hRn hLin nf) hx hpos hn h1 h2) x
  have hc := rootnGF_mag hf hd
  obtain ⟨hxf, hx0, hn, -⟩ := id hd
  set ax0 := word64 x &&& 0x7fffffffffffffff#64 with hax0
  have haf : Fin64 (ofW64 ax0) := by rw [hax0, ofW64_ax]; exact abs_fin hxf
  have hav : val (ofW64 ax0) = |val x| := by rw [hax0, ofW64_ax]; exact val_abs hxf
  have ha0 : 0 < val (ofW64 ax0) := by rw [hav]; exact abs_pos.2 hx0
  have hni : n.toInt ≠ 0 := fun h => hn (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have he : (1 : ℝ) / n.toInt ≠ 0 := one_div_ne_zero (by exact_mod_cast hni)
  have h := rootnG_dom (mag := rtcMagW nf L E (rtAcW (fun w => ExecFloat.Binary.ofNatBits w)
      (rtAccP nf D L E Q)))
    (fun z r => r ≠ 0 ∧ (|r| = val (ofW64 ax0) ^ ((1 : ℝ) / n.toInt) → RN64 z r))
    (fun m r hm h => ⟨neg_ne_zero.2 h.1,
      fun e => rn64_neg hm h.1 (h.2 (by rwa [abs_neg] at e))⟩)
    (x := x) (n := n) (fun _ ax hx hpos => ?_) hd
  · refine h.2 ?_
    rw [hav]
    unfold rootR
    split_ifs with hs
    · rw [abs_neg, abs_of_neg hs, abs_of_nonneg (Real.rpow_nonneg (by linarith only [hs]) _)]
    · rw [abs_of_nonneg (not_lt.1 hs), abs_of_nonneg (Real.rpow_nonneg (not_lt.1 hs) _)]
  have hr := Real.rpow_pos_of_pos hpos ((1 : ℝ) / n.toInt)
  have hlt : (rtcMagW nf L E (rtAcW (fun w => ExecFloat.Binary.ofNatBits w)
      (rtAccP nf D L E Q)) ax n).toNat < 2 ^ 63 := by
    unfold rtcMagW
    split_ifs
    · by_contra hge
      have := (val_word_sign (ofW64 ax) hx).2.1 (by rw [toNatBits_ofW64]; omega)
      linarith only [this, hpos]
    · rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
  refine ⟨hlt, hr.ne', fun e => ?_⟩
  rw [abs_of_pos hr] at e
  have hv : val (ofW64 ax) = val (ofW64 ax0) :=
    Real.rpow_left_injOn he (le_of_lt hpos) (le_of_lt ha0) e
  have hax : ax = ax0 := rt_word_inj hx haf hpos ha0 hv
  subst hax
  exact (rtcMagW_cr _ hI hE (rtAccP_ok _ hI htab hE hQ hDL hD hRn hLin nf) hx hpos hn hc).2

end Mathri.Rootn
