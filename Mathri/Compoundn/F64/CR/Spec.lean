/-
The promise of the correctly rounded binary64 `compoundn` and its proof outline.

`compoundn_cr` may fail (`Mathri.IR.Exp.fail`): no search of the hardest cases of `(1 + x)^n`
exists in general. `CompoundnSpec64CR` says that a run that does not fail is correctly rounded
(with no axiom), and that no run fails on `CompoundnNF64`: where Liouville's bound decides
(`n = ±1`, `n = 2`, `n = -2` on `Mathri.Compoundn.CnFarN`'s ranges, and `|x| < 2^-126` for every
`n`), and where `1 + x` is a binary64 (`CnTmdN`), by `Mathri.TMD.pow_tmd` (`pow_in_tmd` for
`compoundn_in`).

The definitions belong with `Mathri.Compoundn.Spec`; they live here until the family's promise
takes them (phase 2).

The core's theorems are in `Mathri.Compoundn.F64.CR.Core` (`cncMagW_cr`: the word rounds
`(1 + x)^n` unless it fails; `cncMag_nfL`: no failure on Liouville's ranges), on the lemmas of
`Mathri.Compoundn.F64.CR.Mid`; here the shell (`compoundnIR`) around them (`compoundnCR_spec`).
-/
module

public import Mathri.Compoundn.F64.CR.AccMidNFSpec
public import Mathri.Compoundn.F64.CR.AccMidSpec
public import Mathri.Compoundn.Spec
public import Mathri.Compoundn.F64.CR.Fn
public import Mathri.Compoundn.F64.CR.LinAcc
public import Mathri.Compoundn.F64.CR.Far
public import Mathri.Compoundn.F64.CR.Core
public import Mathri.Compoundn.F64.CR.NFTmd
public import Mathri.Pow.F64.CR.ShellN
import Mathri.Rootn.F64.IN.PowEq
import Mathri.IR.LinNoFail
import Mathri.Compoundn.F64.Shell
import Mathri.Pow.F64.Shell
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Log2 (DdWords ddQOK l2TabOKG L64Words L64Inst L64AccData L64AccOK)

variable {nf : Bool}

open Mathri.Pow Mathri.Rootn Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Exp2 (E64Words E64Inst)

/-! ## The shell's failures -/

/-- Where `compoundnG`'s run fails, around the core's failures: only in the core's branch. -/
def compoundnGF (magF : Binary64 → BitVec 64 → Bool) (x : Binary64) (n : BitVec 64) : Bool :=
  let ux := word64 x
  if decide (ux.toNat < (0x7ff0000000000000#64 + ((ux >>> 63) <<< 62)).toNat) then
    (if decide (ux &&& 0x7fffffffffffffff#64 = 0#64) then false
    else if decide (n = 0#64) then false
    else magF x n)
  else false

/-- The core's failures, for the shell. -/
abbrev CnMagFOK (mag : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .u64 → Exp Γ .u64)
    (magF : Binary64 → BitVec 64 → Bool) : Prop :=
  ∀ {Γ : List Ty} (x : Exp Γ .f64) (n : Exp Γ .u64) (ρ : Env Γ),
    (mag x n).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      (x.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ ||
        n.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ ||
        magF (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ))

/-- **`compoundn`'s run fails only where the core does, in its branch.** -/
theorem compoundnIR_fails {mag : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .u64 → Exp Γ .u64}
    {magFl : Binary64 → BitVec 64 → Bool} (hf : CnMagFOK mag magFl) (x : Binary64) (n : BitVec 64) :
    (compoundnIR mag).failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      compoundnGF magFl x n := by
  simp only [compoundnIR, Exp.failsP, Exp.evalP, Env.get, hf, Bool.false_or, Bool.or_false,
    ite_self]
  simp only [compoundnGF, word64]

/-- **The core never fails on `CompoundnNF64`'s inputs**: Liouville's ranges (`cncMag_nfL`) and, by
the `pow` axiom, `CnTmdN` (`cncMag_nfT`). -/
theorem cncMag_nf (pool : ℕ → Binary32) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (E : E64Words)
    {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64} (hacc : CnAccCR pool acc)
    {x : Binary64} {n : BitVec 64} (hd : CompoundnDom64 x n)
    (hn : n.toInt = 1 ∨ CnFarN (F64.val x) n.toInt ∨ |F64.val x| < 1 / 2 ^ 126 ∨
      CnTmdN x n.toInt) :
    cncMagFails nf L E (cncAcFails pool acc (powEqIR _)) x n = false := by
  rcases hn with h | h | h | h
  · exact cncMag_nfL pool hL E hacc hd (Or.inl h)
  · exact cncMag_nfL pool hL E hacc hd (Or.inr (Or.inl h))
  · exact cncMag_nfL pool hL E hacc hd (Or.inr (Or.inr h))
  · exact cncMag_nfT pool hL E hacc hd h

/-! ## The accurate word program -/

/-- The mid path in front of `cnAccP` (the FMA ladder). -/
theorem cnAccCR_mid (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d W.R W.Lh W.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData} (hDL : L64AccOK W DL = true) {D : PAccData}
    (hD : PAccOK D) (hRn : D.Rn = DL.Rn) (hLin : paLinOK D = true) (nm na : String) :
    CnAccCR pool (cnAccMIR nm na (cnMidIR W E Q) (cnAccP D)) := by
  intro x n hp hx52
  have hw := cn_words (x := x) hp.1 hp.2.1
  have e4 := cncAccF_eq pool hI hDL hD hRn hLin hp hx52
  have hs := cnAcc_spec hI hDL hD hRn hp hw
  have hlt : cnAccW D (ExecFloat.Binary.toNatBits x)
      (word64 (Mathri.Log1p.log1pT x).1).toNat (word64 (Mathri.Log1p.log1pT x).2).toNat
      (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)).toNat n.toNat < 2 ^ 64 := by
    rcases lt_or_ge (cnAccW D (ExecFloat.Binary.toNatBits x)
      (word64 (Mathri.Log1p.log1pT x).1).toNat (word64 (Mathri.Log1p.log1pT x).2).toNat
      (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)).toNat n.toNat) (2 ^ 63) with h | h
    · omega
    · have := (hs.2 h).2.1; omega
  have e : (cncAccF pool (cnAccMIR nm na (cnMidIR W E Q) (cnAccP D)) x n).toNat =
      cnAccMM W E Q D x (word64 (Mathri.Log1p.log1pT x).1).toNat
        (word64 (Mathri.Log1p.log1pT x).2).toNat
        (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)).toNat n :=
    cnAccMIR_cr_eval pool nm na W E Q D (ow_toNat hlt) e4
  rw [e]
  exact cnAccM_spec hI htab hE hQ hDL hD hRn hp hw

/-- The FMA-free mid path in front of the accurate program (the FMA-free ladder). -/
theorem cnAccCR_midN (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d W.R W.Lh W.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData} (hDL : L64AccOK W DL = true) {D : PAccData}
    (hD : PAccOK D) (hRn : D.Rn = DL.Rn) (hLin : paLinOK D = true) (nm na : String) :
    CnAccCR pool (cnAccMIR nm na (cnMidNIR W E Q) (cnAccP D)) := by
  intro x n hp hx52
  have hw := cn_words (x := x) hp.1 hp.2.1
  have e4 := cncAccF_eq pool hI hDL hD hRn hLin hp hx52
  have hs := cnAcc_spec hI hDL hD hRn hp hw
  have hlt : cnAccW D (ExecFloat.Binary.toNatBits x)
      (word64 (Mathri.Log1p.log1pT x).1).toNat (word64 (Mathri.Log1p.log1pT x).2).toNat
      (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)).toNat n.toNat < 2 ^ 64 := by
    rcases lt_or_ge (cnAccW D (ExecFloat.Binary.toNatBits x)
      (word64 (Mathri.Log1p.log1pT x).1).toNat (word64 (Mathri.Log1p.log1pT x).2).toNat
      (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)).toNat n.toNat) (2 ^ 63) with h | h
    · omega
    · have := (hs.2 h).2.1; omega
  have e : (cncAccF pool (cnAccMIR nm na (cnMidNIR W E Q) (cnAccP D)) x n).toNat =
      cnAccMNM W E Q D x (word64 (Mathri.Log1p.log1pT x).1).toNat
        (word64 (Mathri.Log1p.log1pT x).2).toNat
        (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)).toNat n :=
    cnAccMNIR_cr_eval pool nm na W E Q D (ow_toNat hlt) e4
  rw [e]
  exact cnAccMN_spec hI htab hE hQ hDL hD hRn hp hw

/-- **The accurate word program of `compoundn_cr`**: the mid path (FMA-free without FMA) in
front of `cnAccP`. -/
def cnAccOf (nf : Bool) (D : PAccData) (L : L64Words) (E : E64Words) (Q : DdWords) :
    Exp [.u64, .u64, .u64, .u64, .u64] .u64 :=
  if nf then
    cnAccMIR "compoundn_mid_nofma" "compoundn_accurate_int" (cnMidNIR L E Q) (cnAccP D)
  else cnAccMIR "compoundn_mid" "compoundn_accurate_int" (cnMidIR L E Q) (cnAccP D)

theorem cnAccOf_ok (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d W.R W.Lh W.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData} (hDL : L64AccOK W DL = true) {D : PAccData}
    (hD : PAccOK D) (hRn : D.Rn = DL.Rn) (hLin : paLinOK D = true) (nf : Bool) :
    CnAccCR pool (cnAccOf nf D W E Q) := by
  cases nf
  · exact cnAccCR_mid pool hI htab hE hQ hDL hD hRn hLin _ _
  · exact cnAccCR_midN pool hI htab hE hQ hDL hD hRn hLin _ _

/-! ## The program -/

/-- The program of `compoundn_cr`: `compoundn_p0`'s shell around the core's call `name`. -/
def compoundnCRIR (nf : Bool) (name : String) (D : PAccData) (L : L64Words) (E : E64Words)
    (Q : DdWords) : Exp [.u64, .f64] .f64 :=
  compoundnIR fun x n => cncCallIR nf name (cnAccOf nf D L E Q) (powEqIR _) L E x n

private theorem cncCallIR_ok (name : String) (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words) :
    CnMagOK (fun x n => cncCallIR nf name acc eq L E x n)
      (cncMagW nf L E (cncAcW (fun w => ExecFloat.Binary.ofNatBits w) acc eq)) := by
  intro Γ x n ρ
  unfold cncCallIR
  rw [show ∀ (B : Exp [.u64, .f64] .u64),
      (Exp.call (ps := [.f64, .u64]) (params := ["x", "n"]) name .hot B
        (.tcons x (.tcons n .tnil))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      B.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (.cons (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil)) from fun _ => rfl,
    cncMagWIR_eval]

theorem cncCall_fails (name : String) (B : Exp [.u64, .f64] .u64) {Γ : List Ty}
    (x : Exp Γ .f64) (n : Exp Γ .u64) (ρ : Env Γ) :
    (Exp.call (ps := [.f64, .u64]) (params := ["x", "n"]) name .hot B
        (.tcons x (.tcons n .tnil))).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      (x.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ ||
        n.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ ||
        B.failsP (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
            (.cons (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil))) := by
  simp only [Exp.failsP, Bool.or_false, Bool.or_assoc]
  rfl

private theorem cncCallIR_fok (name : String) {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64}
    {eq : Exp [.u64, .u64, .u64, .u64] .u64}
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (heq : ∀ ρ, eq.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false) (L : L64Words)
    (E : E64Words) :
    CnMagFOK (fun x n => cncCallIR nf name acc eq L E x n)
      (cncMagFails nf L E (cncAcFails (fun w => ExecFloat.Binary.ofNatBits w) acc eq)) := by
  intro Γ x n ρ
  unfold cncCallIR
  rw [cncCall_fails, cncMagWIR_fails _ hacc heq]

private theorem cnAccP_nf (D : PAccData) (ρ : Env [.u64, .u64, .u64, .u64, .u64]) :
    (cnAccP D).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false := by
  unfold cnAccP cnAccIR
  exact Exp.failsP_of_hasFail _ _ (Mathri.IR.Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ

theorem powEqIR_nf (ρ : Env [.u64, .u64, .u64, .u64]) :
    (powEqIR [.u64, .u64, .u64, .u64]).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
  Exp.failsP_of_hasFail _ _ (Mathri.IR.Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ

private theorem cnAccOf_nf (nf : Bool) (D : PAccData) (L : L64Words) (E : E64Words)
    (Q : DdWords) (ρ : Env [.u64, .u64, .u64, .u64, .u64]) :
    (cnAccOf nf D L E Q).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false := by
  cases nf
  · exact cnAccM_nf _ _ _ L E Q D ρ (cnAccP_nf D)
  · exact cnAccMN_nf _ _ _ L E Q D ρ (cnAccP_nf D)

/-- The shell's core branch is `CompoundnDom64`. -/
theorem compoundnGF_false {magF : Binary64 → BitVec 64 → Bool} {x : Binary64}
    {n : BitVec 64} (h : CompoundnDom64 x n → magF x n = false) : compoundnGF magF x n = false := by
  unfold compoundnGF
  dsimp only
  have hw : (word64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have hlim : (0x7ff0000000000000#64 + ((word64 x >>> 63) <<< 62)).toNat =
      if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0x7ff0000000000000 else 0xbff0000000000000 := by
    have h63 : (word64 x >>> 63).toNat = ExecFloat.Binary.toNatBits x / 2 ^ 63 := by
      rw [BitVec.toNat_ushiftRight, hw, Nat.shiftRight_eq_div_pow]
    have := toNatBits_lt64 x
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, h63, Nat.shiftLeft_eq,
      show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
    split_ifs with hs
    · rw [Nat.div_eq_of_lt hs]
    · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega]
  by_cases hb : (word64 x).toNat < (0x7ff0000000000000#64 + ((word64 x >>> 63) <<< 62)).toNat
  swap
  · rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hb)]
  rw [ite_eq_left (decide_eq_true hb)]
  by_cases h0 : (word64 x &&& 0x7fffffffffffffff#64) = 0#64
  · rw [ite_eq_left (decide_eq_true h0)]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact h0)]
  by_cases hn : n = 0#64
  · rw [ite_eq_left (decide_eq_true hn)]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hn)]
  refine h ?_
  rw [hlim, hw] at hb
  have hdom := (cn_dom_iff x).2 (by split_ifs at hb <;> omega)
  refine ⟨hdom.1, hdom.2, fun hv => h0 ?_, hn⟩
  apply BitVec.eq_of_toNat_eq
  rw [ax_toNatD]
  show _ = 0
  by_contra hc
  exact (val_word_sign x hdom.1).2.2.1 hc hv

/-- **`compoundn_cr` keeps its promise**: correct with no axiom; `CnTmdN` needs `pow_tmd`. -/
theorem compoundnCR_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true) {Q : DdWords}
    (hQ : ddQOK Q = true) (name : String) :
    CompoundnSpec64CR (Fn2ND.run ⟨"mathri_compoundn_cr", compoundnCRIR nf name D L E Q⟩)
      (Fn2ND.fails ⟨"mathri_compoundn_cr", compoundnCRIR nf name D L E Q⟩) := by
  have hacc := cnAccOf_ok (fun w => ExecFloat.Binary.ofNatBits w) hI htab hE hQ hDL hD hRn hLin nf
  have hev : ∀ x n, Fn2ND.run ⟨"mathri_compoundn_cr", compoundnCRIR nf name D L E Q⟩ x n =
      compoundnG (cncMagW nf L E (cncAcW (fun w => ExecFloat.Binary.ofNatBits w) (cnAccOf nf D L E
          Q)
        (powEqIR _))) x n :=
    fun x n => by
      unfold Fn2ND.run Exp.eval
      exact compoundnIR_eval (cncCallIR_ok name (cnAccOf nf D L E Q) (powEqIR _) L E) x n
  have hfl : ∀ x n, Fn2ND.fails ⟨"mathri_compoundn_cr", compoundnCRIR nf name D L E Q⟩ x n =
      compoundnGF (cncMagFails nf L E (cncAcFails (fun w => ExecFloat.Binary.ofNatBits w)
        (cnAccOf nf D L E Q) (powEqIR _))) x n :=
    fun x n => compoundnIR_fails (cncCallIR_fok name (cnAccOf_nf nf D L E Q) powEqIR_nf L E) x n
  refine ⟨fun x n hd hf => ?_, ?_, fun x n hn => ?_⟩
  · rw [hfl] at hf
    have hm : cncMagFails nf L E (cncAcFails (fun w => ExecFloat.Binary.ofNatBits w)
        (cnAccOf nf D L E Q) (powEqIR _)) x n = false := by
      obtain ⟨hx, h1, h0, hn⟩ := hd
      have hw : (word64 x).toNat = ExecFloat.Binary.toNatBits x := by
        rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
      have hdm := (cn_dom_iff x).1 ⟨hx, h1⟩
      have hb : (word64 x).toNat < (0x7ff0000000000000#64 + ((word64 x >>> 63) <<< 62)).toNat := by
        have h63 : (word64 x >>> 63).toNat = ExecFloat.Binary.toNatBits x / 2 ^ 63 := by
          rw [BitVec.toNat_ushiftRight, hw, Nat.shiftRight_eq_div_pow]
        have := toNatBits_lt64 x
        rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, h63, Nat.shiftLeft_eq,
          show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl, hw]
        rcases hdm with h | ⟨h, h'⟩
        · rw [Nat.div_eq_of_lt (by omega)]; omega
        · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega]; omega
      have h0' : ¬ (word64 x &&& 0x7fffffffffffffff#64) = 0#64 := by
        intro e
        refine word_nonzero hx h0 ?_
        rw [← ax_toNatD, e]; rfl
      unfold compoundnGF at hf
      dsimp only at hf
      rwa [ite_eq_left (decide_eq_true hb),
        ite_eq_right (by rw [decide_eq_true_iff]; exact h0'),
        ite_eq_right (by rw [decide_eq_true_iff]; exact hn)] at hf
    obtain ⟨-, hr⟩ := cncMagW_cr _ hI hE hacc hd hm
    rw [hev, compoundnG_dom _ hd]
    exact hr
  · rw [show Fn2ND.run ⟨"mathri_compoundn_cr", compoundnCRIR nf name D L E Q⟩ = compoundnG
      (cncMagW nf L E (cncAcW (fun w => ExecFloat.Binary.ofNatBits w) (cnAccOf nf D L E Q) (powEqIR
          _)))
      from funext fun x => funext fun n => hev x n]
    exact compoundnG_ends _
  · rw [hfl]
    exact compoundnGF_false fun hd => cncMag_nf _ hI E hacc hd hn

end Mathri.Compoundn
