/-
The promise of the interval binary64 `compoundn_in` and its proof outline.

`compoundn_in` may fail as `compoundn_cr` does; a run that does not fail encloses `(1 + x)^n`
strictly (`Mathri.F64.EnclX`), with no axiom, and no run fails on `CompoundnNF64`'s inputs
(`CnTmdN` among them by `Mathri.TMD.pow_in_tmd`, the rest with no axiom).

The core's theorems are in `Mathri.Compoundn.F64.IN.Core` (`cniMagW_in`, `cniMag_nfL`); here the
shell (`compoundnIRI`) around them (`compoundnIN_spec`).
-/
module

public import Mathri.Compoundn.F64.CR.AccMidNFSpec
public import Mathri.Compoundn.F64.CR.AccMidSpec
public import Mathri.Compoundn.F64.CR.Spec
public import Mathri.Compoundn.F64.IN.Fn
public import Mathri.Compoundn.F64.IN.Shell
public import Mathri.Compoundn.F64.IN.Core
public import Mathri.Compoundn.F64.IN.NFTmd
import Mathri.IR.LinNoFail
import Mathri.Compoundn.F64.Shell
import Mathri.Pow.F64.Shell
import Mathri.F64.Class
import Mathri.Rootn.F64.IN.PowEq
public import Mathri.F64.EndsW

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Log2 (DdWords ddQOK l2TabOKG L64Words L64Inst L64AccData L64AccOK)

variable {nf : Bool}

open Mathri.Pow Mathri.Rootn Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Exp2 (E64Words E64Inst)

/-- **`compoundn_in`'s run fails only where the core does, in its branch** (`compoundnGF`). -/
theorem compoundnIRI_fails {mag : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .u64 → Exp Γ .u64}
    {magFl : Binary64 → BitVec 64 → Bool} (hf : CnMagFOK mag magFl) (x : Binary64) (n : BitVec 64) :
    (compoundnIRI mag).failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      compoundnGF magFl x n := by
  simp only [compoundnIRI, dupIR64, magIR64, Exp.failsP, Exp.evalP, Env.get, hf, Bool.false_or,
    Bool.or_false, ite_self]
  simp only [compoundnGF, word64]

/-- **The core never fails on `CompoundnNF64`'s inputs**: Liouville's ranges (`cniMag_nfL`) and, by
the `pow` axiom, `CnTmdN` (`cniMag_nfT`). -/
theorem cniMag_nf (pool : ℕ → Binary32) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (E : E64Words)
    {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64} (hacc : CnAccIN pool acc)
    {x : Binary64} {n : BitVec 64} (hd : CompoundnDom64 x n)
    (hn : n.toInt = 1 ∨ CnFarN (F64.val x) n.toInt ∨ |F64.val x| < 1 / 2 ^ 126 ∨
      CnTmdN x n.toInt) :
    cniMagFails nf L E (cniAcFails pool acc (powEqIR _)) x n = false := by
  rcases hn with h | h | h | h
  · exact cniMag_nfL pool hL E hacc hd (Or.inl h)
  · exact cniMag_nfL pool hL E hacc hd (Or.inr (Or.inl h))
  · exact cniMag_nfL pool hL E hacc hd (Or.inr (Or.inr h))
  · exact cniMag_nfT pool hL E hacc hd h

/-! ## The accurate word program -/

/-- The mid path in front of `cnAccInP` (the FMA ladder). -/
theorem cnAccIN_mid (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d W.R W.Lh W.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData} (hDL : L64AccOK W DL = true) {D : PAccData}
    (hD : PAccOK D) (hRn : D.Rn = DL.Rn) (hLin : paLinOK D = true) (nm na : String) :
    CnAccIN pool (cnAccMIR nm na (cnMidInIR W E Q) (cnAccInP D)) := by
  intro x n hp hx52
  have hw := cn_words (x := x) hp.1 hp.2.1
  have e4 := cniAccF_eq pool hI hDL hD hRn hLin hp hx52
  have hs := cnAccIn_spec hI hDL hD hRn hp hw
  have hlt : cnAccInW D (ExecFloat.Binary.toNatBits x)
      (word64 (Mathri.Log1p.log1pT x).1).toNat (word64 (Mathri.Log1p.log1pT x).2).toNat
      (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)).toNat n.toNat < 2 ^ 64 := by
    rcases lt_or_ge (cnAccInW D (ExecFloat.Binary.toNatBits x)
      (word64 (Mathri.Log1p.log1pT x).1).toNat (word64 (Mathri.Log1p.log1pT x).2).toNat
      (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)).toNat n.toNat) (2 ^ 63) with h | h
    · omega
    · have := (hs.2 h).1; omega
  have e : (cncAccF pool (cnAccMIR nm na (cnMidInIR W E Q) (cnAccInP D)) x n).toNat =
      cnAccInMM W E Q D x (word64 (Mathri.Log1p.log1pT x).1).toNat
        (word64 (Mathri.Log1p.log1pT x).2).toNat
        (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)).toNat n :=
    cnAccMIR_in_eval pool nm na W E Q D (ow_toNat hlt) e4
  rw [e]
  exact cnAccInM_spec hI htab hE hQ hDL hD hRn hp hw

/-- The FMA-free mid path in front of the accurate program (the FMA-free ladder). -/
theorem cnAccIN_midN (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d W.R W.Lh W.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData} (hDL : L64AccOK W DL = true) {D : PAccData}
    (hD : PAccOK D) (hRn : D.Rn = DL.Rn) (hLin : paLinOK D = true) (nm na : String) :
    CnAccIN pool (cnAccMIR nm na (cnMidInNIR W E Q) (cnAccInP D)) := by
  intro x n hp hx52
  have hw := cn_words (x := x) hp.1 hp.2.1
  have e4 := cniAccF_eq pool hI hDL hD hRn hLin hp hx52
  have hs := cnAccIn_spec hI hDL hD hRn hp hw
  have hlt : cnAccInW D (ExecFloat.Binary.toNatBits x)
      (word64 (Mathri.Log1p.log1pT x).1).toNat (word64 (Mathri.Log1p.log1pT x).2).toNat
      (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)).toNat n.toNat < 2 ^ 64 := by
    rcases lt_or_ge (cnAccInW D (ExecFloat.Binary.toNatBits x)
      (word64 (Mathri.Log1p.log1pT x).1).toNat (word64 (Mathri.Log1p.log1pT x).2).toNat
      (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)).toNat n.toNat) (2 ^ 63) with h | h
    · omega
    · have := (hs.2 h).1; omega
  have e : (cncAccF pool (cnAccMIR nm na (cnMidInNIR W E Q) (cnAccInP D)) x n).toNat =
      cnAccInMNM W E Q D x (word64 (Mathri.Log1p.log1pT x).1).toNat
        (word64 (Mathri.Log1p.log1pT x).2).toNat
        (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)).toNat n :=
    cnAccMNIR_in_eval pool nm na W E Q D (ow_toNat hlt) e4
  rw [e]
  exact cnAccInMN_spec hI htab hE hQ hDL hD hRn hp hw

/-- **The accurate word program of `compoundn_in`**: the mid path (FMA-free without FMA) in
front of `cnAccInP`. -/
def cnAccInOf (nf : Bool) (D : PAccData) (L : L64Words) (E : E64Words) (Q : DdWords) :
    Exp [.u64, .u64, .u64, .u64, .u64] .u64 :=
  if nf then
    cnAccMIR "compoundn_mid_in_nofma" "compoundn_accurate_in_int" (cnMidInNIR L E Q) (cnAccInP D)
  else cnAccMIR "compoundn_mid_in" "compoundn_accurate_in_int" (cnMidInIR L E Q) (cnAccInP D)

theorem cnAccInOf_ok (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d W.R W.Lh W.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData} (hDL : L64AccOK W DL = true) {D : PAccData}
    (hD : PAccOK D) (hRn : D.Rn = DL.Rn) (hLin : paLinOK D = true) (nf : Bool) :
    CnAccIN pool (cnAccInOf nf D W E Q) := by
  cases nf
  · exact cnAccIN_mid pool hI htab hE hQ hDL hD hRn hLin _ _
  · exact cnAccIN_midN pool hI htab hE hQ hDL hD hRn hLin _ _

/-! ## The program -/

/-- The program of `compoundn_in`: the interval shell around the core's call `name`. -/
def compoundnINIR (nf : Bool) (name : String) (D : PAccData) (L : L64Words) (E : E64Words)
    (Q : DdWords) : Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  compoundnIRI fun x n => cniCallIR nf name (cnAccInOf nf D L E Q) (powEqIR _) L E x n

private theorem cniCallIR_ok (name : String) (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words) :
    CnMagOK (fun x n => cniCallIR nf name acc eq L E x n)
      (cniMagW nf L E (cniAcW (fun w => ExecFloat.Binary.ofNatBits w) acc eq)) := by
  intro Γ x n ρ
  unfold cniCallIR
  rw [show ∀ (B : Exp [.u64, .f64] .u64),
      (Exp.call (ps := [.f64, .u64]) (params := ["x", "n"]) name .hot B
        (.tcons x (.tcons n .tnil))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      B.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (.cons (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil)) from fun _ => rfl,
    cniMagWIR_eval]

private theorem cniCallIR_fok (name : String) {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64}
    {eq : Exp [.u64, .u64, .u64, .u64] .u64}
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (heq : ∀ ρ, eq.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false) (L : L64Words)
    (E : E64Words) :
    CnMagFOK (fun x n => cniCallIR nf name acc eq L E x n)
      (cniMagFails nf L E (cniAcFails (fun w => ExecFloat.Binary.ofNatBits w) acc eq)) := by
  intro Γ x n ρ
  unfold cniCallIR
  rw [cncCall_fails, cniMagWIR_fails _ hacc heq]

private theorem cnAccInP_nf (D : PAccData) (ρ : Env [.u64, .u64, .u64, .u64, .u64]) :
    (cnAccInP D).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false := by
  unfold cnAccInP cnAccInIR
  exact Exp.failsP_of_hasFail _ _ (Mathri.IR.Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ

private theorem cnAccInOf_nf (nf : Bool) (D : PAccData) (L : L64Words) (E : E64Words)
    (Q : DdWords) (ρ : Env [.u64, .u64, .u64, .u64, .u64]) :
    (cnAccInOf nf D L E Q).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false := by
  cases nf
  · exact cnAccInM_nf _ _ _ L E Q D ρ (cnAccInP_nf D)
  · exact cnAccInMN_nf _ _ _ L E Q D ρ (cnAccInP_nf D)

/-- **`compoundn_in` keeps its promise**: correct with no axiom; `CnTmdN` needs
`pow_in_tmd`. -/
theorem compoundnIN_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true) {Q : DdWords}
    (hQ : ddQOK Q = true) (name : String) :
    CompoundnSpec64In (Fn2NDI.run ⟨"mathri_compoundn_in", compoundnINIR nf name D L E Q⟩)
      (Fn2NDI.fails ⟨"mathri_compoundn_in", compoundnINIR nf name D L E Q⟩) := by
  have hacc := cnAccInOf_ok (fun w => ExecFloat.Binary.ofNatBits w) hI htab hE hQ hDL hD hRn hLin nf
  obtain ⟨mag, hmag⟩ : ∃ m, m = cniMagW nf L E (cniAcW (fun w => ExecFloat.Binary.ofNatBits w)
      (cnAccInOf nf D L E Q) (powEqIR _)) := ⟨_, rfl⟩
  have hev : ∀ x n, Fn2NDI.run ⟨"mathri_compoundn_in", compoundnINIR nf name D L E Q⟩ x n =
      ((compoundnGIW mag x n).1, (compoundnGIW mag x n).2.1) := fun x n => by
    have h := compoundnIRI_eval (cniCallIR_ok (nf := nf) name (cnAccInOf nf D L E Q) (powEqIR _) L
        E) x n
    unfold Fn2NDI.run Exp.eval compoundnINIR
    rw [hmag]
    simp only [h]
  have hfl : ∀ x n, Fn2NDI.fails ⟨"mathri_compoundn_in", compoundnINIR nf name D L E Q⟩ x n =
      compoundnGF (cniMagFails nf L E (cniAcFails (fun w => ExecFloat.Binary.ofNatBits w)
        (cnAccInOf nf D L E Q) (powEqIR _))) x n :=
    fun x n => compoundnIRI_fails (cniCallIR_fok name (cnAccInOf_nf nf D L E Q) powEqIR_nf L E) x n
  have hlo : ∀ x n, (compoundnGIW mag x n).1 = compoundnG (fun x n => decLo64 (mag x n)) x n := by
    intro x n
    unfold compoundnGIW compoundnG
    simp only [dupE64, magE64, Bool.false_eq_true, ite_false, apply_ite Prod.fst]
  have hhi : ∀ x n, (compoundnGIW mag x n).2.1 = compoundnG (fun x n => decHi64 (mag x n)) x n := by
    intro x n
    unfold compoundnGIW compoundnG
    simp only [dupE64, magE64, Bool.false_eq_true, ite_false, apply_ite Prod.fst,
      apply_ite Prod.snd]
  unfold CompoundnSpec64In
  generalize Fn2NDI.run ⟨"mathri_compoundn_in", compoundnINIR nf name D L E Q⟩ = run at hev ⊢
  generalize Fn2NDI.fails ⟨"mathri_compoundn_in", compoundnINIR nf name D L E Q⟩ = fails at hfl ⊢
  have elo : (fun x n => (run x n).1) = compoundnG (fun x n => decLo64 (mag x n)) :=
    funext fun x => funext fun n => by
      show (run x n).1 = _
      rw [hev]; dsimp only; exact hlo x n
  have ehi : (fun x n => (run x n).2) = compoundnG (fun x n => decHi64 (mag x n)) :=
    funext fun x => funext fun n => by
      show (run x n).2 = _
      rw [hev]; dsimp only; exact hhi x n
  refine ⟨fun x n hd hf => ?_, ?_, ?_, fun x n hn => ?_⟩
  · rw [hfl] at hf
    have hm : cniMagFails nf L E (cniAcFails (fun w => ExecFloat.Binary.ofNatBits w)
        (cnAccInOf nf D L E Q) (powEqIR _)) x n = false := by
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
    have h := cniMagW_in (nf := nf) _ hI hE hacc hd hm
    rw [← hmag] at h
    rw [hev]
    dsimp only
    rw [hlo, hhi, compoundnG_dom _ hd, compoundnG_dom _ hd]
    exact dec_enclX64 h
  · rw [elo]; exact compoundnG_ends _
  · rw [ehi]; exact compoundnG_ends _
  · rw [hfl]
    exact compoundnGF_false fun hd => cniMag_nf _ hI E hacc hd hn

end Mathri.Compoundn
