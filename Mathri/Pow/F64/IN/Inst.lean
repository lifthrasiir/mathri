/-
The interval binary64 powers: `mathri_pow_in`, `mathri_powr_in` (`Mathri.Pow.powIRI` and
`Mathri.Pow.powrIRI` around the one core `pcInCallIR`, the C function `pow_core_in`) and
`mathri_pown_in` (`Mathri.Pow.pownIRI` around `pncInCallIR`, the C function `pown_core_in`), on
the kernels of `log2_cr` and `exp2` and the accurate path of `Mathri.Pow.F64.CR.AccData` with the
interval output (`pow_accurate_in_int`, behind the double-double mid path `pow_mid_in`,
`Mathri.Pow.paAccInMid`) and the exact check (`pow_exact_in`). A run that returns encloses `x^y`
with no axiom; it may fail where `y` (or `n`) is not an integer from `-180` to
`13113`, and does not fail where it is (axiom `Mathri.TMD.pow_in_tmd`).

The FMA-free variants (`pow_inNoFma`, …) run the same steps with the operations of
`Mathri.Pow.F64.Ops` without FMA, in the cores `pow_core_in_nofma` and `pown_core_in_nofma`.
-/
module

public import Mathri.Pow.F64.IN.SpecN
public import Mathri.Pow.F64.IN.AccMid
import Mathri.Log2.F64.Dd.Cert
public import Mathri.Pow.F64.CR.Inst
public import Mathri.Pow.F64.IN.FastWrap

@[expose] public section

namespace Mathri.Pow.F64.IN.Inst

open Mathri.IR Mathri.Pow FloatLib.Floats
open Mathri.Log2 (L64Words)
open Mathri.Exp2 (E64Words)
open Mathri.Pow.F64.CR.Inst (lin rn)

/-- The name of `pow_in`'s core: `pow_core_in`, or `pow_core_in_nofma`. -/
def coreName (nf : Bool) : String := if nf then "pow_core_in_nofma" else "pow_core_in"

/-- The name of `pown_in`'s core: `pown_core_in`, or `pown_core_in_nofma`. -/
def coreNameN (nf : Bool) : String := if nf then "pown_core_in_nofma" else "pown_core_in"

def wrapPowIn (nf : Bool) (L : L64Words) (E : E64Words) (slowName coreName thm : String)
    (acc : Exp [.u64, .u64, .u64] .u64)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (hspec : PowSpec64In (Fn2DI.run ⟨"mathri_pow_in",
      powIRI fun ax y => pcInCallIR nf coreName acc L E ax y⟩)
      (Fn2DI.fails ⟨"mathri_pow_in", powIRI fun ax y => pcInCallIR nf coreName acc L E ax y⟩)) :
    CertifiedPowIn where
  fn := ⟨"mathri_pow_in", powInFastIR nf L E slowName
      (powIRI fun ax y => pcInCallIR nf coreName acc L E ax y)⟩
  theorem_ := thm
  sound := by
    have hev : Fn2DI.run ⟨"mathri_pow_in", powInFastIR nf L E slowName
        (powIRI fun ax y => pcInCallIR nf coreName acc L E ax y)⟩ =
        Fn2DI.run ⟨"mathri_pow_in", powIRI fun ax y => pcInCallIR nf coreName acc L E ax y⟩ :=
      funext fun x => funext fun y => by
        unfold Fn2DI.run Exp.eval
        rw [powInFast_eval nf L E slowName acc coreName x y]
    have hfl : Fn2DI.fails ⟨"mathri_pow_in", powInFastIR nf L E slowName
        (powIRI fun ax y => pcInCallIR nf coreName acc L E ax y)⟩ =
        Fn2DI.fails ⟨"mathri_pow_in", powIRI fun ax y => pcInCallIR nf coreName acc L E ax y⟩ :=
      funext fun x => funext fun y => powInFast_fails nf L E slowName acc hacc coreName x y
    rw [hev, hfl]; exact hspec

def wrapPowrIn (nf : Bool) (L : L64Words) (E : E64Words) (slowName coreName thm : String)
    (acc : Exp [.u64, .u64, .u64] .u64)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (hspec : PowrSpec64In (Fn2DI.run ⟨"mathri_powr_in",
      powrIRI fun ax y => pcInCallIR nf coreName acc L E ax y⟩)
      (Fn2DI.fails ⟨"mathri_powr_in",
        powrIRI fun ax y => pcInCallIR nf coreName acc L E ax y⟩)) :
    CertifiedPowrIn where
  fn := ⟨"mathri_powr_in", powInFastIR nf L E slowName
      (powrIRI fun ax y => pcInCallIR nf coreName acc L E ax y)⟩
  theorem_ := thm
  sound := by
    have hev : Fn2DI.run ⟨"mathri_powr_in", powInFastIR nf L E slowName
        (powrIRI fun ax y => pcInCallIR nf coreName acc L E ax y)⟩ =
        Fn2DI.run ⟨"mathri_powr_in", powrIRI fun ax y => pcInCallIR nf coreName acc L E ax y⟩ :=
      funext fun x => funext fun y => by
        unfold Fn2DI.run Exp.eval
        rw [powrInFast_eval nf L E slowName acc coreName x y]
    have hfl : Fn2DI.fails ⟨"mathri_powr_in", powInFastIR nf L E slowName
        (powrIRI fun ax y => pcInCallIR nf coreName acc L E ax y)⟩ =
        Fn2DI.fails ⟨"mathri_powr_in", powrIRI fun ax y =>
          pcInCallIR nf coreName acc L E ax y⟩ :=
      funext fun x => funext fun y => powrInFast_fails nf L E slowName acc hacc coreName x y
    rw [hev, hfl]; exact hspec

def wrapPownIn (nf : Bool) (L : L64Words) (E : E64Words) (slowName coreNameN coreName thm : String)
    (accP acc : Exp [.u64, .u64, .u64] .u64)
    (haccP : ∀ ρ, accP.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (hspec : PownSpec64In (Fn2NDI.run ⟨"mathri_pown_in",
      pownIRI fun ax n => pncInCallIR nf coreNameN coreName accP acc L E ax n⟩)
      (Fn2NDI.fails ⟨"mathri_pown_in",
        pownIRI fun ax n => pncInCallIR nf coreNameN coreName accP acc L E ax n⟩)) :
    CertifiedPownIn where
  fn := ⟨"mathri_pown_in", pownInFastIR nf L E slowName
      (pownIRI fun ax n => pncInCallIR nf coreNameN coreName accP acc L E ax n)⟩
  theorem_ := thm
  sound := by
    have hev : Fn2NDI.run ⟨"mathri_pown_in", pownInFastIR nf L E slowName
        (pownIRI fun ax n => pncInCallIR nf coreNameN coreName accP acc L E ax n)⟩ =
        Fn2NDI.run ⟨"mathri_pown_in", pownIRI fun ax n =>
          pncInCallIR nf coreNameN coreName accP acc L E ax n⟩ :=
      funext fun x => funext fun n => by
        unfold Fn2NDI.run Exp.eval
        rw [pownInFast_eval nf L E slowName accP acc coreNameN coreName x n]
    have hfl : Fn2NDI.fails ⟨"mathri_pown_in", pownInFastIR nf L E slowName
        (pownIRI fun ax n => pncInCallIR nf coreNameN coreName accP acc L E ax n)⟩ =
        Fn2NDI.fails ⟨"mathri_pown_in", pownIRI fun ax n =>
          pncInCallIR nf coreNameN coreName accP acc L E ax n⟩ :=
      funext fun x => funext fun n => pownInFast_fails nf L E slowName accP acc haccP hacc
        coreNameN coreName x n
    rw [hev, hfl]; exact hspec

/-- `pow_in`'s accurate path: the double-double mid path with the integer path behind it. -/
def inAcc (nf : Bool) : Exp [.u64, .u64, .u64] .u64 :=
  paAccInMid nf Mathri.Log2.F64.Data.W Mathri.Exp2.F64.Data.W Mathri.Log2.F64.Dd.Data.Q
    CR.AccData.D

theorem inAcc_nf (nf : Bool) (ρ : Env [.u64, .u64, .u64]) :
    (inAcc nf).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
  paAccInMid_nf _ nf _ _ _ _ ρ

theorem inAcc_ref (nf : Bool) :
    PaInRef (fun w => ExecFloat.Binary.ofNatBits w) CR.AccData.D (inAcc nf) :=
  paAccInMid_ref _ nf Mathri.Log2.F64.Inst.inst Mathri.Log2.ddTab_ok Mathri.Exp2.F64.Inst.inst
    Mathri.Log2.ddQ_ok _

/-- `mathri_pow_in`, around the core as the C function `coreName nf`. -/
def powIn (nf : Bool) (thm : String) : CertifiedPowIn :=
  wrapPowIn nf Log2.F64.Data.W Exp2.F64.Data.W (if nf then "pow_in_nofma_slow" else "pow_in_slow")
    (coreName nf) thm (inAcc nf) (inAcc_nf nf) <| by
      have h : ∀ x y, Fn2DI.run ⟨"mathri_pow_in", powIRI fun ax y => pcInCallIR nf (coreName nf)
          (inAcc nf) Log2.F64.Data.W Exp2.F64.Data.W ax y⟩ x y =
          ((powGI (pcMagInM nf Log2.F64.Data.W Exp2.F64.Data.W (inAcc nf)) x y).1,
            (powGI (pcMagInM nf Log2.F64.Data.W Exp2.F64.Data.W (inAcc nf))
              x y).2.1) := fun x y => by
        unfold Fn2DI.run Exp.eval
        rw [powIRI_eval (pcInCallIR_ok (coreName nf) _ Log2.F64.Data.W Exp2.F64.Data.W) x y,
          powGIW_eq]
      have hf : ∀ x y, Fn2DI.fails ⟨"mathri_pow_in",
        powIRI fun ax y => pcInCallIR nf (coreName nf)
          (inAcc nf) Log2.F64.Data.W Exp2.F64.Data.W ax y⟩ x y =
          powGF (pcMagInF nf Log2.F64.Data.W Exp2.F64.Data.W (inAcc nf)) x y := fun x y => by
        unfold Fn2DI.fails
        exact powIRI_fails (pcInCallIR_fok (coreName nf) (inAcc_nf nf)
          Log2.F64.Data.W Exp2.F64.Data.W) x y
      rw [funext₂ h, funext₂ hf]
      exact powGI_in Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK CR.AccData.ok rn lin
        (inAcc_ref nf)

/-- `mathri_powr_in`, around the same core as `mathri_pow_in`. -/
def powrIn (nf : Bool) (thm : String) : CertifiedPowrIn :=
  wrapPowrIn nf Log2.F64.Data.W Exp2.F64.Data.W
    (if nf then "powr_in_nofma_slow" else "powr_in_slow")
    (coreName nf) thm (inAcc nf) (inAcc_nf nf) <| by
      have h : ∀ x y, Fn2DI.run ⟨"mathri_powr_in",
        powrIRI fun ax y => pcInCallIR nf (coreName nf)
          (inAcc nf) Log2.F64.Data.W Exp2.F64.Data.W ax y⟩ x y =
          ((powrGI (pcMagInM nf Log2.F64.Data.W Exp2.F64.Data.W (inAcc nf)) x y).1,
            (powrGI (pcMagInM nf Log2.F64.Data.W Exp2.F64.Data.W (inAcc nf))
              x y).2.1) := fun x y => by
        unfold Fn2DI.run Exp.eval
        rw [powrIRI_eval (pcInCallIR_ok (coreName nf) _ Log2.F64.Data.W Exp2.F64.Data.W) x y,
          powrGIW_eq]
      have hf : ∀ x y, Fn2DI.fails ⟨"mathri_powr_in",
        powrIRI fun ax y => pcInCallIR nf (coreName nf)
          (inAcc nf) Log2.F64.Data.W Exp2.F64.Data.W ax y⟩ x y =
          powrGF (pcMagInF nf Log2.F64.Data.W Exp2.F64.Data.W (inAcc nf)) x y := fun x y => by
        unfold Fn2DI.fails
        exact powrIRI_fails (pcInCallIR_fok (coreName nf) (inAcc_nf nf)
          Log2.F64.Data.W Exp2.F64.Data.W) x y
      rw [funext₂ h, funext₂ hf]
      exact powrGI_in Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK CR.AccData.ok rn lin
        (inAcc_ref nf)

/-- `mathri_pown_in`, around the core as the C function `coreNameN nf`, which calls `pow_in`'s core
`coreName nf` for `|n| ≤ 2^53`. -/
def pownIn (nf : Bool) (thm : String) : CertifiedPownIn :=
  wrapPownIn nf Log2.F64.Data.W Exp2.F64.Data.W
    (if nf then "pown_in_nofma_slow" else "pown_in_slow")
    (coreNameN nf) (coreName nf) thm (inAcc nf) (paAccInIR CR.AccData.D [.u64, .u64, .u64])
    (inAcc_nf nf) (paAccInIR_nf CR.AccData.D) <| by
      have h : ∀ x n, Fn2NDI.run ⟨"mathri_pown_in",
        pownIRI fun ax n => pncInCallIR nf (coreNameN nf)
          (coreName nf) (inAcc nf) (paAccInIR CR.AccData.D [.u64, .u64, .u64])
          Log2.F64.Data.W Exp2.F64.Data.W ax n⟩ x n =
          ((pownGI (pncMagInM nf Log2.F64.Data.W Exp2.F64.Data.W (inAcc nf) CR.AccData.D) x n).1,
            (pownGI (pncMagInM nf Log2.F64.Data.W Exp2.F64.Data.W (inAcc nf) CR.AccData.D)
              x n).2.1) := fun x n => by
        unfold Fn2NDI.run Exp.eval
        rw [pownIRI_eval (pncInCallIR_ok (coreNameN nf) (coreName nf) _ _ Log2.F64.Data.W
          Exp2.F64.Data.W) x n, pownGIW_eq]
      have hf : ∀ x n, Fn2NDI.fails ⟨"mathri_pown_in", pownIRI fun ax n => pncInCallIR nf
          (coreNameN nf) (coreName nf) (inAcc nf) (paAccInIR CR.AccData.D [.u64, .u64, .u64])
          Log2.F64.Data.W
          Exp2.F64.Data.W ax n⟩ x n =
          pownGF (pncMagInF nf Log2.F64.Data.W Exp2.F64.Data.W (inAcc nf) CR.AccData.D) x n :=
          fun x n => by
        unfold Fn2NDI.fails
        exact pownIRI_fails (pncInCallIR_fok (coreNameN nf) (coreName nf) (inAcc_nf nf)
          (paAccInIR_nf CR.AccData.D)
          Log2.F64.Data.W Exp2.F64.Data.W) x n
      rw [funext₂ h, funext₂ hf]
      exact pownGI_in Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK CR.AccData.ok rn lin
        (inAcc_ref nf)

def pow_in : CertifiedPowIn := powIn false "Mathri.Pow.F64.IN.Inst.pow_in"
def powr_in : CertifiedPowrIn := powrIn false "Mathri.Pow.F64.IN.Inst.powr_in"
def pown_in : CertifiedPownIn := pownIn false "Mathri.Pow.F64.IN.Inst.pown_in"

/-- `mathri_pow_in` without FMA. -/
def pow_inNoFma : CertifiedPowIn := powIn true "Mathri.Pow.F64.IN.Inst.pow_inNoFma"
/-- `mathri_powr_in` without FMA. -/
def powr_inNoFma : CertifiedPowrIn := powrIn true "Mathri.Pow.F64.IN.Inst.powr_inNoFma"
/-- `mathri_pown_in` without FMA. -/
def pown_inNoFma : CertifiedPownIn := pownIn true "Mathri.Pow.F64.IN.Inst.pown_inNoFma"

end Mathri.Pow.F64.IN.Inst
