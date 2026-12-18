/-
The correctly rounded binary64 `pow` and `powr`: `mathri_pow_cr` and `mathri_powr_cr`
(`Mathri.Pow.powIR` and `Mathri.Pow.powrIR` around the one core `pcCallIR`) on the kernel of
`log2_cr` (`Mathri.Log2.F64.Inst`), the kernel of `exp2` (`Mathri.Exp2.F64.Inst`), the accurate
path of `Mathri.Pow.F64.CR.AccData` and the exact path `pxIR`. It can fail (`Mathri.IR.Exp.fail`):
`sound` and `noFail` rest on the axiom `Mathri.TMD.pow_tmd`; `exact`, that a run that does not fail
is correctly rounded, on none.

And `mathri_pown_cr` (`Mathri.Pow.pownIR` around `pncCallIR`, the C function `pown_core_cr`): for
`|n| ≤ 2^53`, `pow`'s core on `n` as a binary64; otherwise `pow`'s steps from the split exponent
on, with the accurate path on `Y = |n|`. A run that does not fail is correctly rounded with no
axiom; that no run with `|n| ≤ 2^53` fails rests on `Mathri.TMD.pow_tmd`. For `|n| > 2^53` a run
may fail.

The FMA-free variants (`pow_crNoFma`, …) run the same steps with the operations of
`Mathri.Pow.F64.Ops` without FMA, in the cores `pow_core_cr_nofma` and `pown_core_cr_nofma`.
-/
module

public import Mathri.Pow.F64.CR.SpecR
public import Mathri.Pow.F64.CR.SpecN
public import Mathri.Pow.F64.CR.AccData
import Mathri.Pow.Promise
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.Inst
public import Mathri.Pow.F64.ShellN
public import Mathri.Pow.F64.FastWrap

@[expose] public section

namespace Mathri.Pow.F64.CR.Inst

open Mathri.IR Mathri.Pow FloatLib.Floats
open Mathri.Log2 (L64Words)
open Mathri.Exp2 (E64Words)

/-- The accurate path's data fit its word program. -/
theorem lin : paLinOK AccData.D = true := by decide +kernel

theorem rn : AccData.D.Rn = Log2.F64.Data.D.Rn := rfl

/-- The name of `pow`'s core: `pow_core_cr`, or `pow_core_cr_nofma`. -/
def coreName (nf : Bool) : String := if nf then "pow_core_cr_nofma" else "pow_core_cr"

/-- The name of `pown`'s core: `pown_core_cr`, or `pown_core_cr_nofma`. -/
def coreNameN (nf : Bool) : String := if nf then "pown_core_cr_nofma" else "pown_core_cr"

def wrapPowCR (nf : Bool) (L : L64Words) (E : E64Words) (slowName coreName thm : String)
    (acc : Exp [.u64, .u64, .u64] .u64) (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (ex : Exp [.f64, .u64] .u64)
    (hspec : PowSpec64CR (Fn2D.run ⟨"mathri_pow_cr", powIR fun ax y => pcCallIR nf coreName acc ex L E ax y⟩))
    (hnf : ∀ x y, Fn2D.fails ⟨"mathri_pow_cr", powIR fun ax y => pcCallIR nf coreName acc ex L E ax y⟩ x y = false)
    (hex : ∀ x y, Fn2D.fails ⟨"mathri_pow_cr", powIR fun ax y => pcCallIR nf coreName acc ex L E ax y⟩ x y = false →
      PowDom64 x y → RN64 (Fn2D.run ⟨"mathri_pow_cr", powIR fun ax y => pcCallIR nf coreName acc ex L E ax y⟩ x y)
        (powR (Mathri.F64.val x) (Mathri.F64.val y))) :
    CertifiedPowCR where
  fn := ⟨"mathri_pow_cr", powCRFastIR nf L E slowName (powIR fun ax y => pcCallIR nf coreName acc ex L E ax y)⟩
  theorem_ := thm
  sound := by
    have hev : Fn2D.run ⟨"mathri_pow_cr", powCRFastIR nf L E slowName (powIR fun ax y => pcCallIR nf coreName acc ex L E ax y)⟩ =
        Fn2D.run ⟨"mathri_pow_cr", powIR fun ax y => pcCallIR nf coreName acc ex L E ax y⟩ :=
      funext fun x => funext fun y => powCRFast_eval nf L E slowName acc ex coreName x y
    rw [hev]; exact hspec
  noFail := fun x y => by
    change (powCRFastIR nf L E slowName (powIR fun ax y => pcCallIR nf coreName acc ex L E ax y)).failsP _ _ = false
    rw [powCRFast_fails nf L E slowName acc hacc ex coreName x y]; exact hnf x y
  exact := fun x y hf hd => by
    have hev := powCRFast_eval nf L E slowName acc ex coreName x y
    have hfl := powCRFast_fails nf L E slowName acc hacc ex coreName x y
    change (powCRFastIR nf L E slowName _).failsP _ _ = false at hf
    rw [hfl] at hf
    change RN64 ((powCRFastIR nf L E slowName _).evalP _ _) _
    rw [hev]
    exact hex x y hf hd

def wrapPowrCR (nf : Bool) (L : L64Words) (E : E64Words) (slowName coreName thm : String)
    (acc : Exp [.u64, .u64, .u64] .u64) (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (ex : Exp [.f64, .u64] .u64)
    (hspec : PowrSpec64CR (Fn2D.run ⟨"mathri_powr_cr", powrIR fun ax y => pcCallIR nf coreName acc ex L E ax y⟩))
    (hnf : ∀ x y, Fn2D.fails ⟨"mathri_powr_cr", powrIR fun ax y => pcCallIR nf coreName acc ex L E ax y⟩ x y = false)
    (hex : ∀ x y, Fn2D.fails ⟨"mathri_powr_cr", powrIR fun ax y => pcCallIR nf coreName acc ex L E ax y⟩ x y = false →
      PowrDom64 x y → RN64 (Fn2D.run ⟨"mathri_powr_cr", powrIR fun ax y => pcCallIR nf coreName acc ex L E ax y⟩ x y)
        (powR (Mathri.F64.val x) (Mathri.F64.val y))) :
    CertifiedPowrCR where
  fn := ⟨"mathri_powr_cr", powCRFastIR nf L E slowName (powrIR fun ax y => pcCallIR nf coreName acc ex L E ax y)⟩
  theorem_ := thm
  sound := by
    have hev : Fn2D.run ⟨"mathri_powr_cr", powCRFastIR nf L E slowName (powrIR fun ax y => pcCallIR nf coreName acc ex L E ax y)⟩ =
        Fn2D.run ⟨"mathri_powr_cr", powrIR fun ax y => pcCallIR nf coreName acc ex L E ax y⟩ :=
      funext fun x => funext fun y => powrCRFast_eval nf L E slowName acc ex coreName x y
    rw [hev]; exact hspec
  noFail := fun x y => by
    change (powCRFastIR nf L E slowName (powrIR fun ax y => pcCallIR nf coreName acc ex L E ax y)).failsP _ _ = false
    rw [powrCRFast_fails nf L E slowName acc hacc ex coreName x y]; exact hnf x y
  exact := fun x y hf hd => by
    have hev := powrCRFast_eval nf L E slowName acc ex coreName x y
    have hfl := powrCRFast_fails nf L E slowName acc hacc ex coreName x y
    change (powCRFastIR nf L E slowName _).failsP _ _ = false at hf
    rw [hfl] at hf
    change RN64 ((powCRFastIR nf L E slowName _).evalP _ _) _
    rw [hev]
    exact hex x y hf hd

def wrapPownCR (nf : Bool) (L : L64Words) (E : E64Words) (slowName coreNameN coreName thm : String)
    (accP : Exp [.u64, .u64, .u64] .u64) (haccP : ∀ ρ, accP.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (ex : Exp [.f64, .u64] .u64)
    (acc : Exp [.u64, .u64, .u64] .u64) (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (hspec : PownSpec64CR (Fn2ND.run ⟨"mathri_pown_cr", pownIR fun ax n => pncCallIR nf coreNameN coreName accP ex acc L E ax n⟩)
      (Fn2ND.fails ⟨"mathri_pown_cr", pownIR fun ax n => pncCallIR nf coreNameN coreName accP ex acc L E ax n⟩)) :
    CertifiedPownCR where
  fn := ⟨"mathri_pown_cr", pownCRFastIR nf L E slowName (pownIR fun ax n => pncCallIR nf coreNameN coreName accP ex acc L E ax n)⟩
  theorem_ := thm
  sound := by
    have hev : Fn2ND.run ⟨"mathri_pown_cr", pownCRFastIR nf L E slowName (pownIR fun ax n => pncCallIR nf coreNameN coreName accP ex acc L E ax n)⟩ =
        Fn2ND.run ⟨"mathri_pown_cr", pownIR fun ax n => pncCallIR nf coreNameN coreName accP ex acc L E ax n⟩ :=
      funext fun x => funext fun n => pownCRFast_eval nf L E slowName accP ex acc coreNameN coreName x n
    have hfl : Fn2ND.fails ⟨"mathri_pown_cr", pownCRFastIR nf L E slowName (pownIR fun ax n => pncCallIR nf coreNameN coreName accP ex acc L E ax n)⟩ =
        Fn2ND.fails ⟨"mathri_pown_cr", pownIR fun ax n => pncCallIR nf coreNameN coreName accP ex acc L E ax n⟩ :=
      funext fun x => funext fun n => pownCRFast_fails nf L E slowName accP haccP ex acc hacc coreNameN coreName x n
    rw [hev, hfl]; exact hspec

/-- `mathri_pow_cr`, around the core as the C function `coreName nf`. -/
def powCR (nf : Bool) (thm : String) : CertifiedPowCR :=
  wrapPowCR nf Log2.F64.Data.W Exp2.F64.Data.W (if nf then "pow_cr_nofma_slow" else "pow_cr_slow")
    (coreName nf) thm (paAccIR AccData.D [.u64, .u64, .u64]) (paAccIR_nf AccData.D) pxIR
    ⟨fun x y hd =>
      powCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK AccData.ok rn lin
        (coreName nf) (powCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _ x y) hd,
      by
        have h : ∀ x y, Fn2D.run ⟨"mathri_pow_cr", powIR fun ax y => pcCallIR nf (coreName nf)
              (paAccIR AccData.D [.u64, .u64, .u64]) pxIR Log2.F64.Data.W Exp2.F64.Data.W ax y⟩ x y =
            powG (pcMagW nf Log2.F64.Data.W Exp2.F64.Data.W
              (pcAcW (fun w => ExecFloat.Binary.ofNatBits w) (paAccIR AccData.D [.u64, .u64, .u64]) pxIR)) x y :=
          fun x y => by
            unfold Fn2D.run Exp.eval
            exact powIR_eval (pcCallIR_ok (coreName nf) (paAccIR AccData.D [.u64, .u64, .u64]) pxIR
              Log2.F64.Data.W Exp2.F64.Data.W) x y
        rw [funext₂ h]
        exact powG_endsD _⟩
    (fun x y => powCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _ x y)
    (fun _ _ hf hd => powCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK AccData.ok rn lin
      (coreName nf) hf hd)

/-- `mathri_powr_cr`, around the same core as `mathri_pow_cr`. -/
def powrCR (nf : Bool) (thm : String) : CertifiedPowrCR :=
  wrapPowrCR nf Log2.F64.Data.W Exp2.F64.Data.W (if nf then "powr_cr_nofma_slow" else "powr_cr_slow")
    (coreName nf) thm (paAccIR AccData.D [.u64, .u64, .u64]) (paAccIR_nf AccData.D) pxIR
    ⟨fun x y hd =>
      powrCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK AccData.ok rn lin
        (coreName nf) (powrCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _ x y) hd,
      by
        have h : ∀ x y, Fn2D.run ⟨"mathri_powr_cr", powrIR fun ax y => pcCallIR nf (coreName nf)
              (paAccIR AccData.D [.u64, .u64, .u64]) pxIR Log2.F64.Data.W Exp2.F64.Data.W ax y⟩ x y =
            powrG (pcMagW nf Log2.F64.Data.W Exp2.F64.Data.W
              (pcAcW (fun w => ExecFloat.Binary.ofNatBits w) (paAccIR AccData.D [.u64, .u64, .u64]) pxIR)) x y :=
          fun x y => by
            unfold Fn2D.run Exp.eval
            exact powrIR_eval (pcCallIR_ok (coreName nf) (paAccIR AccData.D [.u64, .u64, .u64]) pxIR
              Log2.F64.Data.W Exp2.F64.Data.W) x y
        rw [funext₂ h]
        exact powrG_endsD _⟩
    (fun x y => powrCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _ x y)
    (fun _ _ hf hd => powrCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK AccData.ok rn lin
      (coreName nf) hf hd)

/-- `mathri_pown_cr`, around the core as the C function `coreNameN nf`, which calls `pow`'s core
`coreName nf` for `|n| ≤ 2^53`. -/
def pownCR (nf : Bool) (thm : String) : CertifiedPownCR :=
  wrapPownCR nf Log2.F64.Data.W Exp2.F64.Data.W (if nf then "pown_cr_nofma_slow" else "pown_cr_slow")
    (coreNameN nf) (coreName nf) thm (paAccIR AccData.D [.u64, .u64, .u64]) (paAccIR_nf AccData.D) pxIR
    (paAccIR AccData.D [.u64, .u64, .u64]) (paAccIR_nf AccData.D)
    ⟨fun x n hxf hx0 hf =>
      pownCR_exact Log2.F64.Inst.inst Exp2.F64.Inst.inst Log2.F64.Inst.accOK AccData.ok rn lin
        (coreNameN nf) (coreName nf) hf hxf hx0,
      by
        have h : ∀ x n, Fn2ND.run ⟨"mathri_pown_cr", pownIR fun ax n => pncCallIR nf (coreNameN nf)
              (coreName nf) (paAccIR AccData.D [.u64, .u64, .u64]) pxIR
              (paAccIR AccData.D [.u64, .u64, .u64]) Log2.F64.Data.W Exp2.F64.Data.W ax n⟩ x n =
            pownG (pncMagW nf Log2.F64.Data.W Exp2.F64.Data.W (pcMagW nf Log2.F64.Data.W Exp2.F64.Data.W
              (pcAcW (fun w => ExecFloat.Binary.ofNatBits w) (paAccIR AccData.D [.u64, .u64, .u64]) pxIR))
              (pncAcW (fun w => ExecFloat.Binary.ofNatBits w) (paAccIR AccData.D [.u64, .u64, .u64])))
              x n :=
          fun x n => by
            unfold Fn2ND.run Exp.eval
            exact pownIR_eval (pncCallIR_ok (coreNameN nf) (coreName nf) _ pxIR _
              Log2.F64.Data.W Exp2.F64.Data.W) x n
        rw [funext₂ h]
        exact pownG_ends _,
      fun x n hn => pownCR_noFail Log2.F64.Inst.inst _ Log2.F64.Inst.accOK AccData.ok rn lin _ _ x hn⟩

def pow_cr : CertifiedPowCR := powCR false "Mathri.Pow.F64.CR.Inst.pow_cr"
def powr_cr : CertifiedPowrCR := powrCR false "Mathri.Pow.F64.CR.Inst.powr_cr"
def pown_cr : CertifiedPownCR := pownCR false "Mathri.Pow.F64.CR.Inst.pown_cr"

/-- `mathri_pow_cr` without FMA. -/
def pow_crNoFma : CertifiedPowCR := powCR true "Mathri.Pow.F64.CR.Inst.pow_crNoFma"
/-- `mathri_powr_cr` without FMA. -/
def powr_crNoFma : CertifiedPowrCR := powrCR true "Mathri.Pow.F64.CR.Inst.powr_crNoFma"
/-- `mathri_pown_cr` without FMA. -/
def pown_crNoFma : CertifiedPownCR := pownCR true "Mathri.Pow.F64.CR.Inst.pown_crNoFma"

end Mathri.Pow.F64.CR.Inst
