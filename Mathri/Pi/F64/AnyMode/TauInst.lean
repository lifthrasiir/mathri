/-
The binary64 `tanpi` with FMA outside round-to-nearest, in the caller's mode for every finite `x`: `mathri_tanpi_p0` and
`_p2` run `tanpiTauFn`, `_p19` the rough quotient `tanpiTauLowFn` (`Mathri.AltMode64`), and `mathri_tanpi_cr` first tries
`tanpiTauCRFn` (`Mathri.AltDir64`).
-/
module

public import Mathri.Pi.F64.AnyMode.TauSpec
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
import Mathri.Tan.F64.TableRot
public import Mathri.Pi.Promise
public import Mathri.Pi.F64.RowInst
public import Mathri.Pi.F64.P2.Inst
public import Mathri.Pi.F64.P19.Inst
public import Mathri.Promise.AltDir64

@[expose] public section

namespace Mathri.Pi.F64.AnyMode.TauInst

open Mathri.IR Mathri.Pi Mathri.Sin Mathri.Sin.F64.TableData Mathri.F64

/-- `c`, of accuracy `2^n` ulp, with `g` outside round-to-nearest. -/
def alt (c : CertifiedPi64) (hc : c.which = .tan) (n : ℕ) (h : c.p = some (n : ℤ)) (g : Fn1D)
    (hg : ∀ m : Mode, m.InC → ∀ {f : Fn1D}, TanPiSpec64 f.run (some (n : ℤ)) →
      TanPiSpec64 (f.runAlt64 g wAnInf m) (some (n : ℤ))) (thm : String) : AltMode64 :=
  ⟨pi64 c.which, fun g a => PiSpec64 c.which g a.opt, fun _ _ => Iff.rfl, ofPi64 c, g, wAnInf,
    fun m hm => by
      have hs := c.sound
      change PiSpec64 c.which (c.fn.runAlt64 g wAnInf m) (Acc.ofOpt c.p).opt
      rw [Acc.opt_ofOpt]
      rw [h, hc] at hs ⊢
      exact hg m hm hs,
    thm⟩

def tanpi_p0 : AltMode64 := alt RowInst.tanpi_p0 rfl 0 rfl (tanpiTauFn T.ws "mathri_tanpi_p0_any")
  (fun m hm _ hf => tanpiTau_alt64_spec (by norm_num) hf T_ok d1TabCR_ok Mathri.Tan.T_rot _ m hm)
  "Mathri.Pi.F64.AnyMode.TauInst.tanpi_p0"
def tanpi_p2 : AltMode64 := alt P2.Inst.tanpi_p2 rfl 2 rfl (tanpiTauFn T.ws "mathri_tanpi_p2_any")
  (fun m hm _ hf => tanpiTau_alt64_spec (by norm_num) hf T_ok d1TabCR_ok Mathri.Tan.T_rot _ m hm)
  "Mathri.Pi.F64.AnyMode.TauInst.tanpi_p2"
def tanpi_p19 : AltMode64 := alt P19.Inst.tanpi_p19 rfl 19 rfl (tanpiTauLowFn T.ws "mathri_tanpi_p19_any")
  (fun m hm _ hf => tanpiTauLow_alt64_spec (by norm_num) hf T_ok d1TabCR_ok Mathri.Tan.T_rot _ m hm)
  "Mathri.Pi.F64.AnyMode.TauInst.tanpi_p19"

/-- `mathri_tanpi_cr` in the directed modes on `2^-1022 ≤ |x| < 2^1024`. -/
def tanpiDir : AltDir64 where
  func := "tanpi"
  F := .mk fun x => Real.tan (Real.pi * x)
  alt := tanpiTauCRFn T.ws "mathri_tanpi_cr_any"
  lo := wPiNfLo
  bound := wAnInf
  special := tanpiSpecial
  anyMode := fun m hm x hx hl _ => by
    rw [tanpiTauCRFn_runM, Erased.out_mk]
    exact (tanpiTauCR_spec T_ok d1TabCR_ok Mathri.Tan.T_rot hm hx hl).imp_right AltDirOK.of
  theorem_ := "Mathri.Pi.F64.AnyMode.TauInst.tanpiDir"

end Mathri.Pi.F64.AnyMode.TauInst
