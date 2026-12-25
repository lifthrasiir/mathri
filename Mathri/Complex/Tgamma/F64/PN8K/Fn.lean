/-
`mathri_ctgamma_pn8k`: the program of `Mathri.Complex.Tgamma.F64.Prog`, on `mathri_clog_pe3` and
`mathri_cexp_pe3`.
-/
module

public import Mathri.Complex.Tgamma.Promise
public import Mathri.Complex.Tgamma.F64.Fn
public import Mathri.Complex.Log.F64.PE3.Fn
public import Mathri.Complex.Exp.F64.PE3.Fn
public import Mathri.Complex.Pi.Trig

@[expose] public section

namespace Mathri.Complex.Tgamma.F64.PN8K

open Mathri.Complex.Pi (IsSin IsCos)

/-- `Γ(z)` within `256·(1 + κ)` ulp of the modulus, from the certified `log_cr`, `log1p_cr`,
`atan2_cr`, `exp_cr`, `sin_cr`, `cos_cr`, `sinpi_cr`, `cospi_cr`, `sinh_cr`, `cosh_cr` and
`tgamma_cr`. -/
def impl (l : _root_.Mathri.Log.CertifiedLogCR) (l1 : _root_.Mathri.Log1p.CertifiedLog1pCR)
    (a : _root_.Mathri.Atan2.CertifiedAtan2CR) (e : _root_.Mathri.Exp.CertifiedExpCR)
    (s : _root_.Mathri.Sin.CertifiedSin64CR) (c : _root_.Mathri.Cos.CertifiedCos64CR)
    (sp cp : _root_.Mathri.Pi.CertifiedPi64) (hs : IsSin sp) (hc : IsCos cp)
    (sh : _root_.Mathri.Sinh.CertifiedSinhCR) (ch : _root_.Mathri.Sinh.CertifiedCoshCR)
    (g : _root_.Mathri.Tgamma.CertifiedTgammaCR) : CImpl ctgamma where
  fn := Tgamma.F64.tgFn "mathri_ctgamma_pn8k" (Log.clogPE3 l l1 a).fn (Exp.F64.PE3.impl e s c).fn
    ⟨l.fn, sp.fn, cp.fn, sh.fn, ch.fn, g.fn⟩
  p := 8
  theorem_ := "Mathri.Complex.Tgamma.F64.PN8K.impl"
  sound := Tgamma.F64.core_spec _ (Log.clogPE3 l l1 a).sound (Exp.F64.PE3.impl e s c).sound l.sound
    hs.sound hc.sound sh.sound ch.sound g.sound

end Mathri.Complex.Tgamma.F64.PN8K
