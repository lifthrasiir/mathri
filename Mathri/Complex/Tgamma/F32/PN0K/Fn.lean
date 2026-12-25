/-
`mathri_ctgammaf_pn0k`: `mathri_ctgamma_pn8k`, rounded.
-/
module

public import Mathri.Complex.Tgamma.F32.Core
public import Mathri.Complex.Tgamma.F64.PN8K.Fn

@[expose] public section

namespace Mathri.Complex.Tgamma.F32.PN0K

open Mathri.Complex.Pi (IsSin IsCos)

/-- `Γ(z)` within `1 + κ·2^-20` ulp of the modulus, from the functions of `mathri_ctgamma_pn8k`. -/
def impl (l : _root_.Mathri.Log.CertifiedLogCR) (l1 : _root_.Mathri.Log1p.CertifiedLog1pCR)
    (a : _root_.Mathri.Atan2.CertifiedAtan2CR) (e : _root_.Mathri.Exp.CertifiedExpCR)
    (s : _root_.Mathri.Sin.CertifiedSin64CR) (c : _root_.Mathri.Cos.CertifiedCos64CR)
    (sp cp : _root_.Mathri.Pi.CertifiedPi64) (hs : IsSin sp) (hc : IsCos cp)
    (sh : _root_.Mathri.Sinh.CertifiedSinhCR) (ch : _root_.Mathri.Sinh.CertifiedCoshCR)
    (g : _root_.Mathri.Tgamma.CertifiedTgammaCR) : CImpl ctgammaf where
  fn := Tgamma.F32.tgFn32 "mathri_ctgammaf_pn0k" (F64.PN8K.impl l l1 a e s c sp cp hs hc sh ch g).fn
  p := 0
  theorem_ := "Mathri.Complex.Tgamma.F32.PN0K.impl"
  sound := Tgamma.F32.tgFn32_spec _ (F64.PN8K.impl l l1 a e s c sp cp hs hc sh ch g).sound

end Mathri.Complex.Tgamma.F32.PN0K
