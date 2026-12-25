/-
The correctly rounded real functions the complex ones call, as one structure: a complex program and
its theorem are given for any certified programs of these.
-/
module

public import Mathri.Exp.Promise
public import Mathri.Exp2.Promise
public import Mathri.Exp10.Promise
public import Mathri.Sin.Promise
public import Mathri.Cos.Promise
public import Mathri.Sinh.Promise
public import Mathri.Log.Promise
public import Mathri.Log1p.Promise
public import Mathri.Log2.Promise
public import Mathri.Log2p1.Promise
public import Mathri.Log10.Promise
public import Mathri.Log10p1.Promise
public import Mathri.Atan2.Promise
public import Mathri.Hypot.Promise
public import Mathri.Tgamma.Promise
public import Mathri.Expm1.Promise
public import Mathri.Exp2m1.Promise
public import Mathri.Exp10m1.Promise
public import Mathri.Asinh.Promise
public import Mathri.Rootn.Promise
public import Mathri.Complex.Pi.Trig

@[expose] public section

namespace Mathri.Complex

open Mathri.Complex.Pi in
structure Reals where
  exp : Exp.CertifiedExpCR
  exp2 : Exp2.CertifiedExp2CR
  exp10 : Exp10.CertifiedExp10CR
  expm1 : Expm1.CertifiedExpm1CR
  exp2m1 : Exp2m1.CertifiedExp2m1CR
  exp10m1 : Exp10m1.CertifiedExp10m1CR
  sin : Sin.CertifiedSin64CR
  cos : Cos.CertifiedCos64CR
  sinpi : Mathri.Pi.CertifiedPi64
  cospi : Mathri.Pi.CertifiedPi64
  sinh : Sinh.CertifiedSinhCR
  cosh : Sinh.CertifiedCoshCR
  log : Log.CertifiedLogCR
  log1p : Log1p.CertifiedLog1pCR
  log2 : Log2.CertifiedLog2CR
  log2p1 : Log2p1.CertifiedLog2p1CR
  log10 : Log10.CertifiedLog10CR
  log10p1 : Log10p1.CertifiedLog10p1CR
  atan2 : Atan2.CertifiedAtan2CR
  hypot : Hypot.CertifiedHypotCR
  asinh : Asinh.CertifiedAsinhCR
  tgamma : _root_.Mathri.Tgamma.CertifiedTgammaCR
  /-- The one that is not correctly rounded: within an ulp. -/
  rootn : _root_.Mathri.Rootn.CertifiedRootn
  isSin : IsSin sinpi
  isCos : IsCos cospi
  rootn_le : rootn.p ≤ 0

end Mathri.Complex
