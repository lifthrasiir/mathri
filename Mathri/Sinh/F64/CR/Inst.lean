/-
The correctly rounded binary64 `cosh`: `mathri_cosh_cr`, the fast paths of `p0` with Ziv's test
(`Mathri.Sinh.F64.CR.FastFn`, on the binary64 `exp`'s kernel words `Mathri.Exp.F64.Inst.E`) around
the accurate path (`Mathri.Sinh.F64.CR.LinAcc`: the binary64 `exp`'s reduction `Mathri.Exp.F64.Inst.I`
and the binary64 `exp2`'s accurate kernel `Mathri.Exp2.F64.Data.D`), with the axiom
`Mathri.TMD.cosh_tmd`. The program needs FMA (the kernel of `exp` and the big path).

The correctly rounded binary64 `sinh`: `mathri_sinh_cr`, the fast paths of `p0` with Ziv's test
(`Mathri.Sinh.F64.CR.SinhFastFn`, the polynomial below `1/16`) around two accurate paths: the series
below `1/16` (`Mathri.Sinh.F64.CR.SinhLinAccS`, in `atan`'s fixed point) and the difference of the
`exp2` kernels above (`Mathri.Sinh.F64.CR.SinhLinAccB`), with the axiom `Mathri.TMD.sinh_tmd`.

The correctly rounded binary64 `tanh`: `mathri_tanh_cr`, the fast paths of `p0` with Ziv's test
(`Mathri.Sinh.F64.CR.TanhFn`) around one accurate path (`Mathri.Sinh.F64.CR.TanhLinAcc`, in `atan`'s
fixed point): the series of `sinh`/`cosh` below `1/8`, the `exp2` kernel at `-2|x|` above, and a
division, with the axiom `Mathri.TMD.tanh_tmd`.
-/
module

public import Mathri.Sinh.F64.CR.FastSpec
public import Mathri.Sinh.F64.CR.SinhFastSpec
public import Mathri.Exp.F64.Inst
public import Mathri.Sinh.F64.CR.TanhSpec
public import Mathri.Atan.F64.CR.Inst

@[expose] public section

namespace Mathri.Sinh.F64.CR.Inst

open Mathri.Sinh

/-- The correctly rounded function. -/
def cosh_cr : CertifiedCoshCR where
  fn := coshCRFn64 Mathri.Exp.F64.Inst.E Mathri.Exp.F64.Inst.I Mathri.Exp2.F64.Data.D
    "mathri_cosh_cr"
  theorem_ := "Mathri.Sinh.F64.CR.Inst.cosh_cr"
  sound := coshCRFn64_spec Mathri.Exp.F64.Inst.inst Mathri.Exp.F64.Inst.instI
    Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- The correctly rounded `sinh`. -/
def sinh_cr : CertifiedSinhCR where
  fn := sinhCRFn64 Mathri.Exp.F64.Inst.E Mathri.Exp.F64.Inst.I Mathri.Exp2.F64.Data.D
    "mathri_sinh_cr"
  theorem_ := "Mathri.Sinh.F64.CR.Inst.sinh_cr"
  sound := sinhCRFn64_spec Mathri.Exp.F64.Inst.inst Mathri.Exp.F64.Inst.instI
    Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

/-- The correctly rounded `tanh`. -/
def tanh_cr : CertifiedTanhCR where
  fn := tanhCRFn64 Mathri.Exp.F64.Inst.E Mathri.Exp.F64.Inst.I Mathri.Exp2.F64.Data.D
    Mathri.Atan.F64.CR.AccData.D "mathri_tanh_cr"
  theorem_ := "Mathri.Sinh.F64.CR.Inst.tanh_cr"
  sound := tanhCRFn64_spec Mathri.Exp.F64.Inst.inst Mathri.Exp.F64.Inst.instI
    Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK Mathri.Atan.F64.CR.AccData.inst
    Mathri.Atan.F64.CR.Inst.lin _

end Mathri.Sinh.F64.CR.Inst
