/-
`mathri_ctan_pe4`: `mathri_ctanh_pe4` with the parts of the argument and of the result exchanged
(`Mathri.Complex.Tan.tan_swap`).
-/
module

public import Mathri.Complex.Tan.Promise
public import Mathri.Complex.Tanh.F64.PE4.Fn

@[expose] public section

namespace Mathri.Complex.Tan.F64.PE4

open Mathri.IR

/-- `ctanh` on `(y, x)`, its parts exchanged. -/
def body (f : Fn2DI) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "tan(x + iy) is tanh(y + ix) with the parts exchanged.") <|
  .unpack (names := ["re", "im"])
    (.call (ps := [.f64, .f64]) f.name .dontCare f.body (.tcons (v# 0) (.tcons (v# 1) .tnil))
      (params := ["x", "y"]))
    (pairE (v# 0) (v# 1))

variable (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR) (sh : Sinh.CertifiedSinhCR)
  (ch : Sinh.CertifiedCoshCR)

/-- The program. -/
def fn : Fn2DI := ⟨"mathri_ctan_pe4", body (Tanh.F64.PE4.fn s c sh ch)⟩

private theorem run_swap (f : Fn2DI) (n : String) :
    (⟨n, body f⟩ : Fn2DI).run = fun x y => (f.run y x).swap := rfl

/-- **`mathri_ctan_pe4`**: each part within 16 ulp, and the special values. -/
theorem fn_spec : Spec64 (fn s c sh ch).run 4 := by
  rw [fn, run_swap]; exact .of_tanh (Tanh.F64.PE4.fn_spec s c sh ch)

/-- `mathri_ctan_pe4`. -/
def impl : CImpl ctan := ⟨fn s c sh ch, 4, "Mathri.Complex.Tan.F64.PE4.fn_spec", fn_spec s c sh ch⟩

end Mathri.Complex.Tan.F64.PE4
