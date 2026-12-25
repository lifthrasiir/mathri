/-
`mathri_ctanf_pe0`: `mathri_ctanhf_pe0` with the parts of the argument and of the result exchanged
(`Mathri.Complex.Tan.tan_swap`).
-/
module

public import Mathri.Complex.Tan.Promise
public import Mathri.Complex.Tanh.F32.PE0.Fn

@[expose] public section

namespace Mathri.Complex.Tan.F32.PE0

open Mathri.IR

/-- `ctanhf` on `(y, x)`, its parts exchanged. -/
def body (f : Fn2I) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "tan(x + iy) is tanh(y + ix) with the parts exchanged.") <|
  .unpack (names := ["re", "im"])
    (.call (ps := [.f32, .f32]) f.name .dontCare f.body (.tcons (v# 0) (.tcons (v# 1) .tnil))
      (params := ["x", "y"]))
    (pairE (v# 0) (v# 1))

variable (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR) (sh : Sinh.CertifiedSinhCR)
  (ch : Sinh.CertifiedCoshCR)

/-- The program. -/
def fn : Fn2I := ⟨"mathri_ctanf_pe0", body (Tanh.F32.PE0.fn s c sh ch)⟩

private theorem run_swap (f : Fn2I) (n : String) :
    (⟨n, body f⟩ : Fn2I).run = fun x y => (f.run y x).swap := rfl

/-- **`mathri_ctanf_pe0`**: each part within one ulp, and the special values. -/
theorem fn_spec : Spec32 (fn s c sh ch).run 0 := by
  rw [fn, run_swap]; exact .of_tanh (Tanh.F32.PE0.fn_spec s c sh ch)

/-- `mathri_ctanf_pe0`. -/
def impl : CImpl ctanf := ⟨fn s c sh ch, 0, "Mathri.Complex.Tan.F32.PE0.fn_spec", fn_spec s c sh ch⟩

end Mathri.Complex.Tan.F32.PE0
