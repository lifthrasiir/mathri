/-
`mathri_catanf_pe0`: `mathri_catanhf_pe0` with the parts of the argument and of the result exchanged
(`Mathri.Complex.Atan.arctan_re`, `arctan_im`).
-/
module

public import Mathri.Complex.Atan.Promise
public import Mathri.Complex.Atanh.F32.PE0.Fn

@[expose] public section

namespace Mathri.Complex.Atan.F32.PE0

open Mathri.IR

/-- `catanhf` on `(y, x)`, its parts exchanged. -/
def body (f : Fn2I) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "atan z from atanh of (y, x), the parts of its result exchanged") <|
  .unpack (names := ["im", "re"]) (.call (ps := [.f32, .f32]) (params := ["x", "y"]) f.name .dontCare f.body
      (.tcons (v# 0) (.tcons (v# 1) .tnil)))
    (pairE (v# 0) (v# 1))

variable (l : Log1p.CertifiedLog1pCR) (t : Atan2.CertifiedAtan2CR)

/-- The program. -/
def fn : Fn2I := ⟨"mathri_catanf_pe0", body (Atanh.F32.PE0.fn l t)⟩

private theorem run_swap (f : Fn2I) (n : String) :
    (⟨n, body f⟩ : Fn2I).run = fun x y => (f.run y x).swap := rfl

/-- **`mathri_catanf_pe0`**: each part within one ulp, and the special values. -/
theorem fn_spec : Spec32 (fn l t).run 0 := by
  rw [fn, run_swap]; exact .of_atanh (Atanh.F32.PE0.fn_spec l t)

/-- `mathri_catanf_pe0`. -/
def impl : CImpl catanf := ⟨fn l t, 0, "Mathri.Complex.Atan.F32.PE0.fn_spec", fn_spec l t⟩

end Mathri.Complex.Atan.F32.PE0
