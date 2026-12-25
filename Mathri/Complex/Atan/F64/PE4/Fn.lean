/-
`mathri_catan_pe4`: `mathri_catanh_pe4` with the parts of the argument and of the result exchanged
(`Mathri.Complex.Atan.arctan_re`, `arctan_im`).
-/
module

public import Mathri.Complex.Atan.Promise
public import Mathri.Complex.Atanh.F64.PE4.Fn

@[expose] public section

namespace Mathri.Complex.Atan.F64.PE4

open Mathri.IR

/-- `catanh` on `(y, x)`, its parts exchanged. -/
def body (f : Fn2DI) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "atan z from atanh of (y, x), the parts of its result exchanged") <|
  .unpack (names := ["im", "re"]) (.call (ps := [.f64, .f64]) (params := ["x", "y"]) f.name .dontCare f.body
      (.tcons (v# 0) (.tcons (v# 1) .tnil)))
    (pairE (v# 0) (v# 1))

variable (l : Log1p.CertifiedLog1pCR) (t : Atan2.CertifiedAtan2CR)
  (lg : Log.CertifiedLogCR) (h : Hypot.CertifiedHypotCR)

/-- The program. -/
def fn : Fn2DI := ⟨"mathri_catan_pe4", body (Atanh.F64.PE4.fn l t lg h)⟩

private theorem run_swap (f : Fn2DI) (n : String) :
    (⟨n, body f⟩ : Fn2DI).run = fun x y => (f.run y x).swap := rfl

/-- **`mathri_catan_pe4`**: each part within 16 ulp, and the special values. -/
theorem fn_spec : Spec64 (fn l t lg h).run 4 := by
  rw [fn, run_swap]; exact .of_atanh (Atanh.F64.PE4.fn_spec l t lg h)

/-- `mathri_catan_pe4`. -/
def impl : CImpl catan := ⟨fn l t lg h, 4, "Mathri.Complex.Atan.F64.PE4.fn_spec", fn_spec l t lg h⟩

end Mathri.Complex.Atan.F64.PE4
