/-
`csin_pe3` and `ccos_pe3`: the programs of `csinh` and `ccosh` on `y + ix` and `-y + ix`, the parts
of the first swapped.
-/
module

public import Mathri.Complex.Sin.Promise
public import Mathri.Complex.Sinh.F64.PE3.Fn
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Complex.Sin

open Mathri.IR FloatLib.Floats

/-- `csin` from a `csinh`. -/
def csinFn (g : Fn2DI) : Fn2DI where
  name := "mathri_csin_pe3"
  body := .note (.rem "sin(x + iy) is sinh(y + ix) with the parts exchanged.") <|
    .unpack (names := ["re", "im"])
    (.call (ps := [.f64, .f64]) g.name .dontCare g.body (.tcons (v# 0) (.tcons (v# 1) .tnil))
      (params := ["x", "y"]))
    (pairE (v# 0) (v# 1))

/-- `ccos` from a `ccosh`. -/
def ccosFn (g : Fn2DI) : Fn2DI where
  name := "mathri_ccos_pe3"
  body := .note (.rem "cos(x + iy) is cosh(-y + ix).") <|
    .call (ps := [.f64, .f64]) g.name .dontCare g.body
    (.tcons (.neg64 (v# 0)) (.tcons (v# 1) .tnil))
      (params := ["x", "y"])

theorem csinFn_run (g : Fn2DI) (x y : Binary64) : (csinFn g).run x y = (g.run y x).swap := rfl

theorem ccosFn_run (g : Fn2DI) (x y : Binary64) : (ccosFn g).run x y = g.run (-y) x := rfl

private theorem neg_neg' (y : Binary64) : - -y = y := by
  rw [← ExecFloat.Binary.ofModel_toModel (- -y), ExecFloat.Binary.toModel_neg,
    ExecFloat.Binary.toModel_neg, Formats.BinaryInterchange.Model.neg_neg,
    ExecFloat.Binary.ofModel_toModel]

theorem csin_of {g : Fn2DI} {p : ℤ} (h : Sinh.CsinhSpec64 g.run p) :
    CsinSpec64 (csinFn g).run p := by
  refine ⟨fun x y hx hy => ?_, h.2⟩
  have h1 := h.1 y x hy hx
  unfold CClose64 c64 at h1 ⊢
  rw [(csinh_parts _ _).1, (csinh_parts _ _).2] at h1
  rw [(csin_parts _ _).1, (csin_parts _ _).2]
  exact ⟨h1.2, h1.1⟩

theorem ccos_of {g : Fn2DI} {p : ℤ} (h : Sinh.CcoshSpec64 g.run p) :
    CcosSpec64 (ccosFn g).run p := by
  constructor
  · intro x y hx hy
    have h1 := h.1 (-y) x (F64.neg_fin hy) hx
    unfold CClose64 c64 at h1 ⊢
    rw [(ccosh_parts _ _).1, (ccosh_parts _ _).2, F64.val_neg hy, Real.cosh_neg, Real.sinh_neg,
      neg_mul] at h1
    rw [(ccos_parts _ _).1, (ccos_parts _ _).2]
    exact h1
  · have e : (fun y x => (ccosFn g).run x (-y)) = g.run := by
      funext y x; rw [ccosFn_run, neg_neg']
    rw [e]; exact h.2

section

variable (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
  (s : Mathri.Sin.CertifiedSin64CR) (c : Mathri.Cos.CertifiedCos64CR)
  (e : Mathri.Exp.CertifiedExpCR)

theorem csin_sound : CsinSpec64 (csinFn (Sinh.csinhFn sh ch s c e)).run 3 :=
  csin_of (Sinh.csinh_sound sh ch s c e)

theorem ccos_sound : CcosSpec64 (ccosFn (Sinh.ccoshFn sh ch s c e)).run 3 :=
  ccos_of (Sinh.ccosh_sound sh ch s c e)

def csinImpl : CImpl csin :=
  ⟨csinFn (Sinh.csinhFn sh ch s c e), 3, "Mathri.Complex.Sin.csin_sound", csin_sound sh ch s c e⟩

def ccosImpl : CImpl ccos :=
  ⟨ccosFn (Sinh.ccoshFn sh ch s c e), 3, "Mathri.Complex.Sin.ccos_sound", ccos_sound sh ch s c e⟩

end

end Mathri.Complex.Sin
