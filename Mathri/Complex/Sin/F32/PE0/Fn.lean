/-
`csinf_pe0` and `ccosf_pe0`: the programs of `csinhf` and `ccoshf` on `y + ix` and `-y + ix`, the parts
of the first swapped.
-/
module

public import Mathri.Complex.Sin.Promise
public import Mathri.Complex.Sinh.F32.PE0.Fn
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Complex.Sin

open Mathri.IR FloatLib.Floats

/-- `csinf` from a `csinhf`. -/
def csinfFn (g : Fn2I) : Fn2I where
  name := "mathri_csinf_pe0"
  body := .note (.rem "sin(x + iy) is sinh(y + ix) with the parts exchanged.") <|
    .unpack (names := ["re", "im"])
    (.call (ps := [.f32, .f32]) g.name .dontCare g.body (.tcons (v# 0) (.tcons (v# 1) .tnil))
      (params := ["x", "y"]))
    (pairE (v# 0) (v# 1))

/-- `ccosf` from a `ccoshf`. -/
def ccosfFn (g : Fn2I) : Fn2I where
  name := "mathri_ccosf_pe0"
  body := .note (.rem "cos(x + iy) is cosh(-y + ix).") <|
    .call (ps := [.f32, .f32]) g.name .dontCare g.body
    (.tcons (.neg (v# 0)) (.tcons (v# 1) .tnil))
      (params := ["x", "y"])

theorem csinfFn_run (g : Fn2I) (x y : Binary32) : (csinfFn g).run x y = (g.run y x).swap := rfl

theorem ccosfFn_run (g : Fn2I) (x y : Binary32) : (ccosfFn g).run x y = g.run (-y) x := rfl

private theorem neg_neg' (y : Binary32) : - -y = y := by
  rw [← ExecFloat.Binary.ofModel_toModel (- -y), ExecFloat.Binary.toModel_neg,
    ExecFloat.Binary.toModel_neg, Formats.BinaryInterchange.Model.neg_neg,
    ExecFloat.Binary.ofModel_toModel]

theorem csinf_of {g : Fn2I} {p : ℤ} (h : Sinh.CsinhSpec32 g.run p) :
    CsinSpec32 (csinfFn g).run p := by
  refine ⟨fun x y hx hy => ?_, h.2⟩
  have h1 := h.1 y x hy hx
  unfold CClose32 c32 at h1 ⊢
  rw [(csinh_parts _ _).1, (csinh_parts _ _).2] at h1
  rw [(csin_parts _ _).1, (csin_parts _ _).2]
  exact ⟨h1.2, h1.1⟩

theorem ccosf_of {g : Fn2I} {p : ℤ} (h : Sinh.CcoshSpec32 g.run p) :
    CcosSpec32 (ccosfFn g).run p := by
  constructor
  · intro x y hx hy
    have h1 := h.1 (-y) x (F32.neg_fin hy) hx
    unfold CClose32 c32 at h1 ⊢
    rw [(ccosh_parts _ _).1, (ccosh_parts _ _).2, F32.val_neg hy, Real.cosh_neg, Real.sinh_neg,
      neg_mul] at h1
    rw [(ccos_parts _ _).1, (ccos_parts _ _).2]
    exact h1
  · have e : (fun y x => (ccosfFn g).run x (-y)) = g.run := by
      funext y x; rw [ccosfFn_run, neg_neg']
    rw [e]; exact h.2

section

variable (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
  (s : Mathri.Sin.CertifiedSin64CR) (c : Mathri.Cos.CertifiedCos64CR)

theorem csinf_sound : CsinSpec32 (csinfFn (Sinh.csinhfFn sh ch s c)).run 0 :=
  csinf_of (Sinh.csinhf_sound sh ch s c)

theorem ccosf_sound : CcosSpec32 (ccosfFn (Sinh.ccoshfFn sh ch s c)).run 0 :=
  ccosf_of (Sinh.ccoshf_sound sh ch s c)

def csinfImpl : CImpl csinf :=
  ⟨csinfFn (Sinh.csinhfFn sh ch s c), 0, "Mathri.Complex.Sin.csinf_sound", csinf_sound sh ch s c⟩

def ccosfImpl : CImpl ccosf :=
  ⟨ccosfFn (Sinh.ccoshfFn sh ch s c), 0, "Mathri.Complex.Sin.ccosf_sound", ccosf_sound sh ch s c⟩

end

end Mathri.Complex.Sin
