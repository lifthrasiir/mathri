/-
The `log_ndtrf` and `log_ndtr` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.LogNdtr.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.LogNdtr

/-- The promise of `mathri_log_ndtrf_<acc>`. -/
def logNdtrfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => LogNdtrSpec32 f.run n

theorem logNdtrfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, logNdtrfPromise f a → a.le b → logNdtrfPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def logNdtrf : Family IR.Fn1 where
  name := "log_ndtrf"
  progs := .f32
  promise := logNdtrfPromise
  weaken := logNdtrfPromise_weaken
  doc := "log_ndtr(x) = log(Phi(x)), Phi(x) = 1/sqrt(2*pi) * (integral of exp(-t^2/2) from -inf to x).
   For every finite binary32 x with log_ndtr(x) > -2^128 (x > -2^64.5), mathri_log_ndtrf_pN(x) is
   finite and within 2^N ulp of log_ndtr(x); below, the result is -inf; +inf gives +0, -inf gives
   -inf, NaN gives NaN."
  noCR := some "no search of the hard cases of log_ndtrf was made"

def ofLogNdtrf (c : CertifiedLogNdtrf) : Impl logNdtrf :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-! ## binary64 -/

/-- The promise of `mathri_log_ndtr_<acc>`. No program is correctly rounded. -/
def logNdtrPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => LogNdtrSpec64 f.run n

theorem logNdtrPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, logNdtrPromise f a → a.le b → logNdtrPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The `log_ndtr` family. -/
def logNdtr64 : Family IR.Fn1D where
  name := "log_ndtr"
  progs := .f64
  promise := logNdtrPromise
  weaken := logNdtrPromise_weaken
  doc := "log_ndtr(x) = log(Phi(x)), Phi(x) = 1/sqrt(2*pi) * (integral of exp(-t^2/2) from -inf to x).
   For every finite binary64 x with log_ndtr(x) > -2^1024 (x > -2^512.5), mathri_log_ndtr_pN(x) is
   finite and within 2^N ulp of log_ndtr(x); below, the result is -inf; +inf gives +0, -inf gives
   -inf, NaN gives NaN."
  noCR := some "no search of the hard cases of log_ndtr was made"

def ofLogNdtr (c : CertifiedLogNdtr) : Impl logNdtr64 :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.LogNdtr
