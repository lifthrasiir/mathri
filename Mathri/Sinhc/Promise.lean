/-
The `sinhcf` and `sinhc` families (`Mathri.Promise`).
-/
module

public import Mathri.Sinhc.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Sinhc

/-- The promise of `mathri_sinhcf_<acc>`. -/
def sinhcfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => SinhcSpec32 f.run n

theorem sinhcfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, sinhcfPromise f a → a.le b → sinhcfPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def sinhcf : Family IR.Fn1 where
  name := "sinhcf"
  progs := .f32
  promise := sinhcfPromise
  weaken := sinhcfPromise_weaken
  doc := "for every finite binary32 x with sinh(x)/x < 2^128, mathri_sinhcf_pN(x) is finite and within
   2^N ulp of sinh(x)/x (1 at 0); +-0 give 1, +-inf give +inf, NaN gives NaN, and sinh(x)/x >=
   2^128 gives +inf."
  noCR := some "no search of its hardest cases exists"

def ofSinhcf (c : CertifiedSinhc32) : Impl sinhcf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_sinhc_<acc>`. -/
def sinhcPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => SinhcSpec64 f.run n

theorem sinhcPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, sinhcPromise f a → a.le b → sinhcPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def sinhc : Family IR.Fn1D where
  name := "sinhc"
  progs := .f64
  promise := sinhcPromise
  weaken := sinhcPromise_weaken
  doc := "for every finite binary64 x with sinh(x)/x < 2^1024, mathri_sinhc_pN(x) is finite and within
   2^N ulp of sinh(x)/x (1 at 0); +-0 give 1, +-inf give +inf, NaN gives NaN, and sinh(x)/x >=
   2^1024 gives +inf."
  noCR := some "no search of its hardest cases exists"

def ofSinhc (c : CertifiedSinhc64) : Impl sinhc := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Sinhc
