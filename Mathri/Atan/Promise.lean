/-
The `atanf`, `asinf` and `acosf` families (`Mathri.Promise`).
-/
import Mathri.Atan.Spec
import Mathri.Promise

namespace Mathri.Atan

/-- The promise of `mathri_atanf_<acc>`. -/
def atanfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => AtanSpec32CR f.run
  | .p n => AtanSpec32 f.run n

theorem atanfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, atanfPromise f a → a.le b → atanfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def atanf : Family IR.Fn1 where
  name := "atanf"
  progs := .f32
  promise := atanfPromise
  weaken := atanfPromise_weaken
  doc := "for every finite binary32 x, mathri_atanf_pN(x) is finite and within 2^N ulp of atan(x),
   and mathri_atanf_cr(x) is atan(x) correctly rounded to nearest-even; +-inf give +-RN(pi/2),
   +-0 give +-0, NaN gives NaN."

def ofAtanf (c : CertifiedAtanf) : Impl atanf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound⟩

def ofAtanfCR (c : CertifiedAtanfCR) : Impl atanf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.atanf_tmd", c.sound⟩

/-- The promise of `mathri_asinf_<acc>`. -/
def asinfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => AsinSpec32CR f.run
  | .p n => AsinSpec32 f.run n

theorem asinfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, asinfPromise f a → a.le b → asinfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def asinf : Family IR.Fn1 where
  name := "asinf"
  progs := .f32
  promise := asinfPromise
  weaken := asinfPromise_weaken
  doc := "for every finite binary32 x in [-1, 1], mathri_asinf_pN(x) is finite and within 2^N ulp of
   asin(x), and mathri_asinf_cr(x) is asin(x) correctly rounded to nearest-even; +-0 give +-0,
   every other input gives NaN."

def ofAsinf (c : CertifiedAsinf) : Impl asinf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound⟩

def ofAsinfCR (c : CertifiedAsinfCR) : Impl asinf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.asinf_tmd", c.sound⟩

/-- The promise of `mathri_acosf_<acc>`. -/
def acosfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => AcosSpec32CR f.run
  | .p n => AcosSpec32 f.run n

theorem acosfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, acosfPromise f a → a.le b → acosfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def acosf : Family IR.Fn1 where
  name := "acosf"
  progs := .f32
  promise := acosfPromise
  weaken := acosfPromise_weaken
  doc := "for every finite binary32 x in [-1, 1], mathri_acosf_pN(x) is finite and within 2^N ulp of
   acos(x), and mathri_acosf_cr(x) is acos(x) correctly rounded to nearest-even; every other input
   gives NaN."

def ofAcosf (c : CertifiedAcosf) : Impl acosf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound⟩

def ofAcosfCR (c : CertifiedAcosfCR) : Impl acosf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.acosf_tmd", c.sound⟩

end Mathri.Atan
