/-
The `dawsonf` and `dawson` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Dawson.Spec
public import Mathri.Special.Dawson.F64.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Dawson

/-- The promise of `mathri_dawsonf_<acc>`. -/
def dawsonfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => DawsonSpec32CR f.run
  | .p n => DawsonSpec32 f.run n

theorem dawsonfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, dawsonfPromise f a → a.le b → dawsonfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def dawsonf : Family IR.Fn1 where
  name := "dawsonf"
  progs := .f32
  promise := dawsonfPromise
  weaken := dawsonfPromise_weaken
  doc := "dawson(x) = exp(-x^2) * (integral of exp(t^2) from 0 to x). For every finite binary32 x,
   mathri_dawsonf_pN(x) is within 2^N ulp of dawson(x), and mathri_dawsonf_cr(x) is dawson(x)
   correctly rounded to nearest-even; +-0 give +-0, +-inf give +-0, NaN gives NaN."

def ofDawsonf (c : CertifiedDawsonf) : Impl dawsonf :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofDawsonfCR (c : CertifiedDawsonfCR) : Impl dawsonf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.dawsonf_cell", c.sound, none⟩

/-- The interval version of `dawsonf`. -/
def dawsonfIn : InFamily IR.Fn1I where
  name := "dawsonf"
  progs := .f32
  promise f := DawsonSpec32In f.run
  doc := "for every finite binary32 x, mathri_dawsonf_in(x) is [lo, hi] with lo <= dawson(x) <= hi
   and no finite binary32 strictly between lo and hi (lo == hi only at x = ±0, which gives [x, x]);
   +inf gives [+0, +0], -inf gives [-0, -0], NaN gives [NaN, NaN]."

/-- A `dawsonf_in` on the kernel of `dawsonf_cr`, under its axiom. -/
def ofDawsonfIn (c : CertifiedDawsonfIn) : InImpl dawsonfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.dawsonf_cell", c.sound, none⟩

/-! ## binary64 -/

/-- The promise of `mathri_dawson_<acc>`. No program is correctly rounded. -/
def dawsonPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => DawsonSpec64 f.run n

theorem dawsonPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, dawsonPromise f a → a.le b → dawsonPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The `dawson` family. -/
def dawson64 : Family IR.Fn1D where
  name := "dawson"
  progs := .f64
  promise := dawsonPromise
  weaken := dawsonPromise_weaken
  noCR := some "no search of the hard cases of dawson was made"
  doc := "dawson(x) = exp(-x^2) * (integral of exp(t^2) from 0 to x). For every finite binary64 x,
   mathri_dawson_pN(x) is within 2^N ulp of dawson(x); +-inf give +-0, +-0 give +-0, NaN gives NaN."

def ofDawson (c : CertifiedDawson) : Impl dawson64 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Dawson
