/-
The `comp_ellint_1f` and `comp_ellint_1` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.CompEllint1.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.CompEllint1

/-- The promise of `mathri_comp_ellint_1f_<acc>`; there is no correctly rounded program
(`Family.noCR`). -/
def kfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => KSpec32 f.run n

theorem kfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, kfPromise f a → a.le b → kfPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F32.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def kf : Family IR.Fn1 where
  name := "comp_ellint_1f"
  progs := .f32
  promise := kfPromise
  weaken := kfPromise_weaken
  doc := "for every binary32 k with |k| < 1, mathri_comp_ellint_1f_pN(k) is finite and within 2^N ulp
   of K(k), the complete elliptic integral of the first kind of the modulus k; +-1 give +inf,
   |k| > 1, +-inf and NaN give NaN."
  noCR := some "the hardest cases of comp_ellint_1f to round have not been searched"

def ofKf (c : CertifiedKf) : Impl kf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_comp_ellint_1_<acc>`; there is no correctly rounded program
(`Family.noCR`). -/
def kPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => KSpec64 f.run n

theorem kPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, kPromise f a → a.le b → kPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F64.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def k : Family IR.Fn1D where
  name := "comp_ellint_1"
  progs := .f64
  promise := kPromise
  weaken := kPromise_weaken
  doc := "for every binary64 k with |k| < 1, mathri_comp_ellint_1_pN(k) is finite and within 2^N ulp
   of K(k), the complete elliptic integral of the first kind of the modulus k; +-1 give +inf,
   |k| > 1, +-inf and NaN give NaN."
  noCR := some "the hardest cases of comp_ellint_1 to round have not been searched"

def ofK (c : CertifiedK) : Impl k := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.CompEllint1
