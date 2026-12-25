/-
The `comp_ellint_2f` and `comp_ellint_2` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.CompEllint2.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.CompEllint2

/-- The promise of `mathri_comp_ellint_2f_<acc>`; there is no correctly rounded program
(`Family.noCR`). -/
def efPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => ESpec32 f.run n

theorem efPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, efPromise f a → a.le b → efPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F32.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def ef : Family IR.Fn1 where
  name := "comp_ellint_2f"
  progs := .f32
  promise := efPromise
  weaken := efPromise_weaken
  doc := "for every binary32 k with |k| < 1, mathri_comp_ellint_2f_pN(k) is finite and within 2^N ulp
   of E(k), the complete elliptic integral of the second kind of the modulus k; +-1 give 1,
   |k| > 1, +-inf and NaN give NaN."
  noCR := some "the hardest cases of comp_ellint_2f to round have not been searched"

def ofEf (c : CertifiedEf) : Impl ef := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_comp_ellint_2_<acc>`; there is no correctly rounded program
(`Family.noCR`). -/
def ePromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => ESpec64 f.run n

theorem ePromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, ePromise f a → a.le b → ePromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F64.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def e : Family IR.Fn1D where
  name := "comp_ellint_2"
  progs := .f64
  promise := ePromise
  weaken := ePromise_weaken
  doc := "for every binary64 k with |k| < 1, mathri_comp_ellint_2_pN(k) is finite and within 2^N ulp
   of E(k), the complete elliptic integral of the second kind of the modulus k; +-1 give 1,
   |k| > 1, +-inf and NaN give NaN."
  noCR := some "the hardest cases of comp_ellint_2 to round have not been searched"

def ofE (c : CertifiedE) : Impl e := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.CompEllint2
