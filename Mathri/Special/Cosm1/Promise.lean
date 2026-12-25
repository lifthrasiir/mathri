/-
The `cosm1f` and `cosm1` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Cosm1.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Cosm1

/-- The promise of `mathri_cosm1f_<acc>`. -/
def cosm1fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => Cosm1Spec32 f.run n

theorem cosm1fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, cosm1fPromise f a → a.le b → cosm1fPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def cosm1f : Family IR.Fn1 where
  name := "cosm1f"
  progs := .f32
  promise := cosm1fPromise
  weaken := cosm1fPromise_weaken
  doc := "for every finite binary32 x, mathri_cosm1f_pN(x) is finite and within 2^N ulp of cos(x) - 1;
   +-0 give +0, +-inf and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def ofCosm1f (c : CertifiedCosm132) : Impl cosm1f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_cosm1_<acc>`. -/
def cosm1Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Cosm1Spec64 f.run n

theorem cosm1Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, cosm1Promise f a → a.le b → cosm1Promise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def cosm1 : Family IR.Fn1D where
  name := "cosm1"
  progs := .f64
  promise := cosm1Promise
  weaken := cosm1Promise_weaken
  doc := "for every finite binary64 x, mathri_cosm1_pN(x) is finite and within 2^N ulp of cos(x) - 1;
   +-0 give +0, +-inf and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def ofCosm1 (c : CertifiedCosm164) : Impl cosm1 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Cosm1
