/-
The `invgdf` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Invgd.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Invgd

/-- The promise of `mathri_invgdf_<acc>`. No program is correctly rounded. -/
def promise32 (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

theorem promise32_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, promise32 f a → a.le b → promise32 f b
  | .p _, .p _, h, hmn => ⟨fun x hx hd => F32.close_mono (h.1 x hx hd) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def invgdf : Family IR.Fn1 where
  name := "invgdf"
  progs := .f32
  promise := promise32
  weaken := promise32_weaken
  doc := "for every finite binary32 x with |x| < pi/2, mathri_invgdf_pN(x) is within 2^N ulp of the inverse
   Gudermannian function asinh(tan x); +-0 give +-0, every other input gives NaN."
  noCR := some "no search of its hardest cases exists"

/-- A certified `invgdf`, without axioms. -/
def of32 (c : Certified32) : Impl invgdf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Invgd
