/-
The `logcoshf` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Logcosh.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Logcosh

/-- The promise of `mathri_logcoshf_<acc>`. No program is correctly rounded. -/
def promise32 (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

theorem promise32_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, promise32 f a → a.le b → promise32 f b
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def logcoshf : Family IR.Fn1 where
  name := "logcoshf"
  progs := .f32
  promise := promise32
  weaken := promise32_weaken
  doc := "for every finite binary32 x, mathri_logcoshf_pN(x) is finite and within 2^N ulp of log(cosh x);
   +-0 give +0, +-inf give +inf, NaN gives NaN."
  noCR := some "no search of its hardest cases exists"

/-- A certified `logcoshf`, without axioms. -/
def of32 (c : Certified32) : Impl logcoshf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Logcosh
