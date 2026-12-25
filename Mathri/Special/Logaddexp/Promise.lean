/-
The `logaddexpf` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Logaddexp.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Logaddexp

/-- The promise of `mathri_logaddexpf_<acc>`. -/
def logaddexpfPromise (f : IR.Fn2) : Acc → Prop
  | .cr => LogaddexpSpec32CR f.run
  | .p n => LogaddexpSpec32 f.run n

theorem logaddexpfPromise_weaken {f : IR.Fn2} :
    ∀ {a b : Acc}, logaddexpfPromise f a → a.le b → logaddexpfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x y hx hy => F32.close_of_rn (h.1 x y hx hy) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x y hx hy => F32.close_mono (h.1 x y hx hy) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def logaddexpf : Family IR.Fn2 where
  name := "logaddexpf"
  progs := .f32x2
  promise := logaddexpfPromise
  weaken := logaddexpfPromise_weaken
  noCR := some "no search has decided the hard cases of its 2^64 pairs of inputs"
  doc := "for every pair of finite binary32 x, y, mathri_logaddexpf_pN(x, y) is finite and within
   2^N ulp of log(e^x + e^y); a NaN gives NaN; otherwise an input +inf gives +inf, and an input -inf
   gives the other input."

def ofLogaddexpf (c : CertifiedLogaddexpf) : Impl logaddexpf :=
  ⟨c.fn, .p c.p, c.theorem_, some "Mathri.TMD.logaddexpf_zero", c.sound, none⟩

end Mathri.Special.Logaddexp
