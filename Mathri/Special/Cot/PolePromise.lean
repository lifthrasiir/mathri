/-
The promise of an odd function with its only pole at `0` (`Mathri.Special.Cot.PoleSpec32CR`, …), for
the families `cotf`, `cscf`, `cot` and `csc`, and how a stronger one implies a weaker.
-/
module

public import Mathri.Special.Cot.Spec
public import Mathri.Promise
import Mathri.Tgamma.F32.Close

@[expose] public section

namespace Mathri.Special.Cot

/-- The promise of `mathri_<f>f_<acc>`, `F` the function. -/
def polePromise (F : ℝ → ℝ) (f : IR.Fn1) : Acc → Prop
  | .cr => PoleSpec32CR F f.run
  | .p n => PoleSpec32 F f.run n

theorem polePromise_weaken {F : ℝ → ℝ} {f : IR.Fn1} :
    ∀ {a b : Acc}, polePromise F f a → a.le b → polePromise F f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h0 =>
      have hc := Mathri.Tgamma.isRound_close .nearest (h.1 x hx h0)
      ⟨fun hv => F32.close_mono (hc.1 hv) hn, hc.2⟩, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h0 =>
      ⟨fun hv => F32.close_mono ((h.1 x hx h0).1 hv) hmn, (h.1 x hx h0).2⟩, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The promise of `mathri_<f>_<acc>`, binary64: no program is correctly rounded. -/
def polePromise64 (F : ℝ → ℝ) (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => PoleSpec64 F f.run n

theorem polePromise64_weaken {F : ℝ → ℝ} {f : IR.Fn1D} :
    ∀ {a b : Acc}, polePromise64 F f a → a.le b → polePromise64 F f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => (h.1 x hx h0).mono hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

end Mathri.Special.Cot
