/-
The `lgammaf` family (`Mathri.Promise`).
-/
module

public import Mathri.Lgamma.Spec
public import Mathri.Promise
import Mathri.Tgamma.F32.Close
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Lgamma

open FloatLib.Floats

/-- Within `2^m` ulp is within `2^n` ulp for `m ≤ n`. -/
private theorem spec_mono {f : Binary32 → Binary32} {m n : ℤ} (h : LgammaSpec32 f m) (hmn : m ≤ n) :
    LgammaSpec32 f n :=
  ⟨fun x hx hr => ⟨fun hv => F32.close_mono ((h.1 x hx hr).1 hv) hmn, (h.1 x hx hr).2⟩, h.2⟩

/-- Correct rounding is within `2^n` ulp for `n ≥ 0`. -/
private theorem spec_of_cr {f : Binary32 → Binary32} (h : LgammaSpec32CR f) {n : ℤ} (hn : 0 ≤ n) :
    LgammaSpec32 f n :=
  spec_mono ⟨fun x hx hr => Tgamma.isRound_close .nearest (h.1 x hx hr), h.2⟩ hn

/-- The promise of `mathri_lgammaf_<acc>`. -/
def lgammafPromise (f : IR.Fn1) : Acc → Prop
  | .cr => LgammaSpec32CR f.run
  | .p n => LgammaSpec32 f.run n

theorem lgammafPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, lgammafPromise f a → a.le b → lgammafPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => spec_of_cr h hn
  | .p _, .p _, h, hmn => spec_mono h hmn
  | .p _, .cr, _, h => h.elim

def lgammaf : Family IR.Fn1 where
  name := "lgammaf"
  progs := .f32
  promise := lgammafPromise
  weaken := lgammafPromise_weaken
  doc := "for every finite binary32 x other than 0 and the negative integers, mathri_lgammaf_pN(x)
   is within 2^N ulp of log|Gamma(x)| up to the largest finite binary32 and +inf or that value
   past it, and mathri_lgammaf_cr(x) is log|Gamma(x)| correctly rounded to nearest-even (+inf
   from the overflow threshold up); 1 and 2 give +0, +-0, the negative integers and +-inf give
   +inf, NaN gives NaN."

def ofLgammaf (c : CertifiedLgammaf) : Impl lgammaf :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofLgammafCR (c : CertifiedLgammafCR) : Impl lgammaf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.lgammaf_cell", c.sound, none⟩

/-- The promise of `mathri_lgammaf_<acc>`, of the function a program computes. -/
def lgammafOn (g : Binary32 → Binary32) : Acc → Prop
  | .cr => LgammaSpec32CR g
  | .p n => LgammaSpec32 g n

/-- A program of `lgammaf` proved in every rounding mode. -/
def anyLgammaf (c : CertifiedLgammaf) (h : ∀ m : IR.Mode, LgammaSpec32 (c.fn.runM m) c.p)
    (thm : String) (ax : Option String := none) : AnyMode32 :=
  ⟨lgammaf, lgammafOn, fun _ a => by cases a <;> exact Iff.rfl, { ofLgammaf c with axiom_ := ax },
    h, thm⟩

end Mathri.Lgamma
