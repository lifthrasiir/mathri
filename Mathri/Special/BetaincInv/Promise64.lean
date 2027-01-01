/-
The `betainc_reg_inv` and `betaincc_reg_inv` families in binary64 (`Mathri.Promise`).
-/
module

public import Mathri.Special.BetaincInv.Spec64
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.BetaincInv

open FloatLib.Floats

/-- The promise of `mathri_betainc_reg_inv_<acc>` and `mathri_betaincc_reg_inv_<acc>`. -/
def promise64 (c : Bool) (f : IR.Fn3D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 c f.run n

theorem promise64_weaken {c : Bool} {f : IR.Fn3D} :
    ∀ {a b : Acc}, promise64 c f a → a.le b → promise64 c f b
  | .p _, .p _, h, hmn => ⟨fun a b q ha hb hq h1 => by
      obtain ⟨x, x0, x1, hu, hx⟩ := h.1 a b q ha hb hq h1
      exact ⟨x, x0, x1, hu, hx.mono hmn⟩, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def betainc_reg_inv : Family IR.Fn3D where
  name := "betainc_reg_inv"
  progs := .f64x3
  promise := promise64 false
  weaken := promise64_weaken
  doc := "for finite positive binary64 a and b and 0 < p < 1, mathri_betainc_reg_inv_pN(a, b, p) is within 2^N ulp of the
   x with I_x(a, b) = p, I the regularized incomplete beta function (mathri_betainc_reg). It is +0 for p = 0 and 1 for
   p = 1; an a or b that is not finite and positive, a p outside [0, 1] and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def betaincc_reg_inv : Family IR.Fn3D where
  name := "betaincc_reg_inv"
  progs := .f64x3
  promise := promise64 true
  weaken := promise64_weaken
  doc := "for finite positive binary64 a and b and 0 < q < 1, mathri_betaincc_reg_inv_pN(a, b, q) is within 2^N ulp of the
   x with 1 - I_x(a, b) = q, I the regularized incomplete beta function (mathri_betainc_reg). It is 1 for q = 0 and +0
   for q = 1; an a or b that is not finite and positive, a q outside [0, 1] and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def of64 (c : Certified64 false) : Impl betainc_reg_inv := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩
def ofc64 (c : Certified64 true) : Impl betaincc_reg_inv := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.BetaincInv
