/-
The `gamma_p_inv` and `gamma_q_inv` families in binary64 (`Mathri.Promise`).
-/
module

public import Mathri.Special.GammaIncInv.Spec64
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.GammaIncInv

/-- The promise of `mathri_gamma_p_inv_<acc>` and `mathri_gamma_q_inv_<acc>`. -/
def promise64 (c : Bool) (f : IR.Fn2D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 c f.run n

theorem promise64_weaken {c : Bool} {f : IR.Fn2D} : ∀ {a b : Acc}, promise64 c f a → a.le b → promise64 c f b
  | .p _, .p _, h, hmn => ⟨fun a q ha hq h1 => by
      obtain ⟨x, x0, hu, hx⟩ := h.1 a q ha hq h1
      exact ⟨x, x0, hu, hx.mono hmn⟩, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def gamma_p_inv : Family IR.Fn2D where
  name := "gamma_p_inv"
  progs := .f64x2
  promise := promise64 false
  weaken := promise64_weaken
  doc := "for finite positive binary64 a and 0 < p < 1, mathri_gamma_p_inv_pN(a, p) is within 2^N ulp of the x > 0 with
   P(a, x) = p, P the regularized lower incomplete gamma function (mathri_gamma_p). It is +0 for p = 0 and +inf for
   p = 1; an a that is not finite and positive, a p outside [0, 1] and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def gamma_q_inv : Family IR.Fn2D where
  name := "gamma_q_inv"
  progs := .f64x2
  promise := promise64 true
  weaken := promise64_weaken
  doc := "for finite positive binary64 a and 0 < q < 1, mathri_gamma_q_inv_pN(a, q) is within 2^N ulp of the x > 0 with
   Q(a, x) = q, Q the regularized upper incomplete gamma function (mathri_gamma_q). It is +inf for q = 0 and +0 for
   q = 1; an a that is not finite and positive, a q outside [0, 1] and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def ofP64 (c : Certified64 false) : Impl gamma_p_inv := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩
def ofQ64 (c : Certified64 true) : Impl gamma_q_inv := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.GammaIncInv
