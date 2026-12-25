/-
The `gdf` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Gd.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Gd

/-- The promise of `mathri_gdf_<acc>`. No program is correctly rounded. -/
def promise32 (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => Spec32 f.run n

theorem promise32_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, promise32 f a → a.le b → promise32 f b
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def gdf : Family IR.Fn1 where
  name := "gdf"
  progs := .f32
  promise := promise32
  weaken := promise32_weaken
  doc := "for every finite binary32 x, mathri_gdf_pN(x) is within 2^N ulp of the Gudermannian function
   gd(x) = atan(sinh x); +-0 give +-0, +-inf give +-pi/2 rounded to nearest, NaN gives NaN."
  noCR := some "no search of its hardest cases exists"

/-- A certified `gdf`, without axioms. -/
def of32 (c : Certified32) : Impl gdf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Gd
