/-
The `npdff` family (`Mathri.Promise`).
-/
module

public import Mathri.Npdf.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Npdf

/-- The promise of `mathri_npdff_<acc>`. -/
def promise32 (f : IR.Fn1) : Acc → Prop
  | .cr => Spec32CR f.run
  | .p n => Spec32 f.run n

theorem promise32_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, promise32 f a → a.le b → promise32 f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def npdff : Family IR.Fn1 where
  name := "npdff"
  progs := .f32
  promise := promise32
  weaken := promise32_weaken
  doc := "for every finite binary32 x, mathri_npdff_pN(x) is within 2^N ulp of the density of the
   normal distribution, e^(-x^2/2)/sqrt(2 pi), and mathri_npdff_cr(x) is that value correctly
   rounded to nearest-even; +-inf gives +0, NaN gives NaN."

/-- A correctly rounded `npdff`, under its cell axiom. -/
def of32CR (c : Certified32CR) : Impl npdff :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.npdff_cell", c.sound, none⟩

/-- The interval version of `npdff`. -/
def npdffIn : InFamily IR.Fn1I where
  name := "npdff"
  progs := .f32
  promise f := Spec32In f.run
  doc := "for every finite binary32 x, mathri_npdff_in(x) is [lo, hi] with lo <= y <= hi, y =
   e^(-x^2/2)/sqrt(2 pi), and no finite binary32 strictly between lo and hi (lo < hi; [+0,
   2^-149] where it is below 2^-149); +-inf gives [+0, +0], NaN gives [NaN, NaN]."

/-- An interval version, under the same axiom. It has no FMA. -/
def of32In (c : Certified32In) : InImpl npdffIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.npdff_cell", c.sound, none⟩

end Mathri.Npdf
