/-
The `cotf` and `cot` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Cot.Spec
public import Mathri.Special.Cot.PolePromise
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Cot

/-- The promise of `mathri_cotf_<acc>`. -/
def cotfPromise (f : IR.Fn1) : Acc → Prop := Mathri.Special.Cot.polePromise Real.cot f

def cotf : Family IR.Fn1 where
  name := "cotf"
  progs := .f32
  promise := cotfPromise
  weaken := Mathri.Special.Cot.polePromise_weaken
  doc := "for every finite binary32 x != 0, mathri_cotf_pN(x) is within 2^N ulp of cot(x) =
   cos/sin(x) up to the largest finite binary32 and +-inf or +-that value past it
   (0 < |x| <= 2^-128), and mathri_cotf_cr(x) is cot(x) correctly rounded to nearest-even (+-inf from
   the overflow threshold up); +-0 give +-inf, +-inf and NaN give NaN."

/-- The interval version of `cotf`. -/
def cotfIn : InFamily IR.Fn1I where
  name := "cotf"
  progs := .f32
  promise f := Mathri.Special.Cot.PoleSpec32In Real.cot f.run
  doc := "for every finite binary32 x != 0, mathri_cotf_in(x) is [lo, hi] with lo <= cot(x) <= hi
   and no finite binary32 strictly between lo and hi; where |cot(x)| exceeds the largest finite
   binary32 M (0 < |x| <= 2^-128) it is [M, +inf] or [-inf, -M]; +-0 give [+-inf, +-inf], +-inf and
   NaN give [NaN, NaN]."

def ofCotfCR (c : Mathri.Special.Cot.CertifiedPolefCR Real.cot) : Impl cotf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.cotf_cell", c.sound, none⟩

def ofCotfIn (c : Mathri.Special.Cot.CertifiedPolefIn Real.cot) : InImpl cotfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.cotf_cell", c.sound, none⟩

/-! ## binary64 -/

/-- The `cot` family. -/
def cot : Family IR.Fn1D where
  name := "cot"
  progs := .f64
  promise := Mathri.Special.Cot.polePromise64 Real.cot
  weaken := Mathri.Special.Cot.polePromise64_weaken
  noCR := some "the hardest cases of binary64 cot are not known"
  doc := "for every finite binary64 x != 0, mathri_cot_pN(x) is within 2^N ulp of cot(x) =
   cos/sin(x), or +-inf where a value within 2^N ulp of it is beyond the largest finite binary64
   (|x| <= 2^-1024); +-0 give +-inf, +-inf and NaN give NaN."

def ofCot (c : Mathri.Special.Cot.CertifiedPole Real.cot) : Impl cot :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Cot
