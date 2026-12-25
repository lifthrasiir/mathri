/-
The `cscf` and `csc` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Csc.Spec
public import Mathri.Special.Cot.PolePromise
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Csc

/-- The promise of `mathri_cscf_<acc>`. -/
def cscfPromise (f : IR.Fn1) : Acc → Prop := Mathri.Special.Cot.polePromise Mathri.Special.Csc.cscR f

def cscf : Family IR.Fn1 where
  name := "cscf"
  progs := .f32
  promise := cscfPromise
  weaken := Mathri.Special.Cot.polePromise_weaken
  doc := "for every finite binary32 x != 0, mathri_cscf_pN(x) is within 2^N ulp of csc(x) =
   1/sin(x) up to the largest finite binary32 and +-inf or +-that value past it
   (0 < |x| <= 2^-128), and mathri_cscf_cr(x) is csc(x) correctly rounded to nearest-even (+-inf from
   the overflow threshold up); +-0 give +-inf, +-inf and NaN give NaN."

/-- The interval version of `cscf`. -/
def cscfIn : InFamily IR.Fn1I where
  name := "cscf"
  progs := .f32
  promise f := Mathri.Special.Cot.PoleSpec32In Mathri.Special.Csc.cscR f.run
  doc := "for every finite binary32 x != 0, mathri_cscf_in(x) is [lo, hi] with lo <= csc(x) <= hi
   and no finite binary32 strictly between lo and hi; where |csc(x)| exceeds the largest finite
   binary32 M (0 < |x| <= 2^-128) it is [M, +inf] or [-inf, -M]; +-0 give [+-inf, +-inf], +-inf and
   NaN give [NaN, NaN]."

def ofCscfCR (c : Mathri.Special.Cot.CertifiedPolefCR Mathri.Special.Csc.cscR) : Impl cscf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.cscf_cell", c.sound, none⟩

def ofCscfIn (c : Mathri.Special.Cot.CertifiedPolefIn Mathri.Special.Csc.cscR) : InImpl cscfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.cscf_cell", c.sound, none⟩

/-! ## binary64 -/

/-- The `csc` family. -/
def csc : Family IR.Fn1D where
  name := "csc"
  progs := .f64
  promise := Mathri.Special.Cot.polePromise64 Mathri.Special.Csc.cscR
  weaken := Mathri.Special.Cot.polePromise64_weaken
  noCR := some "the hardest cases of binary64 csc are not known"
  doc := "for every finite binary64 x != 0, mathri_csc_pN(x) is within 2^N ulp of csc(x) =
   1/sin(x), or +-inf where a value within 2^N ulp of it is beyond the largest finite binary64
   (|x| <= 2^-1024); +-0 give +-inf, +-inf and NaN give NaN."

def ofCsc (c : Mathri.Special.Cot.CertifiedPole Mathri.Special.Csc.cscR) : Impl csc :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Csc
