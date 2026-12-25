/-
The `sincpif` and `sincpi` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Sincpi.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Sincpi

/-- The promise of `mathri_sincpif_<acc>`. -/
def sincpifPromise (f : IR.Fn1) : Acc → Prop
  | .cr => SincpiSpec32CR f.run
  | .p n => SincpiSpec32 f.run n

theorem sincpifPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, sincpifPromise f a → a.le b → sincpifPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .cr, _, h => h.elim

def sincpif : Family IR.Fn1 where
  name := "sincpif"
  progs := .f32
  promise := sincpifPromise
  weaken := sincpifPromise_weaken
  doc := "for every finite binary32 x, mathri_sincpif_pN(x) is finite and within 2^N ulp of sin(pi
   x)/(pi x) (1 at 0), and mathri_sincpif_cr(x) is it correctly rounded to nearest-even; +-0 give 1, the
   other integers a zero, +-inf give +0, NaN gives NaN."

def ofSincpif (c : CertifiedSincpi32) : Impl sincpif := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofSincpifCR (c : CertifiedSincpi32CR) : Impl sincpif :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.sincpif_tmd", c.sound, none⟩

/-- The interval version of `sincpif`. -/
def sincpifIn : InFamily IR.Fn1I where
  name := "sincpif"
  progs := .f32
  promise f := SincpiSpec32In f.run
  doc := "for every finite binary32 x, mathri_sincpif_in(x) is [lo, hi] with lo <= sin(pi x)/(pi x) <= hi and
   no finite binary32 strictly between lo and hi (lo == hi only at the integers, where it is [1, 1] at
   +-0 and a zero twice at the others); +-inf give [+0, +0]; NaN gives [NaN, NaN]."

def ofSincpifIn (c : CertifiedSincpi32In) : InImpl sincpifIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.sincpif_in_tmd", c.sound, none⟩

/-- The promise of `mathri_sincpi_<acc>`. -/
def sincpiPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => SincpiSpec64 f.run n

theorem sincpiPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, sincpiPromise f a → a.le b → sincpiPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def sincpi : Family IR.Fn1D where
  name := "sincpi"
  progs := .f64
  promise := sincpiPromise
  weaken := sincpiPromise_weaken
  doc := "for every finite binary64 x, mathri_sincpi_pN(x) is finite and within 2^N ulp of sin(pi x)/(pi
   x) (1 at 0); +-0 give 1, the other integers a zero, +-inf give +0, NaN gives NaN."
  noCR := some "no search of its hardest cases exists"

def ofSincpi (c : CertifiedSincpi64) : Impl sincpi := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Sincpi
