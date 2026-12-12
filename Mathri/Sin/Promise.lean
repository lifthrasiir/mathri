/-
The `sinf` and `sin` families (`Mathri.Promise`): `SinSpecFull` and `SinSpecCR` as one promise per
accuracy, and the programs of `Mathri.Sin.Spec` as members.
-/
import Mathri.Sin.Spec
import Mathri.Promise

namespace Mathri.Sin

/-- The promise of `mathri_sinf_<acc>`. -/
def sinfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => SinSpecCR f.run
  | .p n => SinSpecFull f.run n

theorem sinfPromise_weaken {f : IR.Fn1} : ∀ {a b : Acc}, sinfPromise f a → a.le b → sinfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def sinf : Family IR.Fn1 where
  name := "sinf"
  progs := .f32
  promise := sinfPromise
  weaken := sinfPromise_weaken
  doc := "for every finite binary32 x, mathri_sinf_pN(x) is finite and within 2^N ulp of sin(x), and
   mathri_sinf_cr(x) is sin(x) correctly rounded to nearest-even; NaN and infinities give NaN; +-0
   give +-0."

def ofSinf (c : CertifiedSinFull) : Impl sinf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofSinfCR (c : CertifiedSinCR) : Impl sinf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.sinf_tmd", c.sound, none⟩

/-- The promise of `mathri_sin_<acc>`. -/
def sinPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => SinSpec64CR f.run
  | .p n => SinSpec64 f.run n

theorem sinPromise_weaken {f : IR.Fn1D} : ∀ {a b : Acc}, sinPromise f a → a.le b → sinPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F64.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def sin : Family IR.Fn1D where
  name := "sin"
  progs := .f64
  promise := sinPromise
  weaken := sinPromise_weaken
  doc := "for every finite binary64 x, mathri_sin_pN(x) is finite and within 2^N ulp of sin(x), and
   mathri_sin_cr(x) is sin(x) correctly rounded to nearest-even; NaN and infinities give NaN; +-0
   give +-0."

def ofSin (c : CertifiedSin64) : Impl sin := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofSinCR (c : CertifiedSin64CR) : Impl sin :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.sin_tmd", c.sound, none⟩

/-- The interval version of `sinf`. -/
def sinfIn : InFamily IR.Fn1I where
  name := "sinf"
  progs := .f32
  promise f := SinSpec32In f.run
  doc := "for every finite binary32 x, mathri_sinf_in(x) is [lo, hi] with lo <= sin x <= hi and no
   finite binary32 strictly between lo and hi (lo == hi only at x = ±0, which gives [x, x]); NaN and
   infinities give [NaN, NaN]."

def ofSinfIn (c : CertifiedSinfIn) : InImpl sinfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.sinf_in_tmd", c.sound, none⟩

end Mathri.Sin
