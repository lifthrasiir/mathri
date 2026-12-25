/-
The `asecf` and `asec` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Asec.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Asec

/-- The promise of `mathri_asecf_<acc>`. -/
def asecfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => AsecSpec32CR f.run
  | .p n => AsecSpec32 f.run n

theorem asecfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, asecfPromise f a → a.le b → asecfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h1 hne => F32.close_of_rn (h.1 x hx h1 hne) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h1 hne => F32.close_mono (h.1 x hx h1 hne) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def asecf : Family IR.Fn1 where
  name := "asecf"
  progs := .f32
  promise := asecfPromise
  weaken := asecfPromise_weaken
  doc := "for every finite binary32 x with |x| >= 1, mathri_asecf_pN(x) is finite and within 2^N ulp
   of asec(x) = acos(1/x), in [0, pi], and mathri_asecf_cr(x) is asec(x) correctly rounded to
   nearest-even; 1 gives +0, +-inf give RN(pi/2), |x| < 1 gives NaN, NaN
   gives NaN."

def ofAsecf (c : CertifiedAsecf) : Impl asecf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAsecfCR (c : CertifiedAsecfCR) : Impl asecf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.asecf_cell", c.sound, none⟩

/-- The interval version of `asecf`. -/
def asecfIn : InFamily IR.Fn1I where
  name := "asecf"
  progs := .f32
  promise f := AsecSpec32In f.run
  doc := "for every finite binary32 x with |x| >= 1, mathri_asecf_in(x) is [lo, hi] with
   lo <= asec(x) <= hi and no finite binary32 strictly between lo and hi (lo == hi only at 1, which
   gives [+0, +0]); +-inf give the enclosure of pi/2, |x| < 1 and NaN give [NaN, NaN]."

/-- The interval program: no FMA, one program for both ladders. -/
def ofAsecfIn (c : CertifiedAsecfIn) : InImpl asecfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.asecf_cell", c.sound, none⟩

/-- The promise of `mathri_asec_<acc>`; there is no correctly rounded program (`Family.noCR`). -/
def asecPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => AsecSpec64 f.run n

theorem asecPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, asecPromise f a → a.le b → asecPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h1 hne => F64.close_mono (h.1 x hx h1 hne) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def asec : Family IR.Fn1D where
  name := "asec"
  progs := .f64
  promise := asecPromise
  weaken := asecPromise_weaken
  doc := "for every finite binary64 x with |x| >= 1, mathri_asec_pN(x) is finite and within 2^N ulp
   of asec(x) = acos(1/x), in [0, pi]; 1 gives +0, +-inf give RN(pi/2), |x| < 1 gives NaN, NaN
   gives NaN."
  noCR := some "the hardest cases of asec to round have not been searched"

def ofAsec (c : CertifiedAsec) : Impl asec := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Asec
