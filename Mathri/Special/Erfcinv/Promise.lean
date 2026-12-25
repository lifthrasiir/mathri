/-
The `erfcinvf` and `erfcinv` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Erfcinv.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Erfcinv

/-- The promise of `mathri_erfcinvf_<acc>`. -/
def erfcinvfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => ErfcinvSpec32CR f.run
  | .p n => ErfcinvSpec32 f.run n

theorem erfcinvfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, erfcinvfPromise f a → a.le b → erfcinvfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h0 h1 => F32.close_of_rn (h.1 x hx h0 h1) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h0 h1 => F32.close_mono (h.1 x hx h0 h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def erfcinvf : Family IR.Fn1 where
  name := "erfcinvf"
  progs := .f32
  promise := erfcinvfPromise
  weaken := erfcinvfPromise_weaken
  doc := "for every binary32 x with 0 < x < 2, mathri_erfcinvf_pN(x) is finite and within 2^N ulp of
   erfc^-1(x), and mathri_erfcinvf_cr(x) is its correct rounding to nearest-even; +-0 give +inf, 2 gives -inf, 1 gives +0, x < 0, x > 2, +-inf and NaN give NaN."

def ofErfcinvf (c : CertifiedErfcinvf) : Impl erfcinvf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The correctly rounded program, under its cell axiom. -/
def ofErfcinvfCR (c : CertifiedErfcinvfCR) : Impl erfcinvf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.erfcinvf_cell", c.sound, none⟩

/-- The interval version of `erfcinvf`. -/
def erfcinvfIn : InFamily IR.Fn1I where
  name := "erfcinvf"
  progs := .f32
  promise f := ErfcinvSpec32In f.run
  doc := "for every binary32 x with 0 < x < 2, mathri_erfcinvf_in(x) is [lo, hi] with lo <= erfc^-1(x) <= hi
   and no finite binary32 strictly between lo and hi (lo == hi where erfc^-1(x) is a binary32);
   +-0 give [+inf, +inf], 2 gives [-inf, -inf], 1 gives [+0, +0], x < 0, x > 2, +-inf and
   NaN give [NaN, NaN]."

/-- The interval version on the kernel of `erfcinvf_cr`, under its axiom; no FMA. -/
def ofErfcinvfIn (c : CertifiedErfcinvfIn) : InImpl erfcinvfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.erfcinvf_cell", c.sound, none⟩

/-- The promise of `mathri_erfcinv_<acc>`. -/
def erfcinvPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => ErfcinvSpec64CR f.run
  | .p n => ErfcinvSpec64 f.run n

theorem erfcinvPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, erfcinvPromise f a → a.le b → erfcinvPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h0 h1 => F64.close_of_rn (h.1 x hx h0 h1) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h0 h1 => F64.close_mono (h.1 x hx h0 h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def erfcinv64 : Family IR.Fn1D where
  name := "erfcinv"
  progs := .f64
  promise := erfcinvPromise
  weaken := erfcinvPromise_weaken
  noCR := some "no search of the hard cases exists"
  doc := "for every binary64 x with 0 < x < 2, mathri_erfcinv_pN(x) is finite and within 2^N ulp of
   erfc^-1(x); +-0 give +inf, 2 gives -inf, 1 gives +0, x < 0, x > 2, +-inf and NaN give NaN."

def ofErfcinv (c : CertifiedErfcinv) : Impl erfcinv64 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Erfcinv
