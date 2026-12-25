/-
The `xlogyf` and `xlogy` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Xlogy.Spec
public import Mathri.Special.F32.XLogWeaken
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Xlogy

/-- The promise of `mathri_xlogyf_<acc>`. -/
def xlogyfPromise (f : IR.Fn2) : Acc → Prop
  | .cr => XlogySpec32CR f.run
  | .p n => XlogySpec32 f.run n

theorem xlogyfPromise_weaken {f : IR.Fn2} :
    ∀ {a b : Acc}, xlogyfPromise f a → a.le b → xlogyfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x y hx hy hl => (h.1 x y hx hy hl).close hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x y hx hy hl => (h.1 x y hx hy hl).mono hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def xlogyf : Family IR.Fn2 where
  name := "xlogyf"
  progs := .f32x2
  promise := xlogyfPromise
  weaken := xlogyfPromise_weaken
  noCR := some "no search has decided the hard cases of its 2^64 pairs of inputs"
  doc := "for every finite binary32 x and finite y > 0, mathri_xlogyf_pN(x, y) is within 2^N ulp of
   x log(y), or an infinity where that is within 2^N ulp of leaving the finite range; x = +-0 gives
   +0 for every y but a NaN; otherwise y = +-0, y = +inf and x = +-inf give the infinity of the
   sign of x log(y); y < 0, a NaN, and an infinite x with y = 1 give NaN."

def ofXlogyf (c : CertifiedXlogyf) : Impl xlogyf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_xlogy_<acc>`. -/
def xlogyPromise (f : IR.Fn2D) : Acc → Prop
  | .cr => XlogySpec64CR f.run
  | .p n => XlogySpec64 f.run n

theorem xlogyPromise_weaken {f : IR.Fn2D} :
    ∀ {a b : Acc}, xlogyPromise f a → a.le b → xlogyPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x y hx hy hl => (h.1 x y hx hy hl).close hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x y hx hy hl => (h.1 x y hx hy hl).mono hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def xlogy : Family IR.Fn2D where
  name := "xlogy"
  progs := .f64x2
  promise := xlogyPromise
  weaken := xlogyPromise_weaken
  noCR := some "no search has decided the hard cases of its 2^128 pairs of inputs"
  doc := "for every finite binary64 x and finite y > 0, mathri_xlogy_pN(x, y) is within 2^N ulp of
   x log(y), or an infinity where that is within 2^N ulp of leaving the finite range; x = +-0 gives
   +0 for every y but a NaN; otherwise y = +-0, y = +inf and x = +-inf give the infinity of the
   sign of x log(y); y < 0, a NaN, and an infinite x with y = 1 give NaN."

def ofXlogy (c : CertifiedXlogy) : Impl xlogy := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Xlogy
