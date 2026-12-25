/-
The `xlog1pyf` and `xlog1py` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Xlog1py.Spec
public import Mathri.Special.F32.XLogWeaken
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Xlog1py

/-- The promise of `mathri_xlog1pyf_<acc>`. -/
def xlog1pyfPromise (f : IR.Fn2) : Acc → Prop
  | .cr => Xlog1pySpec32CR f.run
  | .p n => Xlog1pySpec32 f.run n

theorem xlog1pyfPromise_weaken {f : IR.Fn2} :
    ∀ {a b : Acc}, xlog1pyfPromise f a → a.le b → xlog1pyfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x y hx hy hl => (h.1 x y hx hy hl).close hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x y hx hy hl => (h.1 x y hx hy hl).mono hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def xlog1pyf : Family IR.Fn2 where
  name := "xlog1pyf"
  progs := .f32x2
  promise := xlog1pyfPromise
  weaken := xlog1pyfPromise_weaken
  noCR := some "no search has decided the hard cases of its 2^64 pairs of inputs"
  doc := "for every finite binary32 x and finite y > -1, mathri_xlog1pyf_pN(x, y) is within 2^N ulp of
   x log(1 + y), or an infinity where that is within 2^N ulp of leaving the finite range; x = +-0
   gives +0 for every y but a NaN; otherwise y = -1, y = +inf and x = +-inf give the infinity of the
   sign of x log(1 + y); y < -1, a NaN, and an infinite x with y = +-0 give NaN."

def ofXlog1pyf (c : CertifiedXlog1pyf) : Impl xlog1pyf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_xlog1py_<acc>`. -/
def xlog1pyPromise (f : IR.Fn2D) : Acc → Prop
  | .cr => Xlog1pySpec64CR f.run
  | .p n => Xlog1pySpec64 f.run n

theorem xlog1pyPromise_weaken {f : IR.Fn2D} :
    ∀ {a b : Acc}, xlog1pyPromise f a → a.le b → xlog1pyPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x y hx hy hl => (h.1 x y hx hy hl).close hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x y hx hy hl => (h.1 x y hx hy hl).mono hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def xlog1py : Family IR.Fn2D where
  name := "xlog1py"
  progs := .f64x2
  promise := xlog1pyPromise
  weaken := xlog1pyPromise_weaken
  noCR := some "no search has decided the hard cases of its 2^128 pairs of inputs"
  doc := "for every finite binary64 x and finite y > -1, mathri_xlog1py_pN(x, y) is within 2^N ulp of
   x log(1 + y), or an infinity where that is within 2^N ulp of leaving the finite range; x = +-0
   gives +0 for every y but a NaN; otherwise y = -1, y = +inf and x = +-inf give the infinity of the
   sign of x log(1 + y); y < -1, a NaN, and an infinite x with y = +-0 give NaN."

def ofXlog1py (c : CertifiedXlog1py) : Impl xlog1py := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Xlog1py
