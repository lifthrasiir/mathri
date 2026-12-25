/-
The `i0f` and `i1f` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.BesselI.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.BesselI

/-- The promise of `mathri_i0f_<acc>`. -/
def i0fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => I0Spec32CR f.run
  | .p n => I0Spec32 f.run n

theorem i0fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, i0fPromise f a → a.le b → i0fPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .cr, _, h => h.elim

def i0f : Family IR.Fn1 where
  name := "i0f"
  progs := .f32
  promise := i0fPromise
  weaken := i0fPromise_weaken
  doc := "for every finite binary32 x with I0(x) < 2^128 (the modified Bessel function), mathri_i0f_pN(x) is
   finite and within 2^N ulp of I0(x), and mathri_i0f_cr(x) is I0(x) correctly rounded to
   nearest-even; past that it returns +inf, as do +-inf; NaN gives NaN."

def ofI0fCR (c : CertifiedI0fCR) : Impl i0f :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.i0f_cell", c.sound, none⟩

/-- The interval version of `i0f`. -/
def i0fIn : InFamily IR.Fn1I where
  name := "i0f"
  progs := .f32
  promise f := I0Spec32In f.run
  doc := "for every finite binary32 x, mathri_i0f_in(x) is [lo, hi] with lo <= I0(x) <= hi and no
   finite binary32 strictly between lo and hi (lo == hi only at x = +-0, which gives [1, 1]; hi = +inf past the
   largest binary32); +-inf give [+inf, +inf]; NaN gives [NaN, NaN]."

/-- The interval program, with FMA (`c`) and without (`n`), under the axiom of `_cr`. -/
def ofI0fIn (c n : CertifiedI0fIn) : InImpl i0fIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.i0f_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

def ofI0f (c : CertifiedI0f) : Impl i0f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_i1f_<acc>`. -/
def i1fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => I1Spec32CR f.run
  | .p n => I1Spec32 f.run n

theorem i1fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, i1fPromise f a → a.le b → i1fPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .cr, _, h => h.elim

def i1f : Family IR.Fn1 where
  name := "i1f"
  progs := .f32
  promise := i1fPromise
  weaken := i1fPromise_weaken
  doc := "for every finite binary32 x with |I1(x)| < 2^128 (the modified Bessel function), mathri_i1f_pN(x) is
   finite and within 2^N ulp of I1(x), and mathri_i1f_cr(x) is I1(x) correctly rounded to
   nearest-even; past that it returns +-inf, as do +-inf; +-0 give +-0, NaN gives
   NaN."

def ofI1fCR (c : CertifiedI1fCR) : Impl i1f :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.i1f_cell", c.sound, none⟩

/-- The interval version of `i1f`. -/
def i1fIn : InFamily IR.Fn1I where
  name := "i1f"
  progs := .f32
  promise f := I1Spec32In f.run
  doc := "for every finite binary32 x, mathri_i1f_in(x) is [lo, hi] with lo <= I1(x) <= hi and no
   finite binary32 strictly between lo and hi (hi = +inf past the largest binary32, lo = -inf below
   the least); +-0 give [+-0, +-0], +-inf give [+-inf, +-inf]; NaN gives [NaN, NaN]."

/-- The interval program, with FMA (`c`) and without (`n`), under the axiom of `_cr`. -/
def ofI1fIn (c n : CertifiedI1fIn) : InImpl i1fIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.i1f_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

def ofI1f (c : CertifiedI1f) : Impl i1f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.BesselI
