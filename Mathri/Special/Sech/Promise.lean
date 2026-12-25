/-
The `sechf`, `cschf`, `cothf`, `sech`, `csch` and `coth` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Sech.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Sech

set_option maxRecDepth 10000

/-- The promise of `mathri_sechf_<acc>`. -/
def sechfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => SechSpec32CR f.run
  | .p n => SechSpec32 f.run n

theorem sechfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, sechfPromise f a → a.le b → sechfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def sechf : Family IR.Fn1 where
  name := "sechf"
  progs := .f32
  promise := sechfPromise
  weaken := sechfPromise_weaken
  doc := "for every finite binary32 x, mathri_sechf_pN(x) is finite and within 2^N ulp of
   sech(x) = 1/cosh(x), and mathri_sechf_cr(x) is sech(x) correctly rounded to nearest-even; +-inf
   give +0, NaN gives NaN."

/-- The promise of an odd binary32 function with a pole at `0`. -/
def poleSpec32Of (F : ℝ → ℝ) (e e' : FloatLib.Floats.Binary32) (f : IR.Fn1) : Acc → Prop
  | .cr => PoleSpec32CR F e e' f.run
  | .p n => PoleSpec32 F e e' f.run n

theorem poleSpec32Of_weaken {F : ℝ → ℝ} {e e' : FloatLib.Floats.Binary32} {f : IR.Fn1} :
    ∀ {a b : Acc}, poleSpec32Of F e e' f a → a.le b → poleSpec32Of F e e' f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h0 hl => F32.close_of_rn (h.1 x hx h0 hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h0 hl => F32.close_mono (h.1 x hx h0 hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def cschf : Family IR.Fn1 where
  name := "cschf"
  progs := .f32
  promise := poleSpec32Of cschR F32.zero32 nzero32
  weaken := poleSpec32Of_weaken
  doc := "for every finite binary32 x != 0 with |csch(x)| < 2^128 - 2^103, csch(x) = 1/sinh(x),
   mathri_cschf_pN(x) is finite and within 2^N ulp of csch(x), and mathri_cschf_cr(x) is csch(x)
   correctly rounded to nearest-even; past that (|x| <= 2^-128) it returns +-inf, as do +-0;
   +-inf give +-0, NaN gives NaN."

def cothf : Family IR.Fn1 where
  name := "cothf"
  progs := .f32
  promise := poleSpec32Of cothR Sinh.one32 Sinh.none32
  weaken := poleSpec32Of_weaken
  doc := "for every finite binary32 x != 0 with |coth(x)| < 2^128 - 2^103, coth(x) = 1/tanh(x),
   mathri_cothf_pN(x) is finite and within 2^N ulp of coth(x), and mathri_cothf_cr(x) is coth(x)
   correctly rounded to nearest-even; past that (|x| <= 2^-128) it returns +-inf, as do +-0;
   +-inf give +-1, NaN gives NaN."

def ofSechfCR (c : CertifiedSechfCR) : Impl sechf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.sechf_cell", c.sound, none⟩

def ofCschfCR (c : CertifiedCschfCR) : Impl cschf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.cschf_cell", c.sound, none⟩

def ofCothfCR (c : CertifiedCothfCR) : Impl cothf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.cothf_cell", c.sound, none⟩

/-- The interval version of `sechf`. -/
def sechfIn : InFamily IR.Fn1I where
  name := "sechf"
  progs := .f32
  promise f := SechSpec32In f.run
  doc := "for every finite binary32 x, mathri_sechf_in(x) is [lo, hi] with lo <= sech(x) <= hi and no
   finite binary32 strictly between lo and hi (lo == hi only at x = +-0, which gives [1, 1]); +-inf
   give [+0, +0]; NaN gives [NaN, NaN]."

/-- The interval version of `cschf`. -/
def cschfIn : InFamily IR.Fn1I where
  name := "cschf"
  progs := .f32
  promise f := CschSpec32In f.run
  doc := "for every finite binary32 x != 0, mathri_cschf_in(x) is [lo, hi] with lo <= csch(x) <= hi
   and no finite binary32 strictly between lo and hi (hi = +inf past the largest binary32,
   lo = -inf below the least); +-0 give [+-inf, +-inf], +-inf give [+-0, +-0], NaN gives
   [NaN, NaN]."

/-- The interval version of `cothf`. -/
def cothfIn : InFamily IR.Fn1I where
  name := "cothf"
  progs := .f32
  promise f := CothSpec32In f.run
  doc := "for every finite binary32 x != 0, mathri_cothf_in(x) is [lo, hi] with lo <= coth(x) <= hi
   and no finite binary32 strictly between lo and hi (hi = +inf past the largest binary32,
   lo = -inf below the least); +-0 give [+-inf, +-inf], +-inf give [+-1, +-1], NaN gives
   [NaN, NaN]."

/-- The interval programs, with FMA (`c`) and without (`n`), under the axioms of `_cr`. -/
def ofSechfIn (c n : CertifiedSechfIn) : InImpl sechfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.sechf_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

def ofCschfIn (c n : CertifiedCschfIn) : InImpl cschfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.cschf_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

def ofCothfIn (c n : CertifiedCothfIn) : InImpl cothfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.cothf_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-! ## binary64 -/

/-- Why the binary64 families have no correctly rounded program. -/
def noCR64 : String := "no search of its hardest cases exists"

/-- The promise of `mathri_sech_<acc>`. -/
def sechPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => SechSpec64 f.run n

theorem sechPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, sechPromise f a → a.le b → sechPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def sech : Family IR.Fn1D where
  name := "sech"
  progs := .f64
  promise := sechPromise
  weaken := sechPromise_weaken
  noCR := some noCR64
  doc := "for every finite binary64 x, mathri_sech_pN(x) is finite and within 2^N ulp of
   sech(x) = 1/cosh(x); +-inf give +0, NaN gives NaN."

/-- The promise of an odd binary64 function with a pole at `0`. -/
def poleSpec64Of (F : ℝ → ℝ) (e e' : FloatLib.Floats.Binary64) (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => PoleSpec64 F e e' f.run n

theorem poleSpec64Of_weaken {F : ℝ → ℝ} {e e' : FloatLib.Floats.Binary64} {f : IR.Fn1D} :
    ∀ {a b : Acc}, poleSpec64Of F e e' f a → a.le b → poleSpec64Of F e e' f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h0 hl => F64.close_mono (h.1 x hx h0 hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def csch : Family IR.Fn1D where
  name := "csch"
  progs := .f64
  promise := poleSpec64Of cschR (F64.d64 0) nzero64
  weaken := poleSpec64Of_weaken
  noCR := some noCR64
  doc := "for every finite binary64 x != 0 with |csch(x)| < 2^1024 - 2^970, csch(x) = 1/sinh(x),
   mathri_csch_pN(x) is finite and within 2^N ulp of csch(x); past that (|x| <= 2^-1024) it returns
   +-inf, as do +-0; +-inf give +-0, NaN gives NaN."

def coth : Family IR.Fn1D where
  name := "coth"
  progs := .f64
  promise := poleSpec64Of cothR Sinh.one64 Sinh.none64
  weaken := poleSpec64Of_weaken
  noCR := some noCR64
  doc := "for every finite binary64 x != 0 with |coth(x)| < 2^1024 - 2^970, coth(x) = 1/tanh(x),
   mathri_coth_pN(x) is finite and within 2^N ulp of coth(x); past that (|x| <= 2^-1024) it returns
   +-inf, as do +-0; +-inf give +-1, NaN gives NaN."

def ofSech (c : CertifiedSech) : Impl sech := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩
def ofCsch (c : CertifiedCsch) : Impl csch := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩
def ofCoth (c : CertifiedCoth) : Impl coth := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Sech
