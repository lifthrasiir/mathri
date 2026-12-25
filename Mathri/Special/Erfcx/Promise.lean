/-
The `erfcxf` and `erfcx` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Erfcx.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Erfcx

/-- The promise of `mathri_erfcxf_<acc>`. -/
def erfcxfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => ErfcxSpec32CR f.run
  | .p n => ErfcxSpec32 f.run n

theorem erfcxfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, erfcxfPromise f a → a.le b → erfcxfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def erfcxf : Family IR.Fn1 where
  name := "erfcxf"
  progs := .f32
  promise := erfcxfPromise
  weaken := erfcxfPromise_weaken
  doc := "erfcx(x) = exp(x^2)*erfc(x). For every finite binary32 x with erfcx(x) < 2^128 (x >
   -9.38245...), mathri_erfcxf_pN(x) is finite and within 2^N ulp of erfcx(x), and
   mathri_erfcxf_cr(x) is erfcx(x) correctly rounded to nearest-even; below, the result is +inf;
   +inf gives +0, -inf gives +inf, +-0 give 1, NaN gives NaN."

def ofErfcxf (c : CertifiedErfcxf) : Impl erfcxf :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofErfcxfCR (c : CertifiedErfcxfCR) : Impl erfcxf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.erfcxf_cell", c.sound, none⟩

/-- The interval version of `erfcxf`. -/
def erfcxfIn : InFamily IR.Fn1I where
  name := "erfcxf"
  progs := .f32
  promise f := ErfcxSpec32In f.run
  doc := "for every finite binary32 x, mathri_erfcxf_in(x) is [lo, hi] with lo <= erfcx(x) <= hi and
   no finite binary32 strictly between lo and hi (lo == hi only at x = ±0, which gives [1, 1]; [the
   largest finite value, +inf] where erfcx(x) is above it); +inf gives [+0, +0], -inf gives
   [+inf, +inf], NaN gives [NaN, NaN]."

/-- An `erfcxf_in` on the kernel of `erfcxf_cr`, under its axiom. -/
def ofErfcxfIn (c : CertifiedErfcxfIn) : InImpl erfcxfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.erfcxf_cell", c.sound, none⟩

/-! ## binary64 -/

/-- The promise of `mathri_erfcx_<acc>`. No program is correctly rounded. -/
def erfcxPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => ErfcxSpec64 f.run n

theorem erfcxPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, erfcxPromise f a → a.le b → erfcxPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The `erfcx` family (`erfcx64`: `erfcx` names the function). -/
def erfcx64 : Family IR.Fn1D where
  name := "erfcx"
  progs := .f64
  promise := erfcxPromise
  weaken := erfcxPromise_weaken
  noCR := some "no search of the hard cases of erfcx was made"
  doc := "erfcx(x) = exp(x^2)*erfc(x). For every finite binary64 x with erfcx(x) < 2^1024 (x >
   -26.6287...), mathri_erfcx_pN(x) is finite and within 2^N ulp of erfcx(x); below, the result is
   +inf; +inf gives +0, -inf gives +inf, +-0 give 1, NaN gives NaN."

def ofErfcx (c : CertifiedErfcx) : Impl erfcx64 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Erfcx
