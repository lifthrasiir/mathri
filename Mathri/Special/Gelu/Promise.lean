/-
The `geluf` and `gelu` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Gelu.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Gelu

/-- The promise of `mathri_geluf_<acc>`. -/
def gelufPromise (f : IR.Fn1) : Acc → Prop
  | .cr => GeluSpec32CR f.run
  | .p n => GeluSpec32 f.run n

theorem gelufPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, gelufPromise f a → a.le b → gelufPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def geluf : Family IR.Fn1 where
  name := "geluf"
  progs := .f32
  promise := gelufPromise
  weaken := gelufPromise_weaken
  doc := "gelu(x) = x*Phi(x) = x*erfc(-x/sqrt(2))/2 (exact GELU, not its tanh approximation): for every
   finite binary32 x, mathri_geluf_pN(x) is within 2^N ulp of gelu(x), and mathri_geluf_cr(x) is gelu(x)
   correctly rounded to nearest-even; +-0 give +-0, +inf gives +inf, -inf gives -0 (as
   gelu(x) -> 0 from below), NaN gives NaN."

def ofGelufCR (c : CertifiedGelufCR) : Impl geluf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.geluf_cell", c.sound, none⟩

/-- The interval version of `geluf`. -/
def gelufIn : InFamily IR.Fn1I where
  name := "geluf"
  progs := .f32
  promise f := GeluSpec32In f.run
  doc := "for every finite binary32 x, mathri_geluf_in(x) is [lo, hi] with lo <= gelu(x) <= hi and no
   finite binary32 strictly between lo and hi (lo == hi only where gelu(x) is a binary32, at
   x = +-0, which gives [x, x]); +inf gives [+inf, +inf], -inf gives [-0, -0], NaN gives
   [NaN, NaN]."

def ofGelufIn (c : CertifiedGelufIn) : InImpl gelufIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.geluf_cell", c.sound, none⟩

/-! ## binary64 -/

/-- The promise of `mathri_gelu_<acc>`. -/
def geluPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => GeluSpec64CR f.run
  | .p n => GeluSpec64 f.run n

theorem geluPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, geluPromise f a → a.le b → geluPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F64.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The `gelu` family (`gelu64`: `gelu` names the function). -/
def gelu64 : Family IR.Fn1D where
  name := "gelu"
  progs := .f64
  promise := geluPromise
  weaken := geluPromise_weaken
  doc := "gelu(x) = x*Phi(x) = x*erfc(-x/sqrt(2))/2 (exact GELU): for every finite binary64 x,
   mathri_gelu_pN(x) is finite and within 2^N ulp of gelu(x); +-0 give +-0, +inf gives +inf,
   -inf gives -0 (as gelu(x) -> 0 from below), NaN gives NaN."
  noCR := some "no search of the hardest cases of gelu to round exists"

def ofGelu (c : CertifiedGelu) : Impl gelu64 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Gelu
