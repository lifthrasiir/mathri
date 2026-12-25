/-
The `siluf` and `silu` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Silu.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Silu

/-- The promise of `mathri_siluf_<acc>`. -/
def silufPromise (f : IR.Fn1) : Acc → Prop
  | .cr => SiluSpec32CR f.run
  | .p n => SiluSpec32 f.run n

theorem silufPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, silufPromise f a → a.le b → silufPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def siluf : Family IR.Fn1 where
  name := "siluf"
  progs := .f32
  promise := silufPromise
  weaken := silufPromise_weaken
  doc := "silu(x) = x/(1 + e^-x) (also called swish): for every finite binary32 x, mathri_siluf_pN(x)
   is within 2^N ulp of silu(x), and mathri_siluf_cr(x) is silu(x) correctly rounded to
   nearest-even; +-0 give +-0, +inf gives +inf, -inf gives -0 (as silu(x) -> 0 from below), NaN
   gives NaN."

def ofSilufCR (c : CertifiedSilufCR) : Impl siluf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.siluf_cell", c.sound, none⟩

/-- The interval version of `siluf`. -/
def silufIn : InFamily IR.Fn1I where
  name := "siluf"
  progs := .f32
  promise f := SiluSpec32In f.run
  doc := "for every finite binary32 x, mathri_siluf_in(x) is [lo, hi] with lo <= silu(x) <= hi and no
   finite binary32 strictly between lo and hi (lo == hi only where silu(x) is a binary32, at
   x = +-0, which gives [x, x]); +inf gives [+inf, +inf], -inf gives [-0, -0], NaN gives
   [NaN, NaN]."

def ofSilufIn (c : CertifiedSilufIn) : InImpl silufIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.siluf_cell", c.sound, none⟩

/-! ## binary64 -/

/-- The promise of `mathri_silu_<acc>`. -/
def siluPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => SiluSpec64CR f.run
  | .p n => SiluSpec64 f.run n

theorem siluPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, siluPromise f a → a.le b → siluPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F64.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The `silu` family (`silu64`: `silu` names the function). -/
def silu64 : Family IR.Fn1D where
  name := "silu"
  progs := .f64
  promise := siluPromise
  weaken := siluPromise_weaken
  doc := "silu(x) = x/(1 + e^-x) (also called swish): for every finite binary64 x, mathri_silu_pN(x) is
   finite and within 2^N ulp of silu(x); +-0 give +-0, +inf gives +inf, -inf gives -0 (as
   silu(x) -> 0 from below), NaN gives NaN."
  noCR := some "no search of the hardest cases of silu to round exists"

def ofSilu (c : CertifiedSilu) : Impl silu64 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Silu
