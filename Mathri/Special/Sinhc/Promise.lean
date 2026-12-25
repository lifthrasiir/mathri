/-
The `sinhcf` and `sinhc` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Sinhc.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Sinhc

/-- The promise of `mathri_sinhcf_<acc>`. -/
def sinhcfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => SinhcSpec32CR f.run
  | .p n => SinhcSpec32 f.run n

theorem sinhcfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, sinhcfPromise f a → a.le b → sinhcfPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .cr, _, h => h.elim

def sinhcf : Family IR.Fn1 where
  name := "sinhcf"
  progs := .f32
  promise := sinhcfPromise
  weaken := sinhcfPromise_weaken
  doc := "for every finite binary32 x with sinh(x)/x < 2^128, mathri_sinhcf_pN(x) is finite and within
   2^N ulp of sinh(x)/x (1 at 0), and mathri_sinhcf_cr(x) is it correctly rounded to nearest-even;
   +-0 give 1, +-inf give +inf, NaN gives NaN, and sinh(x)/x >= 2^128 gives +inf."

def ofSinhcf (c : CertifiedSinhc32) : Impl sinhcf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofSinhcfCR (c : CertifiedSinhc32CR) : Impl sinhcf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.sinhcf_tmd", c.sound, none⟩

/-- The interval version of `sinhcf`. -/
def sinhcfIn : InFamily IR.Fn1I where
  name := "sinhcf"
  progs := .f32
  promise f := SinhcSpec32In f.run
  doc := "for every finite binary32 x, mathri_sinhcf_in(x) is [lo, hi] with lo <= sinh(x)/x <= hi and no
   finite binary32 strictly between lo and hi (lo == hi only at x = +-0, which gives [1, 1]);
   [largest finite, +inf] where sinh(x)/x >= 2^128; +-inf give [+inf, +inf]; NaN gives [NaN, NaN]."

def ofSinhcfIn (c : CertifiedSinhc32In) : InImpl sinhcfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.sinhcf_in_tmd", c.sound, none⟩

/-- The promise of `mathri_sinhc_<acc>`. -/
def sinhcPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => SinhcSpec64 f.run n

theorem sinhcPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, sinhcPromise f a → a.le b → sinhcPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def sinhc : Family IR.Fn1D where
  name := "sinhc"
  progs := .f64
  promise := sinhcPromise
  weaken := sinhcPromise_weaken
  doc := "for every finite binary64 x with sinh(x)/x < 2^1024, mathri_sinhc_pN(x) is finite and within
   2^N ulp of sinh(x)/x (1 at 0); +-0 give 1, +-inf give +inf, NaN gives NaN, and sinh(x)/x >=
   2^1024 gives +inf."
  noCR := some "no search of its hardest cases exists"

def ofSinhc (c : CertifiedSinhc64) : Impl sinhc := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Sinhc
