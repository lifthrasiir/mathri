/-
The `cosf` and `cos` families (`Mathri.Promise`).
-/
import Mathri.Cos.Spec
import Mathri.Promise

namespace Mathri.Cos

/-- The promise of `mathri_cosf_<acc>`. -/
def cosfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => CosSpecCR f.run
  | .p n => CosSpecFull f.run n

theorem cosfPromise_weaken {f : IR.Fn1} : ∀ {a b : Acc}, cosfPromise f a → a.le b → cosfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def cosf : Family IR.Fn1 where
  name := "cosf"
  progs := .f32
  promise := cosfPromise
  weaken := cosfPromise_weaken
  doc := "for every finite binary32 x, mathri_cosf_pN(x) is finite and within 2^N ulp of cos(x), and
   mathri_cosf_cr(x) is cos(x) correctly rounded to nearest-even; NaN and infinities give NaN."

def ofCosf (c : CertifiedCosFull) : Impl cosf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofCosfCR (c : CertifiedCosCR) : Impl cosf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.cosf_tmd", c.sound, none⟩

/-- The promise of `mathri_cos_<acc>`. -/
def cosPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => CosSpec64CR f.run
  | .p n => CosSpec64 f.run n

theorem cosPromise_weaken {f : IR.Fn1D} : ∀ {a b : Acc}, cosPromise f a → a.le b → cosPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F64.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def cos : Family IR.Fn1D where
  name := "cos"
  progs := .f64
  promise := cosPromise
  weaken := cosPromise_weaken
  doc := "for every finite binary64 x, mathri_cos_pN(x) is finite and within 2^N ulp of cos(x), and
   mathri_cos_cr(x) is cos(x) correctly rounded to nearest-even; NaN and infinities give NaN."

def ofCos (c : CertifiedCos64) : Impl cos := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofCosCR (c : CertifiedCos64CR) : Impl cos :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.cos_tmd", c.sound, none⟩

/-- The interval version of `cosf`. -/
def cosfIn : InFamily IR.Fn1I where
  name := "cosf"
  progs := .f32
  promise f := CosSpec32In f.run
  doc := "for every finite binary32 x, mathri_cosf_in(x) is [lo, hi] with lo <= cos x <= hi and no
   finite binary32 strictly between lo and hi (lo == hi only at x = ±0, which gives [1, 1]); NaN and
   infinities give [NaN, NaN]."

def ofCosfIn (c : CertifiedCosfIn) : InImpl cosfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.cosf_in_tmd", c.sound, none⟩

end Mathri.Cos
