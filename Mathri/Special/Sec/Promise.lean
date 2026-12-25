/-
The `secf` and `sec` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Sec.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Sec

/-- The promise of `mathri_secf_<acc>`. -/
def secfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => SecSpec32CR f.run
  | .p n => SecSpec32 f.run n

theorem secfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, secfPromise f a → a.le b → secfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def secf : Family IR.Fn1 where
  name := "secf"
  progs := .f32
  promise := secfPromise
  weaken := secfPromise_weaken
  doc := "for every finite binary32 x, mathri_secf_pN(x) is finite and within 2^N ulp of sec(x) =
   1/cos(x), and mathri_secf_cr(x) is sec(x) correctly rounded to nearest-even; +-0 give 1, +-inf and
   NaN give NaN."

/-- The interval version of `secf`. -/
def secfIn : InFamily IR.Fn1I where
  name := "secf"
  progs := .f32
  promise f := SecSpec32In f.run
  doc := "for every finite binary32 x, mathri_secf_in(x) is [lo, hi] with lo <= sec(x) <= hi and no
   finite binary32 strictly between lo and hi (lo == hi only at x = +-0, which gives [1, 1]); +-inf
   and NaN give [NaN, NaN]."

def ofSecfCR (c : CertifiedSecfCR) : Impl secf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.secf_cell", c.sound, none⟩

def ofSecfIn (c : CertifiedSecfIn) : InImpl secfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.secf_cell", c.sound, none⟩

/-! ## binary64 -/

/-- The promise of `mathri_sec_<acc>`: no program is correctly rounded. -/
def secPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => SecSpec64 f.run n

theorem secPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, secPromise f a → a.le b → secPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The `sec` family. -/
def sec : Family IR.Fn1D where
  name := "sec"
  progs := .f64
  promise := secPromise
  weaken := secPromise_weaken
  noCR := some "the hardest cases of binary64 sec are not known"
  doc := "for every finite binary64 x, mathri_sec_pN(x) is finite and within 2^N ulp of sec(x) =
   1/cos(x); +-0 give 1, +-inf and NaN give NaN."

def ofSec (c : CertifiedSec) : Impl sec :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Sec
