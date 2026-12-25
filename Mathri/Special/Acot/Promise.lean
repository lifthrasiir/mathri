/-
The `acotf` and `acot` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Acot.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Acot

/-- The promise of `mathri_acotf_<acc>`. -/
def acotfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => AcotSpec32CR f.run
  | .p n => AcotSpec32 f.run n

theorem acotfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, acotfPromise f a → a.le b → acotfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h0 => F32.close_of_rn (h.1 x hx h0) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => F32.close_mono (h.1 x hx h0) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def acotf : Family IR.Fn1 where
  name := "acotf"
  progs := .f32
  promise := acotfPromise
  weaken := acotfPromise_weaken
  doc := "for every finite binary32 x != 0, mathri_acotf_pN(x) is finite and within 2^N ulp of
   acot(x) = atan(1/x), in [-pi/2, pi/2], and mathri_acotf_cr(x) is acot(x) correctly rounded to
   nearest-even; +-0 give +-RN(pi/2), +-inf give +-0, NaN gives NaN."

def ofAcotfCR (c : CertifiedAcotfCR) : Impl acotf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.atan2f_tmd", c.sound, none⟩

/-- The interval version of `acotf`. -/
def acotfIn : InFamily IR.Fn1I where
  name := "acotf"
  progs := .f32
  promise f := AcotSpec32In f.run
  doc := "for every finite binary32 x != 0, mathri_acotf_in(x) is [lo, hi] with lo < acot(x) < hi and
   no finite binary32 between them (acot(x) = atan(1/x) is never a binary32 there); +-0 give the
   binary32 around +-pi/2, +-inf give [+-0, +-0], NaN gives [NaN, NaN]."

def ofAcotfIn (c : CertifiedAcotfIn) : InImpl acotfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.atan2f_in_tmd", c.sound, none⟩

/-- The promise of `mathri_acot_<acc>`; there is no correctly rounded program (`Family.noCR`). -/
def acotPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => AcotSpec64 f.run n

theorem acotPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, acotPromise f a → a.le b → acotPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => F64.close_mono (h.1 x hx h0) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def acot : Family IR.Fn1D where
  name := "acot"
  progs := .f64
  promise := acotPromise
  weaken := acotPromise_weaken
  doc := "for every finite binary64 x != 0, mathri_acot_pN(x) is finite and within 2^N ulp of
   acot(x) = atan(1/x), in [-pi/2, pi/2]; +-0 give +-RN(pi/2), +-inf give +-0, NaN gives NaN."
  noCR := some "the hardest cases of acot to round have not been searched"

def ofAcot (c : CertifiedAcot) : Impl acot := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Acot
