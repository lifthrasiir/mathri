/-
The `atanpif`, `asinpif` and `acospif` families (`Mathri.Promise`).
-/
module

public import Mathri.Atanpi.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Atanpi

/-- The promise of `mathri_atanpif_<acc>`. -/
def atanpifPromise (f : IR.Fn1) : Acc → Prop
  | .cr => AtanpiSpec32CR f.run
  | .p n => AtanpiSpec32 f.run n

theorem atanpifPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, atanpifPromise f a → a.le b → atanpifPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def atanpif : Family IR.Fn1 where
  name := "atanpif"
  progs := .f32
  promise := atanpifPromise
  weaken := atanpifPromise_weaken
  doc := "for every finite binary32 x, mathri_atanpif_pN(x) is finite and within 2^N ulp of
   atan(x)/pi, and mathri_atanpif_cr(x) is atan(x)/pi correctly rounded to nearest-even;
   +-inf give +-1/2, +-0 give +-0, NaN gives NaN."

def ofAtanpif (c : CertifiedAtanpif) : Impl atanpif := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAtanpifCR (c : CertifiedAtanpifCR) : Impl atanpif :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.atanpif_cell", c.sound, none⟩

/-- The promise of `mathri_asinpif_<acc>`. -/
def asinpifPromise (f : IR.Fn1) : Acc → Prop
  | .cr => AsinpiSpec32CR f.run
  | .p n => AsinpiSpec32 f.run n

theorem asinpifPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, asinpifPromise f a → a.le b → asinpifPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def asinpif : Family IR.Fn1 where
  name := "asinpif"
  progs := .f32
  promise := asinpifPromise
  weaken := asinpifPromise_weaken
  doc := "for every finite binary32 x in [-1, 1], mathri_asinpif_pN(x) is finite and within 2^N ulp
   of asin(x)/pi, and mathri_asinpif_cr(x) is asin(x)/pi correctly rounded to nearest-even; +-1
   give +-1/2, +-0 give +-0, every other input gives NaN."

def ofAsinpif (c : CertifiedAsinpif) : Impl asinpif := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAsinpifCR (c : CertifiedAsinpifCR) : Impl asinpif :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.asinpif_cell", c.sound, none⟩

/-- The promise of `mathri_acospif_<acc>`. -/
def acospifPromise (f : IR.Fn1) : Acc → Prop
  | .cr => AcospiSpec32CR f.run
  | .p n => AcospiSpec32 f.run n

theorem acospifPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, acospifPromise f a → a.le b → acospifPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def acospif : Family IR.Fn1 where
  name := "acospif"
  progs := .f32
  promise := acospifPromise
  weaken := acospifPromise_weaken
  doc := "for every finite binary32 x in [-1, 1], mathri_acospif_pN(x) is finite and within 2^N ulp
   of acos(x)/pi, and mathri_acospif_cr(x) is acos(x)/pi correctly rounded to nearest-even; +-0
   give 1/2, 1 gives +0, -1 gives 1, every other input gives NaN."

def ofAcospif (c : CertifiedAcospif) : Impl acospif := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAcospifCR (c : CertifiedAcospifCR) : Impl acospif :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.acospif_cell", c.sound, none⟩

/-- The promise of `mathri_atanpi_<acc>`. -/
def atanpiPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => AtanpiSpec64CR f.run
  | .p n => AtanpiSpec64 f.run n

theorem atanpiPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, atanpiPromise f a → a.le b → atanpiPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F64.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def atanpi : Family IR.Fn1D where
  name := "atanpi"
  progs := .f64
  promise := atanpiPromise
  weaken := atanpiPromise_weaken
  doc := "for every finite binary64 x, mathri_atanpi_pN(x) is finite and within 2^N ulp of
   atan(x)/pi, and mathri_atanpi_cr(x) is atan(x)/pi correctly rounded to nearest-even;
   +-inf give +-1/2, +-0 give +-0, NaN gives NaN."
  noCR := some "TEMPORARY (g3-atanpi: atanpi_cr not yet written)"

def ofAtanpi (c : CertifiedAtanpi) : Impl atanpi := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Atanpi
