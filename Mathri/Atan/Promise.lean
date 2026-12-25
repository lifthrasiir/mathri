/-
The `atanf`, `asinf` and `acosf` families (`Mathri.Promise`).
-/
module

public import Mathri.Atan.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Atan

/-- The promise of `mathri_atanf_<acc>`. -/
def atanfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => AtanSpec32CR f.run
  | .p n => AtanSpec32 f.run n

theorem atanfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, atanfPromise f a → a.le b → atanfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def atanf : Family IR.Fn1 where
  name := "atanf"
  progs := .f32
  promise := atanfPromise
  weaken := atanfPromise_weaken
  doc := "for every finite binary32 x, mathri_atanf_pN(x) is finite and within 2^N ulp of atan(x),
   and mathri_atanf_cr(x) is atan(x) correctly rounded to nearest-even; +-inf give +-RN(pi/2),
   +-0 give +-0, NaN gives NaN."

def ofAtanf (c : CertifiedAtanf) : Impl atanf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAtanfCR (c : CertifiedAtanfCR) : Impl atanf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.atanf_cell", c.sound, none⟩

/-- The promise of `mathri_atanf_<acc>`, of the function a program computes. -/
def atanfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => AtanSpec32CR g
  | .p n => AtanSpec32 g n

/-- A faithful program of `atanf` proved in every rounding mode, on the axiom `ax` if any. -/
def anyAtanf (c : CertifiedAtanf) (h : ∀ m : IR.Mode, AtanSpec32 (c.fn.runM m) c.p)
    (thm : String) (ax : Option String := none) : AnyMode32 :=
  ⟨atanf, atanfOn, fun _ a => by cases a <;> exact Iff.rfl, { ofAtanf c with axiom_ := ax }, h, thm⟩

/-- The promise of `mathri_asinf_<acc>`. -/
def asinfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => AsinSpec32CR f.run
  | .p n => AsinSpec32 f.run n

theorem asinfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, asinfPromise f a → a.le b → asinfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def asinf : Family IR.Fn1 where
  name := "asinf"
  progs := .f32
  promise := asinfPromise
  weaken := asinfPromise_weaken
  doc := "for every finite binary32 x in [-1, 1], mathri_asinf_pN(x) is finite and within 2^N ulp of
   asin(x), and mathri_asinf_cr(x) is asin(x) correctly rounded to nearest-even; +-0 give +-0,
   every other input gives NaN."

def ofAsinf (c : CertifiedAsinf) : Impl asinf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAsinfCR (c : CertifiedAsinfCR) : Impl asinf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.asinf_cell", c.sound, none⟩

/-- The promise of `mathri_asinf_<acc>`, of the function a program computes. -/
def asinfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => AsinSpec32CR g
  | .p n => AsinSpec32 g n

/-- A faithful program of `asinf` proved in every rounding mode. -/
def anyAsinf (c : CertifiedAsinf) (h : ∀ m : IR.Mode, AsinSpec32 (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨asinf, asinfOn, fun _ a => by cases a <;> exact Iff.rfl, ofAsinf c, h, thm⟩

/-- The promise of `mathri_acosf_<acc>`. -/
def acosfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => AcosSpec32CR f.run
  | .p n => AcosSpec32 f.run n

theorem acosfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, acosfPromise f a → a.le b → acosfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def acosf : Family IR.Fn1 where
  name := "acosf"
  progs := .f32
  promise := acosfPromise
  weaken := acosfPromise_weaken
  doc := "for every finite binary32 x in [-1, 1], mathri_acosf_pN(x) is finite and within 2^N ulp of
   acos(x), and mathri_acosf_cr(x) is acos(x) correctly rounded to nearest-even; every other input
   gives NaN."

def ofAcosf (c : CertifiedAcosf) : Impl acosf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAcosfCR (c : CertifiedAcosfCR) : Impl acosf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.acosf_cell", c.sound, none⟩

/-- The promise of `mathri_acosf_<acc>`, of the function a program computes. -/
def acosfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => AcosSpec32CR g
  | .p n => AcosSpec32 g n

/-- A faithful program of `acosf` proved in every rounding mode. -/
def anyAcosf (c : CertifiedAcosf) (h : ∀ m : IR.Mode, AcosSpec32 (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨acosf, acosfOn, fun _ a => by cases a <;> exact Iff.rfl, ofAcosf c, h, thm⟩

/-- The interval version of `atanf`. -/
def atanfIn : InFamily IR.Fn1I where
  name := "atanf"
  progs := .f32
  promise f := AtanSpec32In f.run
  doc := "for every finite binary32 x, mathri_atanf_in(x) is [lo, hi] with lo <= atan(x) <= hi and no
   finite binary32 strictly between lo and hi (lo == hi only at x = ±0, which gives [x, x]); ±inf give
   the binary32 numbers around ±pi/2; NaN gives [NaN, NaN]."

/-- The interval version on the kernel of `atanf_cr`, under the axiom of `atanf_cr`. -/
def ofAtanfInCell (c : CertifiedAtanfIn) : InImpl atanfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.atanf_cell", c.sound, none⟩

/-- The interval version of `asinf`. -/
def asinfIn : InFamily IR.Fn1I where
  name := "asinf"
  progs := .f32
  promise f := AsinSpec32In f.run
  doc := "for every finite binary32 x in [-1, 1], mathri_asinf_in(x) is [lo, hi] with
   lo <= asin(x) <= hi and no finite binary32 strictly between lo and hi (lo == hi only at x = ±0,
   which gives [x, x]); every other input gives [NaN, NaN]."

def ofAsinfIn (c : CertifiedAsinfIn) (n : Option CertifiedAsinfIn := none) : InImpl asinfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.asinf_in_tmd", c.sound, n.map fun n => ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The interval version of `acosf`. -/
def acosfIn : InFamily IR.Fn1I where
  name := "acosf"
  progs := .f32
  promise f := AcosSpec32In f.run
  doc := "for every finite binary32 x in [-1, 1], mathri_acosf_in(x) is [lo, hi] with
   lo <= acos(x) <= hi and no finite binary32 strictly between lo and hi (lo == hi only at x = 1,
   which gives [+0, +0]); every other input gives [NaN, NaN]."

def ofAcosfIn (c : CertifiedAcosfIn) (n : Option CertifiedAcosfIn := none) : InImpl acosfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.acosf_in_tmd", c.sound, n.map fun n => ⟨n.fn, n.theorem_, n.sound⟩⟩

def acosIn : InFamily IR.Fn1DI where
  name := "acos"
  progs := .f64
  promise f := AcosSpec64In f.run
  doc := "for every finite binary64 x in [-1, 1], mathri_acos_in(x) is [lo, hi] with
   lo <= acos(x) <= hi and no finite binary64 strictly between lo and hi (lo == hi only at x = 1,
   which gives [+0, +0]); every other input gives [NaN, NaN]."

/-- The interval `acos` with FMA, and its FMA-free variant. -/
def ofAcosIn (c n : CertifiedAcosIn) : InImpl acosIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.acos_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The binary64 interval version of `atan`. -/
def atanIn : InFamily IR.Fn1DI where
  name := "atan"
  progs := .f64
  promise f := AtanSpec64In f.run
  doc := "for every finite binary64 x, mathri_atan_in(x) is [lo, hi] with lo <= atan(x) <= hi and no
   finite binary64 strictly between lo and hi (lo == hi only at x = ±0, which gives [x, x]; ±2^-1074
   give [+0, 2^-1074] and [-2^-1074, -0]); ±inf give the binary64 numbers around ±pi/2; NaN gives
   [NaN, NaN]."

/-- The interval `atan` with FMA, and its FMA-free variant. -/
def ofAtanIn (c n : CertifiedAtanIn) : InImpl atanIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.atan_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The binary64 interval version of `asin`. -/
def asinIn : InFamily IR.Fn1DI where
  name := "asin"
  progs := .f64
  promise f := AsinSpec64In f.run
  doc := "for every finite binary64 x in [-1, 1], mathri_asin_in(x) is [lo, hi] with
   lo <= asin(x) <= hi and no finite binary64 strictly between lo and hi (lo == hi only at x = ±0,
   which gives [x, x]); every other input gives [NaN, NaN]."

/-- The interval `asin` with FMA, and its FMA-free variant. -/
def ofAsinIn (c n : CertifiedAsinIn) : InImpl asinIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.asin_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The promise of `mathri_atan_<acc>`. -/
def atanPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => AtanSpec64CR f.run
  | .p n => AtanSpec64 f.run n

theorem atanPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, atanPromise f a → a.le b → atanPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F64.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def atan : Family IR.Fn1D where
  name := "atan"
  progs := .f64
  promise := atanPromise
  weaken := atanPromise_weaken
  doc := "for every finite binary64 x, mathri_atan_pN(x) is finite and within 2^N ulp of
   atan(x), and mathri_atan_cr(x) is atan(x) correctly rounded to nearest-even; +-inf give +-RN(pi/2), +-0 give +-0, NaN gives NaN."

def ofAtan (c : CertifiedAtan) : Impl atan := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAtanCR (c : CertifiedAtanCR) : Impl atan :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.atan_tmd", c.sound, none⟩

/-- The promise of `mathri_asin_<acc>`. -/
def asinPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => AsinSpec64CR f.run
  | .p n => AsinSpec64 f.run n

theorem asinPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, asinPromise f a → a.le b → asinPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F64.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def asin : Family IR.Fn1D where
  name := "asin"
  progs := .f64
  promise := asinPromise
  weaken := asinPromise_weaken
  doc := "for every finite binary64 x in [-1, 1], mathri_asin_pN(x) is finite and within 2^N ulp of
   asin(x), and mathri_asin_cr(x) is asin(x) correctly rounded to nearest-even; +-0 give +-0, every other input gives NaN."

def ofAsin (c : CertifiedAsin) : Impl asin := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAsinCR (c : CertifiedAsinCR) : Impl asin :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.asin_tmd", c.sound, none⟩

/-- The promise of `mathri_acos_<acc>`. -/
def acosPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => AcosSpec64CR f.run
  | .p n => AcosSpec64 f.run n

theorem acosPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, acosPromise f a → a.le b → acosPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F64.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def acos : Family IR.Fn1D where
  name := "acos"
  progs := .f64
  promise := acosPromise
  weaken := acosPromise_weaken
  doc := "for every finite binary64 x in [-1, 1], mathri_acos_pN(x) is finite and within 2^N ulp of
   acos(x), and mathri_acos_cr(x) is acos(x) correctly rounded to nearest-even; every other input gives NaN."

def ofAcos (c : CertifiedAcos) : Impl acos := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAcosCR (c : CertifiedAcosCR) : Impl acos :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.acos_tmd", c.sound, none⟩

end Mathri.Atan
