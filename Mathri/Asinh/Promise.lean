/-
The `asinhf`, `acoshf` and `atanhf` families (`Mathri.Promise`).
-/
module

public import Mathri.Asinh.Spec
public import Mathri.Asinh.F64.IN.Promise
public import Mathri.Promise

@[expose] public section

namespace Mathri.Asinh

set_option maxRecDepth 10000

/-- The promise of `mathri_asinhf_<acc>`. -/
def asinhfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => AsinhSpec32CR f.run
  | .p n => AsinhSpec32 f.run n

theorem asinhfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, asinhfPromise f a → a.le b → asinhfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def asinhf : Family IR.Fn1 where
  name := "asinhf"
  progs := .f32
  promise := asinhfPromise
  weaken := asinhfPromise_weaken
  doc := "for every finite binary32 x, mathri_asinhf_pN(x) is finite and within 2^N ulp of
   asinh(x), and mathri_asinhf_cr(x) is asinh(x) correctly rounded to nearest-even; +-inf give
   +-inf, +-0 give +-0, NaN gives NaN."

def ofAsinhf (c : CertifiedAsinhf) : Impl asinhf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_asinhf_<acc>`, of the function a program computes. -/
def asinhfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => AsinhSpec32CR g
  | .p n => AsinhSpec32 g n

/-- A faithful program of `asinhf` proved in every rounding mode. -/
def anyAsinhf (c : CertifiedAsinhf) (h : ∀ m : IR.Mode, AsinhSpec32 (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨asinhf, asinhfOn, fun _ a => by cases a <;> exact Iff.rfl, ofAsinhf c, h, thm⟩

def ofAsinhfCR (c : CertifiedAsinhfCR) : Impl asinhf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.asinhf_cell", c.sound, none⟩

/-- The promise of `mathri_acoshf_<acc>`. -/
def acoshfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => AcoshSpec32CR f.run
  | .p n => AcoshSpec32 f.run n

theorem acoshfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, acoshfPromise f a → a.le b → acoshfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h1 => F32.close_of_rn (h.1 x hx h1) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F32.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def acoshf : Family IR.Fn1 where
  name := "acoshf"
  progs := .f32
  promise := acoshfPromise
  weaken := acoshfPromise_weaken
  doc := "for every finite binary32 x >= 1, mathri_acoshf_pN(x) is finite and within 2^N ulp of
   acosh(x), and mathri_acoshf_cr(x) is acosh(x) correctly rounded to nearest-even; +inf gives
   +inf, every other input (x < 1, -inf, NaN) a NaN."

def ofAcoshf (c : CertifiedAcoshf) : Impl acoshf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_acoshf_<acc>`, of the function a program computes. -/
def acoshfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => AcoshSpec32CR g
  | .p n => AcoshSpec32 g n

/-- A faithful program of `acoshf` proved in every rounding mode. -/
def anyAcoshf (c : CertifiedAcoshf) (h : ∀ m : IR.Mode, AcoshSpec32 (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨acoshf, acoshfOn, fun _ a => by cases a <;> exact Iff.rfl, ofAcoshf c, h, thm⟩

def ofAcoshfCR (c : CertifiedAcoshfCR) : Impl acoshf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.acoshf_cell", c.sound, none⟩

/-- The promise of `mathri_atanhf_<acc>`. -/
def atanhfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => AtanhSpec32CR f.run
  | .p n => AtanhSpec32 f.run n

theorem atanhfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, atanhfPromise f a → a.le b → atanhfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h1 => F32.close_of_rn (h.1 x hx h1) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F32.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def atanhf : Family IR.Fn1 where
  name := "atanhf"
  progs := .f32
  promise := atanhfPromise
  weaken := atanhfPromise_weaken
  doc := "for every finite binary32 x with |x| < 1, mathri_atanhf_pN(x) is finite and within 2^N
   ulp of atanh(x), and mathri_atanhf_cr(x) is atanh(x) correctly rounded to nearest-even; +-1
   give +-inf, every input outside [-1, 1] a NaN; +-0 give +-0, NaN gives NaN."

def ofAtanhf (c : CertifiedAtanhf) : Impl atanhf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_atanhf_<acc>`, of the function a program computes. -/
def atanhfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => AtanhSpec32CR g
  | .p n => AtanhSpec32 g n

/-- A faithful program of `atanhf` proved in every rounding mode. -/
def anyAtanhf (c : CertifiedAtanhf) (h : ∀ m : IR.Mode, AtanhSpec32 (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨atanhf, atanhfOn, fun _ a => by cases a <;> exact Iff.rfl, ofAtanhf c, h, thm⟩

def ofAtanhfCR (c : CertifiedAtanhfCR) : Impl atanhf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.atanhf_cell", c.sound, none⟩

/-- The interval version of `asinhf`. -/
def asinhfIn : InFamily IR.Fn1I where
  name := "asinhf"
  progs := .f32
  promise f := AsinhSpec32In f.run
  doc := "for every finite binary32 x, mathri_asinhf_in(x) is [lo, hi] with lo <= asinh(x) <= hi and
   no finite binary32 strictly between lo and hi (lo == hi only at x = ±0, which gives [x, x]); ±inf
   give [x, x]; NaN gives [NaN, NaN]."

def ofAsinhfIn (c : CertifiedAsinhfIn) : InImpl asinhfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.asinhf_in_tmd", c.sound, none⟩

/-- The interval version on the kernel of `asinhf_cr`, under the axiom of `asinhf_cr`. -/
def ofAsinhfInCell (c : CertifiedAsinhfIn) : InImpl asinhfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.asinhf_cell", c.sound, none⟩

/-- The interval version of `acoshf`. -/
def acoshfIn : InFamily IR.Fn1I where
  name := "acoshf"
  progs := .f32
  promise f := AcoshSpec32In f.run
  doc := "for every finite binary32 x >= 1, mathri_acoshf_in(x) is [lo, hi] with
   lo <= acosh(x) <= hi and no finite binary32 strictly between lo and hi (lo == hi only at x = 1,
   which gives [+0, +0]); +inf gives [+inf, +inf]; every other input gives [NaN, NaN]."

def ofAcoshfIn (c : CertifiedAcoshfIn) : InImpl acoshfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.acoshf_in_tmd", c.sound, none⟩

/-- The interval version on the kernel of `acoshf_cr`, under the axiom of `acoshf_cr`. -/
def ofAcoshfInCell (c : CertifiedAcoshfIn) : InImpl acoshfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.acoshf_cell", c.sound, none⟩

/-- The interval version of `atanhf`. -/
def atanhfIn : InFamily IR.Fn1I where
  name := "atanhf"
  progs := .f32
  promise f := AtanhSpec32In f.run
  doc := "for every finite binary32 x with |x| < 1, mathri_atanhf_in(x) is [lo, hi] with
   lo <= atanh(x) <= hi and no finite binary32 strictly between lo and hi (lo == hi only at x = ±0,
   which gives [x, x]); ±1 give [±inf, ±inf]; |x| > 1 and NaN give [NaN, NaN]."

def ofAtanhfIn (c : CertifiedAtanhfIn) : InImpl atanhfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.atanhf_in_tmd", c.sound, none⟩

/-- The interval version on the kernel of `atanhf_cr`, under the axiom of `atanhf_cr`. -/
def ofAtanhfInCell (c : CertifiedAtanhfIn) : InImpl atanhfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.atanhf_cell", c.sound, none⟩

/-- The promise of `mathri_asinh_<acc>`. -/
def asinhPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => AsinhSpec64CR f.run
  | .p n => AsinhSpec64 f.run n

theorem asinhPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, asinhPromise f a → a.le b → asinhPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F64.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def asinh : Family IR.Fn1D where
  name := "asinh"
  progs := .f64
  promise := asinhPromise
  weaken := asinhPromise_weaken
  doc := "for every finite binary64 x, mathri_asinh_pN(x) is finite and within 2^N ulp of
   asinh(x), and mathri_asinh_cr(x) is asinh(x) correctly rounded to nearest-even; +-inf give
   +-inf, +-0 give +-0, NaN gives NaN."

def ofAsinh (c : CertifiedAsinh) : Impl asinh := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAsinhCR (c : CertifiedAsinhCR) : Impl asinh :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.asinh_tmd", c.sound, none⟩

/-- The promise of `mathri_acosh_<acc>`. -/
def acoshPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => AcoshSpec64CR f.run
  | .p n => AcoshSpec64 f.run n

theorem acoshPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, acoshPromise f a → a.le b → acoshPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h1 => F64.close_of_rn (h.1 x hx h1) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F64.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def acosh : Family IR.Fn1D where
  name := "acosh"
  progs := .f64
  promise := acoshPromise
  weaken := acoshPromise_weaken
  doc := "for every finite binary64 x >= 1, mathri_acosh_pN(x) is finite and within 2^N ulp of
   acosh(x), and mathri_acosh_cr(x) is acosh(x) correctly rounded to nearest-even; +inf gives
   +inf, every other input (x < 1, -inf, NaN) a NaN."

def ofAcosh (c : CertifiedAcosh) : Impl acosh := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAcoshCR (c : CertifiedAcoshCR) : Impl acosh :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.acosh_tmd", c.sound, none⟩

/-- The promise of `mathri_atanh_<acc>`. -/
def atanhPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => AtanhSpec64CR f.run
  | .p n => AtanhSpec64 f.run n

theorem atanhPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, atanhPromise f a → a.le b → atanhPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h1 => F64.close_of_rn (h.1 x hx h1) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F64.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def atanh : Family IR.Fn1D where
  name := "atanh"
  progs := .f64
  promise := atanhPromise
  weaken := atanhPromise_weaken
  doc := "for every finite binary64 x with |x| < 1, mathri_atanh_pN(x) is finite and within 2^N
   ulp of atanh(x), and mathri_atanh_cr(x) is atanh(x) correctly rounded to nearest-even; +-1
   give +-inf, every input outside [-1, 1] a NaN; +-0 give +-0, NaN gives NaN."

def ofAtanh (c : CertifiedAtanh) : Impl atanh := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAtanhCR (c : CertifiedAtanhCR) : Impl atanh :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.atanh_tmd", c.sound, none⟩

/-- The binary64 interval version of `asinh`. -/
def asinhIn : InFamily IR.Fn1DI where
  name := "asinh"
  progs := .f64
  promise f := AsinhSpec64In f.run
  doc := "for every finite binary64 x, mathri_asinh_in(x) is [lo, hi] with lo <= asinh(x) <= hi and
   no finite binary64 strictly between lo and hi (lo == hi only at x = ±0, which gives [x, x]); ±inf
   give [x, x]; NaN gives [NaN, NaN]."

/-- The interval `asinh` with FMA, and its FMA-free variant. -/
def ofAsinhIn (c n : CertifiedAsinhIn) : InImpl asinhIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.asinh_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The binary64 interval version of `acosh`. -/
def acoshIn : InFamily IR.Fn1DI where
  name := "acosh"
  progs := .f64
  promise f := AcoshSpec64In f.run
  doc := "for every finite binary64 x >= 1, mathri_acosh_in(x) is [lo, hi] with
   lo <= acosh(x) <= hi and no finite binary64 strictly between lo and hi (lo == hi only at x = 1,
   which gives [+0, +0]); +inf gives [+inf, +inf]; every other input gives [NaN, NaN]."

/-- The interval `acosh` with FMA, and its FMA-free variant. -/
def ofAcoshIn (c n : CertifiedAcoshIn) : InImpl acoshIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.acosh_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The binary64 interval version of `atanh`. -/
def atanhIn : InFamily IR.Fn1DI where
  name := "atanh"
  progs := .f64
  promise f := AtanhSpec64In f.run
  doc := "for every finite binary64 x with |x| < 1, mathri_atanh_in(x) is [lo, hi] with
   lo <= atanh(x) <= hi and no finite binary64 strictly between lo and hi (lo == hi only at x = ±0,
   which gives [x, x]); ±1 give [±inf, ±inf]; |x| > 1 and NaN give [NaN, NaN]."

/-- The interval `atanh` with FMA, and its FMA-free variant. -/
def ofAtanhIn (c n : CertifiedAtanhIn) : InImpl atanhIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.atanh_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Asinh
