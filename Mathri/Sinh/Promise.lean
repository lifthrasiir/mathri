/-
The `sinhf`, `coshf`, `tanhf`, `sinh`, `cosh` and `tanh` families (`Mathri.Promise`).
-/
module

public import Mathri.Sinh.Spec
public import Mathri.Sinh.F64.IN.Promise
public import Mathri.Promise

@[expose] public section

namespace Mathri.Sinh

set_option maxRecDepth 10000

/-- The promise of `mathri_sinhf_<acc>`. -/
def sinhfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => SinhSpec32CR f.run
  | .p n => SinhSpec32 f.run n

theorem sinhfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, sinhfPromise f a → a.le b → sinhfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def sinhf : Family IR.Fn1 where
  name := "sinhf"
  progs := .f32
  promise := sinhfPromise
  weaken := sinhfPromise_weaken
  doc := "for every finite binary32 x with |sinh(x)| < 2^128, mathri_sinhf_pN(x) is finite and
   within 2^N ulp of sinh(x), and mathri_sinhf_cr(x) is sinh(x) correctly rounded to nearest-even;
   past that it returns +-inf, as do +-inf; +-0 give +-0, NaN gives NaN."

def ofSinhf (c : CertifiedSinhf) : Impl sinhf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_sinhf_<acc>`, of the function a program computes. -/
def sinhfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => SinhSpec32CR g
  | .p n => SinhSpec32 g n

/-- A faithful program of `sinhf` proved in every rounding mode. -/
def anySinhf (c : CertifiedSinhf) (h : ∀ m : IR.Mode, SinhSpec32 (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨sinhf, sinhfOn, fun _ a => by cases a <;> exact Iff.rfl, ofSinhf c, h, thm⟩

/-- A correctly rounded program of `sinhf`, resting on the axioms `ax`. -/
def ofSinhfCR (c : CertifiedSinhfCR) (ax : String := "Mathri.TMD.sinhf_tmd") : Impl sinhf :=
  ⟨c.fn, .cr, c.theorem_, some ax, c.sound, none⟩

/-- The promise of `mathri_coshf_<acc>`. -/
def coshfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => CoshSpec32CR f.run
  | .p n => CoshSpec32 f.run n

theorem coshfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, coshfPromise f a → a.le b → coshfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def coshf : Family IR.Fn1 where
  name := "coshf"
  progs := .f32
  promise := coshfPromise
  weaken := coshfPromise_weaken
  doc := "for every finite binary32 x with cosh(x) < 2^128, mathri_coshf_pN(x) is finite and
   within 2^N ulp of cosh(x), and mathri_coshf_cr(x) is cosh(x) correctly rounded to nearest-even;
   past that it returns +inf, as do +-inf; NaN gives NaN."

def ofCoshf (c : CertifiedCoshf) : Impl coshf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_coshf_<acc>`, of the function a program computes. -/
def coshfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => CoshSpec32CR g
  | .p n => CoshSpec32 g n

/-- A faithful program of `coshf` proved in every rounding mode. -/
def anyCoshf (c : CertifiedCoshf) (h : ∀ m : IR.Mode, CoshSpec32 (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨coshf, coshfOn, fun _ a => by cases a <;> exact Iff.rfl, ofCoshf c, h, thm⟩

/-- A correctly rounded program of `coshf`, resting on the axioms `ax`. -/
def ofCoshfCR (c : CertifiedCoshfCR) (ax : String := "Mathri.TMD.coshf_tmd") : Impl coshf :=
  ⟨c.fn, .cr, c.theorem_, some ax, c.sound, none⟩

/-- The promise of `mathri_tanhf_<acc>`. -/
def tanhfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => TanhSpec32CR f.run
  | .p n => TanhSpec32 f.run n

theorem tanhfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, tanhfPromise f a → a.le b → tanhfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def tanhf : Family IR.Fn1 where
  name := "tanhf"
  progs := .f32
  promise := tanhfPromise
  weaken := tanhfPromise_weaken
  doc := "for every finite binary32 x, mathri_tanhf_pN(x) is finite and within 2^N ulp of
   tanh(x), and mathri_tanhf_cr(x) is tanh(x) correctly rounded to nearest-even; +-inf give +-1,
   +-0 give +-0, NaN gives NaN."

def ofTanhf (c : CertifiedTanhf) : Impl tanhf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_tanhf_<acc>`, of the function a program computes. -/
def tanhfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => TanhSpec32CR g
  | .p n => TanhSpec32 g n

/-- A faithful program of `tanhf` proved in every rounding mode. -/
def anyTanhf (c : CertifiedTanhf) (h : ∀ m : IR.Mode, TanhSpec32 (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨tanhf, tanhfOn, fun _ a => by cases a <;> exact Iff.rfl, ofTanhf c, h, thm⟩

/-- A correctly rounded program of `tanhf`, resting on the axioms `ax`. -/
def ofTanhfCR (c : CertifiedTanhfCR) (ax : String := "Mathri.TMD.tanhf_tmd") : Impl tanhf :=
  ⟨c.fn, .cr, c.theorem_, some ax, c.sound, none⟩

/-- The interval version of `sinhf`. -/
def sinhfIn : InFamily IR.Fn1I where
  name := "sinhf"
  progs := .f32
  promise f := SinhSpec32In f.run
  doc := "for every finite binary32 x, mathri_sinhf_in(x) is [lo, hi] with lo <= sinh(x) <= hi and no
   finite binary32 strictly between lo and hi (lo == hi only at x = ±0, which gives [x, x]);
   [largest finite, +inf] where sinh(x) >= 2^128, negated for the negative ones; ±inf give [x, x];
   NaN gives [NaN, NaN]."

def ofSinhfIn (c : CertifiedSinhfIn) : InImpl sinhfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.sinhf_in_tmd", c.sound, none⟩

/-- The interval version that runs the earlier program in round-to-nearest-even and the kernel
of `sinhf_cr` in the other modes, under the axioms of both. -/
def ofSinhfInCell (c : CertifiedSinhfIn) : InImpl sinhfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.sinhf_in_tmd, Mathri.TMD.sinhf_cell", c.sound, none⟩

/-- The interval version of `coshf`. -/
def coshfIn : InFamily IR.Fn1I where
  name := "coshf"
  progs := .f32
  promise f := CoshSpec32In f.run
  doc := "for every finite binary32 x, mathri_coshf_in(x) is [lo, hi] with lo <= cosh(x) <= hi and no
   finite binary32 strictly between lo and hi (lo == hi only at x = ±0, which gives [1, 1]);
   [largest finite, +inf] where cosh(x) >= 2^128; ±inf give [+inf, +inf]; NaN gives [NaN, NaN]."

def ofCoshfIn (c : CertifiedCoshfIn) : InImpl coshfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.coshf_in_tmd", c.sound, none⟩

/-- The interval version that runs the earlier program in round-to-nearest-even and the kernel
of `coshf_cr` in the other modes, under the axioms of both. -/
def ofCoshfInCell (c : CertifiedCoshfIn) : InImpl coshfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.coshf_in_tmd, Mathri.TMD.coshf_cell", c.sound, none⟩

/-- The interval version of `tanhf`. -/
def tanhfIn : InFamily IR.Fn1I where
  name := "tanhf"
  progs := .f32
  promise f := TanhSpec32In f.run
  doc := "for every finite binary32 x, mathri_tanhf_in(x) is [lo, hi] with lo <= tanh(x) <= hi and no
   finite binary32 strictly between lo and hi (lo == hi only at x = ±0, which gives [x, x]); ±inf
   give [±1, ±1]; NaN gives [NaN, NaN]."

def ofTanhfIn (c : CertifiedTanhfIn) : InImpl tanhfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.tanhf_in_tmd", c.sound, none⟩

/-- The interval version on the kernel of `tanhf_cr`, under the axiom of `tanhf_cr`. -/
def ofTanhfInCell (c : CertifiedTanhfIn) : InImpl tanhfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.tanhf_cell", c.sound, none⟩

/-- The promise of `mathri_cosh_<acc>`. -/
def coshPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => CoshSpec64CR f.run
  | .p n => CoshSpec64 f.run n

theorem coshPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, coshPromise f a → a.le b → coshPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F64.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def cosh : Family IR.Fn1D where
  name := "cosh"
  progs := .f64
  promise := coshPromise
  weaken := coshPromise_weaken
  doc := "for every finite binary64 x with cosh(x) < 2^1024, mathri_cosh_pN(x) is finite and
   within 2^N ulp of cosh(x), and mathri_cosh_cr(x) is cosh(x) correctly rounded to nearest-even;
   past that it returns +inf, as do +-inf; NaN gives NaN."

def ofCosh (c : CertifiedCosh) : Impl cosh := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofCoshCR (c : CertifiedCoshCR) : Impl cosh :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.cosh_tmd", c.sound, none⟩

/-- The promise of `mathri_sinh_<acc>`. -/
def sinhPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => SinhSpec64CR f.run
  | .p n => SinhSpec64 f.run n

theorem sinhPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, sinhPromise f a → a.le b → sinhPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F64.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def sinh : Family IR.Fn1D where
  name := "sinh"
  progs := .f64
  promise := sinhPromise
  weaken := sinhPromise_weaken
  doc := "for every finite binary64 x with |sinh(x)| < 2^1024, mathri_sinh_pN(x) is finite and
   within 2^N ulp of sinh(x), and mathri_sinh_cr(x) is sinh(x) correctly rounded to nearest-even;
   past that it returns +-inf, as do +-inf; +-0 give +-0, NaN gives NaN."

def ofSinh (c : CertifiedSinh) : Impl sinh := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofSinhCR (c : CertifiedSinhCR) : Impl sinh :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.sinh_tmd", c.sound, none⟩

/-- The promise of `mathri_tanh_<acc>`. -/
def tanhPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => TanhSpec64CR f.run
  | .p n => TanhSpec64 f.run n

theorem tanhPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, tanhPromise f a → a.le b → tanhPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F64.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def tanh : Family IR.Fn1D where
  name := "tanh"
  progs := .f64
  promise := tanhPromise
  weaken := tanhPromise_weaken
  doc := "for every finite binary64 x, mathri_tanh_pN(x) is finite and within 2^N ulp of
   tanh(x), and mathri_tanh_cr(x) is tanh(x) correctly rounded to nearest-even; +-inf give +-1,
   +-0 give +-0, NaN gives NaN."

def ofTanh (c : CertifiedTanh) : Impl tanh := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofTanhCR (c : CertifiedTanhCR) : Impl tanh :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.tanh_tmd", c.sound, none⟩

/-- The binary64 interval version of `sinh`. -/
def sinhIn : InFamily IR.Fn1DI where
  name := "sinh"
  progs := .f64
  promise f := SinhSpec64In f.run
  doc := "for every finite binary64 x, mathri_sinh_in(x) is [lo, hi] with lo <= sinh(x) <= hi and no
   finite binary64 strictly between lo and hi (lo == hi only at x = ±0, which gives [x, x]);
   [largest finite, +inf] where sinh(x) >= 2^1024, negated for the negative ones; ±inf give [x, x];
   NaN gives [NaN, NaN]."

/-- The interval `sinh` with FMA, and its FMA-free variant. -/
def ofSinhIn (c n : CertifiedSinhIn) : InImpl sinhIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.sinh_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The binary64 interval version of `cosh`. -/
def coshIn : InFamily IR.Fn1DI where
  name := "cosh"
  progs := .f64
  promise f := CoshSpec64In f.run
  doc := "for every finite binary64 x, mathri_cosh_in(x) is [lo, hi] with lo <= cosh(x) <= hi and no
   finite binary64 strictly between lo and hi (lo == hi only at x = ±0, which gives [1, 1]);
   [largest finite, +inf] where cosh(x) >= 2^1024; ±inf give [+inf, +inf]; NaN gives [NaN, NaN]."

/-- The interval `cosh` with FMA, and its FMA-free variant. -/
def ofCoshIn (c n : CertifiedCoshIn) : InImpl coshIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.cosh_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The binary64 interval version of `tanh`. -/
def tanhIn : InFamily IR.Fn1DI where
  name := "tanh"
  progs := .f64
  promise f := TanhSpec64In f.run
  doc := "for every finite binary64 x, mathri_tanh_in(x) is [lo, hi] with lo <= tanh(x) <= hi and no
   finite binary64 strictly between lo and hi (lo == hi only at x = ±0, which gives [x, x]); ±inf
   give [±1, ±1]; NaN gives [NaN, NaN]."

/-- The interval `tanh` with FMA, and its FMA-free variant. -/
def ofTanhIn (c n : CertifiedTanhIn) : InImpl tanhIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.tanh_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Sinh
