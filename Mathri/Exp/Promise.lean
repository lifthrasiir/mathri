/-
The `expf` and `exp` families (`Mathri.Promise`).
-/
module

public import Mathri.Exp.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Exp

/-- The promise of `mathri_expf_<acc>`. -/
def expfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => ExpSpec32CR f.run
  | .p n => ExpSpec32 f.run n

theorem expfPromise_weaken {f : IR.Fn1} : ∀ {a b : Acc}, expfPromise f a → a.le b → expfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def expf : Family IR.Fn1 where
  name := "expf"
  progs := .f32
  promise := expfPromise
  weaken := expfPromise_weaken
  doc := "for every finite binary32 x < 128 log 2, mathri_expf_pN(x) is finite and within 2^N ulp of
   e^x, and mathri_expf_cr(x) is e^x correctly rounded to nearest-even; x > 128 log 2 and +inf give
   +inf, x < -150 log 2 and -inf give +0, NaN gives NaN."

def ofExpf (c : CertifiedExpf) : Impl expf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_expf_<acc>`, of the function a program computes. -/
def expfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => ExpSpec32CR g
  | .p n => ExpSpec32 g n

/-- A faithful program of `expf` proved in every rounding mode. -/
def anyExpf (c : CertifiedExpf) (h : ∀ m : IR.Mode, ExpSpec32 (c.fn.runM m) c.p) (thm : String)
    (ax : Option String := none) : AnyMode32 :=
  ⟨expf, expfOn, fun _ a => by cases a <;> exact Iff.rfl, { ofExpf c with axiom_ := ax }, h,
    thm⟩

/-- A program `c` run in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode
when `c0` keeps its own, at least as strong, in every mode. -/
theorem expf_alt (c c0 : CertifiedExpf) (h0 : ∀ m : IR.Mode, ExpSpec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : ExpSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx hl => F32.close_mono ((h0 m).1 x hx hl) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altExpf (c c0 : CertifiedExpf) (h0 : ∀ m : IR.Mode, ExpSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, ExpSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String)
    (ax0 : Option String := none) : AltMode32 :=
  ⟨expf, expfOn, fun _ a => by cases a <;> exact Iff.rfl, ofExpf c,
    anyExpf c0 h0 thm0 ax0, h, thm⟩

def ofExpfCR (c : CertifiedExpfCR) : Impl expf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.expf_cell", c.sound, none⟩

/-- The promise of `mathri_exp_<acc>`. -/
def expPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => ExpSpec64CR f.run
  | .p n => ExpSpec64 f.run n

theorem expPromise_weaken {f : IR.Fn1D} : ∀ {a b : Acc}, expPromise f a → a.le b → expPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F64.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def exp : Family IR.Fn1D where
  name := "exp"
  progs := .f64
  promise := expPromise
  weaken := expPromise_weaken
  doc := "for every finite binary64 x < 1024 log 2, mathri_exp_pN(x) is finite and within 2^N ulp of
   e^x, and mathri_exp_cr(x) is e^x correctly rounded to nearest-even; x > 1024 log 2 and +inf give
   +inf, x < -1075 log 2 and -inf give +0, NaN gives NaN."

def ofExp (c : CertifiedExp) : Impl exp := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofExpCR (c : CertifiedExpCR) : Impl exp :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.exp_tmd", c.sound, none⟩

/-- The interval version of `expf`. -/
def expfIn : InFamily IR.Fn1I where
  name := "expf"
  progs := .f32
  promise f := ExpSpec32In f.run
  doc := "for every finite binary32 x, mathri_expf_in(x) is [lo, hi] with lo <= e^x <= hi and no
   finite binary32 strictly between lo and hi (lo == hi when e^x is a binary32; hi = +inf above the
   largest finite value); +inf gives [+inf, +inf], -inf gives [+0, +0], NaN gives [NaN, NaN]."

/-- An `expf_in` on the kernel of `expf_cr`, under its axiom. -/
def ofExpfInCell (c n : CertifiedExpfIn) : InImpl expfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.expf_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The interval version of `exp`. -/
def expIn : InFamily IR.Fn1DI where
  name := "exp"
  progs := .f64
  promise f := ExpSpec64In f.run
  doc := "for every finite binary64 x, mathri_exp_in(x) is [lo, hi] with lo <= e^x <= hi and no
   finite binary64 strictly between lo and hi (lo == hi exactly when e^x is a binary64, at x = ±0;
   [+0, 2^-1074] where e^x < 2^-1074; hi = +inf above the largest finite value); +inf gives
   [+inf, +inf], -inf gives [+0, +0], NaN gives [NaN, NaN]."

/-- The interval `exp` with FMA, and its FMA-free variant. -/
def ofExpIn (c n : CertifiedExpIn) : InImpl expIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.exp_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Exp
