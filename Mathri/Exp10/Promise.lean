/-
The `exp10f` and `exp10` families (`Mathri.Promise`).
-/
module

public import Mathri.Exp10.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Exp10

/-- The promise of `mathri_exp10f_<acc>`. -/
def exp10fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => Exp10Spec32CR f.run
  | .p n => Exp10Spec32 f.run n

theorem exp10fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, exp10fPromise f a → a.le b → exp10fPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def exp10f : Family IR.Fn1 where
  name := "exp10f"
  progs := .f32
  promise := exp10fPromise
  weaken := exp10fPromise_weaken
  doc := "for every finite binary32 x < 128 log10 2, mathri_exp10f_pN(x) is finite and within 2^N
   ulp of 10^x, and mathri_exp10f_cr(x) is 10^x correctly rounded to nearest-even; x > 128 log10 2
   and +inf give +inf, x < -150 log10 2 and -inf give +0, NaN gives NaN."

def ofExp10f (c : CertifiedExp10f) : Impl exp10f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_exp10f_<acc>`, of the function a program computes. -/
def exp10fOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => Exp10Spec32CR g
  | .p n => Exp10Spec32 g n

/-- A faithful program of `exp10f` proved in every rounding mode, on the axiom `ax` if any. -/
def anyExp10f (c : CertifiedExp10f) (h : ∀ m : IR.Mode, Exp10Spec32 (c.fn.runM m) c.p)
    (thm : String) (ax : Option String := none) : AnyMode32 :=
  ⟨exp10f, exp10fOn, fun _ a => by cases a <;> exact Iff.rfl, { ofExp10f c with axiom_ := ax }, h,
    thm⟩

/-- A program `c` run in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode
when `c0` keeps its own, at least as strong, in every mode. -/
theorem exp10f_alt (c c0 : CertifiedExp10f) (h0 : ∀ m : IR.Mode, Exp10Spec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : Exp10Spec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx hl => F32.close_mono ((h0 m).1 x hx hl) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altExp10f (c c0 : CertifiedExp10f) (h0 : ∀ m : IR.Mode, Exp10Spec32 (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, Exp10Spec32 (c.fn.runAlt c0.fn m) c.p) (thm : String)
    (ax0 : Option String := none) : AltMode32 :=
  ⟨exp10f, exp10fOn, fun _ a => by cases a <;> exact Iff.rfl, ofExp10f c, anyExp10f c0 h0 thm0 ax0,
    h, thm⟩

def ofExp10fCR (c : CertifiedExp10fCR) : Impl exp10f :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.exp10f_cell", c.sound, none⟩

/-- The interval version of `exp10f`. -/
def exp10fIn : InFamily IR.Fn1I where
  name := "exp10f"
  progs := .f32
  promise f := Exp10Spec32In f.run
  doc := "for every finite binary32 x, mathri_exp10f_in(x) is [lo, hi] with lo <= 10^x <= hi and no
   finite binary32 strictly between lo and hi (lo == hi exactly when 10^x is a binary32, at x = ±0
   and the integers 1 ... 10; [+0, 2^-149] where 10^x < 2^-149; hi = +inf above the largest finite
   value); +inf gives [+inf, +inf], -inf gives [+0, +0], NaN gives [NaN, NaN]."

/-- An `exp10f_in` on the kernel of `exp10f_cr`, under its axiom, and its FMA-free variant. -/
def ofExp10fInCell (c n : CertifiedExp10fIn) : InImpl exp10fIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.exp10f_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The promise of `mathri_exp10_<acc>`. -/
def exp10Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => Exp10Spec64CR f.run
  | .p n => Exp10Spec64 f.run n

theorem exp10Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, exp10Promise f a → a.le b → exp10Promise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F64.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def exp10 : Family IR.Fn1D where
  name := "exp10"
  progs := .f64
  promise := exp10Promise
  weaken := exp10Promise_weaken
  doc := "for every finite binary64 x < 1024 log10 2, mathri_exp10_pN(x) is finite and within 2^N
   ulp of 10^x, and mathri_exp10_cr(x) is 10^x correctly rounded to nearest-even;
   x > 1024 log10 2 and +inf give +inf, x < -1075 log10 2 and -inf give +0, NaN gives NaN."

def ofExp10 (c : CertifiedExp10) : Impl exp10 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofExp10CR (c : CertifiedExp10CR) : Impl exp10 :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.exp10_tmd", c.sound, none⟩

/-- The interval version of `exp10`. -/
def exp10In : InFamily IR.Fn1DI where
  name := "exp10"
  progs := .f64
  promise f := Exp10Spec64In f.run
  doc := "for every finite binary64 x, mathri_exp10_in(x) is [lo, hi] with lo <= 10^x <= hi and no
   finite binary64 strictly between lo and hi (lo == hi exactly when 10^x is a binary64, at x = ±0
   and the integers 1 ... 22; [+0, 2^-1074] where 10^x < 2^-1074; hi = +inf above the largest
   finite value); +inf gives [+inf, +inf], -inf gives [+0, +0], NaN gives [NaN, NaN]."

/-- The interval `exp10` with FMA, and its FMA-free variant. -/
def ofExp10In (c n : CertifiedExp10In) : InImpl exp10In :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.exp10_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Exp10
