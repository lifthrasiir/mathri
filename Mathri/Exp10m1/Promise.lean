/-
The `exp10m1f` and `exp10m1` families (`Mathri.Promise`).
-/
module

public import Mathri.Exp10m1.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Exp10m1

/-- The promise of `mathri_exp10m1f_<acc>`. -/
def exp10m1fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => Exp10m1Spec32CR f.run
  | .p n => Exp10m1Spec32 f.run n

theorem exp10m1fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, exp10m1fPromise f a → a.le b → exp10m1fPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def exp10m1f : Family IR.Fn1 where
  name := "exp10m1f"
  progs := .f32
  promise := exp10m1fPromise
  weaken := exp10m1fPromise_weaken
  doc := "for every finite binary32 x with 10^x - 1 < 2^128, mathri_exp10m1f_pN(x) is finite and
   within 2^N ulp of 10^x - 1, and mathri_exp10m1f_cr(x) is 10^x - 1 correctly rounded to
   nearest-even; larger x and +inf give +inf, -inf gives -1, +-0 give +-0, NaN gives NaN."

def ofExp10m1f (c : CertifiedExp10m1f) : Impl exp10m1f :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_exp10m1f_<acc>`, of the function a program computes. -/
def exp10m1fOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => Exp10m1Spec32CR g
  | .p n => Exp10m1Spec32 g n

/-- A faithful program of `exp10m1f` proved in every rounding mode. -/
def anyExp10m1f (c : CertifiedExp10m1f) (h : ∀ m : IR.Mode, Exp10m1Spec32 (c.fn.runM m) c.p)
    (thm : String) (ax : Option String := none) : AnyMode32 :=
  ⟨exp10m1f, exp10m1fOn, fun _ a => by cases a <;> exact Iff.rfl,
    { ofExp10m1f c with axiom_ := ax }, h, thm⟩

/-- `c` keeps its promise in every rounding mode when run as `c0` outside round-to-nearest, for a
`c0` at least as accurate in every mode. -/
theorem exp10m1f_alt (c c0 : CertifiedExp10m1f)
    (h0 : ∀ m : IR.Mode, Exp10m1Spec32 (c0.fn.runM m) c0.p) (hp : c0.p ≤ c.p) (m : IR.Mode) :
    Exp10m1Spec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx hl => F32.close_mono ((h0 m).1 x hx hl) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altExp10m1f (c c0 : CertifiedExp10m1f)
    (h0 : ∀ m : IR.Mode, Exp10m1Spec32 (c0.fn.runM m) c0.p) (thm0 : String)
    (h : ∀ m : IR.Mode, Exp10m1Spec32 (c.fn.runAlt c0.fn m) c.p) (thm : String)
    (ax0 : Option String := none) : AltMode32 :=
  ⟨exp10m1f, exp10m1fOn, fun _ a => by cases a <;> exact Iff.rfl, ofExp10m1f c,
    anyExp10m1f c0 h0 thm0 ax0, h, thm⟩

def ofExp10m1fCR (c : CertifiedExp10m1fCR) : Impl exp10m1f :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.exp10m1f_cell", c.sound, none⟩

/-- The interval version of `exp10m1f`. -/
def exp10m1fIn : InFamily IR.Fn1I where
  name := "exp10m1f"
  progs := .f32
  promise f := Exp10m1Spec32In f.run
  doc := "for every finite binary32 x, mathri_exp10m1f_in(x) is [lo, hi] with lo <= 10^x - 1 <= hi
   and no finite binary32 strictly between lo and hi (lo == hi exactly where 10^x - 1 is a
   binary32: at x = +-0 and the integers 1 ... 7; hi = +inf from x = 0x1.344136p5 up); +inf gives
   [+inf, +inf], -inf gives [-1, -1], NaN gives [NaN, NaN]."

/-- An `exp10m1f_in` with its FMA-free variant, under the axiom of `exp10m1f_cr`. -/
def ofExp10m1fInCell (c n : CertifiedExp10m1fIn) : InImpl exp10m1fIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.exp10m1f_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The promise of `mathri_exp10m1_<acc>`. -/
def exp10m1Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => Exp10m1Spec64CR f.run
  | .p n => Exp10m1Spec64 f.run n

theorem exp10m1Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, exp10m1Promise f a → a.le b → exp10m1Promise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F64.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def exp10m1 : Family IR.Fn1D where
  name := "exp10m1"
  progs := .f64
  promise := exp10m1Promise
  weaken := exp10m1Promise_weaken
  doc := "for every finite binary64 x with 10^x - 1 < 2^1024, mathri_exp10m1_pN(x) is finite and
   within 2^N ulp of 10^x - 1, and mathri_exp10m1_cr(x) is 10^x - 1 correctly rounded to
   nearest-even; larger x and +inf give +inf, -inf gives -1, +-0 give +-0, NaN gives NaN."

def ofExp10m1 (c : CertifiedExp10m1) : Impl exp10m1 :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofExp10m1CR (c : CertifiedExp10m1CR) : Impl exp10m1 :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.exp10m1_tmd", c.sound, none⟩

/-- The interval version of `exp10m1`. -/
def exp10m1In : InFamily IR.Fn1DI where
  name := "exp10m1"
  progs := .f64
  promise f := Exp10m1Spec64In f.run
  doc := "for every finite binary64 x, mathri_exp10m1_in(x) is [lo, hi] with lo <= 10^x - 1 <= hi and
   no finite binary64 strictly between lo and hi (lo == hi exactly at x = +-0 and at the integers
   1 to 15; hi = +inf above the largest finite value); +inf gives [+inf, +inf], -inf gives [-1, -1],
   NaN gives [NaN, NaN]."

/-- The interval `exp10m1` with FMA, and its FMA-free variant. -/
def ofExp10m1In (c n : CertifiedExp10m1In) : InImpl exp10m1In :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.exp10m1_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Exp10m1
