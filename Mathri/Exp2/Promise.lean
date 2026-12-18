/-
The `exp2f` and `exp2` families (`Mathri.Promise`).
-/
module

public import Mathri.Exp2.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Exp2

/-- The promise of `mathri_exp2f_<acc>`. -/
def exp2fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => Exp2Spec32CR f.run
  | .p n => Exp2Spec32 f.run n

theorem exp2fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, exp2fPromise f a → a.le b → exp2fPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def exp2f : Family IR.Fn1 where
  name := "exp2f"
  progs := .f32
  promise := exp2fPromise
  weaken := exp2fPromise_weaken
  doc := "for every finite binary32 x < 128, mathri_exp2f_pN(x) is finite and within 2^N ulp of 2^x,
   and mathri_exp2f_cr(x) is 2^x correctly rounded to nearest-even; x >= 128 and +inf give +inf,
   x <= -150 and -inf give +0, NaN gives NaN."

def ofExp2f (c : CertifiedExp2f) : Impl exp2f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_exp2f_<acc>`, of the function a program computes. -/
def exp2fOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => Exp2Spec32CR g
  | .p n => Exp2Spec32 g n

/-- A faithful program of `exp2f` proved in every rounding mode. -/
def anyExp2f (c : CertifiedExp2f) (h : ∀ m : IR.Mode, Exp2Spec32 (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨exp2f, exp2fOn, fun _ a => by cases a <;> exact Iff.rfl, ofExp2f c, h, thm⟩

/-- A program `c` run in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode
when `c0` keeps its own, at least as strong, in every mode. -/
theorem exp2f_alt (c c0 : CertifiedExp2f) (h0 : ∀ m : IR.Mode, Exp2Spec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : Exp2Spec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx hl => F32.close_mono ((h0 m).1 x hx hl) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altExp2f (c c0 : CertifiedExp2f) (h0 : ∀ m : IR.Mode, Exp2Spec32 (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, Exp2Spec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) : AltMode32 :=
  ⟨exp2f, exp2fOn, fun _ a => by cases a <;> exact Iff.rfl, ofExp2f c, anyExp2f c0 h0 thm0, h,
    thm⟩

def ofExp2fCR (c : CertifiedExp2fCR) : Impl exp2f :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.exp2f_cell", c.sound, none⟩

/-- The promise of `mathri_exp2_<acc>`. -/
def exp2Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => Exp2Spec64CR f.run
  | .p n => Exp2Spec64 f.run n

theorem exp2Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, exp2Promise f a → a.le b → exp2Promise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F64.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def exp2 : Family IR.Fn1D where
  name := "exp2"
  progs := .f64
  promise := exp2Promise
  weaken := exp2Promise_weaken
  doc := "for every finite binary64 x < 1024, mathri_exp2_pN(x) is finite and within 2^N ulp of 2^x,
   and mathri_exp2_cr(x) is 2^x correctly rounded to nearest-even; x >= 1024 and +inf give +inf,
   x <= -1075 and -inf give +0, NaN gives NaN."

def ofExp2 (c : CertifiedExp2) : Impl exp2 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofExp2CR (c : CertifiedExp2CR) : Impl exp2 :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.exp2_tmd", c.sound, none⟩

/-- The interval version of `exp2f`. -/
def exp2fIn : InFamily IR.Fn1I where
  name := "exp2f"
  progs := .f32
  promise f := Exp2Spec32In f.run
  doc := "for every finite binary32 x, mathri_exp2f_in(x) is [lo, hi] with lo <= 2^x <= hi and no
   finite binary32 strictly between lo and hi (lo == hi when 2^x is a binary32; hi = +inf above the
   largest finite value); +inf gives [+inf, +inf], -inf gives [+0, +0], NaN gives [NaN, NaN]."

def ofExp2fIn (c : CertifiedExp2fIn) : InImpl exp2fIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.exp2f_in_tmd", c.sound, none⟩

/-- An `exp2f_in` on the kernel of `exp2f_cr`, under its axiom. -/
def ofExp2fInCell (c : CertifiedExp2fIn) : InImpl exp2fIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.exp2f_cell", c.sound, none⟩

/-- The interval version of `exp2`. -/
def exp2In : InFamily IR.Fn1DI where
  name := "exp2"
  progs := .f64
  promise f := Exp2Spec64In f.run
  doc := "for every finite binary64 x, mathri_exp2_in(x) is [lo, hi] with lo <= 2^x <= hi and no
   finite binary64 strictly between lo and hi (lo == hi exactly when 2^x is a binary64; [+0, 2^-1074]
   where 2^x < 2^-1074; hi = +inf above the largest finite value); +inf gives [+inf, +inf], -inf
   gives [+0, +0], NaN gives [NaN, NaN]."

/-- The interval `exp2` with FMA, and its FMA-free variant. -/
def ofExp2In (c n : CertifiedExp2In) : InImpl exp2In :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.exp2_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Exp2
