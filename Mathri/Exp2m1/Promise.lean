/-
The `exp2m1f` and `exp2m1` families (`Mathri.Promise`).
-/
module

public import Mathri.Exp2m1.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Exp2m1

/-- The promise of `mathri_exp2m1f_<acc>`. -/
def exp2m1fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => Exp2m1Spec32CR f.run
  | .p n => Exp2m1Spec32 f.run n

theorem exp2m1fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, exp2m1fPromise f a → a.le b → exp2m1fPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def exp2m1f : Family IR.Fn1 where
  name := "exp2m1f"
  progs := .f32
  promise := exp2m1fPromise
  weaken := exp2m1fPromise_weaken
  doc := "for every finite binary32 x < 128, mathri_exp2m1f_pN(x) is finite and within 2^N ulp of
   2^x - 1, and mathri_exp2m1f_cr(x) is 2^x - 1 correctly rounded to nearest-even; x >= 128 and
   +inf give +inf, -inf gives -1, +-0 give +-0, NaN gives NaN."

def ofExp2m1f (c : CertifiedExp2m1f) : Impl exp2m1f :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_exp2m1f_<acc>`, of the function a program computes. -/
def exp2m1fOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => Exp2m1Spec32CR g
  | .p n => Exp2m1Spec32 g n

/-- A faithful program of `exp2m1f` proved in every rounding mode. -/
def anyExp2m1f (c : CertifiedExp2m1f) (h : ∀ m : IR.Mode, Exp2m1Spec32 (c.fn.runM m) c.p)
    (thm : String) (ax : Option String := none) : AnyMode32 :=
  ⟨exp2m1f, exp2m1fOn, fun _ a => by cases a <;> exact Iff.rfl, { ofExp2m1f c with axiom_ := ax },
    h, thm⟩

/-- `c` keeps its promise in every rounding mode when run as `c0` outside round-to-nearest, for a
`c0` at least as accurate in every mode. -/
theorem exp2m1f_alt (c c0 : CertifiedExp2m1f) (h0 : ∀ m : IR.Mode, Exp2m1Spec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : Exp2m1Spec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx hl => F32.close_mono ((h0 m).1 x hx hl) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altExp2m1f (c c0 : CertifiedExp2m1f) (h0 : ∀ m : IR.Mode, Exp2m1Spec32 (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, Exp2m1Spec32 (c.fn.runAlt c0.fn m) c.p) (thm : String)
    (ax0 : Option String := none) : AltMode32 :=
  ⟨exp2m1f, exp2m1fOn, fun _ a => by cases a <;> exact Iff.rfl, ofExp2m1f c,
    anyExp2m1f c0 h0 thm0 ax0, h, thm⟩

def ofExp2m1fCR (c : CertifiedExp2m1fCR) : Impl exp2m1f :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.exp2m1f_cell", c.sound, none⟩

/-- The interval version of `exp2m1f`. -/
def exp2m1fIn : InFamily IR.Fn1I where
  name := "exp2m1f"
  progs := .f32
  promise f := Exp2m1Spec32In f.run
  doc := "for every finite binary32 x, mathri_exp2m1f_in(x) is [lo, hi] with lo <= 2^x - 1 <= hi and
   no finite binary32 strictly between lo and hi (lo == hi exactly where 2^x - 1 is a binary32: at
   x = +-0 and the integers from -24 to 24; hi = +inf from x = 128 up); +inf gives [+inf, +inf],
   -inf gives [-1, -1], NaN gives [NaN, NaN]."

/-- An `exp2m1f_in` with its FMA-free variant, under the axiom of `exp2m1f_cr`. -/
def ofExp2m1fInCell (c n : CertifiedExp2m1fIn) : InImpl exp2m1fIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.exp2m1f_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The promise of `mathri_exp2m1_<acc>`. -/
def exp2m1Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => Exp2m1Spec64CR f.run
  | .p n => Exp2m1Spec64 f.run n

theorem exp2m1Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, exp2m1Promise f a → a.le b → exp2m1Promise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F64.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def exp2m1 : Family IR.Fn1D where
  name := "exp2m1"
  progs := .f64
  promise := exp2m1Promise
  weaken := exp2m1Promise_weaken
  doc := "for every finite binary64 x < 1024, mathri_exp2m1_pN(x) is finite and within 2^N ulp of
   2^x - 1, and mathri_exp2m1_cr(x) is 2^x - 1 correctly rounded to nearest-even; x >= 1024 and
   +inf give +inf, -inf gives -1, +-0 give +-0, NaN gives NaN."

def ofExp2m1 (c : CertifiedExp2m1) : Impl exp2m1 :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofExp2m1CR (c : CertifiedExp2m1CR) : Impl exp2m1 :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.exp2m1_tmd", c.sound, none⟩

/-- The interval version of `exp2m1`. -/
def exp2m1In : InFamily IR.Fn1DI where
  name := "exp2m1"
  progs := .f64
  promise f := Exp2m1Spec64In f.run
  doc := "for every finite binary64 x, mathri_exp2m1_in(x) is [lo, hi] with lo <= 2^x - 1 <= hi and
   no finite binary64 strictly between lo and hi (lo == hi exactly where 2^x - 1 is a binary64: at
   x = +-0 and the integers from -53 to 53; hi = +inf from x = 1024 up); +inf gives [+inf, +inf],
   -inf gives [-1, -1], NaN gives [NaN, NaN]."

/-- The interval `exp2m1` with FMA, and its FMA-free variant. -/
def ofExp2m1In (c n : CertifiedExp2m1In) : InImpl exp2m1In :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.exp2m1_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Exp2m1
