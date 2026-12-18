/-
The `log2f` and `log2` families (`Mathri.Promise`).
-/
module

public import Mathri.Log2.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Log2

/-- The promise of `mathri_log2f_<acc>`. -/
def log2fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => Log2Spec32CR f.run
  | .p n => Log2Spec32 f.run n

theorem log2fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, log2fPromise f a → a.le b → log2fPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def log2f : Family IR.Fn1 where
  name := "log2f"
  progs := .f32
  promise := log2fPromise
  weaken := log2fPromise_weaken
  doc := "for every finite binary32 x > 0, mathri_log2f_pN(x) is finite and within 2^N ulp of
   log2(x), and mathri_log2f_cr(x) is log2(x) correctly rounded to nearest-even; +-0 give -inf,
   x < 0 and -inf give NaN, +inf gives +inf, NaN gives NaN."

def ofLog2f (c : CertifiedLog2f) : Impl log2f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_log2f_<acc>`, of the function a program computes. -/
def log2fOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => Log2Spec32CR g
  | .p n => Log2Spec32 g n

/-- A faithful program of `log2f` proved in every rounding mode. -/
def anyLog2f (c : CertifiedLog2f)
    (h : ∀ m : IR.Mode, Log2Spec32 (c.fn.runM m) c.p) (thm : String) :
    AnyMode32 :=
  ⟨log2f, log2fOn, fun _ a => by cases a <;> exact Iff.rfl, ofLog2f c, h, thm⟩

/-- A program `c` run in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode
when `c0` keeps its own, at least as strong, in every mode. -/
theorem log2f_alt (c c0 : CertifiedLog2f) (h0 : ∀ m : IR.Mode, Log2Spec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : Log2Spec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx hl => F32.close_mono ((h0 m).1 x hx hl) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altLog2f (c c0 : CertifiedLog2f) (h0 : ∀ m : IR.Mode, Log2Spec32 (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, Log2Spec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) : AltMode32 :=
  ⟨log2f, log2fOn, fun _ a => by cases a <;> exact Iff.rfl, ofLog2f c, anyLog2f c0 h0 thm0, h, thm⟩

def ofLog2fCR (c : CertifiedLog2fCR) : Impl log2f :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.log2f_cell", c.sound, none⟩

/-- The promise of `mathri_log2_<acc>`. -/
def log2Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => Log2Spec64CR f.run
  | .p n => Log2Spec64 f.run n

theorem log2Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, log2Promise f a → a.le b → log2Promise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F64.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def log2 : Family IR.Fn1D where
  name := "log2"
  progs := .f64
  promise := log2Promise
  weaken := log2Promise_weaken
  doc := "for every finite binary64 x > 0, mathri_log2_pN(x) is finite and within 2^N ulp of
   log2(x), and mathri_log2_cr(x) is log2(x) correctly rounded to nearest-even; +-0 give -inf,
   x < 0 and -inf give NaN, +inf gives +inf, NaN gives NaN."

def ofLog2 (c : CertifiedLog2) : Impl log2 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofLog2CR (c : CertifiedLog2CR) : Impl log2 :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.log2_tmd", c.sound, none⟩

/-- The interval version of `log2f`. -/
def log2fIn : InFamily IR.Fn1I where
  name := "log2f"
  progs := .f32
  promise f := Log2Spec32In f.run
  doc := "for every finite binary32 x > 0, mathri_log2f_in(x) is [lo, hi] with lo <= log2 x <= hi and
   no finite binary32 strictly between lo and hi (lo == hi when log2 x is a binary32); ±0 give
   [-inf, -inf], +inf gives [+inf, +inf], x < 0, -inf and NaN give [NaN, NaN]."

def ofLog2fIn (c : CertifiedLog2fIn) : InImpl log2fIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.log2f_in_tmd", c.sound, none⟩

/-- The interval version on the kernel of `log2f_cr`, under the axiom of `log2f_cr`. -/
def ofLog2fInCell (c : CertifiedLog2fIn) : InImpl log2fIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.log2f_cell", c.sound, none⟩

/-- The interval version of `log2`. -/
def log2In : InFamily IR.Fn1DI where
  name := "log2"
  progs := .f64
  promise f := Log2Spec64In f.run
  doc := "for every finite binary64 x > 0, mathri_log2_in(x) is [lo, hi] with lo <= log2 x <= hi and
   no finite binary64 strictly between lo and hi (lo == hi exactly when log2 x is a binary64, at
   the powers of two; 1 gives [+0, +0]); ±0 give
   [-inf, -inf], +inf gives [+inf, +inf], x < 0, -inf and NaN give [NaN, NaN]."

/-- The interval `log2` with FMA, and its FMA-free variant. -/
def ofLog2In (c n : CertifiedLog2In) : InImpl log2In :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.log2_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Log2
