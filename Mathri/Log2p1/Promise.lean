/-
The `log2p1f` and `log2p1` families (`Mathri.Promise`).
-/
module

public import Mathri.Log2p1.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Log2p1

/-- The promise of `mathri_log2p1f_<acc>`. -/
def log2p1fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => Log2p1Spec32CR f.run
  | .p n => Log2p1Spec32 f.run n

theorem log2p1fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, log2p1fPromise f a → a.le b → log2p1fPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl h0 => F32.close_of_rn (h.1 x hx hl h0) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl h0 => F32.close_mono (h.1 x hx hl h0) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def log2p1f : Family IR.Fn1 where
  name := "log2p1f"
  progs := .f32
  promise := log2p1fPromise
  weaken := log2p1fPromise_weaken
  doc := "for every finite binary32 x > -1, x != 0, mathri_log2p1f_pN(x) is finite and within 2^N
   ulp of log2(1 + x), and mathri_log2p1f_cr(x) is log2(1 + x) correctly rounded to nearest-even;
   +-0 give +-0, -1 gives -inf, x < -1 and -inf give NaN, +inf gives +inf, NaN gives NaN."

def ofLog2p1f (c : CertifiedLog2p1f) : Impl log2p1f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_log2p1f_<acc>`, of the function a program computes. -/
def log2p1fOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => Log2p1Spec32CR g
  | .p n => Log2p1Spec32 g n

/-- A faithful program of `log2p1f` proved in every rounding mode. -/
def anyLog2p1f (c : CertifiedLog2p1f)
    (h : ∀ m : IR.Mode, Log2p1Spec32 (c.fn.runM m) c.p) (thm : String) :
    AnyMode32 :=
  ⟨log2p1f, log2p1fOn, fun _ a => by cases a <;> exact Iff.rfl, ofLog2p1f c, h, thm⟩

/-- A program `c` run in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode
when `c0` keeps its own, at least as strong, in every mode. -/
theorem log2p1f_alt (c c0 : CertifiedLog2p1f)
    (h0 : ∀ m : IR.Mode, Log2p1Spec32 (c0.fn.runM m) c0.p) (hp : c0.p ≤ c.p) (m : IR.Mode) :
    Log2p1Spec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx hl h0' => F32.close_mono ((h0 m).1 x hx hl h0') hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altLog2p1f (c c0 : CertifiedLog2p1f) (h0 : ∀ m : IR.Mode, Log2p1Spec32 (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, Log2p1Spec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) : AltMode32 :=
  ⟨log2p1f, log2p1fOn, fun _ a => by cases a <;> exact Iff.rfl, ofLog2p1f c, anyLog2p1f c0 h0 thm0,
    h, thm⟩

def ofLog2p1fCR (c : CertifiedLog2p1fCR) : Impl log2p1f :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.log2p1f_cell", c.sound, none⟩

/-- The promise of `mathri_log2p1_<acc>`. -/
def log2p1Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => Log2p1Spec64CR f.run
  | .p n => Log2p1Spec64 f.run n

theorem log2p1Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, log2p1Promise f a → a.le b → log2p1Promise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl h0 => F64.close_of_rn (h.1 x hx hl h0) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl h0 => F64.close_mono (h.1 x hx hl h0) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def log2p1 : Family IR.Fn1D where
  name := "log2p1"
  progs := .f64
  promise := log2p1Promise
  weaken := log2p1Promise_weaken
  doc := "for every finite binary64 x > -1, x != 0, mathri_log2p1_pN(x) is finite and within 2^N
   ulp of log2(1 + x), and mathri_log2p1_cr(x) is log2(1 + x) correctly rounded to nearest-even;
   +-0 give +-0, -1 gives -inf, x < -1 and -inf give NaN, +inf gives +inf, NaN gives NaN."

def ofLog2p1 (c : CertifiedLog2p1) : Impl log2p1 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofLog2p1CR (c : CertifiedLog2p1CR) : Impl log2p1 :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.log2p1_tmd", c.sound, none⟩

/-- The interval version of `log2p1f`. -/
def log2p1fIn : InFamily IR.Fn1I where
  name := "log2p1f"
  progs := .f32
  promise f := Log2p1Spec32In f.run
  doc := "for every finite binary32 x > -1, x != 0, mathri_log2p1f_in(x) is [lo, hi] with
   lo <= log2(1 + x) <= hi and no finite binary32 strictly between lo and hi (lo == hi exactly
   when log2(1 + x) is a binary32: at x = 2^k - 1, which gives [k, k]); +-0 give [x, x], -1 gives
   [-inf, -inf], +inf gives [+inf, +inf], x < -1, -inf and NaN give [NaN, NaN]."

/-- The interval `log2p1f` with FMA and its FMA-free variant, on the kernels of `log2p1f_cr`, under
the axiom of `log2p1f_cr`. -/
def ofLog2p1fInCell (c n : CertifiedLog2p1fIn) : InImpl log2p1fIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.log2p1f_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The interval version of `log2p1`. -/
def log2p1In : InFamily IR.Fn1DI where
  name := "log2p1"
  progs := .f64
  promise f := Log2p1Spec64In f.run
  doc := "for every finite binary64 x > -1, x != 0, mathri_log2p1_in(x) is [lo, hi] with
   lo <= log2(1 + x) <= hi and no finite binary64 strictly between lo and hi (lo == hi exactly
   when log2(1 + x) is a binary64); +-0 give [x, x], -1 gives [-inf, -inf], +inf gives
   [+inf, +inf], x < -1, -inf and NaN give [NaN, NaN]."

/-- The interval `log2p1` with FMA, and its FMA-free variant. -/
def ofLog2p1In (c n : CertifiedLog2p1In) : InImpl log2p1In :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.log2p1_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Log2p1
