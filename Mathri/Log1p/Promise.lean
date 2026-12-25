/-
The `log1pf` and `log1p` families (`Mathri.Promise`).
-/
module

public import Mathri.Log1p.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Log1p

set_option maxRecDepth 10000

/-- The promise of `mathri_log1pf_<acc>`. -/
def log1pfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => Log1pSpec32CR f.run
  | .p n => Log1pSpec32 f.run n

theorem log1pfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, log1pfPromise f a → a.le b → log1pfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h1 => F32.close_of_rn (h.1 x hx h1) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F32.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def log1pf : Family IR.Fn1 where
  name := "log1pf"
  progs := .f32
  promise := log1pfPromise
  weaken := log1pfPromise_weaken
  doc := "for every finite binary32 x > -1, mathri_log1pf_pN(x) is finite and within 2^N ulp of
   log(1 + x), and mathri_log1pf_cr(x) is log(1 + x) correctly rounded to nearest-even; -1 gives
   -inf, every input below -1 (-inf included) a NaN; +inf gives +inf, +-0 give +-0, NaN gives NaN."

def ofLog1pf (c : CertifiedLog1pf) : Impl log1pf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_log1pf_<acc>`, of the function a program computes. -/
def log1pfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => Log1pSpec32CR g
  | .p n => Log1pSpec32 g n

/-- A faithful program of `log1pf` proved in every rounding mode. -/
def anyLog1pf (c : CertifiedLog1pf) (h : ∀ m : IR.Mode, Log1pSpec32 (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨log1pf, log1pfOn, fun _ a => by cases a <;> exact Iff.rfl, ofLog1pf c, h, thm⟩

/-- A program `c` run in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode
when `c0` keeps its own, at least as strong, in every mode. -/
theorem log1pf_alt (c c0 : CertifiedLog1pf) (h0 : ∀ m : IR.Mode, Log1pSpec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : Log1pSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx hl => F32.close_mono ((h0 m).1 x hx hl) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altLog1pf (c c0 : CertifiedLog1pf) (h0 : ∀ m : IR.Mode, Log1pSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, Log1pSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) : AltMode32 :=
  ⟨log1pf, log1pfOn, fun _ a => by cases a <;> exact Iff.rfl, ofLog1pf c, anyLog1pf c0 h0 thm0, h,
    thm⟩

def ofLog1pfCR (c : CertifiedLog1pfCR) : Impl log1pf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.log1pf_cell", c.sound, none⟩

/-- The promise of `mathri_log1p_<acc>`. -/
def log1pPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => Log1pSpec64CR f.run
  | .p n => Log1pSpec64 f.run n

theorem log1pPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, log1pPromise f a → a.le b → log1pPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h1 => F64.close_of_rn (h.1 x hx h1) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F64.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def log1p : Family IR.Fn1D where
  name := "log1p"
  progs := .f64
  promise := log1pPromise
  weaken := log1pPromise_weaken
  doc := "for every finite binary64 x > -1, mathri_log1p_pN(x) is finite and within 2^N ulp of
   log(1 + x), and mathri_log1p_cr(x) is log(1 + x) correctly rounded to nearest-even; -1 gives
   -inf, every input below -1 (-inf included) a NaN; +inf gives +inf, +-0 give +-0, NaN gives NaN."

def ofLog1p (c : CertifiedLog1p) : Impl log1p := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofLog1pCR (c : CertifiedLog1pCR) : Impl log1p :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.log1p_tmd, Mathri.TMD.log1p_tmd_small", c.sound, none⟩

/-- The interval version of `log1pf`. -/
def log1pfIn : InFamily IR.Fn1I where
  name := "log1pf"
  progs := .f32
  promise f := Log1pSpec32In f.run
  doc := "for every finite binary32 x > -1, mathri_log1pf_in(x) is [lo, hi] with lo <= log(1 + x) <= hi
   and no finite binary32 strictly between lo and hi (lo == hi exactly when log(1 + x) is a binary32,
   only at x = +-0, which gives [x, x]); -1 gives [-inf, -inf], +inf gives [+inf, +inf], x < -1,
   -inf and NaN give [NaN, NaN]."

/-- The interval version on the kernel of `log1pf_cr` (no FMA), under the axiom of `log1pf_cr`. -/
def ofLog1pfInCell (c n : CertifiedLog1pfIn) : InImpl log1pfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.log1pf_cell", c.sound,
    some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The interval version of `log1p`. -/
def log1pIn : InFamily IR.Fn1DI where
  name := "log1p"
  progs := .f64
  promise f := Log1pSpec64In f.run
  doc := "for every finite binary64 x > -1, mathri_log1p_in(x) is [lo, hi] with lo <= log(1 + x) <= hi
   and no finite binary64 strictly between lo and hi (lo == hi exactly when log(1 + x) is a binary64,
   only at x = +-0, which gives [x, x]); -1 gives [-inf, -inf], +inf gives [+inf, +inf], x < -1,
   -inf and NaN give [NaN, NaN]."

/-- The interval `log1p` with FMA, and its FMA-free variant. -/
def ofLog1pIn (c n : CertifiedLog1pIn) : InImpl log1pIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.log1p_in_tmd, Mathri.TMD.log1p_in_tmd_small", c.sound,
    some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Log1p
