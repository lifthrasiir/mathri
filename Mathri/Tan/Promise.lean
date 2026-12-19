/-
The `tanf` and `tan` families (`Mathri.Promise`).
-/
module

public import Mathri.Tan.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Tan

/-- The promise of `mathri_tanf_<acc>`. -/
def tanfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => TanSpecCR f.run
  | .p n => TanSpecFull f.run n

theorem tanfPromise_weaken {f : IR.Fn1} : ∀ {a b : Acc}, tanfPromise f a → a.le b → tanfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def tanf : Family IR.Fn1 where
  name := "tanf"
  progs := .f32
  promise := tanfPromise
  weaken := tanfPromise_weaken
  doc := "for every finite binary32 x, mathri_tanf_pN(x) is finite and within 2^N ulp of tan(x), and
   mathri_tanf_cr(x) is tan(x) correctly rounded to nearest-even; NaN and infinities give NaN; +-0
   give +-0."

def ofTanf (c : CertifiedTanFull) : Impl tanf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_tanf_<acc>`, of the function a program computes. -/
def tanfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => TanSpecCR g
  | .p n => TanSpecFull g n

/-- A faithful program of `tanf` proved in every rounding mode. -/
def anyTanf (c : CertifiedTanFull)
    (h : ∀ m : IR.Mode, TanSpecFull (c.fn.runM m) c.p) (thm : String) :
    AnyMode32 :=
  ⟨tanf, tanfOn, fun _ a => by cases a <;> exact Iff.rfl, ofTanf c, h, thm⟩

def ofTanfCR (c : CertifiedTanCR) (ax : String := "Mathri.TMD.tanf_tmd") : Impl tanf :=
  ⟨c.fn, .cr, c.theorem_, some ax, c.sound, none⟩

/-- The promise of `mathri_tan_<acc>`. -/
def tanPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => TanSpec64CR f.run
  | .p n => TanSpec64 f.run n

theorem tanPromise_weaken {f : IR.Fn1D} : ∀ {a b : Acc}, tanPromise f a → a.le b → tanPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F64.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def tan : Family IR.Fn1D where
  name := "tan"
  progs := .f64
  promise := tanPromise
  weaken := tanPromise_weaken
  doc := "for every finite binary64 x, mathri_tan_pN(x) is finite and within 2^N ulp of tan(x), and
   mathri_tan_cr(x) is tan(x) correctly rounded to nearest-even; NaN and infinities give NaN; +-0
   give +-0."

def ofTan (c : CertifiedTan64) : Impl tan := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofTanCR (c : CertifiedTan64CR) : Impl tan :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.tan_tmd", c.sound, none⟩

/-- The interval version of `tanf`. -/
def tanfIn : InFamily IR.Fn1I where
  name := "tanf"
  progs := .f32
  promise f := TanSpec32In f.run
  doc := "for every finite binary32 x, mathri_tanf_in(x) is [lo, hi] with lo <= tan x <= hi and no
   finite binary32 strictly between lo and hi (lo == hi only at x = ±0, which gives [x, x]); NaN and
   infinities give [NaN, NaN]."

def ofTanfIn (c : CertifiedTanfIn) : InImpl tanfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.tanf_in_tmd", c.sound, none⟩

/-- The interval version that runs the earlier program in round-to-nearest-even and the kernel
of `tanf_cr` in the other modes, under the axioms of both. -/
def ofTanfInCell (c : CertifiedTanfIn) : InImpl tanfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.tanf_in_tmd, Mathri.TMD.tanf_cell", c.sound, none⟩

/-- The interval version of `tan`. -/
def tanIn : InFamily IR.Fn1DI where
  name := "tan"
  progs := .f64
  promise f := TanSpec64In f.run
  doc := "for every finite binary64 x, mathri_tan_in(x) is [lo, hi] with lo <= tan x <= hi and no
   finite binary64 strictly between lo and hi (lo == hi only at x = ±0, which gives [x, x]); NaN and
   infinities give [NaN, NaN]."

/-- The interval `tan`, and its FMA-free variant. -/
def ofTanIn (c n : CertifiedTan64In) : InImpl tanIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.tan_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Tan
