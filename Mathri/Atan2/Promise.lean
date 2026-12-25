/-
The `atan2f` and `atan2` families (`Mathri.Promise`).
-/
module

public import Mathri.Atan2.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Atan2

/-- The promise of `mathri_atan2f_<acc>`. -/
def atan2fPromise (f : IR.Fn2) : Acc → Prop
  | .cr => Atan2Spec32CR f.run
  | .p n => Atan2Spec32 f.run n

theorem atan2fPromise_weaken {f : IR.Fn2} :
    ∀ {a b : Acc}, atan2fPromise f a → a.le b → atan2fPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn =>
      ⟨fun y x hy hx hy0 hx0 => F32.close_of_rn (h.1 y x hy hx hy0 hx0) hn, h.2⟩
  | .p _, .p _, h, hmn =>
      ⟨fun y x hy hx hy0 hx0 => F32.close_mono (h.1 y x hy hx hy0 hx0) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def atan2f : Family IR.Fn2 where
  name := "atan2f"
  progs := .f32x2
  promise := atan2fPromise
  weaken := atan2fPromise_weaken
  doc := "for every pair of finite nonzero binary32 y, x, mathri_atan2f_pN(y, x) is finite and within
   2^N ulp of atan2(y, x), the argument of x + iy in (-pi, pi], and mathri_atan2f_cr(y, x) is
   atan2(y, x) correctly rounded to nearest-even; zeros, infinities and NaN follow ISO C Annex F
   (atan2(+-0, x) is +-0 for x with a clear sign bit, +-RN(pi) otherwise)."

def ofAtan2f (c : CertifiedAtan2f) : Impl atan2f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_atan2f_<acc>`, of the function a program computes. -/
def atan2fOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) :
    Acc → Prop
  | .cr => Atan2Spec32CR g
  | .p n => Atan2Spec32 g n

/-- A faithful program of `atan2f` proved in every rounding mode. -/
def anyAtan2f (c : CertifiedAtan2f) (h : ∀ m : IR.Mode, Atan2Spec32 (c.fn.runM m) c.p)
    (thm : String) : AnyMode32Of2 :=
  ⟨atan2f, atan2fOn, fun _ a => by cases a <;> exact Iff.rfl, ofAtan2f c, h, thm⟩

def ofAtan2fCR (c : CertifiedAtan2fCR) : Impl atan2f :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.atan2f_tmd", c.sound, none⟩

/-- The interval version of `atan2f`. -/
def atan2fIn : InFamily IR.Fn2I where
  name := "atan2f"
  progs := .f32x2
  promise f := Atan2Spec32In f.run
  doc := "for every pair of finite nonzero binary32 y, x, mathri_atan2f_in(y, x) is [lo, hi] with
   lo < atan2(y, x) < hi and no finite binary32 between them (atan2(y, x) is never a binary32
   there); a NaN gives [NaN, NaN]; atan2(+-0, x) gives [+-0, +-0] for x with a clear sign bit, and
   the other zeros and infinities the binary32 below and above the value of ISO C Annex F (+-pi,
   +-pi/2, +-pi/4, +-3pi/4), or [+-0, +-0]."

/-- The interval `atan2f` with FMA, and its FMA-free variant. -/
def ofAtan2fIn (c n : CertifiedAtan2fIn) : InImpl atan2fIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.atan2f_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The promise of `mathri_atan2_<acc>`. -/
def atan2Promise (f : IR.Fn2D) : Acc → Prop
  | .cr => Atan2Spec64CR f.run
  | .p n => Atan2Spec64 f.run n

theorem atan2Promise_weaken {f : IR.Fn2D} :
    ∀ {a b : Acc}, atan2Promise f a → a.le b → atan2Promise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn =>
      ⟨fun y x hy hx hy0 hx0 => F64.close_of_rn (h.1 y x hy hx hy0 hx0) hn, h.2⟩
  | .p _, .p _, h, hmn =>
      ⟨fun y x hy hx hy0 hx0 => F64.close_mono (h.1 y x hy hx hy0 hx0) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def atan2 : Family IR.Fn2D where
  name := "atan2"
  progs := .f64x2
  promise := atan2Promise
  weaken := atan2Promise_weaken
  doc := "for every pair of finite nonzero binary64 y, x, mathri_atan2_pN(y, x) is finite and within
   2^N ulp of atan2(y, x), the argument of x + iy in (-pi, pi], and mathri_atan2_cr(y, x) is
   atan2(y, x) correctly rounded to nearest-even; zeros, infinities and NaN follow ISO C Annex F
   (atan2(+-0, x) is +-0 for x with a clear sign bit, +-RN(pi) otherwise)."

def ofAtan2 (c : CertifiedAtan2) : Impl atan2 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofAtan2CR (c : CertifiedAtan2CR) : Impl atan2 :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.atan2_tmd", c.sound, some ⟨c.noFail⟩⟩

def atan2In : InFamily IR.Fn2DI where
  name := "atan2"
  progs := .f64x2
  promise f := Atan2Spec64In f.run
  doc := "for every pair of finite nonzero binary64 y, x, mathri_atan2_in(y, x) is [lo, hi] with
   lo < atan2(y, x) < hi and no finite binary64 between them (atan2(y, x) is never a binary64
   there); a NaN gives [NaN, NaN]; atan2(+-0, x) gives [+-0, +-0] for x with a clear sign bit, and
   the other zeros and infinities the binary64 below and above the value of ISO C Annex F (+-pi,
   +-pi/2, +-pi/4, +-3pi/4), or [+-0, +-0]."

/-- The interval `atan2` with FMA, and its FMA-free variant. -/
def ofAtan2In (c n : CertifiedAtan2In) : InImpl atan2In :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.atan2_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Atan2
