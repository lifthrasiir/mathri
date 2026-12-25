/-
`asecf_cr` and `asecf_in` as MathriIR programs around the body `g` of a binary64 `asec`:

    ux = bits(x)
    y = the binary64 listed for ux (docs/asec.md), else g((double)x)
    asecf_cr:  rnd(y), but NaN for NaN
    asecf_in:  the ends of y, but [+0, +0] at 1, constants at ±∞ and NaN for |x| < 1 and NaN

The binary64 program gives the other special inputs of `_cr` itself; its comparisons would raise
invalid for a quiet NaN.
-/
module

public import Mathri.Special.Sech.F32.Fn

@[expose] public section

namespace Mathri.Special.Asec

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 cpTail2IR cpTail2IR_evalM)
open Mathri.Special.Sech (zOf cpExc_zOf cpTail2_zOf fw endsIR)

/-- `g((double)x)` in the context `[ux, x]`, printed as the C function `nm`. -/
def kerIR32 (nm : String) (g : Exp [.f64] .f64) : Exp [.u32, .f32] .f64 :=
  .call (ps := [.f64]) nm .dontCare g (.tcons (.ext (v# 1)) .tnil)

theorem kerIR32_eval (nm : String) (g : Fn1D) (ux : BitVec 32) (x : Binary32) :
    (kerIR32 nm g.body).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = g.run (extF x) := by
  rw [show g.run = g.runM .nearest from (funext g.runM_nearest).symm]
  simp only [kerIR32, Exp.evalM, Env.get]
  rfl

/-- The MathriIR of `mathri_asecf_cr`. -/
def asecCRIR (X : List (Nat × Nat)) (H : ExHash) (k : Exp [.u32, .f32] .f64) : Exp [.f32] .f32 :=
  .let_ "" (.bits (v# 0))
  (.ite (.expect (.ult (.word 0x7f800000#32) (.and (v# 0) (.word 0x7fffffff#32))) false)
    (.ofBits (.word 0x7fc00000#32)) (cpExcIR H X (.rnd k)))

/-- The MathriIR of `mathri_asecf_in`. -/
def asecInIR (X : List (Nat × Nat)) (H : ExHash) (k : Exp [.u32, .f32] .f64) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3f800000#32))
      (endsIR (.word 0x7fc00000#32) (.word 0x7fc00000#32))
      (.ite (.eq (v# 0) (.word 0x3f800000#32)) (endsIR (.word 0#32) (.word 0#32))
        (cpTail2IR H X k)))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (endsIR (.word 0x3fc90fda#32) (.word 0x3fc90fdb#32))
      (endsIR (.word 0x7fc00000#32) (.word 0x7fc00000#32))))

/-- The model of `asecCRIR` around `g`. -/
def asecCRF (X : List (Nat × Nat)) (g : Binary64 → Binary64) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (0x7f800000#32).toNat < (ux &&& 0x7fffffff#32).toNat then fw 0x7fc00000#32
  else rndM .nearest (zOf X ux (g (extF x)))

/-- The model of `asecInIR`. -/
def asecInF (X : List (Nat × Nat)) (g : Binary64 → Binary64) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (ux &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat then
      (fw 0x7fc00000#32, fw 0x7fc00000#32, ())
    else if ux = 0x3f800000#32 then (fw 0#32, fw 0#32, ())
    else F32.tail2FM .nearest (zOf X ux (g (extF x)))
  else if ux &&& 0x7fffffff#32 = 0x7f800000#32 then (fw 0x3fc90fda#32, fw 0x3fc90fdb#32, ())
  else (fw 0x7fc00000#32, fw 0x7fc00000#32, ())

section
variable {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true) {nm : String}
  {g : Fn1D} (name : String) (x : Binary32)
include hok

theorem asecCR_run : (Fn1.mk name (asecCRIR X H (kerIR32 nm g.body))).run x =
    asecCRF X g.run x := by
  rw [← Fn1.runM_nearest]
  unfold Fn1.runM asecCRIR asecCRF
  dsimp only
  rw [← cpExc_zOf]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM _ hok, kerIR32_eval]
  rfl

theorem asecIn_run : (Fn1I.mk name (asecInIR X H (kerIR32 nm g.body))).run x =
    ((asecInF X g.run x).1, (asecInF X g.run x).2.1) := by
  rw [← Fn1I.runM_nearest]
  unfold Fn1I.runM asecInIR asecInF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpTail2IR_evalM _ hok, kerIR32_eval, endsIR,
    cpTail2_zOf]
  rfl

end

end Mathri.Special.Asec
