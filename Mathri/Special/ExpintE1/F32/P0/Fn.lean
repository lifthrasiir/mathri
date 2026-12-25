/-
The binary32 `expint_e1` as a MathriIR program and its Lean model in round-to-nearest. For `x > 0`, in
binary64, with a binary64 `L ≈ log`:

    0 < x < 4:      y = (Γ + x·Q(x/8)) - L(x)            Γ ≈ -γ, 25 terms of the series
    4 ≤ x < 128:    y = E·P(7/(2x) - 7/16)/x             E = e^(-x) (Mathri.Exp.expE), degree 14
    x ≥ 128:        y = 2^-200                           which rounds to +0

and one rounding to binary32. `±0` give `+∞`, `+∞` gives `+0`, and NaN and `x < 0` give NaN.
-/
module

public import Mathri.Special.Shi.F32.Far
public import Mathri.Special.ExpintE1.F32.P0.Data
public import Mathri.Special.LogNdtr.F32.P0.Fn
public import Mathri.Exp.F64.AnyMode.Sum
public import Mathri.Exp2.F64.AnyMode.Data

@[expose] public section

namespace Mathri.Special.ExpintE1

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Special.LogNdtr (call1 call1_evalM)
open Mathri.Special.Shi (farM farIR farIR_evalM)
open Mathri.Special.ExpintE1.F32.P0.Data (P Q wG)
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- `4` and `128`, as binary32 words. -/
def wFar : Nat := 0x40800000
def wEnd : Nat := 0x43000000

/-- `1/8`, `7/2`, `7/16` and `2^-200`. -/
def wEighth : Nat := 0x3fc0000000000000
def wK : Nat := 0x400c000000000000
def wC : Nat := 0x3fdc000000000000
def wTiny : Nat := 0x3370000000000000

/-- `x < 4`. -/
def nearM (L : Binary64 → Binary64) (za : Binary64) : Binary64 :=
  sub64M .nearest
    (add64M .nearest (f64w wG) (mul64M .nearest za (hornerM .nearest (mul64M .nearest za (f64w wEighth)) Q)))
    (L za)

/-- The binary64 value on `x > 0`, from its word `ux`. -/
noncomputable def valF (L : Binary64 → Binary64) (ux : BitVec 32) : Binary64 :=
  let za := extM .nearest (ExecFloat.Binary.ofNatBits ux.toNat)
  if ux.toNat < wFar then nearM L za
  else if ux.toNat < wEnd then farM .nearest wK wC P za (Mathri.Exp.expE T512 .nearest (-za))
  else f64w wTiny

/-- The model of `mathri_expint_e1f_p0`. -/
noncomputable def e1F (L : Binary64 → Binary64) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if ux &&& 0x7fffffff#32 = 0#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else if ux.toNat < (0x7f800000#32).toNat then rndM .nearest (valF L ux)
  else if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x00000000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- `nearM`, on `[za, …]`. -/
def nearIR (L : Fn1D) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "" (.mul64 (v# 0) (.f64 wEighth)) <|
  .sub64 (.add64 (.f64 wG) (.mul64 (v# 1) (hornerIR (v# 0) Q))) (call1 "expint_e1f_log" L (v# 1))

/-- The binary64 value, in the context `[ux, …]`. -/
def valIR (L : Fn1D) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- za: [za, ux, …]
  .let_ "" (.ext (.ofBits (v# 0))) <|
  .ite (.ult (v# 1) (.word (BitVec.ofNat 32 wFar))) (nearIR L)
    (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 wEnd)))
      (.let_ "" (.let_ "" (.neg64 (v# 0)) (Mathri.Exp.expEIR T512)) (farIR wK wC P))
      (.opq64 (.f64 wTiny)))

/-- The program. -/
def e1Fn (L : Fn1D) (name : String) : Fn1 := ⟨name,
  .let_ "" (.bits (v# 0))
  (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (.ofBits (.word 0x7f800000#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32)) (.rnd (valIR L))
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (.word 0x00000000#32))
        (.ofBits (.word 0x7fc00000#32)))))⟩

theorem e1Fn_run (L : Fn1D) (name : String) (x : Binary32) : (e1Fn L name).run x = e1F L.run x := by
  rw [← Fn1.runM_nearest]
  unfold e1Fn Fn1.runM e1F valF nearM
  simp only [valIR, nearIR, Exp.evalM, Env.get, call1_evalM, hornerIR_evalM, farIR_evalM,
    Mathri.Exp.expEIR_evalM, decide_eq_true_eq]
  rfl

end Mathri.Special.ExpintE1
