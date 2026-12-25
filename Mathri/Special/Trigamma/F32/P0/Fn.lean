/-
The binary32 `trigamma` for `x > 0`, in binary64 without FMA (`fn`):

    0 < x ≤ 2^-64      +∞ (the result overflows)
    x < 8              1/x² + 1/(x+1)² + … + 1/(x+7)² + G(x+8)
    otherwise          G(x)

with `w = 1/z`, `q = w²` and

    G(z) = w·(1 + w·(1/2 + w·(1/6 - q·(1/30 - q/42)))),

rounded once. `±0` give `+∞`, `+∞` gives `+0`; a negative or NaN input gives NaN.
-/
module

public import Mathri.IR
public import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Special.Trigamma

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The binary64 constant of the word `w`. -/
abbrev c64 (w : Nat) : Binary64 := ExecFloat.Binary.ofNatBits w

/-- The words of `1`, `1/2`, `1/6`, `1/30`, `1/42`, `8`. -/
def k1 : Nat := 0x3ff0000000000000
def k2 : Nat := 0x3fe0000000000000
def k6 : Nat := 0x3fc5555555555555
def k30 : Nat := 0x3fa1111111111111
def k42 : Nat := 0x3f98618618618618
def k8 : Nat := 0x4020000000000000

/-- `G(z)` from `w = 1/z` and `q = w²`. -/
def polF (w q : Binary64) : Binary64 :=
  w * (c64 k1 + w * (c64 k2 + w * (c64 k6 - q * (c64 k30 - q * c64 k42))))

def asyF (z : Binary64) : Binary64 := polF (c64 k1 / z) (c64 k1 / z * (c64 k1 / z))

/-- `1/(x + c)²`. -/
def termF (x : Binary64) (c : Nat) : Binary64 := c64 k1 / ((x + c64 c) * (x + c64 c))

/-- The sum below `8`. -/
def sumF (x : Binary64) : Binary64 :=
  termF x 0 + (termF x k1 + (termF x 0x4000000000000000 + (termF x 0x4008000000000000 +
    (termF x 0x4010000000000000 + (termF x 0x4014000000000000 + (termF x 0x4018000000000000 +
      (termF x 0x401c000000000000 + asyF (x + c64 k8))))))))

/-- The model. -/
def triF (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux - 1#32).toNat < (0x7f7fffff#32).toNat then
    if ux.toNat < (0x1f800001#32).toNat then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else if ux.toNat < (0x41000000#32).toNat then rndF (sumF (extF x))
    else rndF (asyF (extF x))
  else if ux &&& 0x7fffffff#32 = 0#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- `asyF` at the variable `0`. -/
def asyIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "" (.div64 (.f64 k1) (v# 0))
  (.let_ "" (.mul64 (v# 0) (v# 0))
    (.mul64 (v# 1) (.add64 (.f64 k1) (.mul64 (v# 1) (.add64 (.f64 k2) (.mul64 (v# 1)
      (.sub64 (.f64 k6) (.mul64 (v# 0) (.sub64 (.f64 k30) (.mul64 (v# 0) (.f64 k42)))))))))))

/-- `termF` at the variable `0`. -/
def termIR {Γ : List Ty} (c : Nat) : Exp (.f64 :: Γ) .f64 :=
  .let_ "" (.add64 (v# 0) (.f64 c)) (.div64 (.f64 k1) (.mul64 (v# 0) (v# 0)))

/-- `sumF` at the variable `0`. -/
def sumIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .add64 (termIR 0) (.add64 (termIR k1) (.add64 (termIR 0x4000000000000000)
    (.add64 (termIR 0x4008000000000000) (.add64 (termIR 0x4010000000000000)
      (.add64 (termIR 0x4014000000000000) (.add64 (termIR 0x4018000000000000)
        (.add64 (termIR 0x401c000000000000) (.let_ "" (.add64 (v# 0) (.f64 k8)) asyIR))))))))

/-- The program. -/
def fn (name : String) : Fn1 :=
  ⟨name, .let_ "" (.bits (v# 0))
    (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
      (.ite (.ult (v# 0) (.word 0x1f800001#32))
        (.flag .overflow (.ofBits (.word 0#32)) (.ofBits (.word 0x7f800000#32)))
        (.ite (.ult (v# 0) (.word 0x41000000#32)) (.rnd (.let_ "" (.ext (v# 1)) sumIR))
          (.rnd (.let_ "" (.ext (v# 1)) asyIR))))
      (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
        (.flag .divByZero (.ofBits (.word 0#32)) (.ofBits (.word 0x7f800000#32)))
        (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (.word 0#32))
          (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))))⟩

/-- **The program is the model.** -/
theorem fn_run (name : String) (x : Binary32) : (fn name).run x = triF x := by
  unfold fn Fn1.run Exp.eval triF
  simp only [sumIR, asyIR, termIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Special.Trigamma
