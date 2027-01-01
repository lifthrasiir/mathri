/-
The binary32 `trigamma` for `x > 0`, in binary64 without FMA (`fn`):

    0 < x ≤ 2^-64      +∞ (the result overflows)
    x < 8              1/x² + 1/(x+1)² + … + 1/(x+7)² + G(x+8)
                         = M₁(t)/(t(t+6))² + M₂(t)/((t+10)(t+12))² + G(x+8),  t = x(x+7)
    otherwise          G(x)

with `w = 1/z`, `q = w²` and

    G(z) = (w + q/2) + w·q·(1/6 - q·(1/30 - q/42)),
    M₁(t) = (2t + 49)(t + 6)² + (2t + 37)t² = (4t + 110)t² + (660t + 1764)
    M₂(t) = (2t + 29)(t + 12)² + (2t + 25)(t + 10)² = (4t + 142)t² + (1684t + 6676),

rounded once. `M₁` and `M₂` have the terms two by two: the product of `x + k` and `x + 7 - k` is
`t + k(7 - k)`, and the sum of their squares `2t + 49 - 2k(7 - k)`. `±0` give `+∞`, `+∞` gives `+0`; a negative or NaN input gives NaN.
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

/-- The words of the coefficients of `M₁` and `M₂`, and of the shifts. -/
def kc : Nat → Nat
  | 0 => 0x4010000000000000  -- 4
  | 1 => 0x405b800000000000  -- 110
  | 2 => 0x4084a00000000000  -- 660
  | 3 => 0x409b900000000000  -- 1764
  | 4 => 0x4061c00000000000  -- 142
  | 5 => 0x409a500000000000  -- 1684
  | 6 => 0x40ba140000000000  -- 6676
  | 7 => 0x401c000000000000  -- 7
  | 8 => 0x4018000000000000  -- 6
  | 9 => 0x4024000000000000  -- 10
  | _ => 0x4028000000000000  -- 12

/-- `G(z)` from `w = 1/z` and `q = w²`. -/
def polF (w q : Binary64) : Binary64 :=
  (w + q * c64 k2) + w * q * (c64 k6 - q * (c64 k30 - q * c64 k42))

def asyF (z : Binary64) : Binary64 := polF (c64 k1 / z) (c64 k1 / z * (c64 k1 / z))

/-- `M(t)/(ab)²`, `M(t) = (4t + c₁)t² + (c₂t + c₃)`. -/
def quoF (t a b : Binary64) (c₁ c₂ c₃ : Nat) : Binary64 :=
  ((t * c64 (kc 0) + c64 c₁) * (t * t) + (t * c64 c₂ + c64 c₃)) / ((a * b) * (a * b))

/-- The eight terms below `8`, from `t = x(x + 7)`. -/
def eightF (t : Binary64) : Binary64 :=
  quoF t t (t + c64 (kc 8)) (kc 1) (kc 2) (kc 3) +
    quoF t (t + c64 (kc 9)) (t + c64 (kc 10)) (kc 4) (kc 5) (kc 6)

/-- The sum below `8`. -/
def sumF (x : Binary64) : Binary64 :=
  eightF (x * (x + c64 (kc 7))) + asyF (x + c64 k8)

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
  .let_ "w" (.div64 (.f64 k1) (v# 0))
  (.let_ "q" (.mul64 (v# 0) (v# 0))
    (.add64 (.add64 (v# 1) (.mul64 (v# 0) (.f64 k2))) (.mul64 (.mul64 (v# 1) (v# 0))
      (.sub64 (.f64 k6) (.mul64 (v# 0) (.sub64 (.f64 k30) (.mul64 (v# 0) (.f64 k42))))))))

/-- `quoF`: `t`, `t²` at the variables `1`, `0`, and `ab`. -/
def quoIR {Γ : List Ty} (d : Exp (.f64 :: .f64 :: Γ) .f64) (c₁ c₂ c₃ : Nat) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "d" d (.div64
    (.add64 (.mul64 (.add64 (.mul64 (v# 2) (.f64 (kc 0))) (.f64 c₁)) (v# 1))
      (.add64 (.mul64 (v# 2) (.f64 c₂)) (.f64 c₃)))
    (.mul64 (v# 0) (v# 0)))

/-- `sumF` at the variable `0`. -/
def sumIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "1/x^2 + ... + 1/(x+7)^2 as two quotients in t = x (x + 7), and the series at x + 8.") <|
  .add64
    (.let_ "t" (.mul64 (v# 0) (.add64 (v# 0) (.f64 (kc 7))))
      (.let_ "t2" (.mul64 (v# 0) (v# 0))
        (.add64
          (quoIR (.mul64 (v# 1) (.add64 (v# 1) (.f64 (kc 8)))) (kc 1) (kc 2) (kc 3))
          (quoIR (.mul64 (.add64 (v# 1) (.f64 (kc 9))) (.add64 (v# 1) (.f64 (kc 10)))) (kc 4) (kc 5) (kc 6)))))
    (.let_ "z" (.add64 (v# 0) (.f64 k8)) asyIR)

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
  simp only [sumIR, asyIR, quoIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Special.Trigamma
