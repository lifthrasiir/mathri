/-
The table-free program of the binary64 `exp_p30`, `exp2_p30` and `exp10_p30`, for vectors, where a
table costs a gather:

    if |x| < H                                 one comparison of the word; excludes NaN, ±∞
      s = x·INV + 1.5·2^52;  k = s - 1.5·2^52  k = round(x/Λ), Λ = log_b 2
      z = x - k·Λ
      p = 1 + C1·z + z²·((C2 + C3·z) + z²·(C4 + C5·z))        b^z
      y = ofBits(bits(p) + (bits(s) <<< 52))   p·2^k
    else slow(x)

every product with the sum after it as one FMA (`f`), or without. `Cᵢ = bᵢ·(log b)^i`, with `bᵢ` the
relative minimax fit of `e^t` on `|t| ≤ 0.3466` with constant term `1` (`Mathri.Exp2.F64.P30.Cert`).
-/
module

public import Mathri.Exp2.F64.PnFn
public import Mathri.Exp2.F64.SchRed

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64)

/-- The words of a program. -/
structure P30Words where
  wInv : Nat
  wL : Nat
  wC1 : Nat
  wC2 : Nat
  wC3 : Nat
  wC4 : Nat
  wC5 : Nat

/-! ## The Lean model -/

/-- `a·b + c`, with one rounding or two. -/
def madF (f : Bool) (a b c : Binary64) : Binary64 :=
  match f with
  | true => ExecFloat.Binary.fma a b c
  | false => a * b + c

/-- The polynomial. -/
def p30P (f : Bool) (V : P30Words) (z : Binary64) : Binary64 :=
  madF f (z * z) (madF f (z * z) (madF f z (d64 V.wC5) (d64 V.wC4)) (madF f z (d64 V.wC3) (d64 V.wC2)))
    (madF f z (d64 V.wC1) (d64 0x3ff0000000000000))

/-- The shifted argument. -/
def p30S (f : Bool) (V : P30Words) (x : Binary64) : Binary64 := madF f x (d64 V.wInv) (d64 wSchS)

/-- The reduced argument. -/
def p30Z (f : Bool) (V : P30Words) (x : Binary64) : Binary64 :=
  madF f (-(p30S f V x - d64 wSchS)) (d64 V.wL) x

/-- The fast path. -/
def p30F (f : Bool) (V : P30Words) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (p30P f V (p30Z f V x))) +
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (p30S f V x)) <<< 52)).toNat

/-! ## The program -/

/-- `a·b + c`. -/
def madIR (f : Bool) {Γ : List Ty} (a b c : Exp Γ .f64) : Exp Γ .f64 :=
  match f with
  | true => .fma64 a b c
  | false => .add64 (.mul64 a b) c

/-- The fast path. -/
def p30IR (f : Bool) (V : P30Words) : Exp [.f64] .f64 :=
  -- s: [s, x]
  .note (.rem "s = 1.5*2^52 + k, k = x*log2(b) rounded; z = the rest of x;") <|
  .note (.rem "b^x = 2^k * p(z), k into the exponent by the bits of s.") <|
  .let_ "s" (madIR f (v# 0) (.f64 V.wInv) (.f64 wSchS))
  -- z: [z, s, x]
  (.let_ "z" (madIR f (.neg64 (.sub64 (v# 0) (.f64 wSchS))) (.f64 V.wL) (v# 1))
  -- w: [w, z, s, x]
  (.let_ "w" (.mul64 (v# 0) (v# 0))
    (.ofBits64 (.iadd (.bits64 (madIR f (v# 0)
        (madIR f (v# 0) (madIR f (v# 1) (.f64 V.wC5) (.f64 V.wC4)) (madIR f (v# 1) (.f64 V.wC3) (.f64 V.wC2)))
        (madIR f (v# 1) (.f64 V.wC1) (.f64 0x3ff0000000000000))))
      (.shl (.bits64 (v# 2)) 52)))))

/-- The program, where the word of `|x|` is below `hi`. -/
def p30Fn (hi : BitVec 64) (f : Bool) (V : P30Words) (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, pnShellIR hi (p30IR f V) slow.body⟩

theorem p30Fn_run (hi : BitVec 64) (f : Bool) (V : P30Words) (slow : Fn1D) (name : String)
    (x : Binary64) :
    (p30Fn hi f V slow name).run x = pnShellF hi (p30F f V) slow.run x := by
  cases f <;>
  · unfold p30Fn pnShellIR p30IR madIR pnShellF Fn1D.run Exp.eval
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    rfl

end Mathri.Exp2
