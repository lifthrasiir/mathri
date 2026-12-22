/-
The binary64 `exp_p49` as a MathriIR program, and its Lean model: Schraudolph's trick
(`Mathri.Exp2.F64.P49.Fn`) with the multiplier `2^16·log2 e`, the word `0x40f71547652b82fe`.

    if (bits(x) & 0x7fffffffffffffff) < 0x4085e00000000000     -- |x| < 700, also excludes NaN, ±∞
      s = x·A + 1.5·2^52               the word of s ends in k = round(A·x)
      y = ofBits((bits(s) << 36) + 0x3fef500000000000)
    else
      the faithful `exp_p0` (`Mathri.Exp.efF64`), or its FMA-free variant, on the same `x`

The fast path is within `1/16` of `e^x`, relatively: within `2^49` ulp. The fast path has no FMA (a
binary64 product and a sum); the program without FMA differs only in its slow path.
-/
module

public import Mathri.Exp.F64.P1.Fn
public import Mathri.Exp2.F64.P49.Fn

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 f64w wOne64 bits64)

/-- `A = RN(2^16·log2 e)`. -/
def wSchAE : Nat := 0x40f71547652b82fe

/-! ## The Lean model -/

/-- The whole function: the fast path below `700` in magnitude, the function `slow` (`p0`)
otherwise. -/
def ef64sF (slow : Binary64 → Binary64) (a : Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wP1E.toNat
  then e2sFast64 a x
  else slow x

/-! ## The program -/

/-- The whole program, around the program `slow` of the other inputs. -/
def ef64sIR (slow : Exp [.f64] .f64) (wa : Nat) : Exp [.f64] .f64 :=
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wP1E))
    (e2sFast64IR wa) slow

/-- The function an instance names, around the function `slow` (`p0`, with or without FMA). -/
def ef64sFn (slow : Fn1D) (wa : Nat) (name : String) : Fn1D :=
  ⟨name, ef64sIR slow.body wa⟩

theorem ef64sFn_run (slow : Fn1D) (wa : Nat) (name : String) (x : Binary64) :
    (ef64sFn slow wa name).run x = ef64sF slow.run (d64 wa) x := by
  unfold ef64sFn Fn1D.run Exp.eval ef64sIR e2sFast64IR ef64sF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Exp
