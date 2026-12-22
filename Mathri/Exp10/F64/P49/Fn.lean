/-
The binary64 `exp10_p49` as a MathriIR program, and its Lean model: Schraudolph's trick
(`Mathri.Exp2.F64.P49.Fn`) with the multiplier `2^16·log2 10`, the word `0x410a934f0979a371`.

    if (bits(x) & 0x7fffffffffffffff) < 0x4073000000000000     -- |x| < 304, also excludes NaN, ±∞
      s = x·A + 1.5·2^52               the word of s ends in k = round(A·x)
      y = ofBits((bits(s) << 36) + 0x3fef500000000000)
    else
      the faithful `exp10_p0` (`Mathri.Exp10.e10F64`), or its FMA-free variant, on the same `x`

The fast path is within `1/16` of `10^x`, relatively: within `2^49` ulp. The fast path has no FMA; the program without FMA differs only in its slow path.
-/
module

public import Mathri.Exp10.F64.P1.Fn
public import Mathri.Exp2.F64.P49.Fn

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 f64w wOne64 bits64)

/-- `A = RN(2^16·log2 10)`. -/
def wSchAT : Nat := 0x410a934f0979a371

/-! ## The Lean model -/

/-- The whole function: the fast path below `304` in magnitude, the function `slow` (`p0`)
otherwise. -/
def e10sF (slow : Binary64 → Binary64) (a : Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wP1T.toNat
  then e2sFast64 a x
  else slow x

/-! ## The program -/

/-- The whole program, around the program `slow` of the other inputs. -/
def e10sIR (slow : Exp [.f64] .f64) (wa : Nat) : Exp [.f64] .f64 :=
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wP1T))
    (e2sFast64IR wa) slow

/-- The function an instance names, around the function `slow` (`p0`, with or without FMA). -/
def e10sFn (slow : Fn1D) (wa : Nat) (name : String) : Fn1D :=
  ⟨name, e10sIR slow.body wa⟩

theorem e10sFn_run (slow : Fn1D) (wa : Nat) (name : String) (x : Binary64) :
    (e10sFn slow wa name).run x = e10sF slow.run (d64 wa) x := by
  unfold e10sFn Fn1D.run Exp.eval e10sIR e2sFast64IR e10sF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Exp10
