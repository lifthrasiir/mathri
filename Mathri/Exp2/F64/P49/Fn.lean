/-
The binary64 `exp2_p49` as a MathriIR program, and its Lean model: Schraudolph's trick.

    if (bits(x) & 0x7fffffffffffffff) < 0x408fa00000000000     -- |x| < 1012, also excludes NaN, ±∞
      s = x·2^16 + 1.5·2^52            the word of s ends in k = round(2^16·x)
      y = ofBits((bits(s) << 36) + 0x3fef500000000000)       -- 2^(k/2^16 - 11/256) as 1 + φ
    else
      the faithful `exp2_p0` (`Mathri.Exp2.e64F`), or its FMA-free variant, on the same `x`

The product by `2^16` is exact, so the fast path has no FMA, and the program without FMA differs
only in its slow path. The fast path is
within `1/16` of `2^x`, relatively (`Mathri.Exp2.e2sWord64_spec`): within `2^49` ulp.
-/
module

public import Mathri.Exp2.F64.P1.Fn
public import Mathri.Exp2.F64.SchWord
public import Mathri.Exp2.F64.SchRed

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64 f64w wOne64 bits64)

/-- `2^16`, the multiplier of `exp2`. -/
def wSchA2 : Nat := 0x40f0000000000000

/-! ## The Lean model -/

/-- The fast path with the multiplier `a`: `ofBits((bits(x·a + 1.5·2^52) << 36) + C)`. -/
def e2sFast64 (a : Binary64) (x : Binary64) : Binary64 :=
  e2sWord64 (x * a + d64 wSchS)

/-- The whole function: the fast path below `1012` in magnitude, the function `slow` (`p0`)
otherwise. -/
def e64sF (slow : Binary64 → Binary64) (a : Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wP1.toNat
  then e2sFast64 a x
  else slow x

/-! ## The program -/

/-- The fast path on `x` (variable 0), with the multiplier word `wa`. -/
def e2sFast64IR (wa : Nat) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .ofBits64 (.iadd (.shl (.bits64 (.add64 (.mul64 (v# 0) (.f64 wa)) (.f64 wSchS))) 36)
    (.word wSchC64))

/-- The whole program, around the program `slow` of the other inputs. -/
def e64sIR (slow : Exp [.f64] .f64) (wa : Nat) : Exp [.f64] .f64 :=
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wP1))
    (e2sFast64IR wa) slow

/-- The function an instance names, around the function `slow` (`p0`, with or without FMA). -/
def e64sFn (slow : Fn1D) (wa : Nat) (name : String) : Fn1D :=
  ⟨name, e64sIR slow.body wa⟩

theorem e64sFn_run (slow : Fn1D) (wa : Nat) (name : String) (x : Binary64) :
    (e64sFn slow wa name).run x = e64sF slow.run (d64 wa) x := by
  unfold e64sFn Fn1D.run Exp.eval e64sIR e2sFast64IR e64sF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Exp2
