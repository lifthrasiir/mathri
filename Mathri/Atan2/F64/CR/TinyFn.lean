/-
The tiny branch of the correctly rounded binary64 `atan2` (`Mathri.Atan2.a2TinyCR`) as a MathriIR
program, in the context `[word(b), word(a), b, a, …]` of a tiny branch (`Mathri.Atan2.Tiny64Ctx`).
Each guard of the tie test (`Mathri.Atan2.a2Tie`) returns `RN(a/b)` when it fails, so the
program is a chain of selections over the predecessor's word.
-/
module

public import Mathri.Atan2.F64.CR.Tiny
public import Mathri.Atan2.F64.Fn

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `wExp` on words. -/
def wExpIR {Γ : List Ty} (w : Exp Γ .u64) : Exp Γ .u64 :=
  .ite (.ult (.shr w 52) (.word 1#64)) (.word 1#64) (.shr w 52)

/-- **The tiny branch**: `RN(a/b)`, or its predecessor at a subnormal tie; underflow (`Flag`) when
`RN(a/b)` is subnormal, where the quotient may be exact but `atan2` is not. -/
def a2TinyIR {Γ : List Ty} : Exp (Tiny64Ctx Γ) .f64 :=
  -- [q, bw, aw, b, a]
  .let_ (.div64 (v# 3) (v# 2))
  -- [k, q, bw, aw, b, a]
  (.flag .underflow (v# 0) (.let_ (.and (.bits64 (v# 0)) (.word mask63))
  (.ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0x10000000000000#64))
    -- [aw', k, q, bw, aw, …]
    (.let_ (.and (v# 3) (.word mask63))
    -- [bw', aw', k, q, …]
    (.let_ (.and (v# 3) (.word mask63))
    -- [eA, bw', aw', k, q, …]
    (.let_ (wExpIR (v# 1))
    -- [eB, eA, bw', aw', k, q, …]
    (.let_ (wExpIR (v# 1))
    -- [s, eB, eA, bw', aw', k, q, …]
    (.let_ (.isub (.iadd (v# 1) (.word 1075#64)) (v# 0))
    (.ite (.ult (v# 0) (.word 53#64))
      -- [ma, s, eB, eA, bw', aw', k, q, …]
      (.let_ (.isub (v# 4) (.shl (.isub (v# 2) (.word 1#64)) 52))
      -- [mb, ma, s, eB, eA, bw', aw', k, q, …]
      (.let_ (.isub (v# 4) (.shl (.isub (v# 2) (.word 1#64)) 52))
      -- [c, mb, ma, s, eB, eA, bw', aw', k, q, …]
      (.let_ (.isub (.shl (v# 7) 1) (.word 1#64))
      (.ite (.eq (.shlv (v# 2) (v# 3)) (.imul (v# 0) (v# 1)))
        -- [p, c, mb, ma, s, …]
        (.let_ (.mul64 (.cvt64 (v# 0)) (.cvt64 (v# 1)))
        -- [r, p, c, mb, ma, s, eB, eA, bw', aw', k, q, …]
        (.let_ (.mul64 (.cvt64 (v# 3)) (.ofBits64 (.shl (.iadd (v# 4) (.word 1023#64)) 52)))
        (.ite (.lt64 (v# 1) (v# 0)) (v# 11)
          (.ite (.lt64 (v# 0) (v# 1)) (v# 11)
            (.ofBits64 (.isub (v# 10) (.word 1#64)))))))
        (v# 9)))))
      (v# 6)))))))
    (v# 1))))

theorem a2TinyIR_ok (pool : Nat → Binary32) : Tiny64OK pool a2TinyIR a2TinyCR := by
  intro Γ' a b ρ
  simp only [a2TinyIR, wExpIR, Exp.evalP, Env.get, decide_eq_true_eq]
  unfold a2TinyCR a2Tie wMan wExp cvt64F
  dsimp only
  split_ifs <;> first | rfl | simp_all

end Mathri.Atan2
