/-
The tiny branch of the binary64 `atan2pi_in` as a MathriIR program (`a2pTinyInIR`), in the context
`[word(b), word(a), b, a, …]` of a tiny branch (`Mathri.Atan2.Tiny64Ctx`): the cold call
`atan2pi_in_tiny(a, b)`, which takes `a1 = a·2^64` for a subnormal `a` (`a` otherwise) and runs the
word program `w` on the words of `a1`, `b` and the flag `s` of the `2^64` (`a2pTinyW`, as in
`atan2pi_cr`), then the ends of the word as the binary64 powers' interval versions decode them
(`Mathri.F64.decLo64`, `Mathri.F64.decHi64`). With `pow`'s interval output (`gTOutIn`) the word is
`paOutIn`; this branch never fails.
-/
module

public import Mathri.Atanpi.F64.CR.Atan2TinyFn
public import Mathri.Atan2.F64.IN.Tiny
public import Mathri.F64.EndsW

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan2 (a2WordF Tiny64Ctx Tiny64InOK a2PairIR)

/-- The cold function on `[b, a]`: the word of the accurate tiny path. -/
def a2pTinyInBodyIR (w : Exp [.u64, .u64, .u64] .u64) : Exp [.f64, .f64] .u64 :=
  -- [sub, b, a]
  .let_ "sub" (.note (.rem "a1 = a*2^64 if a is subnormal; the word program gets that as a flag.")
      (.ult (.bits64 (v# 1)) (.word 0x0010000000000000#64)))
  -- [a1, sub, b, a]
  (.let_ "a1" (.ite (v# 0) (.mul64 (v# 2) (.f64 w2p64)) (v# 2))
  (.call (ps := [.u64, .u64, .u64]) (params := ["s", "wb", "wa"]) "atan2pi_in_tiny_word" .dontCare w
    (.tcons (.ite (v# 1) (.word 1#64) (.word 0#64)) (.tcons (.bits64 (v# 2))
      (.tcons (.bits64 (v# 0)) .tnil)))))

/-- **The tiny branch** of `atan2pi_in`, around the word program `w`: the ends of the word. -/
def a2pTinyInIR (w : Exp [.u64, .u64, .u64] .u64) {Γ : List Ty} :
    Exp (Tiny64Ctx Γ) (.tup [.f64, .f64]) :=
  -- [m, …]
  .let_ "m"
    (.note (.rem "Tiny quotient: m is the interval word of the accurate tiny path (cold).")
      (.call (ps := [.f64, .f64]) (params := ["a", "b"]) "atan2pi_in_tiny" .cold (a2pTinyInBodyIR w)
        (.tcons (v# 3) (.tcons (v# 2) .tnil))))
  -- [lo, m, …]
  (.let_ "lo"
      (.note (.rem "Ends: lo = |m| capped at the largest double, hi = lo + 1 - sign bit of m.") <|
      .ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0x7fefffffffffffff#64))
      (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0x7fefffffffffffff#64))
    (a2PairIR (.ofBits64 (v# 0)) (.ofBits64 (.isub (.iadd (v# 0) (.word 1#64)) (.shr (v# 1) 63)))))

/-- **The tiny branch of `atan2pi_in`**: the ends of the word. -/
def a2pTinyIn (wF : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) (a b : Binary64) :
    Binary64 × Binary64 :=
  (ofW64 (decLo64 (a2pTinyW wF a b)), ofW64 (decHi64 (a2pTinyW wF a b)))

theorem a2pTinyInIR_ok (pool : Nat → Binary32) (w : Exp [.u64, .u64, .u64] .u64) :
    Tiny64InOK pool (a2pTinyInIR w) (a2pTinyIn (a2WordF pool w)) := by
  intro Γ' a b ρ
  rfl

end Mathri.Atanpi
