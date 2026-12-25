/-
The tiny branch of the binary64 `atan2pi_p0` (`a2pTiny`), on `x > 0`, `|y| ≤ |x|` and
`Q = a/b ≤ 2^-55` (`a`, `b` the smaller and the larger of `|y|`, `|x|`, prescaled, `b ≥ 2^-967`),
where `atan2pi(y, x)` is `arctan(Q)/π ≤ 2^-56.6`, subnormal or below the least subnormal for small
`Q`. It is cold, and exact up to two roundings:

    a1 = a·2^64 if a is subnormal, a otherwise           exact, normal
    A  = a1 with the exponent of 1/4, B = b with that of 1/2     A ∈ [1/4, 1/2), B ∈ [1/2, 1)
    q  = A/B as a double-double (Mathri.Atan.a64DivS)
    z  = RN((q·(1/π)) as a double-double, Mathri.Atanpi.ap64MulS)     ≈ (A/B)/π
    f  = E(a1) - E(b) + 2098 (2034 after the 2^64)       the exponent field of 2^(e + 1074), where
                                                          Q = (A/B)·2^e, 1 ≤ f ≤ 2043
    r  = (z·2^(e+1074))·2^-1074                          exact, then one rounding: RN(z·2^e)

`r` raises underflow (`Flag`) when it is subnormal, where the product may be exact.
-/
module

public import Mathri.Atanpi.F64.MulS
public import Mathri.Atan2.F64.Fn

@[expose] public section

namespace Mathri.Atanpi

open Mathri.Atan Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan2 (a2Norm a2NormIR Tiny64Ctx Tiny64OK)

/-- `2^64`. -/
def w2p64 : Nat := 0x43f0000000000000

/-- The exponent field of `2^(e + 1074)`: `E(a1) - E(b) + 2098`, less `64` after the `2^64`. -/
def a2pField (sub : Bool) (w1 wb : BitVec 64) : BitVec 64 :=
  (w1 >>> 52) + (if sub then 2034#64 else 2098#64) - (wb >>> 52)

/-- The model of the tiny branch on `a`, `b`. -/
def a2pTiny (fm : Bool) (a b : Binary64) : Binary64 :=
  let sub := decide ((bits64 a).toNat < (0x0010000000000000#64).toNat)
  let a1 := if sub then a * d64 w2p64 else a
  let A := a2Norm (bits64 a1) (bits64 a1 + 0x0010000000000000#64)
  let B := a2Norm (bits64 b) (bits64 b)
  let q := a64DivS fm A (d64 wZero64) B
  let z := a64Sum (ap64MulS fm (q.1, q.2))
  (z * d64 (a2pField sub (bits64 a1) (bits64 b) <<< 52).toNat) * d64 1

/-- The tiny branch, in a context `[word(b), word(a), b, a, …]`. -/
def a2pTinyIR (fm : Bool) {Γ : List Ty} : Exp (Tiny64Ctx Γ) .f64 :=
  -- [sub, wb, wa, b, a]
  .let_ "sub" (.note (.rem "Tiny ratio: atan2(y, x)/pi ~ (a/b)/pi, computed with scaled operands.")
      (.ult (v# 1) (.word 0x0010000000000000#64)))
  -- [a1, sub, wb, wa, b, a]
  (.let_ "a1" (.ite (v# 0) (.mul64 (v# 4) (.f64 w2p64)) (v# 4))
  -- [w1, a1, sub, wb, …]
  (.let_ "w1" (.bits64 (v# 0))
  -- [A, w1, a1, sub, wb, …]
  (.let_ "A" (.note (.rem "a1: a, scaled by 2^64 if subnormal. A in [1/4, 1/2), B in [1/2, 1).")
    (a2NormIR (v# 0) (.iadd (v# 0) (.word 0x0010000000000000#64))))
  -- [B, A, w1, a1, sub, wb, …]
  (.let_ "B" (a2NormIR (v# 4) (v# 4))
  -- [z, B, A, w1, a1, sub, wb, …]
  (.let_ "z" (a64SumIR (ap64MulSIR fm (a64DivSIR fm (v# 1) (.f64 wZero64) (v# 0))))
  -- [f, z, …]
  (.let_ "f" (.note (.rem "z ~ (A/B)/pi. f: exponent field of 2^(e + 1074), where a/b = (A/B)*2^e.")
    (.isub (.iadd (.shr (v# 3) 52) (.ite (v# 5) (.word 2034#64) (.word 2098#64)))
      (.shr (v# 6) 52)))
  -- [r, f, z, …]
  (.let_ "r" (.note (.rem "z*2^(e + 1074) exactly, then times 2^-1074: a single rounding.")
    (.mul64 (.mul64 (v# 1) (.ofBits64 (.shl (v# 0) 52))) (.f64 1)))
  (.flag .underflow (v# 0) (v# 0)))))))))

theorem a2pTinyIR_ok (fm : Bool) :
    Tiny64OK (fun w => ExecFloat.Binary.ofNatBits w) (a2pTinyIR fm) (a2pTiny fm) := by
  intro Γ' a b ρ
  unfold a2pTinyIR
  rw [a64let_eval, a64let_eval, a64let_eval, a64let_eval, a64let_eval, a64let_eval,
    a64SumIR_eval _ _ _ (ap64MulSIR_eval _ fm _ _ (a64DivSIR_eval _ _ _ _ _))]
  rfl

end Mathri.Atanpi
