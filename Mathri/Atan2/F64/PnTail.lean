/-
The tail of the binary64 `atan2` pN programs (`Mathri.Atan2.a2TailPn`), around a polynomial
evaluation `pe` of the binary64 `atan` pN programs (`Mathri.Atan.AtanPolyOK`), on `A`, `B` of the
general case (`B ∈ [1/2, 1)`, `A ≤ B`), one path with selects:

    q = RN(A/B), ku = ±q, (ch, cl) = 0, π/2 or π     by x > 0 and inv
    r = the tail `Mathri.Atan.pnTail` on (RN(ku·ku), ku, ch, cl) ≈ ch + cl + ku + ku·w·P(w)
    x > 0, |y| ≤ |x|, q < 2^-27  →  q
    otherwise                    →  r
-/
module

public import Mathri.Atan2.F64.Fn
public import Mathri.Atan.F64.PnTail

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (pnTail pnTailIR pnTailIR_eval wPI2h wPI2l wPIh wPIl)

/-- `2^-27`, below which the first case returns `q`. -/
def wPn27 : Nat := 0x3e40000000000000

/-- The tail on `A`, `B`, by `x > 0` and `inv`. -/
def a2TailPn (pe : Binary64 → Binary64) (A B : Binary64) (xpos inv : Bool) : Binary64 :=
  let q := A / B
  let nq := -q
  let ku := if xpos then (if inv then nq else q) else (if inv then q else nq)
  let ch := if xpos then (if inv then d64 wPI2h else d64 wZero64)
    else (if inv then d64 wPI2h else d64 wPIh)
  let cl := if xpos then (if inv then d64 wPI2l else d64 wZero64)
    else (if inv then d64 wPI2l else d64 wPIl)
  let r := pnTail pe (ku * ku) ku ch cl
  if xpos then (if inv then r else (if q < d64 wPn27 then q else r)) else r

/-- The tail, in the context `[A, B, xpos, inv, |y|, x, …]`; the tail of `atan` a call `name`, the
polynomial a call `pname`. -/
def a2TailPnIR (name pname : String) (pB : Exp [.f64] .f64) {Γ : List Ty} :
    Exp (Tail64Ctx Γ) .f64 :=
  -- [q, A, B, xpos, inv, …]
  .let_ "q" (.note
      (.rem "atan2 = ch + cl +- atan(A/B): q = A/B, the sign and constant by x > 0 and inv.")
      (.div64 (v# 0) (v# 1)))
  -- [nq, q, A, B, xpos, inv, …]
  (.let_ "nq" (.neg64 (v# 0))
  -- [ku, nq, q, A, B, xpos, inv, …]
  (.let_ "ku" (.ite (v# 4) (.ite (v# 5) (v# 0) (v# 1)) (.ite (v# 5) (v# 1) (v# 0)))
  -- [ch, ku, nq, q, A, B, xpos, inv, …]
  (.let_ "ch" (.ite (v# 5) (.ite (v# 6) (.f64 wPI2h) (.f64 wZero64))
    (.ite (v# 6) (.f64 wPI2h) (.f64 wPIh)))
  -- [cl, ch, ku, nq, q, A, B, xpos, inv, …]
  (.let_ "cl" (.ite (v# 6) (.ite (v# 7) (.f64 wPI2l) (.f64 wZero64))
    (.ite (v# 7) (.f64 wPI2l) (.f64 wPIl)))
  -- [r, cl, ch, ku, nq, q, A, B, xpos, inv, …]
  (.let_ "r" (.note (.rem "r ~ ch + cl + ku + ku*w*P(w), w = ku^2")
    (pnTailIR name pname pB (.mul64 (v# 2) (v# 2)) (v# 2) (v# 1) (v# 0)))
  -- [t, r, cl, ch, ku, nq, q, A, B, xpos, inv, …]
  (.let_ "t" (.note (.rem "For x > 0, |y| <= |x| and q < 2^-27 return q itself.")
      (.ite (.lt64 (v# 5) (.f64 wPn27)) (v# 5) (v# 0)))
    (.ite (v# 9) (.ite (v# 10) (v# 1) (v# 0)) (v# 1))))))))

set_option maxRecDepth 20000 in
theorem a2TailPn_ok {name pname : String} {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w)
    (pool : Nat → Binary32) : Tail64OK pool (a2TailPnIR name pname pB) (a2TailPn pe) := by
  intro Γ' a b xp iv yv xv ρ
  simp only [a2TailPnIR, a2TailPn, Exp.evalP, Env.get, pnTailIR_eval pool (hp pool)]
  cases xp <;> cases iv <;> rfl

end Mathri.Atan2
