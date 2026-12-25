/-
The kernel of `tanh` on its table without FMA (`Mathri.Sinh.tqGN`, `tqLN`) and its MathriIR: `Mathri.Sinh.tqKerIR`
with each `fma(a, b, c)` as `a·b + c`. `Mathri.Sinh.F64.NoFma.TanhKer` bounds its error.
-/
module

public import Mathri.Sinh.F64.CR.TanhQuickFn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `P`, `Q`, `h` and the quotient `g`, for `w = r²` and `v = T·|r|`. -/
def tqGN (w v : Binary64) : Binary64 :=
  let P := w * d64 tqW1 + d64 wOne64
  let Q := w * (w * d64 tqW2 + d64 tqW3) + d64 wOne64
  let h := w * (w * d64 tqW4 + d64 tqW5)
  (h - v * P) / (v * P + Q)

/-- The correction `l`. -/
def tqLN (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  let r := x - tqMid x
  let g := tqGN (r * r) (tqTabF T x 0#64 * a64Sgn r x)
  let z := tqTabF T x 2#64 * r
  z + (z * g + (r * tqTabF T x 3#64 + a64Sgn (tqTabF T x 1#64) x))

/-- The kernel, as `tqKerIR`. -/
def tqKerNIR (T : List (BitVec 64)) {τ : Ty} (k : Exp TqCtx τ) : Exp [.f64] τ :=
  -- i: [i, x]
  (.note (.rem "tanh x for |x| >= 1/16: row i of the interval of |x| (32 per octave)") <|
  .let_ "i" (.shl (.isub (.shr (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) 47)
      (.word 0x7f60#64)) 2)
  -- T, Tl, A, Al: [Al, A, Tl, T, i, x]
  (.note (.rem "tanh c = T + Tl and 1 - tanh^2 c = A + Al at the midpoint c of the interval") <|
  .let_ "T" (.ofBits64 (.table "" T (.trunc (.iadd (v# 0) (.word 0#64)))))
  (.let_ "Tl" (.ofBits64 (.table "" T (.trunc (.iadd (v# 1) (.word 1#64)))))
  (.let_ "A" (.ofBits64 (.table "" T (.trunc (.iadd (v# 2) (.word 2#64)))))
  (.let_ "Al" (.ofBits64 (.table "" T (.trunc (.iadd (v# 3) (.word 3#64)))))
  -- s: [s, Al, A, Tl, T, i, x]
  (.note (.rem "\nr = x - c, exact, |r| <= 1/32 (c: x with its low 47 bits set to 100...0)") <|
  .let_ "s" (.and (.bits64 (v# 5)) (.word wSgn64))
  -- r: [r, s, Al, A, Tl, T, i, x]
  (.let_ "r" (.sub64 (v# 6) (.ofBits64 (.or (.and (.bits64 (v# 6)) (.word 0xffff800000000000#64))
      (.word 0x0000400000000000#64))))
  -- w: [w, r, s, Al, A, Tl, T, i, x]
  (.note (.rem "tanh r ~ r P/Q; tanh(c + r) = T + A r (1 + g), g a small quotient") <|
  .let_ "w" (.mul64 (v# 0) (v# 0))
  -- vP: [vP, w, r, s, Al, A, Tl, T, i, x]
  (.let_ "vP" (.mul64 (.mul64 (v# 6) (tqSgnIR (v# 1) (v# 2)))
      (.add64 (.mul64 (v# 0) (.f64 tqW1)) (.f64 wOne64)))
  -- Q: [Q, vP, w, r, s, Al, A, Tl, T, i, x]
  (.let_ "Q" (.add64 (.mul64 (v# 1) (.add64 (.mul64 (v# 1) (.f64 tqW2)) (.f64 tqW3))) (.f64 wOne64))
  -- h: [h, Q, vP, w, r, s, Al, A, Tl, T, i, x]
  (.let_ "h" (.mul64 (v# 2) (.add64 (.mul64 (v# 2) (.f64 tqW4)) (.f64 tqW5)))
  -- g: [g, h, Q, vP, w, r, s, Al, A, Tl, T, i, x]
  (.let_ "g" (.div64 (.sub64 (v# 0) (v# 2)) (.add64 (v# 2) (v# 1)))
  -- z: [z, g, h, Q, vP, w, r, s, Al, A, Tl, T, i, x]
  (.let_ "z" (.mul64 (v# 8) (v# 5))
  -- l: [l, z, g, h, Q, vP, w, r, s, Al, A, Tl, T, i, x]
  (.note (.rem "l = correction to T: z (1 + g), z = A r, plus the low parts Al and Tl") <|
  .let_ "l" (.add64 (v# 0) (.add64 (.mul64 (v# 0) (v# 1))
      (.add64 (.mul64 (v# 6) (v# 8)) (tqSgnIR (v# 10) (v# 7)))))
  -- Ts: [Ts, l, z, g, h, Q, vP, w, r, s, Al, A, Tl, T, i, x]
  (.let_ "Ts" (tqSgnIR (v# 12) (v# 8))
    k)))))))))))))))

end Mathri.Sinh
