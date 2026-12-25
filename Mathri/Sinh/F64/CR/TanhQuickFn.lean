/-
The correctly rounded binary64 `tanh` in two stages, as a MathriIR program and its Lean model:

    if 1/16 ≤ |x| < 4                         one comparison of the word; excludes NaN, ±∞
      i = (bits(|x|) >> 47) - 0x7f60          one of the 32 intervals of an octave
      T, Tl, A, Al                            row i: tanh c = T + Tl, 1 - tanh² c = A + Al
      c = x with its low 47 bits 100…0        the midpoint, with the sign of x
      r = x - c                               exact;  ra = r·sign(x);  |r| ≤ 1/32
      w = r²;  P = fma(w, 2/21, 1);  Q = fma(w, fma(w, 1/105, 3/7), 1)
      h = w·fma(w, -1/105, -1/3)              P - Q;  tanh r ≈ r·P/Q
      v = T·ra;  g = fma(-v, P, h)/fma(v, P, Q)
      z = A·r;  l = fma(A, r, fma(z, g, fma(r, Al, Tl·sign(x))))
      Ts = T·sign(x);  y = Ts + l             the result
      d = (Ts - y) + l                        exact
      E = fma(|l|, 0x1.8p-53, 2^-100)
      if |y| - (|d| + E) = |y| then y else slow(x)
    else slow(x)

It is `tanh (c + r) = T + (1 - T²)·τ/(1 + T·τ)`, `τ = tanh r`, written as `A·r·(1 + g)`: only `g`,
below 1/30, sees the errors of the quotient. `slow` is a whole correctly rounded `tanh`, called cold.
-/
module

public import Mathri.Exp2.F64.CR.QuickFn
public import Mathri.F64.Word
public import Mathri.Sinh.F64.CR.TanhQuickTable

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 a64Sgn absW bits64 wSgn64 wOne64)

/-- The words of `1/16` and `4`. -/
def wQuickLoT : BitVec 64 := 0x3fb0000000000000#64
def wQuickHiT : BitVec 64 := 0x4010000000000000#64
/-- The word of 20, where the table ends. -/
def wWideHiT : BitVec 64 := 0x4034000000000000#64
/-- `2/21`, `1/105`, `3/7`, `-1/105` and `-1/3`. -/
def tqW1 : Nat := 0x3fb8618618618618
def tqW2 : Nat := 0x3f83813813813814
def tqW3 : Nat := 0x3fdb6db6db6db6db
def tqW4 : Nat := 0xbf83813813813814
def tqW5 : Nat := 0xbfd5555555555555
/-- `1.5·2^-53` and `2^-100`, the half width of the rounding test. -/
def tqWE : Nat := 0x3ca8000000000000
def tqWF : Nat := 0x39b0000000000000

/-! ## The Lean model -/

/-- The word `k` of the row of `x`. -/
def tqTabF (T : List (BitVec 64)) (x : Binary64) (k : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD
    ((((((absW x >>> 47) - 0x7f60#64) <<< 2) + k).setWidth 32).toNat % T.length) 0).toNat

/-- The midpoint of the interval of `x`, with its sign. -/
def tqMid (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits ((bits64 x &&& 0xffff800000000000#64) ||| 0x0000400000000000#64).toNat

/-- `P`, `Q`, `h` and the quotient `g`, for `w = r²` and `v = T·|r|`. -/
def tqGF (w v : Binary64) : Binary64 :=
  let P := ExecFloat.Binary.fma w (d64 tqW1) (d64 wOne64)
  let Q := ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (d64 tqW2) (d64 tqW3)) (d64 wOne64)
  let h := w * ExecFloat.Binary.fma w (d64 tqW4) (d64 tqW5)
  ExecFloat.Binary.fma (-v) P h / ExecFloat.Binary.fma v P Q

/-- The correction `l`. -/
def tqLF (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  let r := x - tqMid x
  let g := tqGF (r * r) (tqTabF T x 0#64 * a64Sgn r x)
  let A := tqTabF T x 2#64
  ExecFloat.Binary.fma A r (ExecFloat.Binary.fma (A * r) g
    (ExecFloat.Binary.fma r (tqTabF T x 3#64) (a64Sgn (tqTabF T x 1#64) x)))

/-- `|x|` through the word. -/
def tqAbs (x : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (absW x).toNat

/-- `RN(Ts + l)` when it passes the rounding test of half width `E`, else `z`. -/
def tqEndE (E Ts l z : Binary64) : Binary64 :=
  let y := Ts + l
  let d := (Ts - y) + l
  if bits64 (tqAbs y - (tqAbs d + E)) = bits64 (tqAbs y) then y else z

/-- The rounding test of the kernel below 4. -/
def tqEndF (Ts l z : Binary64) : Binary64 :=
  tqEndE (ExecFloat.Binary.fma (tqAbs l) (d64 tqWE) (d64 tqWF)) Ts l z

/-- The whole function. -/
def tqF (T : List (BitVec 64)) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  quickShellF wQuickLoT wQuickHiT
    (fun x => tqEndF (a64Sgn (tqTabF T x 0#64) x) (tqLF T x) (slow x)) slow

/-! ## The program -/

/-- `|y|`. -/
abbrev tqAbsIR {Γ : List Ty} (y : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.and (.bits64 y) (.word 0x7fffffffffffffff#64))

/-- `y` times the sign bit `s`. -/
abbrev tqSgnIR {Γ : List Ty} (y : Exp Γ .f64) (s : Exp Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.xor (.bits64 y) s)

/-- What the kernel leaves in scope: `[Ts, l, …, x]`. -/
abbrev TqCtx : List Ty := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .f64, .f64,
  .f64, .f64, .u64, .f64]

/-- The kernel on `x`, then `k`, which finds `Ts` and `l` in the variables 0 and 1 and `x` in the
variable 15. -/
def tqKerIR (T : List (BitVec 64)) {τ : Ty} (k : Exp TqCtx τ) : Exp [.f64] τ :=
  -- i: [i, x]
  (.note (.rem "tanh x for |x| >= 1/16: row i of the interval of |x| (32 per octave)") <|
  .let_ "i" (.shl (.isub (.shr (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) 47)
      (.word 0x7f60#64)) 2)
  -- T: [T, i, x]
  (.note (.rem "tanh c = T + Tl and 1 - tanh^2 c = A + Al at the midpoint c of the interval") <|
  .let_ "T" (.ofBits64 (.table "" T (.trunc (.iadd (v# 0) (.word 0#64)))))
  -- Tl: [Tl, T, i, x]
  (.let_ "Tl" (.ofBits64 (.table "" T (.trunc (.iadd (v# 1) (.word 1#64)))))
  -- A: [A, Tl, T, i, x]
  (.let_ "A" (.ofBits64 (.table "" T (.trunc (.iadd (v# 2) (.word 2#64)))))
  -- Al: [Al, A, Tl, T, i, x]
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
  -- v: [v, w, r, s, Al, A, Tl, T, i, x]
  (.let_ "v" (.mul64 (v# 6) (tqSgnIR (v# 1) (v# 2)))
  -- P: [P, v, w, r, s, Al, A, Tl, T, i, x]
  (.let_ "P" (.fma64 (v# 1) (.f64 tqW1) (.f64 wOne64))
  -- Q: [Q, P, v, w, r, s, Al, A, Tl, T, i, x]
  (.let_ "Q" (.fma64 (v# 2) (.fma64 (v# 2) (.f64 tqW2) (.f64 tqW3)) (.f64 wOne64))
  -- h: [h, Q, P, v, w, r, s, Al, A, Tl, T, i, x]
  (.let_ "h" (.mul64 (v# 3) (.fma64 (v# 3) (.f64 tqW4) (.f64 tqW5)))
  -- g: [g, h, Q, P, v, w, r, s, Al, A, Tl, T, i, x]
  (.let_ "g" (.div64 (.fma64 (.neg64 (v# 3)) (v# 2) (v# 0)) (.fma64 (v# 3) (v# 2) (v# 1)))
  -- l: [l, g, h, Q, P, v, w, r, s, Al, A, Tl, T, i, x]
  (.note (.rem "l = correction to T: A r (1 + g) plus the low parts Al and Tl") <|
  .let_ "l" (.fma64 (v# 9) (v# 6) (.fma64 (.mul64 (v# 9) (v# 6)) (v# 0)
      (.fma64 (v# 6) (v# 8) (tqSgnIR (v# 10) (v# 7)))))
  -- Ts: [Ts, l, g, h, Q, P, v, w, r, s, Al, A, Tl, T, i, x]
  (.let_ "Ts" (tqSgnIR (v# 12) (v# 8))
    k)))))))))))))))

/-- The program. -/
def tqFn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLoT wQuickHiT (tqKerIR T
    -- y: [y, Ts, l, …, x]
    (.let_ "y" (.add64 (v# 0) (v# 1))
    -- d: [d, y, Ts, l, …, x]
    (.note (.rem "rounding test: d = error of y (exact), E the error bound; else the slow path") <|
    .let_ "d" (.add64 (.sub64 (v# 1) (v# 0)) (v# 2))
    -- E: [E, d, y, Ts, l, …, x]
    (.let_ "E" (.fma64 (tqAbsIR (v# 3)) (.f64 tqWE) (.f64 tqWF))
    -- ay: [ay, E, d, y, Ts, l, …, x]
    (.let_ "ay" (tqAbsIR (v# 2))
      (.ite (.eq (.bits64 (.sub64 (v# 0) (.add64 (tqAbsIR (v# 2)) (v# 1)))) (.bits64 (v# 0)))
        (v# 3)
        (slow.cold slowName (v# 19))))))))
    (slow.cold slowName (v# 0))⟩

theorem tqFn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (tqFn T slow slowName name).run x = tqF T slow.run x := by
  unfold tqFn tqKerIR quickShellIR tqF quickShellF Fn1D.cold Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  rfl

end Mathri.Sinh
