/-
The fast path of `mathri_hypot_cr` with FMA: the squares in any order, no table and no division.

    |x|, |y| < 2^499                        one comparison of words: no undeserved overflow flag
    x2 = x·x, y2 = y·y, r2 = x2 + y2        2^-900 ≤ r2 < 2^1000 (another)
    th = √r2
    e  = (small - (r2 - big)) + ((x² - x2) + (y² - y2))     big, small: the larger and smaller square
    w  = the bit-trick seed of `Mathri.Rsqrt.Seed`, r2·w² ∈ [0.932, 1.07]
    y0 = (w·k2)·(3 - (r2·w)·w)              k2 = (1 - 2^-17)/4: within 2^-9 below 1/(2√r2)
    d  = e - (th² - r2)
    lo = th + d·y0, hi = th + d·(y0·(1 + 119/65536))        one FMA each

`h = √(x² + y²)` lies between the exact values of `lo` and `hi`, or both and `h` round to `th`
(`Mathri.Hypot.F64.CR.FastNErr`); so `lo = hi` is `RN(h)`. Otherwise, and out of the range, the
program of `Mathri.Hypot.F64.CR.Fn` runs, called cold. `nCRg` is the model.
-/
module

public import Mathri.Hypot.F64.CR.Fast
public import Mathri.Rsqrt.F64.CR.Fast
public import Mathri.Rsqrt.F64.P43.Fn

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Rsqrt.F64 (fRange)
open Mathri.Rsqrt.F64.P43 (magicW)

/-- The word of `(1 - 2^-17)/4`. -/
def wK2 : Nat := 0x3fcffff000000000
/-- The word of `3`. -/
def wThree : Nat := 0x4008000000000000
/-- The word of `1 + 119/65536`. -/
def wC : Nat := 0x3ff0077000000000

/-- `r2 = RN(x2 + y2)`. -/
def nR (x y : Binary64) : Binary64 := x * x + y * y
/-- `th = RN(√r2)`. -/
def nTh (x y : Binary64) : Binary64 := ExecFloat.Binary.sqrt (nR x y)
/-- The larger square. -/
def nBig (x y : Binary64) : Binary64 := if x * x < y * y then y * y else x * x
/-- The smaller square. -/
def nSm (x y : Binary64) : Binary64 := if x * x < y * y then x * x else y * y
/-- `e`, the rest of `x² + y²` past `r2`. -/
def nE (x y : Binary64) : Binary64 :=
  (nSm x y - (nR x y - nBig x y)) +
    (ExecFloat.Binary.fma x x (-(x * x)) + ExecFloat.Binary.fma y y (-(y * y)))
/-- The seed `w ≈ 1/√r`. -/
def nW (r : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (magicW - (bits64 r >>> 1)).toNat
/-- `y0`, just below `1/(2√r)`. -/
def nY (r : Binary64) : Binary64 :=
  (nW r * d64 wK2) * ExecFloat.Binary.fma (-(r * nW r)) (nW r) (d64 wThree)
/-- `d = e - (th² - r2)`. -/
def nD (x y : Binary64) : Binary64 :=
  nE x y - ExecFloat.Binary.fma (nTh x y) (nTh x y) (-nR x y)
/-- `lo`, the result. -/
def nLo (x y : Binary64) : Binary64 := ExecFloat.Binary.fma (nD x y) (nY (nR x y)) (nTh x y)
/-- `hi`, to compare with. -/
def nHi (x y : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (nD x y) (nY (nR x y) * d64 wC) (nTh x y)

/-- The model, past the test of the arguments (`nGate`). -/
def nCR (x y : Binary64) : Binary64 :=
  if fRange (nR x y) then
    if bits64 (nLo x y) = bits64 (nHi x y) then nLo x y else hypotCR false x y
  else hypotCR false x y

/-- The words of `|x|` and `|y|` are below that of `2^499`, tested at once by the top bit. -/
def nGate (x y : Binary64) : Bool :=
  decide (((bits64 x &&& 0x7fffffffffffffff#64) + 0x20e0000000000000#64 |||
    (bits64 y &&& 0x7fffffffffffffff#64) + 0x20e0000000000000#64).toNat <
      (0x8000000000000000#64).toNat)

/-- The model of the program: no square is taken of a large number, an infinity or a NaN, which would
raise an undeserved flag. -/
def nCRg (x y : Binary64) : Binary64 := if nGate x y then nCR x y else hypotCR false x y

/-- One side of `nGate`. -/
def gateIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .u64 :=
  .iadd (.and (.bits64 x) (.word 0x7fffffffffffffff#64)) (.word 0x20e0000000000000#64)

/-- The lets of the kernel past the test of `r`, down to `d` and `y0`. -/
def nLetsIR {Γ : List Ty} {τ : Ty}
    (tail : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .bool :: .f64 :: .f64 :: .f64 :: .f64 ::
      .f64 :: .f64 :: Γ) τ) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) τ :=
  -- th: [th, r, y2, x2, y, x]
  .let_ "th" (.sqrt64 (v# 0))
  -- c: [c, th, r, y2, x2, y, x]
  (.note (.rem "e = x^2 + y^2 - r: Fast2Sum of the squares (larger first) plus their") <|
   .note (.rem "rounding errors from FMAs.") <|
   .let_ "c" (.lt64 (v# 3) (v# 2))
  -- big: [big, c, th, r, y2, x2, y, x]
  (.let_ "big" (.ite (v# 0) (v# 3) (v# 4))
  -- small: [small, big, c, th, r, y2, x2, y, x]
  (.let_ "small" (.ite (v# 1) (v# 5) (v# 4))
  -- e: [e, small, big, c, th, r, y2, x2, y, x]
  (.let_ "e" (.add64 (.sub64 (v# 0) (.sub64 (v# 4) (v# 1)))
    (.add64 (.fma64 (v# 8) (v# 8) (.neg64 (v# 6))) (.fma64 (v# 7) (v# 7) (.neg64 (v# 5)))))
  -- w: [w, e, small, big, c, th, r, y2, x2, y, x]
  (.note (.rem "y0 just below 1/(2 sqrt r) (within 2^-9): bit-trick seed w, one Newton") <|
   .note (.rem "step; d = e - (th^2 - r).") <|
   .let_ "w" (.ofBits64 (.isub (.word magicW) (.shr (.bits64 (v# 5)) 1)))
  -- y0: [y0, w, e, small, big, c, th, r, y2, x2, y, x]
  (.let_ "y0" (.mul64 (.mul64 (v# 0) (.f64 wK2))
    (.fma64 (.neg64 (.mul64 (v# 6) (v# 0))) (v# 0) (.f64 wThree)))
  -- d: [d, y0, w, e, small, big, c, th, r, y2, x2, y, x]
  (.let_ "d" (.sub64 (v# 2) (.fma64 (v# 6) (v# 6) (.neg64 (v# 7)))) tail)))))))

/-- The program past the test of the arguments. -/
def nBodyIR : Exp [.f64, .f64] .f64 :=
  -- [y, x]; x2: [x2, y, x]
  .note (.rem "hypot with FMA, |x|, |y| < 2^499: r = RN(x2 + y2), th = sqrt(r) and a") <|
  .note (.rem "correction, evaluated with a lower and an upper factor.") <|
  .let_ "x2" (.mul64 (v# 1) (v# 1))
  -- y2: [y2, x2, y, x]
  (.let_ "y2" (.mul64 (v# 1) (v# 1))
  -- r: [r, y2, x2, y, x]
  (.let_ "r" (.add64 (v# 1) (v# 0))
  (.note (.rem "Fast path for 2^-900 <= r < 2^1000 (one comparison of words).") <|
   .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word 0x07b0000000000000#64))
      (.word 0x76c0000000000000#64)) true)
    (nLetsIR
    -- lo: [lo, d, y0, w, e, small, big, c, th, r, y2, x2, y, x]
    (.note (.rem "lo = th + d*y0, hi = th + d*y0*(1 + 119/65536): the true") <|
     .note (.rem "root is between them, so if lo == hi it is the result; else the full program.") <|
     .let_ "lo" (.fma64 (v# 0) (v# 1) (v# 7))
      (.ite (.expect (.eq (.bits64 (v# 0))
          (.bits64 (.fma64 (v# 1) (.mul64 (v# 2) (.f64 wC)) (v# 8)))) true)
        (v# 0)
        (crSlowCall false (v# 13) (v# 12)))))
    (crSlowCall false (v# 4) (v# 3)))))

/-- The program. -/
def nFastIR : Exp [.f64, .f64] .f64 :=
  .note (.rem "One test on both words for |x|, |y| < 2^499, so that no square overflows.") <|
  .ite (.expect (.ult (.or (gateIR (v# 1)) (gateIR (v# 0))) (.word 0x8000000000000000#64)) true)
    nBodyIR (crSlowCall false (v# 1) (v# 0))

/-- The program. -/
def nFastFn : Fn2D := ⟨"mathri_hypot_cr", nFastIR⟩

private theorem nBody_eval (x y : Binary64) : nBodyIR.eval (.cons y (.cons x .nil)) = nCR x y := by
  unfold Exp.eval nBodyIR nLetsIR nCR
  simp only [Exp.evalP, Env.get, crSlowCall_eval, decide_eq_true_eq]
  rfl

private theorem gate_eval {n : Note} (b c : Exp [.f64, .f64] .f64) (x y : Binary64) :
    (Exp.note n (.ite (.expect (.ult (.or (gateIR (v# 1)) (gateIR (v# 0)))
      (.word 0x8000000000000000#64)) true) b c)).eval (.cons y (.cons x .nil)) =
      if nGate x y then b.eval (.cons y (.cons x .nil)) else c.eval (.cons y (.cons x .nil)) := rfl

private theorem slow_eval (x y : Binary64) :
    (crSlowCall false (v# 1) (v# 0) : Exp [.f64, .f64] .f64).eval (.cons y (.cons x .nil)) =
      hypotCR false x y := crSlowCall_eval false (v# 1) (v# 0) (.cons y (.cons x .nil))

private theorem nFastIR_eval (x y : Binary64) :
    nFastIR.eval (.cons y (.cons x .nil)) = nCRg x y := by
  unfold nFastIR nCRg
  rw [gate_eval, nBody_eval, slow_eval]

/-- **The program is its model.** -/
theorem nFastFn_run (x y : Binary64) : nFastFn.run x y = nCRg x y := by
  have e : nFastFn.body = nFastIR := rfl
  rw [Fn2D.run, e]
  exact nFastIR_eval x y

end Mathri.Hypot.F64
