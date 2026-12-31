/-
The binary32 arcsine and arccosine on the square-root reduction, correctly rounded in every
rounding mode (`mathri_asinf_cr`, `mathri_acosf_cr` with and without FMA, docs/atanf.md "CellPoly"), as
MathriIR programs and their Lean models in the mode `m`. With `a = |x|` (exact in binary64):

    lo = a < 1/2
    wA = a·a  (exact),   wB = ma(a, -1/2, 1/2)  (exact for a ≥ 1/2),   w = lo ? wA : wB
    s = √wB,   u = lo ? a : s
    y = ma(u·(K·w), P(w), ma(K, u, C))

The correction P approximates (arcsin z − z)/z³ at w = z². With FMA, ma is fused and
P is the Estrin polynomial of Mathri.Atan.F64.P0.SqData. Without FMA, each ma uses a
separate multiplication and addition and P is a quotient of two quartics. K·w is exact.
`(K, C)` comes from the sign of
`x` and `lo`, so that `y ≈ K·arcsin u + C` is the function, with its sign, loaded from
4-entry tables at the index `2·hi + neg` (selects of constants would take the floating-point pipes):

    asinf:  lo: (±1, 0);  else (∓2, ±π/2)          arcsin a = π/2 - 2·arcsin √((1 - a)/2)
    acosf:  lo: (∓1, π/2);  x ≥ 1/2: (2, 0);  x ≤ -1/2: (-2, π)

The special inputs are those of `Mathri.Atan.F32.CR.CellPoly.ArcFn`:

    asinf: |x| < 2^-12 → rnd(x·(1 + 2^-26)),  ±1 → rnd(±RN(π/2)),  else outside [-1, 1] → NaN
    acosf: ±0 → rnd(RN(π/2)),  1 → +0,  -1 → rnd(RN(π)),  else outside [-1, 1] → NaN

and the exceptions `E` by a perfect hash (`Mathri.CellPoly.cpExc`). Every binary64 operation
rounds in the caller's mode, the final conversion included. The arms are selects (`?:` in C):
the kernel has no branch.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.ArcFn
public import Mathri.Atan.F32.CR.CellPoly.SqRatData

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats Mathri.Atan.F64.P0.SqData
open Mathri.F32 (wordOf)

/-- `±1/2`, `±1`, `±2`, `-RN(π/2)`. -/
def wAsqHalf : Nat := 0x3fe0000000000000
def wAsqMHalf : Nat := 0xbfe0000000000000
def wAsqOne : Nat := 0x3ff0000000000000
def wAsqMOne : Nat := 0xbff0000000000000
def wAsqTwo : Nat := 0x4000000000000000
def wAsqMTwo : Nat := 0xc000000000000000
def wAsqMPi2 : Nat := 0xbff921fb54442d18
def wAsqZero : Nat := 0

variable (nf : Bool)

/-- Separate multiply and add in the FMA-free program. -/
def asqMA (m : Mode) (x y z : Binary64) : Binary64 :=
  if nf then add64M m (mul64M m x y) z else fma64M m x y z

def asqMAIR {Γ : List Ty} (x y z : Exp Γ .f64) : Exp Γ .f64 :=
  if nf then .add64 (.mul64 x y) z else .fma64 x y z

section
variable (m : Mode)

/-- `P(w)` by Estrin's scheme, in the mode `m`. -/
def asqPolyM (w : Binary64) : Binary64 :=
  let w2 := mul64M m w w
  let w4 := mul64M m w2 w2
  let w8 := mul64M m w4 w4
  let p1 := fma64M m w (f64w wC2) (f64w wC1)
  let p3 := fma64M m w (f64w wC4) (f64w wC3)
  let p5 := fma64M m w (f64w wC6) (f64w wC5)
  let p7 := fma64M m w (f64w wC8) (f64w wC7)
  let p9 := fma64M m w (f64w wC10) (f64w wC9)
  let p11 := fma64M m w (f64w wC12) (f64w wC11)
  let q0 := fma64M m w2 p3 p1
  let q1 := fma64M m w2 p7 p5
  let q2 := fma64M m w2 p11 p9
  let r0 := fma64M m w4 q1 q0
  let r1 := fma64M m w4 (f64w wC13) q2
  let p := fma64M m w8 r1 r0
  fma64M m w p (f64w wC0)

/-- Below `1/2`, on the magnitude word `ax`. -/
def asqApprox (w : Binary64) : Binary64 :=
  if nf then SqRat.eval m w else asqPolyM m w

def asqLo (ax : BitVec 32) : Bool := decide (ax.toNat < (0x3f000000#32).toNat)

/-- The kernel on the magnitude word `ax` with the factor `K` and the term `C`:
`ma(u·(K·w), P(w), ma(K, u, C))`. -/
def asqKerM (K C : Binary64) (ax : BitVec 32) : Binary64 :=
  let a := extM m (ExecFloat.Binary.ofNatBits ax.toNat)
  let wA := mul64M m a a
  let wB := asqMA nf m a (f64w wAsqMHalf) (f64w wAsqHalf)
  let w := if asqLo ax = true then wA else wB
  let s := sqrt64M m wB
  let u := if asqLo ax = true then a else s
  asqMA nf m (mul64M m u (mul64M m K w)) (asqApprox nf m w) (asqMA nf m K u C)

end

/-- Nonnegative, on the word `ux`. -/
def asqPos (ux : BitVec 32) : Bool := decide (ux.toNat < (0x80000000#32).toNat)

/-- `K` of `asinf` on the word `ux`. -/
def asqAsinK (ux : BitVec 32) : Binary64 :=
  if asqLo (ux &&& 0x7fffffff#32) = true then
    (if asqPos ux = true then f64w wAsqOne else f64w wAsqMOne)
  else (if asqPos ux = true then f64w wAsqMTwo else f64w wAsqTwo)

/-- `C` of `asinf` on the word `ux`. -/
def asqAsinC (ux : BitVec 32) : Binary64 :=
  if asqLo (ux &&& 0x7fffffff#32) = true then f64w wAsqZero
  else (if asqPos ux = true then f64w wACPPi2 else f64w wAsqMPi2)

/-- `K` of `acosf` on the word `ux`. -/
def asqAcosK (ux : BitVec 32) : Binary64 :=
  if asqLo (ux &&& 0x7fffffff#32) = true then
    (if asqPos ux = true then f64w wAsqMOne else f64w wAsqOne)
  else (if asqPos ux = true then f64w wAsqTwo else f64w wAsqMTwo)

/-- `C` of `acosf` on the word `ux`. -/
def asqAcosC (ux : BitVec 32) : Binary64 :=
  if asqLo (ux &&& 0x7fffffff#32) = true then f64w wACPPi2
  else (if asqPos ux = true then f64w wAsqZero else f64w wArcPi)

/-- The kernel of `asinf` on the word `ux` of `x`. -/
def asqAsinKerM (m : Mode) (ux : BitVec 32) : Binary64 :=
  asqKerM nf m (asqAsinK ux) (asqAsinC ux) (ux &&& 0x7fffffff#32)

/-- The kernel of `acosf` on the word `ux` of `x`. -/
def asqAcosKerM (m : Mode) (ux : BitVec 32) : Binary64 :=
  asqKerM nf m (asqAcosK ux) (asqAcosC ux) (ux &&& 0x7fffffff#32)

/-- The model of `asinSqCIR` in the mode `m`. -/
def asinSqCF (m : Mode) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := wordOf x
  if (ux &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then
    rndM m (mul64M m (extM m x) (f64w wArcTiny))
  else if (ux &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat then
    cpExc m E ux (rndM m (asqAsinKerM nf m ux))
  else if (ux &&& 0x7fffffff#32) = 0x3f800000#32 then rndM m (acpSgn ux (f64w wACPPi2))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The model of `acosSqCIR` in the mode `m`. -/
def acosSqCF (m : Mode) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := wordOf x
  if (ux &&& 0x7fffffff#32) = 0#32 then rndM m (f64w wACPPi2)
  else if (ux &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat then
    cpExc m E ux (rndM m (asqAcosKerM nf m ux))
  else if ux = 0x3f800000#32 then ExecFloat.Binary.ofNatBits (0#32).toNat
  else if ux = 0xbf800000#32 then rndM m (f64w wArcPi)
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The programs -/

/-- `P(w)`, on `[w, …]`. -/
def asqPolyIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [w2, w]
  .note (.rem "P(w) by Estrin's scheme, where arcsin z = z + z^3*P(z^2) on [0, 1/2].") <|
  .let_ "w2" (.mul64 (v# 0) (v# 0))
  -- [w4, w2, w]
  (.let_ "w4" (.mul64 (v# 0) (v# 0))
  -- [w8, w4, w2, w]
  (.let_ "w8" (.mul64 (v# 0) (v# 0))
  -- [p1, w8, w4, w2, w]
  (.let_ "p1" (.fma64 (v# 3) (.f64 wC2) (.f64 wC1))
  -- [p3, p1, w8, w4, w2, w]
  (.let_ "p3" (.fma64 (v# 4) (.f64 wC4) (.f64 wC3))
  -- [p5, p3, p1, w8, w4, w2, w]
  (.let_ "p5" (.fma64 (v# 5) (.f64 wC6) (.f64 wC5))
  -- [p7, p5, p3, p1, w8, w4, w2, w]
  (.let_ "p7" (.fma64 (v# 6) (.f64 wC8) (.f64 wC7))
  -- [p9, p7, p5, p3, p1, w8, w4, w2, w]
  (.let_ "p9" (.fma64 (v# 7) (.f64 wC10) (.f64 wC9))
  -- [p11, p9, p7, p5, p3, p1, w8, w4, w2, w]
  (.let_ "p11" (.fma64 (v# 8) (.f64 wC12) (.f64 wC11))
  -- [q0, p11, p9, p7, p5, p3, p1, w8, w4, w2, w]
  (.let_ "q0" (.fma64 (v# 8) (v# 4) (v# 5))
  -- [q1, q0, p11, p9, p7, p5, p3, p1, w8, w4, w2, w]
  (.let_ "q1" (.fma64 (v# 9) (v# 3) (v# 4))
  -- [q2, q1, q0, p11, p9, p7, p5, p3, p1, w8, w4, w2, w]
  (.let_ "q2" (.fma64 (v# 10) (v# 2) (v# 3))
  -- [r0, q2, q1, q0, …, w8, w4, w2, w]
  (.let_ "r0" (.fma64 (v# 10) (v# 1) (v# 2))
  -- [r1, r0, q2, q1, q0, p11, p9, p7, p5, p3, p1, w8, w4, w2, w]
  (.let_ "r1" (.fma64 (v# 11) (.f64 wC13) (v# 1))
  -- [p, …]
  (.let_ "p" (.fma64 (v# 11) (v# 0) (v# 1))
  (.fma64 (v# 15) (v# 0) (.f64 wC0))))))))))))))))

/-- Two quartics by Horner, on [w, …]. -/
def asqRatIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "P(w) is approximated by N(w)/D(w), two quartics.") <|
  .let_ "n3" (.add64 (.f64 SqRat.n3) (.mul64 (v# 0) (.f64 SqRat.n4))) <|
  .let_ "n2" (.add64 (.f64 SqRat.n2) (.mul64 (v# 1) (v# 0))) <|
  .let_ "n1" (.add64 (.f64 SqRat.n1) (.mul64 (v# 2) (v# 0))) <|
  .let_ "n" (.add64 (.f64 SqRat.n0) (.mul64 (v# 3) (v# 0))) <|
  .let_ "d3" (.add64 (.f64 SqRat.d3) (.mul64 (v# 4) (.f64 SqRat.d4))) <|
  .let_ "d2" (.add64 (.f64 SqRat.d2) (.mul64 (v# 5) (v# 0))) <|
  .let_ "d1" (.add64 (.f64 SqRat.d1) (.mul64 (v# 6) (v# 0))) <|
  .let_ "d" (.add64 (.f64 SqRat.d0) (.mul64 (v# 7) (v# 0))) <|
  .div64 (v# 4) (v# 0)

def asqApproxIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  if nf then asqRatIR else asqPolyIR

/-- The kernel, on `[C, K, ax, …]`. -/
def asqKerIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  -- [lo, C, K, ax]
  .note (.rem "y = K*arcsin(u) + C. a < 1/2: w = a^2, u = a; else w = (1 - a)/2 (exact), u =
      sqrt(w).
      Both arms are computed and selected, so there is no branch.") <|
  .let_ "lo" (.ult (v# 2) (.word 0x3f000000#32))
  -- [a, lo, C, K, ax]
  (.let_ "a" (.ext (.ofBits (v# 3)))
  -- [wA, a, lo, C, K, ax]
  (.let_ "wA" (.mul64 (v# 0) (v# 0))
  -- [wB, wA, a, lo, C, K, ax]
  (.let_ "wB" (asqMAIR nf (v# 1) (.f64 wAsqMHalf) (.f64 wAsqHalf))
  -- [w, wB, wA, a, lo, C, K, ax]
  (.let_ "w" (.ite (v# 3) (v# 1) (v# 0))
  -- [s, w, wB, wA, a, lo, C, K, ax]
  (.let_ "s" (.sqrt64 (v# 1))
  -- [u, s, w, wB, wA, a, lo, C, K, ax]
  (.let_ "u" (.ite (v# 5) (v# 4) (v# 0))
  -- [p, u, s, w, wB, wA, a, lo, C, K, ax]
  (.note (.rem "y = u*K*w*P(w) + (K*u + C), with K*w exact.") <|
   .let_ "p" (.let_ "w" (v# 2) (asqApproxIR nf))
  (asqMAIR nf (.mul64 (v# 1) (.mul64 (v# 9) (v# 3))) (v# 0) (asqMAIR nf (v# 9) (v# 1) (v# 8))))))))))

/-- The tables of `K` and `C` by the index `2·hi + neg` (`asqIdxIR`): loads, not selects of
constants, which would take the floating-point pipes. -/
def asqAsinKT : List (BitVec 64) :=
  [.ofNat 64 wAsqOne, .ofNat 64 wAsqMOne, .ofNat 64 wAsqMTwo, .ofNat 64 wAsqTwo]
def asqAsinCT : List (BitVec 64) :=
  [.ofNat 64 wAsqZero, .ofNat 64 wAsqZero, .ofNat 64 wACPPi2, .ofNat 64 wAsqMPi2]
def asqAcosKT : List (BitVec 64) :=
  [.ofNat 64 wAsqMOne, .ofNat 64 wAsqOne, .ofNat 64 wAsqTwo, .ofNat 64 wAsqMTwo]
def asqAcosCT : List (BitVec 64) :=
  [.ofNat 64 wACPPi2, .ofNat 64 wACPPi2, .ofNat 64 wAsqZero, .ofNat 64 wArcPi]

/-- `K` and `C` from the tables `KT`, `CT` at the index of `[ax, ux, …]`, then the kernel. -/
def asqTabKerIR {Γ : List Ty} (KT CT : List (BitVec 64)) : Exp (.u32 :: .u32 :: Γ) .f64 :=
  -- [lo, ax, ux]
  .note (.rem "K and C by the range and the sign of x: loaded from tables at the index 2*(a >=
      1/2) + (x < 0), which is cheaper than selects of constants.") <|
  .let_ "lo" (.ult (v# 0) (.word 0x3f000000#32))
  -- [pos, lo, ax, ux]
  (.let_ "pos" (.ult (v# 2) (.word 0x80000000#32))
  -- [i, pos, lo, ax, ux]
  (.let_ "i" (.ite (v# 1) (.ite (v# 0) (.word 0#32) (.word 1#32))
    (.ite (v# 0) (.word 2#32) (.word 3#32)))
  -- [K, i, pos, lo, ax, ux]
  (.let_ "K" (.ofBits64 (.table "" KT (v# 0)))
  -- [C, K, i, pos, lo, ax, ux]
  (.let_ "C" (.ofBits64 (.table "" CT (v# 1)))
  (.let_ "ax" (v# 5) (.let_ "K" (v# 2) (.let_ "C" (v# 2) (asqKerIR nf))))))))

/-- `K` and `C` of `asinf` from `[ax, ux, …]`, then the kernel. -/
def asqAsinKerIR {Γ : List Ty} : Exp (.u32 :: .u32 :: Γ) .f64 := asqTabKerIR nf asqAsinKT asqAsinCT

/-- `K` and `C` of `acosf` from `[ax, ux, …]`, then the kernel. -/
def asqAcosKerIR {Γ : List Ty} : Exp (.u32 :: .u32 :: Γ) .f64 := asqTabKerIR nf asqAcosKT asqAcosCT

/-- The MathriIR of `asinf`. -/
def asinSqCIR (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "asinf, correctly rounded in every rounding mode: |x| < 2^-12 is x*(1 + 2^-26);
      |x| < 1 the kernel, with listed exceptions; +-1 gives +-pi/2; else NaN.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32))
    (.rnd (.mul64 (.ext (v# 1)) (.f64 wArcTiny)))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3f800000#32))
      (cpExcIR H E (.rnd (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) (asqAsinKerIR nf))))
      (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3f800000#32))
        (.rnd (acpSgnIR (.opq64 (.f64 wACPPi2))))
        (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))))

/-- The MathriIR of `acosf`. -/
def acosSqCIR (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "acosf, correctly rounded in every rounding mode: +-0 gives pi/2; |x| < 1 the
      kernel, with listed exceptions; 1 gives +0, -1 gives pi; else NaN.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
    (.rnd (.opq64 (.f64 wACPPi2)))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3f800000#32))
      (cpExcIR H E (.rnd (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) (asqAcosKerIR nf))))
      (.ite (.eq (v# 0) (.word 0x3f800000#32)) (.ofBits (.word 0#32))
        (.ite (.eq (v# 0) (.word 0xbf800000#32)) (.rnd (.opq64 (.f64 wArcPi)))
          (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))))))

/-- The program of `asinf`. -/
def asinSqCFn (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, asinSqCIR nf E H⟩

/-- The program of `acosf`. -/
def acosSqCFn (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, acosSqCIR nf E H⟩

end Mathri.Atan
