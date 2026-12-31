/-
The programs of `mathri_erfinv_p2` and `mathri_erfcinv_p2` (`Mathri.Special.Erfinv.F64.P2.Inst`), in the
caller's mode: the kernels of `Mathri.Special.Erfinv.F64.Fn` with a second word where the error is
largest, the logarithm of the tail (the pair of the FMA-free `log` of every mode) and the last product
of the center. No FMA.
-/
module

public import Mathri.Special.Erfinv.F64.Fn
public import Mathri.Special.Erfinv.F64.Data
public import Mathri.Log.F64.CR.NoFma.Ker
public import Mathri.Log.F64.CR.NoFma.Data
public import Mathri.Log.F64.CR.FastData
public import Mathri.Log.F64.AnyMode.NoFma.Fn

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv FloatLib.Floats
open Mathri.Exp10m1 (hornerIR)

/-- The log's tables and polynomial, and its constants without FMA. -/
abbrev P := Mathri.Log.F64.CR.FastData.P
abbrev N := Mathri.Log.F64.CR.NoFma.Data.N

/-- `erf⁻¹ t`, `2^-27 ≤ |t| ≤ 1/2`: `t·Z₀` with the heads of both apart. -/
def cenWBody (Z : List ℕ) : Exp [.f64] .f64 :=
  .let_ "w" (.sub64 (.mul64 (v# 0) (v# 0)) (.f64 0x3fc0000000000000)) <|
  .let_ "p" (hornerIR (v# 0) (Z.drop 1)) <|
  .let_ "th" (Mathri.Log.LFN.hi27IR (v# 2)) <|
  -- [th, p, w, t]
  .let_ "z" (.f64 (Z.getD 0 0 / 2 ^ 27 * 2 ^ 27)) <|
  -- [z, th, p, w, t]
  .add64 (.mul64 (v# 1) (v# 0))
    (.add64 (.mul64 (.sub64 (v# 4) (v# 1)) (v# 0))
      (.add64 (.mul64 (v# 4) (.sub64 (.f64 (Z.getD 0 0)) (v# 0)))
        (.mul64 (v# 4) (.mul64 (v# 3) (v# 2)))))

def cenWIR (Z : List ℕ) {Γ : List Ty} (t : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) "erfinv_center_dd" .dontCare (cenWBody Z) (.tcons t .tnil)

/-- `erfc⁻¹ u` from `h + l ~ log u`. -/
def tailEndIR (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [l, h]
  .let_ "t" (.add64 (v# 1) (v# 0)) <|
  .let_ "sl" (.neg64 (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))) <|
  .let_ "s" (.neg64 (v# 1)) <|
  -- [s, sl, t, l, h]
  .let_ "r" (.shl (.isub (.trunc (.shr (.bits64 (v# 0)) 49)) (.word 8176#32)) 4) <|
  -- [r, s, sl, t, l, h]
  .let_ "v" (.add64 (.sub64 (.mul64 (v# 1) (tabE T (v# 0) 0)) (tabE T (v# 0) 1))
    (.mul64 (v# 2) (tabE T (v# 0) 0))) <|
  .add64 (tabE T (v# 1) 2) (.mul64 (v# 0)
    (hornerT (v# 0) ((List.range 12).map fun k => tabE T (v# 1) (k + 3))))

/-- `erfc⁻¹ u`, `u` positive and normal, at most `1/2`. -/
def tailWBody (T : List (BitVec 64)) : Exp [.f64] .f64 :=
  Mathri.Log.LFN.lfCoreNIR true P N (.let_ "h" (v# 2) (.let_ "l" (v# 1) (tailEndIR T)))

def tailWIR (T : List (BitVec 64)) {Γ : List Ty} (u : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) "erfinv_tail_dd" .dontCare (tailWBody T) (.tcons u .tnil)

/-- Correct the pair for a subnormal input before the common inverse. -/
def unshiftIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64,.f64]) :=
  .let_ "C" (.mul64 (.f64 Mathri.Log.lnaW52) (.f64 P.wCH)) <|
  .let_ "H" (.sub64 (v# 3) (v# 0)) <|
  .tcons (v# 0) (.tcons (.add64 (.sub64 (.sub64 (v# 4) (v# 0)) (v# 1))
    (.sub64 (v# 2) (.mul64 (.f64 Mathri.Log.lnaW52) (.f64 P.wCL)))) .tnil)

/-- One logarithm and one table evaluation for a mix of normal and subnormal arguments. -/
def tailAllBody (T : List (BitVec 64)) : Exp [.f64] .f64 :=
  .let_ "sub" (.ult (.bits64 (v# 0)) (.word 0x0010000000000000#64)) <|
  .let_ "xp" (.ite (v# 0) (.mul64 (v# 1) (.f64 Mathri.Log2.w2p52)) (v# 1)) <|
  Mathri.Log.LFN.lfCoreNIR true P N <|
    .unpack (names := ["lh","ll"])
      (.ite (v# 17) unshiftIR (.tcons (v# 2) (.tcons (v# 0) .tnil)))
      (tailEndIR T)

def tailAllIR (T : List (BitVec 64)) {Γ : List Ty} (u : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) "erfinv_tail_any" .dontCare (tailAllBody T) (.tcons u .tnil)


/-- The word next to `√π/2`, and of `2^-27`. -/
def wHalfPi : Nat := 0x3fec5bf891b4ef6b
def wTiny : BitVec 64 := 0x3e40000000000000#64

/-- `erfinv`, in `[a, x]`. -/
def erfinvWBody (T : List (BitVec 64)) (Z : List ℕ) : Exp [.f64] .f64 :=
  .let_ "a" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word wTiny)) (.mul64 (v# 1) (.f64 wHalfPi)) <|
  .ite (.ult (v# 0) (.word 0x3fe0000000000000#64)) (cenWIR Z (v# 1)) <|
  .ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ofBits64 (.xor (.bits64 (tailWIR T (.sub64 (.f64 wOne64) (.ofBits64 (v# 0)))))
      (.and (.bits64 (v# 1)) (.word wSgn64)))) <|
  .ite (.eq (v# 0) (.word 0x3ff0000000000000#64))
    (.flag .divByZero (.sub64 (.f64 wOne64) (.ofBits64 (v# 0)))
      (.ofBits64 (.xor (.word 0x7ff0000000000000#64) (.and (.bits64 (v# 1)) (.word wSgn64)))))
    (nanIR (v# 1))

def anyInv : Fn1D := ⟨"mathri_erfinv_p2_any", erfinvWBody F64.Data.T F64.Data.Z⟩

/-- `erfc⁻¹`, on `[w, x]`. -/
def erfcinvWBody (T : List (BitVec 64)) (Z : List ℕ) : Exp [.f64] .f64 :=
  invIR 0x3fe0000000000000 0x3ff8000000000000 0x4000000000000000 0x7ff0000000000000
    0xfff0000000000000
    (tailAllIR T (v# 1))
    (.ite (.eq (v# 0) (.word 0x3ff0000000000000#64)) (.f64 0)
      (cenWIR Z (.sub64 (.f64 wOne64) (v# 1))))
    (.neg64 (tailAllIR T (.sub64 (.f64 0x4000000000000000) (v# 1))))

def anyCinv : Fn1D := ⟨"mathri_erfcinv_p2_any", erfcinvWBody F64.Data.T F64.Data.Z⟩

end Mathri.Special.Erfinv.F64.AnyMode
