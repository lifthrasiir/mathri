/-
The kernel of the FMA-free SPMD programs of `sinf` and `cosf`, in binary64 without FMA and without
tables, in any rounding mode `m`: the polynomials of the FMA-free `mathri_tanf_p0`
(`Mathri.Tan.nfS`, `nfC`: `s ≈ sin(π·y/128)`, `c ≈ cos(π·y/128)` with `y = j + t`), then the
quadrant chosen on the words. With `i' = i + 32`:

    r = bit 6 of i' ? c : s;   negated when bit 7 of i' is set

so that `r ≈ sin x` when `x·128/π ≈ K + t` and `i ≡ K mod 256` (`nsKM`). At the index `i + 64` it
is `sin(x + π/2) = cos x` (`ncKIR`).
-/
module

public import Mathri.Tan.F32.P0.NoFma.Kernel

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Tan

/-- The mask of the odd quadrants: all ones when bit 6 of `i + 32` is set, zero otherwise. -/
def nsMask (i : BitVec 32) : BitVec 64 := 0#64 - (((i + 32#32) >>> 6) &&& 1#32).setWidth 64

/-- The sign bit of the result: bit 7 of `i + 32`, moved to bit 63. -/
def nsSign (i : BitVec 32) : BitVec 64 := (((i + 32#32) >>> 7) &&& 1#32).setWidth 64 <<< 63

/-- The choice on the words: `s` or `c` by bit 6 of `i + 32`, negated by bit 7. -/
def nsSel (i : BitVec 32) (s c : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (nfBits s ^^^ ((nfBits s ^^^ nfBits c) &&& nsMask i) ^^^
    nsSign i).toNat

/-- The kernel in the mode `m`: `r ≈ sin x`. -/
def nsKM (m : Mode) (P : NFPoly) (t : Binary64) (i : BitVec 32) : Binary64 :=
  nsSel i (nfS m P t i) (nfC m P t i)

/-- The kernel in MathriIR, with the index at variable 0 and `t` at variable 1. -/
def nsKIR {Γ : List Ty} (P : NFPoly) : Exp (.u32 :: .f64 :: Γ) .f64 :=
  -- [i', i, t]
  .note (.rem "\nsin(pi*(i + t)/128) without FMA: y = j + t with j = (i + 32) mod 64 - 32.") <|
  .let_ "ip" (.iadd (v# 0) (.word 32#32))
  -- [y, i', i, t]
  (.let_ "y" (.add64 (.cvt64 (.isub (.zext (.and (v# 0) (.word 63#32))) (.word 32#64))) (v# 2))
  -- [z, y, i', i, t]
  (.let_ "z" (.mul64 (v# 0) (v# 0))
  -- [z2, z, y, i', i, t]
  (.let_ "z2" (.mul64 (v# 0) (v# 0))
  -- [s, z2, z, y, i', i, t]
  (.note (.rem "s and c approximate sin(pi*y/128) and cos(pi*y/128).") <|
  .let_ "s" (.mul64 (v# 2) (splitIR (v# 1) (v# 0) P.se P.ses P.so P.sos))
  -- [c, s, z2, z, y, i', i, t]
  (.let_ "c" (splitIR (v# 2) (v# 1) P.ce P.ces P.co P.cos)
  -- [mask, c, s, z2, z, y, i', i, t]
  (.note (.rem "Quadrant on the words: bit 6 of ip picks c, bit 7 flips the sign.") <|
  .let_ "mask" (.isub (.word 0#64) (.zext (.and (.shr (v# 5) 6) (.word 1#32))))
  -- [sign, mask, c, s, …]
  (.let_ "sign" (.shl (.zext (.and (.shr (v# 6) 7) (.word 1#32))) 63)
    (.ofBits64 (.xor (.xor (.bits64 (v# 3))
      (.and (.xor (.bits64 (v# 3)) (.bits64 (v# 2))) (v# 1))) (v# 0))))))))))

theorem nsKIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (P : NFPoly) (i : BitVec 32)
    (t : Binary64) (ρ : Env Γ) : (nsKIR P).evalM m pool (.cons i (.cons t ρ)) = nsKM m P t i := by
  simp only [nsKIR, Exp.evalM, Env.get, splitIR_evalM, nsKM, nsSel, nsMask, nsSign, nfBits, nfS,
    nfC, nfY, nfSinM, nfCosM, cvt64M]

/-- The kernel at the index `i + 64`: `≈ sin(x + π/2) = cos x`. -/
def ncKIR {Γ : List Ty} (P : NFPoly) : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .let_ "t" (v# 1) (.let_ "i" (.iadd (v# 1) (.word 64#32)) (nsKIR P))

theorem ncKIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (P : NFPoly) (i : BitVec 32)
    (t : Binary64) (ρ : Env Γ) :
    (ncKIR P).evalM m pool (.cons i (.cons t ρ)) = nsKM m P t (i + 64#32) := by
  simp only [ncKIR, Exp.evalM, Env.get, nsKIR_evalM]

end Mathri.Sin
