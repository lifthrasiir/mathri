/-
The kernel of the FMA-free binary64 `asinh_p26`, `acosh_p26` and `atanh_p26`: `Mathri.Asinh.ln26`
with each FMA a product and a sum.

    th = 2^k·z,  1 + w* = z·R[j]                    the reduction of `log2`
    w  = RN(z·R) - 1                                  RN(z·R) - 1 exact; z - 1 where R = 1
    kf = kk - off                                     k + e
    s  = kf·CH + Lh[j]                                exact, as with the FMA
    p  = w²·q3 + (w·q2 + q1),  w² = RN(w·w)
    s + (w²·p + w)
-/
module

public import Mathri.Asinh.F64.P26.Kernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- `log th + (1024 - off)·log 2` without FMA, for a finite `th > 1`. -/
def ln26N (P : LQ64Words) (th off : Binary64) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits th)
  let kk := (ix + wAdd) >>> 52
  let iw := (ix + wAdd) >>> 45
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat : Binary64)
  let r := l64Tab P.R iw
  let w := z * r - d64 wOne64
  let kf := cvt64F kk - off
  let s := kf * d64 P.wCH + l64Tab P.Lh iw
  let w2 := w * w
  let p := w2 * d64 wQ3 + (w * d64 wQ2 + d64 wQ1)
  s + (w2 * p + w)

/-- The kernel, on `[th, off, …]`. -/
def ln26NIR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- ix: [th, off, …]
  .note (.rem "log(th) + (1024 - off)*log 2 for a finite th > 1, without FMA, with no low part
      and a cubic.
      th = 2^k * z from the bits of th: kk = k + 1024, j = low bits of iw selects the table
      entry.") <|
  .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, th, off, …]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, th, off, …]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, th, off, …]
  (.let_ "iw" (.shr (v# 1) 45)
  -- z: [iw, kk, u, ix, th, off, …]
  (.let_ "z" (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
  -- r: [z, iw, kk, u, ix, th, off, …]
  (.note (.rem "\nR = R[j] is about 1/z, so w = z*R - 1 is small; the subtraction is exact.") <|
   .let_ "r" (l64TabIR P.R (v# 1))
  -- w: [r, z, iw, kk, u, ix, th, off, …]
  (.let_ "w" (.sub64 (.mul64 (v# 1) (v# 0)) (.f64 wOne64))
  -- kf: [w, r, z, iw, kk, u, ix, th, off, …]
  (.note (.rem "\nlog(th) + (1024 - off)*log 2 = (s + log(1 + w)), with kf = kk - off and s =
      kf*log 2 - log R from the high words (exact).") <|
   .let_ "kf" (.sub64 (.cvt64 (v# 4)) (v# 8))
  -- s: [kf, w, r, z, iw, kk, u, ix, th, off, …]
  (.let_ "s" (.add64 (.mul64 (v# 0) (.f64 P.wCH)) (l64TabIR P.Lh (v# 4)))
  -- w2: [s, kf, w, …]
  (.note (.rem "log(1 + w) = w + w^2 * (q1 + q2*w + q3*w^2), added to s with the small terms
      first.") <|
   .let_ "w2" (.mul64 (v# 2) (v# 2))
  -- p: [w2, s, kf, w, …]
  (.let_ "p" (.add64 (.mul64 (v# 0) (.f64 wQ3)) (.add64 (.mul64 (v# 3) (.f64 wQ2)) (.f64 wQ1)))
  -- [p, w2, s, kf, w, …]
  (.add64 (v# 2) (.add64 (.mul64 (v# 1) (v# 0)) (v# 4)))))))))))))

theorem ln26NIR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty} (th off : Binary64)
    (ρ : Env Γ) : (ln26NIR P).evalP pool (.cons th (.cons off ρ)) = ln26N P th off := by
  simp only [ln26NIR, l64TabIR, Exp.evalP, Env.get]
  rfl

end Mathri.Asinh
