/-
The kernel of the FMA-free binary64 `asinh_p1`, `acosh_p1` and `atanh_p1`: `lnP1`
(`Mathri.Asinh.F64.P1.Kernel`) with each FMA a product and a sum, and `w` and the tail of the
FMA-free `mathri_log_p1` (`Mathri.Log2.F64.P1.NoFma`):

    th = 2^k·z,  sc = 2^-k,  R = R[j]                 as in `lnP1`
    w  = (zh·hi(R) - 1) + (zh·(R - hi(R)) + (z - zh)·R),  zh = hi(z)
    kf = kk - off
    s  = kf·CH + Lh[j],  lo = kf·CL + Ll[j]           s exact
    d  = tl·sc·R,  e = d·(w·w - w) + d
    s + lq64nTail(w, lo + e)

No FMA.
-/
module

public import Mathri.Asinh.F64.P1.Kernel
public import Mathri.Asinh.F64.NoFma.LnRed
public import Mathri.Log2.F64.P1.NoFma.Kernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.NoFma FloatLib.Floats

/-! ## The Lean model -/

/-- `log(th + tl) + (1024 - off)·log 2` without FMA, for `th ≥ 1` and a small `tl`. -/
def lnP1N (P : LQ64Words) (th tl off : Binary64) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits th)
  let kk := (ix + wAdd) >>> 52
  let iw := (ix + wAdd) >>> 45
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat : Binary64)
  let sc := (ExecFloat.Binary.ofNatBits ((2047#64 - kk) <<< 52).toNat : Binary64)
  let r := l64Tab P.R iw
  let zh := hi z 27
  let w := (zh * hi r 26 - d64 wOne64) + (zh * (r - hi r 26) + (z - zh) * r)
  let kf := cvt64F kk - off
  let s := kf * d64 P.wCH + l64Tab P.Lh iw
  let lo := kf * d64 P.wCL + l64Tab P.Ll iw
  let d := tl * sc * r
  let e := d * (w * w - w) + d
  s + lq64nTail P w (lo + e)

/-- The reduced argument `w` of `lnP1N`. -/
def lnWP1N (P : LQ64Words) (th : Binary64) : Binary64 :=
  (hi (lnZ th) 27 * hi (lnR P th) 26 - d64 wOne64) +
    (hi (lnZ th) 27 * (lnR P th - hi (lnR P th) 26) + (lnZ th - hi (lnZ th) 27) * lnR P th)

/-- `lo = RN(RN(kf·CL) + Ll)`. -/
def lnLoN (P : LQ64Words) (th off : Binary64) : Binary64 := lnKf th off * d64 P.wCL + lnLl P th

/-- The kernel, through its head and tail. -/
theorem lnP1N_eq (P : LQ64Words) (th tl off : Binary64) :
    lnP1N P th tl off = lnSN P th off + lq64nTail P (lnWP1N P th)
      (lnLoN P th off + ((tl * lnSc th * lnR P th) * (lnWP1N P th * lnWP1N P th - lnWP1N P th) +
        tl * lnSc th * lnR P th)) := rfl

/-! ## The program -/

/-- The kernel, on `[th, tl, off, …]`. -/
def lnP1NIR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- ix: [th, tl, off, …]
  .note (.rem "log(th + tl) + (1024 - off)*log 2 without FMA, for th >= 1 and a small tl.
      th = 2^k * z from the bits of th: kk = k + 1024, sc = 2^-k, j = low bits of iw selects
      the table entry.") <|
  .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, th, tl, off, …]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, th, tl, off, …]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, th, tl, off, …]
  (.let_ "iw" (.shr (v# 1) 45)
  -- z: [iw, kk, u, ix, th, tl, off, …]
  (.let_ "z" (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
  -- sc: [z, iw, kk, u, ix, th, tl, off, …]
  (.let_ "sc" (.ofBits64 (.shl (.isub (.word 2047#64) (v# 2)) 52))
  -- r: [sc, z, iw, kk, u, ix, th, tl, off, …]
  (.note (.rem "\nR = R[j] is about 1/z, so w = z*R - 1 is small.") <|
   .let_ "r" (l64TabIR P.R (v# 2))
  -- zh: [r, sc, z, iw, kk, u, ix, th, tl, off, …]
  (.note (.rem "w with z and R split in two halves (Dekker): the product of the high halves is
      exact.") <|
   .let_ "zh" (hiIR (v# 2) 27)
  -- w: [zh, r, sc, z, iw, kk, u, ix, th, tl, off, …]
  (.let_ "w" (.add64 (.sub64 (.mul64 (v# 0) (hiIR (v# 1) 26)) (.f64 wOne64))
      (.add64 (.mul64 (v# 0) (.sub64 (v# 1) (hiIR (v# 1) 26)))
        (.mul64 (.sub64 (v# 3) (v# 0)) (v# 1))))
  -- kf: [w, zh, r, sc, z, iw, kk, u, ix, th, tl, off, …]
  (.note (.rem "\ns + lo = kf*log 2 - log R, with kf = kk - off; s is exact, lo holds the low
      parts.") <|
   .let_ "kf" (.sub64 (.cvt64 (v# 6)) (v# 11))
  -- s: [kf, w, zh, r, sc, z, iw, kk, u, ix, th, tl, off, …]
  (.let_ "s" (.add64 (.mul64 (v# 0) (.f64 P.wCH)) (l64TabIR P.Lh (v# 6)))
  -- lo: [s, kf, w, zh, r, sc, z, iw, kk, u, ix, th, tl, off, …]
  (.let_ "lo" (.add64 (.mul64 (v# 1) (.f64 P.wCL)) (l64TabIR P.Ll (v# 7)))
  -- d: [lo, s, kf, w, zh, r, sc, z, iw, kk, u, ix, th, tl, off, …]
  (.note (.rem "The effect of tl: d = tl * 2^-k * R is what it adds to w, and e = d*(1 - w +
      w^2) is about d/(1 + w), its effect on the logarithm.") <|
   .let_ "d" (.mul64 (.mul64 (v# 13) (v# 6)) (v# 5))
  -- e: [d, lo, s, kf, w, …]
  (.let_ "e" (.add64 (.mul64 (v# 0) (.sub64 (.mul64 (v# 4) (v# 4)) (v# 4))) (v# 0))
  -- lo2: [e, d, lo, s, kf, w, …]
  (.let_ "lo2" (.add64 (v# 2) (v# 0))
  -- w2: [lo2, e, d, lo, s, kf, w, …]
  (.note (.rem "\nlog(1 + w) = w*c0 + w^2 * q, where q = c1 + c2*w + ... + c7*w^6 by Estrin's
      scheme.") <|
   .let_ "w2" (.mul64 (v# 6) (v# 6))
  -- w4: [w2, lo2, e, d, lo, s, kf, w, …]
  (.let_ "w4" (.mul64 (v# 0) (v# 0))
  -- q: [w4, w2, lo2, e, d, lo, s, kf, w, …]
  (.let_ "q" (.add64
      (.mul64 (v# 0) (.add64 (.mul64 (v# 1) (.f64 P.c7))
        (.add64 (.mul64 (v# 8) (.f64 P.c6)) (.f64 P.c5))))
      (.add64 (.mul64 (v# 1)
          (.add64 (.mul64 (v# 8) (.f64 P.c4)) (.f64 P.c3)))
        (.add64 (.mul64 (v# 8) (.f64 P.c2)) (.f64 P.c1))))
  -- ch: [q, w4, w2, lo2, e, d, lo, s, kf, w, …]
  (.note (.rem "w*c0 as the exact product of the high halves ch and hi(w), plus the error terms;
      the result is s + (that + w^2*q + lo2).") <|
   .let_ "ch" (hiIR (.f64 P.c0) 27)
  -- t: [ch, q, w4, w2, lo2, e, d, lo, s, kf, w, …]
  (.let_ "t" (.add64 (.mul64 (v# 0) (hiIR (v# 10) 26))
    (.add64 (.add64
        (.mul64 (v# 0) (.sub64 (v# 10) (hiIR (v# 10) 26)))
        (.mul64 (.sub64 (.f64 P.c0) (v# 0)) (v# 10)))
      (.add64 (.mul64 (v# 3) (v# 1)) (v# 4))))
  -- [t, ch, q, w4, w2, lo2, e, d, lo, s, …]
  (.add64 (v# 9) (v# 0)))))))))))))))))))))

set_option maxRecDepth 4000 in
theorem lnP1NIR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (th tl off : Binary64) (ρ : Env Γ) :
    (lnP1NIR P).evalP pool (.cons th (.cons tl (.cons off ρ))) = lnP1N P th tl off := by
  simp only [lnP1NIR, l64TabIR, hiIR, Exp.evalP, Env.get]
  rfl

end Mathri.Asinh
