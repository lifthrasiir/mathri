/-
The kernel of the binary64 `asinh_p1`, `acosh_p1` and `atanh_p1`: `log(th + tl) + e·log 2` for
`th ≥ 1`, a small `tl` and `e ∈ {0, 1, 2}` (`off = 1024 - e`), on the tables and the polynomial of
`mathri_log_p1` (`Mathri.Log2.F64.P1`, base `e`).

    th = 2^k·z,  1 + w* = z·R[j]                    the reduction of `log2`
    sc = 2^-k                                       its word: (2047 - kk)·2^52, finite
                                                    for th ≤ 2^1023 (`+0` when kk = 2047)
    w  = fma(z, R, -1)
    kf = kk - off                                    k + e
    s  = fma(kf, CH, Lh[j]),  lo = fma(kf, CL, Ll[j])
    d  = tl·sc·R                                     ≈ (tl/th)·(1 + w*)
    e  = fma(d, w·w - w, d)                          ≈ tl/th ≈ log(1 + tl/th)
    s + t,  t = the tail of `log_p1` on (w, lo + e)

`log(th + tl) = k·log 2 + log z + log(1 + tl/th)`, so the correction `tl/th` joins the low part of
the tables, with no division. `tl = 0` passes any `th < 2^1023`. The program needs FMA.
-/
module

public import Mathri.Log2.F64.P1.Kernel
public import Mathri.Asinh.F64.LnRed
import Mathri.Log2.Red

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-! ## The Lean model -/

/-- `log(th + tl) + (1024 - off)·log 2`, for `th ≥ 1` and a small `tl`. -/
def lnP1 (P : LQ64Words) (th tl off : Binary64) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits th)
  let kk := (ix + wAdd) >>> 52
  let iw := (ix + wAdd) >>> 45
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat : Binary64)
  let sc := (ExecFloat.Binary.ofNatBits ((2047#64 - kk) <<< 52).toNat : Binary64)
  let r := l64Tab P.R iw
  let w := ExecFloat.Binary.fma z r (d64 wMOne64)
  let kf := cvt64F kk - off
  let s := ExecFloat.Binary.fma kf (d64 P.wCH) (l64Tab P.Lh iw)
  let lo := ExecFloat.Binary.fma kf (d64 P.wCL) (l64Tab P.Ll iw)
  let d := tl * sc * r
  let e := ExecFloat.Binary.fma d (w * w - w) d
  s + lq64Tail P w (lo + e)

/-- The scale `sc = 2^-k`. -/
def lnSc (th : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits ((2047#64 - lnKk th) <<< 52).toNat

/-! ## The program -/

/-- The kernel, on `[th, tl, off, …]`. -/
def lnP1IR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- ix: [th, tl, off, …]
  .note (.rem "log(th + tl) + (1024 - off)*log 2 for th >= 1 and a small tl.\nTable reduction: th \
      = 2^k*z, kk = k + 1023, iw indexes the tables, 1 + w = z*R") <|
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
  (.let_ "r" (l64TabIR P.R (v# 2))
  -- w: [r, sc, z, iw, kk, u, ix, th, tl, off, …]
  (.note (.rem "w = z*R - 1 and s + lo ~= (k + e)*log 2 - log R, with e = 1024 - off") <|
  .let_ "w" (.fma64 (v# 2) (v# 0) (.f64 wMOne64))
  -- kf: [w, r, sc, z, iw, kk, u, ix, th, tl, off, …]
  (.let_ "kf" (.sub64 (.cvt64 (v# 5)) (v# 10))
  -- s: [kf, w, r, sc, z, iw, kk, u, ix, th, tl, off, …]
  (.let_ "s" (.fma64 (v# 0) (.f64 P.wCH) (l64TabIR P.Lh (v# 5)))
  -- lo: [s, kf, w, r, sc, z, iw, kk, u, ix, th, tl, off, …]
  (.let_ "lo" (.fma64 (v# 1) (.f64 P.wCL) (l64TabIR P.Ll (v# 6)))
  -- d: [lo, s, kf, w, r, sc, z, iw, kk, u, ix, th, tl, off, …]
  (.note (.rem "tl/th ~= d = tl*2^-k*R without a division; e = d + d*(w^2 - w) ~= log(1 + \
      tl/th)\njoins the low part lo") <|
  .let_ "d" (.mul64 (.mul64 (v# 12) (v# 5)) (v# 4))
  -- w2: [d, lo, s, kf, w, r, sc, z, iw, kk, u, ix, th, tl, off, …]
  (.let_ "w2" (.mul64 (v# 4) (v# 4))
  -- e: [w2, d, lo, s, kf, w, …]
  (.let_ "e" (.fma64 (v# 1) (.sub64 (v# 0) (v# 5)) (v# 1))
  -- w4: [e, w2, d, lo, s, kf, w, …]
  (.note (.rem "Polynomial for log(1 + w) as in log_p1: s + (w*c0 + (w^2*q + (lo + e)))") <|
  .let_ "w4" (.mul64 (v# 1) (v# 1))
  -- q: [w4, e, w2, d, lo, s, kf, w, …]
  (.let_ "q" (.fma64 (v# 0) (.fma64 (v# 2) (.f64 P.c7) (.fma64 (v# 7) (.f64 P.c6) (.f64 P.c5)))
    (.fma64 (v# 2) (.fma64 (v# 7) (.f64 P.c4) (.f64 P.c3)) (.fma64 (v# 7) (.f64 P.c2) (.f64 P.c1))))
  -- [q, w4, e, w2, d, lo, s, kf, w, …]
  (.add64 (v# 6) (.fma64 (v# 8) (.f64 P.c0) (.fma64 (v# 3) (v# 0) (.add64 (v# 5) (v# 2))))))))))))))))))))

theorem lnP1IR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (th tl off : Binary64) (ρ : Env Γ) :
    (lnP1IR P).evalP pool (.cons th (.cons tl (.cons off ρ))) = lnP1 P th tl off := by
  simp only [lnP1IR, l64TabIR, Exp.evalP, Env.get]
  rfl

/-- The word of `2^(n - 1023)`. -/
theorem wa_exp (n : ℕ) : wordAbs (n * 2 ^ 52) = 2 ^ ((n : ℤ) - 1023) := by
  unfold wordAbs
  rw [show n * 2 ^ 52 % 2 ^ 52 = 0 by omega, show n * 2 ^ 52 / 2 ^ 52 = n by omega]
  push_cast
  rw [show ((n : ℤ) - 1023) = 52 + ((n : ℤ) - 1075) by ring, zpow_add₀ (by norm_num)]
  norm_num

/-- The scale `sc = 2^(1024 - q)` from `kk = q`. -/
theorem lnP1_sc {kk : BitVec 64} {q : ℕ} (hq : kk.toNat = q) (h1 : 1024 ≤ q)
    (h2 : q ≤ 1086) :
    Fin64 (ExecFloat.Binary.ofNatBits ((2047#64 - kk) <<< 52).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits ((2047#64 - kk) <<< 52).toNat : Binary64) =
        2 ^ (1024 - (q : ℤ)) := by
  have hw : ((2047#64 - kk) <<< 52).toNat = (2047 - q) * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, hq]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.shiftLeft_eq]
    omega
  rw [hw]
  have a1 : 2 ^ 52 ≤ (2047 - q) * 2 ^ 52 := by omega
  have a2 : (2047 - q) * 2 ^ 52 < 2 ^ 62 := by omega
  obtain ⟨f, v⟩ := f64_word a1 a2
  refine ⟨f, ?_⟩
  rw [v, wa_exp, show (((2047 - q : ℕ) : ℤ) - 1023) = 1024 - (q : ℤ) by omega]

/-- The exponent `q` of `th ∈ [1, 2^60]`. -/
theorem lnP1_q {q : ℕ} {z th : ℝ} (hz7 : 7 / 10 ≤ z) (hz141 : z ≤ 141 / 100)
    (hzx : z * 2 ^ ((q : ℤ) - 1024) = th) (h1 : 1 ≤ th) (h60 : th ≤ 2 ^ 60) :
    1024 ≤ q ∧ q ≤ 1086 := by
  have hz0 : 0 < z := by linarith only [hz7]
  constructor
  · by_contra hc
    have : (2 : ℝ) ^ ((q : ℤ) - 1024) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 := mul_le_mul_of_nonneg_left this hz0.le
    rw [hzx] at h2
    norm_num at h2
    linarith only [h2, h1, hz141]
  · by_contra hc
    have : (2 : ℝ) ^ (63 : ℤ) ≤ 2 ^ ((q : ℤ) - 1024) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 := mul_le_mul_of_nonneg_left this hz0.le
    rw [hzx] at h2
    norm_num at h2
    nlinarith only [h2, h60, hz7]

set_option exponentiation.threshold 2000 in
/-- The exponent `q` of `th ≤ 2^1023`: at most `2047`. -/
theorem lnP1_qmax {q : ℕ} {z th : ℝ} (hz7 : 7 / 10 ≤ z)
    (hzx : z * 2 ^ ((q : ℤ) - 1024) = th) (hth : th ≤ 2 ^ 1023) : q ≤ 2047 := by
  have hz0 : 0 < z := by linarith only [hz7]
  by_contra hc
  have : (2 : ℝ) ^ (1024 : ℤ) ≤ 2 ^ ((q : ℤ) - 1024) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2 := mul_le_mul_of_nonneg_left this hz0.le
  rw [hzx] at h2
  norm_num at h2
  have h3 : (7 / 10 : ℝ) * 2 ^ 1024 ≤ z * 2 ^ 1024 := mul_le_mul_of_nonneg_right hz7 (by positivity)
  linarith only [h2, h3, hth]

/-- The scale `sc` is finite for `kk ≤ 2047` (`+0` at `2047`). -/
theorem lnP1_scF {kk : BitVec 64} {q : ℕ} (hq : kk.toNat = q) (h1 : 1024 ≤ q) (h2 : q ≤ 2047) :
    Fin64 (ExecFloat.Binary.ofNatBits ((2047#64 - kk) <<< 52).toNat : Binary64) := by
  have hw : ((2047#64 - kk) <<< 52).toNat = (2047 - q) * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, hq]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.shiftLeft_eq]
    omega
  rw [hw]
  rcases Nat.lt_or_ge q 2047 with h | h
  · exact (f64_word (a := (2047 - q) * 2 ^ 52) (by omega) (by omega)).1
  · rw [show (2047 - q) * 2 ^ 52 = 0 by omega]
    exact (F64.of_decodes (w := 0) (q := 0) (by decide +kernel)).1

end Mathri.Asinh
