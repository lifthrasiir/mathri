/-
The fast path of the binary64 `pow_p0` and `powr_p0` with FMA: `x^y = 2^(y·log2 x)` through the
natural logarithm in double-double, with `y/log 2` in double-double, and a short `exp2`.

On a positive normal `x ≠ 1` and `2^-70 ≤ |y| < 2^64` (`pq64FastW`):

    z, R, s0 = k + Lh, Ll       the reduction and the tables of log2 (`Mathri.Log2.l64KerB`)
    Ah = s0·LN2H,  Al = fma(s0, LN2H, -Ah) + (s0·LN2L + Ll·LN2H)      ≈ (k + Lh + Ll)·log 2
    zr = z·R,  zl = fma(z, R, -zr),  wh = zr - 1                      w = wh + zl = z·R - 1
    t2 = Ah + wh,  e1 = (Ah - t2) + wh                                Fast2Sum
    hi = fma(-wh/2, wh, t2),  e2 = fma(-wh/2, wh, t2 - hi)            t2 - wh²/2, its error
    p  = Estrin of 1/3 - w/4 + … + w^6/9 in FMAs                      (log(1+w) - w + w²/2)/w³
    lo = fma(wh·wh², p, (Al + e1) + fma(zl, wh² - wh, zl))
    H  = hi + lo,  L = ((hi - H) + lo) + e2                           H + L ≈ log x
    yh = y·C1h,  yl = fma(y, C1h, -yh) + y·C1l                        ≈ y/log 2
    th = yh·H,  tl = fma(yh, H, -th) + fma(yh, L, yl·H)              ≈ y·log2 x
    |th| < 1012:  the reduction and the table of exp2_p0 (`Mathri.Exp2.p0TF`), r = th - n/256,
                  q = fma(r, P(r), fma(tl, fma(r, 2·C2, C1), tr)),  Y = fma(t, q, t)
    otherwise:    the core of `pow_p0` (`pdMagW`)

`log x` comes as `ln 2·(k + Lh + Ll) + log(1 + w)`, so no product by `1/log 2` lies on the path to
`H`: the conversion to base 2 is folded into `y`. The polynomial of `exp2` takes `tl` to first order
(`2^(r + tl) ≈ 2^r + tl·log 2·(1 + r·log 2)`).
-/
module

public import Mathri.Log2.F64.Kernel
public import Mathri.Exp2.F64.P0.Fn

@[expose] public section

namespace Mathri.Pow.F64.Ln

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (L64Words l64KerB l64Tab l64TabIR wAdd w1024)
open Mathri.Exp2 (E64Words p0TF p0TrF wSH44 wP1)

/-! ## Constants -/

/-- `log 2` rounded, and the binary64 nearest to `log 2 - LN2H`. -/
def wLN2H : Nat := 0x3fe62e42fefa39ef
def wLN2L : Nat := 0x3c7abc9e3b39803f
/-- `-1/2`. -/
def wMHalf : Nat := 0xbfe0000000000000
/-- `1/log 2 ≈ IL2H + IL2L`. -/
def wIL2H : Nat := 0x3ff71547652b82fe
def wIL2L : Nat := 0x3c7777d0ffda0d24
/-- The binary64 nearest to `(-1)^i/(i + 3)`: the tail of `log(1 + w)`. -/
def wP0 : Nat := 0x3fd5555555555555
def wP1' : Nat := 0xbfd0000000000000
def wP2 : Nat := 0x3fc999999999999a
def wP3 : Nat := 0xbfc5555555555555
def wP4 : Nat := 0x3fc2492492492492
def wP5 : Nat := 0xbfc0000000000000
def wP6 : Nat := 0x3fbc71c71c71c71c
/-- The binary64 nearest to `(log 2)^i/i!`, and `2·E2`. -/
def wE1 : Nat := 0x3fe62e42fefa39ef
def wE2 : Nat := 0x3fcebfbdff82c58f
def wE3 : Nat := 0x3fac6b08d704a0c0
def wE4 : Nat := 0x3f83b2ab6fba4e77
def wE5 : Nat := 0x3f55d87fe78a6731
def wE2X2 : Nat := 0x3fdebfbdff82c58f

/-! ## The Lean models -/

/-- The polynomial `p ≈ 1/3 - w/4 + w²/5 - … + w^6/9`, by Estrin's scheme. -/
def pfP (wh rr : Binary64) : Binary64 :=
  let w4 := rr * rr
  ExecFloat.Binary.fma w4
    (ExecFloat.Binary.fma rr (d64 wP6) (ExecFloat.Binary.fma wh (d64 wP5) (d64 wP4)))
    (ExecFloat.Binary.fma rr (ExecFloat.Binary.fma wh (d64 wP3) (d64 wP2))
      (ExecFloat.Binary.fma wh (d64 wP1') (d64 wP0)))

/-- The body after the table reads: `(H, L)`, `H + L ≈ (s0 + Ll)·log 2 + log(z·R)`. -/
def pfBody (z r s0 ll : Binary64) : Binary64 × Binary64 :=
  let Ah := s0 * d64 wLN2H
  let Al := ExecFloat.Binary.fma s0 (d64 wLN2H) (-Ah) + (s0 * d64 wLN2L + ll * d64 wLN2H)
  let zr := z * r
  let zl := ExecFloat.Binary.fma z r (-zr)
  let wh := zr - d64 wOne64
  let rr := wh * wh
  let hw := d64 wMHalf * wh
  let t2 := Ah + wh
  let e1 := (Ah - t2) + wh
  let hi := ExecFloat.Binary.fma hw wh t2
  let e2 := ExecFloat.Binary.fma hw wh (t2 - hi)
  let r3 := wh * rr
  let p := pfP wh rr
  let lo := ExecFloat.Binary.fma r3 p ((Al + e1) + ExecFloat.Binary.fma zl (rr - wh) zl)
  let H := hi + lo
  (H, ((hi - H) + lo) + e2)

/-- `log x` as `(H, L)` on a positive normal `x`. -/
def pfLn (L : L64Words) (x : Binary64) : Binary64 × Binary64 :=
  l64KerB pfBody L x (d64 w1024)

/-- `(th, tl) ≈ y·log2 x`, with `IL2H + IL2L ≈ 1/log 2`. -/
def pfT (L : L64Words) (x y : Binary64) : Binary64 × Binary64 :=
  let hl := pfLn L x
  let yh := y * d64 wIL2H
  let yl := ExecFloat.Binary.fma y (d64 wIL2H) (-yh) + y * d64 wIL2L
  let th := yh * hl.1
  (th, ExecFloat.Binary.fma yh hl.1 (-th) + ExecFloat.Binary.fma yh hl.2 (yl * hl.1))

/-- The polynomial of `exp2`: `≈ (2^r - 1)/r`, degree 4, by Estrin's scheme. -/
def pfQ0 (r : Binary64) : Binary64 :=
  let r2 := r * r
  ExecFloat.Binary.fma r2 (ExecFloat.Binary.fma r2 (d64 wE5) (ExecFloat.Binary.fma r (d64 wE4) (d64 wE3)))
    (ExecFloat.Binary.fma r (d64 wE2) (d64 wE1))

/-- `2^(th + tl)` on `|th| < 1012`, on the 512-word table `T` of `exp2_p0`. -/
def pfE (T : List (BitVec 64)) (th tl : Binary64) : Binary64 :=
  let s := th + d64 wSH44
  let r := th - (s - d64 wSH44)
  let sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  let t := p0TF T sb
  let tr := p0TrF T sb
  let q := ExecFloat.Binary.fma r (pfQ0 r)
    (ExecFloat.Binary.fma tl (ExecFloat.Binary.fma r (d64 wE2X2) (d64 wE1)) tr)
  ExecFloat.Binary.fma t q t

/-! ## The programs -/

/-- The kernel as a program, on `[x, a, …]`: the tuple `(H, L)` of `l64KerB pfBody`. -/
def pfLnIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- ix: [x, a]
  .note (.rem "log(x) as H + L, x = 2^k z with a table entry R ~ 1/z.") <|
  .note (.rem "kk is k in the offset form of a") <|
  .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, x, a]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, x, a]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, x, a]
  (.let_ "iw" (.shr (v# 1) 45)
  -- z: [iw, kk, u, ix, x, a]
  (.let_ "z" (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
  -- r: [z, iw, kk, u, ix, x, a]
  (.note (.rem "\nTable reads R[j] and Lh + Ll ~ -log2 R[j]; s0 = k + Lh") <|
   .let_ "r" (l64TabIR W.R (v# 1))
  -- s0: [r, z, iw, kk, u, ix, x, a]
  (.let_ "s0" (.add64 (.sub64 (.cvt64 (v# 3)) (v# 7)) (l64TabIR W.Lh (v# 2)))
  -- ll: [s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "ll" (l64TabIR W.Ll (v# 3))
  -- Ah: [ll, s0, r, z, …]
  (.note (.rem "\nAh + Al ~ (s0 + Ll) log 2 in double-double") <|
   .let_ "Ah" (.mul64 (v# 1) (.f64 wLN2H))
  -- Al: [Ah, ll, s0, r, z, …]
  (.let_ "Al" (.add64 (.fma64 (v# 2) (.f64 wLN2H) (.neg64 (v# 0)))
      (.add64 (.mul64 (v# 2) (.f64 wLN2L)) (.mul64 (v# 1) (.f64 wLN2H))))
  -- zr: [Al, Ah, ll, s0, r, z, …]
  (.note (.rem "\nw = z R - 1 exactly as wh + zl, by FMA") <| .let_ "zr" (.mul64 (v# 5) (v# 4))
  -- zl: [zr, Al, Ah, ll, s0, r, z, …]
  (.let_ "zl" (.fma64 (v# 6) (v# 5) (.neg64 (v# 0)))
  -- wh: [zl, zr, Al, Ah, …]
  (.let_ "wh" (.sub64 (v# 1) (.f64 wOne64))
  -- rr: [wh, zl, zr, Al, Ah, …]
  (.note (.rem "Sum Ah + wh (Fast2Sum, error e1),") <|
   .note (.rem "then hi = t2 - wh^2/2 and its rounding error e2") <|
   .let_ "rr" (.mul64 (v# 0) (v# 0))
  -- hw: [rr, wh, zl, zr, Al, Ah, …]
  (.let_ "hw" (.mul64 (.f64 wMHalf) (v# 1))
  -- t2: [hw, rr, wh, zl, zr, Al, Ah, …]
  (.let_ "t2" (.add64 (v# 6) (v# 2))
  -- e1: [t2, hw, rr, wh, zl, zr, Al, Ah, …]
  (.let_ "e1" (.add64 (.sub64 (v# 7) (v# 0)) (v# 3))
  -- hi: [e1, t2, hw, rr, wh, zl, zr, Al, Ah, …]
  (.let_ "hi" (.fma64 (v# 2) (v# 4) (v# 1))
  -- e2: [hi, e1, t2, hw, rr, wh, zl, zr, Al, Ah, …]
  (.let_ "e2" (.fma64 (v# 3) (v# 5) (.sub64 (v# 2) (v# 0)))
  -- r3: [e2, hi, e1, t2, hw, rr, wh, zl, zr, Al, Ah, …]
  (.note (.rem "\np ~ (log(1 + w) - w + w^2/2) / w^3, the series 1/3 - w/4 + ..., by Estrin") <|
   .let_ "r3" (.mul64 (v# 6) (v# 5))
  -- p: [r3, e2, hi, e1, t2, hw, rr, wh, zl, zr, Al, Ah, …]
  (.let_ "p" (.let_ "w4" (.mul64 (v# 6) (v# 6))
      -- [w4, r3, e2, hi, e1, t2, hw, rr(7), wh(8), …]
      (.fma64 (v# 0) (.fma64 (v# 7) (.f64 wP6) (.fma64 (v# 8) (.f64 wP5) (.f64 wP4)))
        (.fma64 (v# 7) (.fma64 (v# 8) (.f64 wP3) (.f64 wP2)) (.fma64 (v# 8) (.f64 wP1') (.f64 wP0)))))
  -- lo: [p, r3, e2, hi, e1, t2, hw, rr, wh, zl, zr, Al, Ah, …]
  (.note (.rem "\nlo collects the tail; H + L = log(x), L being the rounding error of hi + lo") <|
   .let_ "lo" (.fma64 (v# 1) (v# 0)
      (.add64 (.add64 (v# 11) (v# 4)) (.fma64 (v# 9) (.sub64 (v# 7) (v# 8)) (v# 9))))
  -- H: [lo, p, r3, e2, hi, …]
  (.let_ "H" (.add64 (v# 4) (v# 0))
  -- [H, lo, p, r3, e2, hi, …]
  (.tcons (v# 0) (.tcons (.add64 (.add64 (.sub64 (v# 5) (v# 0)) (v# 1)) (v# 4)) .tnil))))))))))))))))))))))))

/-- `(th, tl)` as a program on `[x, y, …]`. -/
def pfTIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [a, x, y]; [x, a, x, y]
  .note (.rem "th + tl ~ y log2(x): yh + yl ~ y/log 2 times H + L ~ log(x)") <|
  .let_ "a" (.f64 w1024)
  (.let_ "" (v# 1)
  (.unpack (names := ["H", "L"]) (pfLnIR W)
  -- [L, H, x, a, x, y]
  -- yh: [L, H, x, a, x, y]
  (.note (.rem "y/log 2 as a double-double, with IL2H + IL2L ~ 1/log 2") <|
   .let_ "yh" (.mul64 (v# 5) (.f64 wIL2H))
  -- yl: [yh, L, H, x, a, x, y]
  (.let_ "yl" (.add64 (.fma64 (v# 6) (.f64 wIL2H) (.neg64 (v# 0))) (.mul64 (v# 6) (.f64 wIL2L)))
  -- th: [yl, yh, L, H, …]
  (.note (.rem "Product yh*H with its error, plus the cross terms") <|
   .let_ "th" (.mul64 (v# 1) (v# 3))
  -- [th, yl, yh, L, H, …]
  (.tcons (v# 0) (.tcons (.add64 (.fma64 (v# 2) (v# 4) (.neg64 (v# 0)))
      (.fma64 (v# 2) (v# 3) (.mul64 (v# 1) (v# 4)))) .tnil)))))))

/-- `pfE` as a program on `[th, tl, …]`. -/
def pfEIR (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- s: [th, tl]
  .note (.rem "2^(th + tl) on |th| < 1012. s = th + 3*2^43 rounds th to a multiple of 1/256") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH44))
  -- r: [s, th, tl]
  (.note (.rem "r = th - n/256, the reduced argument") <|
   .let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH44)))
  -- sb: [r, s, th, tl]
  (.let_ "sb" (.bits64 (v# 1))
  -- idx: [sb, r, s, th, tl]
  (.note (.rem "Table: 2^(n/256) = 2^k t[j] with n = 256 k + j;") <|
   .note (.rem "tr is the relative correction of t") <|
   .let_ "idx" (.shl (.and (v# 0) (.word 255#64)) 1)
  -- t: [idx, sb, r, s, th, tl]
  (.let_ "t" (.ofBits64 (.iadd (.table "" T (.trunc (v# 0))) (.shl (.shr (v# 1) 8) 52)))
  -- tr: [t, idx, sb, r, s, th, tl]
  (.let_ "tr" (.ofBits64 (.table "" T (.trunc (.iadd (v# 1) (.word 1#64)))))
  -- r2: [tr, t, idx, sb, r, s, th, tl]
  (.let_ "r2" (.mul64 (v# 4) (v# 4))
  -- q: [r2, tr, t, idx, sb, r, s, th, tl]
  (.note (.rem "q ~ 2^(r + tl) (1 + tr) - 1, with tl to first order; then t + t q") <|
   .let_ "q" (.fma64 (v# 5)
      (.fma64 (v# 0) (.fma64 (v# 0) (.f64 wE5) (.fma64 (v# 5) (.f64 wE4) (.f64 wE3)))
        (.fma64 (v# 5) (.f64 wE2) (.f64 wE1)))
      (.fma64 (v# 8) (.fma64 (v# 5) (.f64 wE2X2) (.f64 wE1)) (v# 1)))
  -- [q, r2, tr, t, …]
  (.fma64 (v# 3) (v# 0) (v# 3)))))))))

/-! ## The programs compute the models -/

theorem pfLnIR_eval (W : L64Words) {pool : Nat → Binary32} {Γ : List Ty} (x a : Binary64)
    (ρ : Env Γ) :
    (pfLnIR W).evalP pool (.cons x (.cons a ρ)) =
      ((l64KerB pfBody W x a).1, (l64KerB pfBody W x a).2, ()) := by
  simp only [pfLnIR, l64TabIR, Exp.evalP, Env.get]
  rfl

end Mathri.Pow.F64.Ln
