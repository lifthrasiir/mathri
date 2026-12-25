/-
The binary64 `log2` as MathriIR programs, and their Lean models.

    ux = bits(x)
    1 ≤ ux ≤ bits(max finite)  → the main path (x positive finite)
    ux = ±0                    → -∞
    x = +∞                     → +∞
    otherwise                  → NaN (x < 0, -∞, NaN)

The main path scales a subnormal `x` by `2^52` (exactly), then runs the kernel on `x' = 2^k·z`,
`z ∈ [0.7, 1.4)`, with `a = 1024` (or `1076` after scaling):

    u  = bits(x') + (2^62 - OFF)             OFF = 0x3fe66aaaaaaaaaab, the word of ≈ 0.7
    kk = u >> 52 = k + 1024,  j = (u >> 45) mod 128
    z  = value of bits(x') - kk·2^52 + 2^62
    zr = z·R[j],  zl = fma(z, R[j], -zr),  wh = zr - 1      w = wh + zl = z·R[j] - 1 exactly
    s0 = (kk - a) + Lh[j]                                   exact: k + Lh[j]
    P1 = C1 + C2·w + w²·(C3 + … + C9·w^6)                   ≈ log2(1 + w)/w, as p1h + lo
      q  = fma(wh, S, C3), S = C4 + … + C9·wh^5 by Estrin's scheme in FMAs
      lo = fma(wh·(wh + 2zl), q, ((p1e + ul) + C1l) + fma(C2l, wh, C2h·zl))
    th + tl ≈ w·P1                                          th = wh·p1h, exact low part by an FMA,
                                                            tl = fma(wh,p1h,-th) + fma(wh+zl, lo, zl·p1h)
    h  = s0 + th,  e = (s0 - h) + th                        Fast2Sum: |th| ≤ |s0| or s0 = 0
    l  = (e + tl) + Ll[j]

* `cr` (`l64CRFK`): Ziv's test, `e = h·2^-63`, `lb = h + (l - e)`, `ub = h + (l + e)`; if they are
  the same word, `lb`; else the accurate path on the word of `x'`, its sign bit set when `x` was
  scaled.

The programs need FMA (`zl`, `ul`, `q`, `lo`, `tl`); the kernel without FMA
(`Mathri.Log2.F64.NoFma.Kernel`) is `l64KerIRP` around Dekker's products, with rounded products in
`q` (`l64Q`, Estrin's scheme), `lo` and `tl`. `p0` (`Mathri.Log2.F64.P0.Fn`) runs the same reduction
and tables (`l64KerB`) with a shorter body, and returns `h + l`.
-/
module

import Mathri.Log2.Spec
public import Mathri.Log2.Red
public import Mathri.IR
public import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The words of the fast path: the coefficients and the three tables. -/
structure L64Words where
  wC1h : Nat
  wC1l : Nat
  wC2h : Nat
  wC2l : Nat
  wC3 : Nat
  wC4 : Nat
  wC5 : Nat
  wC6 : Nat
  wC7 : Nat
  wC8 : Nat
  wC9 : Nat
  R : List (BitVec 64)
  Lh : List (BitVec 64)
  Ll : List (BitVec 64)

/-- `1076 = 1024 + 52`. -/
def w1076 : Nat := 0x4090d00000000000
/-- `2^52`. -/
def w2p52 : Nat := 0x4330000000000000
/-- `2^-63`, the width of Ziv's test. -/
def wE63 : Nat := 0x3c00000000000000
/-- The word of `2^-1022`: a positive `x` below it is subnormal. -/
def wMinN : BitVec 64 := 0x0010000000000000#64

/-! ## The Lean model -/

/-- The table entry at `i mod #T`. -/
def l64Tab (T : List (BitVec 64)) (i : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD ((i.setWidth 32).toNat % T.length) 0).toNat

/-- Reassociated FMA-free Estrin evaluation of `c3 + w·c4 + … + w⁶·c9`. -/
def l64Q (W : L64Words) (wh : Binary64) : Binary64 :=
  let w2 := wh * wh
  let w4 := w2 * w2
  d64 W.wC3 + (wh * d64 W.wC4 + (w2 * (d64 W.wC5 + wh * d64 W.wC6) +
    w4 * ((d64 W.wC7 + wh * d64 W.wC8) + w2 * d64 W.wC9)))

/-- `q = C3 + wh·(C4 + …)` with FMA: `C3 + wh·S` in one rounding, `S` by Estrin's scheme. -/
def l64QF (W : L64Words) (wh : Binary64) : Binary64 :=
  let w2 := wh * wh
  let w4 := w2 * w2
  ExecFloat.Binary.fma wh
    (ExecFloat.Binary.fma w4 (ExecFloat.Binary.fma wh (d64 W.wC9) (d64 W.wC8))
      (ExecFloat.Binary.fma w2 (ExecFloat.Binary.fma wh (d64 W.wC7) (d64 W.wC6))
        (ExecFloat.Binary.fma wh (d64 W.wC5) (d64 W.wC4))))
    (d64 W.wC3)

/-- The kernel on `x` (normal, positive) and `a = 1024` (or `1076`): `(h, l)`. -/
def l64Ker (W : L64Words) (x a : Binary64) : Binary64 × Binary64 :=
  let ix := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
  let u := (ix + wAdd)
  let kk := (u >>> 52)
  let iw := (u >>> 45)
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat : Binary64)
  let r := (l64Tab W.R iw)
  let zr := (z * r)
  let zl := (ExecFloat.Binary.fma z r (-zr))
  let wh := (zr - (d64 wOne64))
  let s0 := (((cvt64F kk) - a) + (l64Tab W.Lh iw))
  let uu := ((d64 W.wC2h) * wh)
  let ul := (ExecFloat.Binary.fma (d64 W.wC2h) wh (-uu))
  let p1h := ((d64 W.wC1h) + uu)
  let p1e := (((d64 W.wC1h) - p1h) + uu)
  let q := l64QF W wh
  let lo := ExecFloat.Binary.fma (wh * (wh + (zl + zl))) q
    (((p1e + ul) + d64 W.wC1l) + ExecFloat.Binary.fma (d64 W.wC2l) wh (d64 W.wC2h * zl))
  let th := (wh * p1h)
  let tl := ExecFloat.Binary.fma wh p1h (-th) + ExecFloat.Binary.fma (wh + zl) lo (zl * p1h)
  let h := (s0 + th)
  let e := ((s0 - h) + th)
  (h, ((e + tl) + (l64Tab W.Ll iw)))

/-- The scaled input, `a`, and the flag of the accurate path. -/
def l64Pre (x : Binary64) : Binary64 × Binary64 × BitVec 64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat then
    (x * d64 w2p52, d64 w1076, 0x8000000000000000#64)
  else (x, d64 w1024, 0#64)

/-- `cr`'s main path around a kernel `ker`, for an accurate path `acc` on a word. -/
def l64CRMainFK (ker : Binary64 → Binary64 → Binary64 × Binary64) (acc : BitVec 64 → Binary64)
    (x : Binary64) : Binary64 :=
  let p := l64Pre x
  let r := ker p.1 p.2.1
  let e := r.1 * d64 wE63
  let lb := r.1 + (r.2 - e)
  let ub := r.1 + (r.2 + e)
  if 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub)).toNat then
    acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.1) ||| p.2.2)
  else lb

/-- The whole function around a main path (on finite `x > 0`). -/
def l64Shell (main : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  if (ux - 1#64).toNat < (0x7fefffffffffffff#64).toNat then main x
  else if (ux &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat then
    ExecFloat.Binary.ofNatBits (0xfff0000000000000#64).toNat
  else if ux = 0x7ff0000000000000#64 then
    ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- `cr` around a kernel. -/
def l64CRFK (ker : Binary64 → Binary64 → Binary64 × Binary64) (acc : BitVec 64 → Binary64) :
    Binary64 → Binary64 :=
  l64Shell (l64CRMainFK ker acc)

/-! ## The programs -/

/-- A table read at the word `i`. -/
def l64TabIR {Γ : List Ty} (T : List (BitVec 64)) (i : Exp Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.table "" T (.trunc i))

/-- The kernel without FMA in its polynomial on `x` on top of `a`, `tp` for the error of a
product: the tuple `(h, l)`. -/
def l64KerIRP (tp : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .f64 → Exp Γ .f64 → Exp Γ .f64)
    (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- ix: [x, a]
  .note (.rem "(h, l) ~ log2(x) + 1024 - a on x = 2^(kk - 1024) * z,")
    <| .note (.rem "z in [0.7, 1.4), j = table index.")
  <| .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, x, a]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, x, a]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, x, a]
  (.let_ "iw" (.shr (v# 1) 45)
  -- z: [iw, kk, u, ix, x, a]
  (.let_ "z" (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
  -- r: [z, iw, kk, u, ix, x, a]
  (.let_ "r" (l64TabIR W.R (v# 1))
  -- zr: [r, z, iw, kk, u, ix, x, a]
  (.note (.rem "\nw = z * R[j] - 1 = wh + zl, exactly.")
  <| .let_ "zr" (.mul64 (v# 1) (v# 0))
  -- zl: [zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "zl" (tp (v# 2) (v# 1) (v# 0))
  -- wh: [zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "wh" (.sub64 (v# 1) (.f64 wOne64))
  -- s0: [wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "s0 = k + Lh[j] is exact; Lh[j] + Ll[j] ~ -log2(R[j]).")
  <| .let_ "s0" (.add64 (.sub64 (.cvt64 (v# 6)) (v# 10)) (l64TabIR W.Lh (v# 5)))
  -- uu: [s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "\nP1 ~ log2(1 + w) / w = C1 + C2 * w + w^2 * (C3 + ... + C9 * w^6),")
    <| .note (.rem "as p1h + lo, with p1h the head of C1 + C2 * wh.")
  <| .let_ "uu" (.mul64 (.f64 W.wC2h) (v# 1))
  -- ul: [uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "ul" (tp (.f64 W.wC2h) (v# 2) (v# 0))
  -- p1h: [ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "p1h" (.add64 (.f64 W.wC1h) (v# 1))
  -- p1e: [p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "p1e" (.add64 (.sub64 (.f64 W.wC1h) (v# 0)) (v# 2))
  -- q: [p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "q" (.let_ "w2" (.mul64 (v# 5) (v# 5))
    -- [w2, p1e, p1h, ul, uu, s0, wh(6), ...]
    (.let_ "w4" (.mul64 (v# 0) (v# 0))
    -- [w4, w2, p1e, p1h, ul, uu, s0, wh(7), ...]
    (.add64 (.f64 W.wC3)
      (.add64 (.mul64 (v# 7) (.f64 W.wC4))
        (.add64 (.mul64 (v# 1) (.add64 (.f64 W.wC5) (.mul64 (v# 7) (.f64 W.wC6))))
          (.mul64 (v# 0) (.add64 (.add64 (.f64 W.wC7) (.mul64 (v# 7) (.f64 W.wC8)))
            (.mul64 (v# 1) (.f64 W.wC9)))))))))
  -- lo: [q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "lo" (.add64 (.add64 (.add64 (.add64 (v# 1) (v# 3)) (.f64 W.wC1l)) (.add64 (.mul64 (.f64 W.wC2l) (v# 6)) (.mul64 (.f64 W.wC2h) (v# 7)))) (.mul64 (.mul64 (v# 6) (.add64 (v# 6) (.add64 (v# 7) (v# 7)))) (v# 0)))
  -- th: [lo, q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "\nth + tl ~ w * P1; then h = s0 + th and l = its error + tl + Ll[j].")
  <| .let_ "th" (.mul64 (v# 7) (v# 3))
  -- tl: [th, lo, q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "tl" (.add64 (tp (v# 8) (v# 4) (v# 0)) (.add64 (.mul64 (.add64 (v# 8) (v# 9)) (v# 1)) (.mul64 (v# 9) (v# 4))))
  -- h: [tl, th, lo, q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "h" (.add64 (v# 8) (v# 1))
  -- e: [h, tl, th, lo, q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "e" (.add64 (.sub64 (v# 9) (v# 0)) (v# 2))
  -- [e, h, tl, th, lo, q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.tcons (v# 1) (.tcons (.add64 (.add64 (v# 0) (v# 2)) (l64TabIR W.Ll (v# 16))) .tnil)))))))))))))))))))))

/-- The kernel as a program (`l64Ker`), on `[x, a, …]`. -/
def l64KerIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- ix: [x, a]
  .note (.rem "(h, l) ~ log2(x) + 1024 - a on x = 2^(kk - 1024) * z,")
    <| .note (.rem "z in [0.7, 1.4), j = table index.")
  <| .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, x, a]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, x, a]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, x, a]
  (.let_ "iw" (.shr (v# 1) 45)
  -- z: [iw, kk, u, ix, x, a]
  (.let_ "z" (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
  -- r: [z, iw, kk, u, ix, x, a]
  (.let_ "r" (l64TabIR W.R (v# 1))
  -- zr: [r, z, iw, kk, u, ix, x, a]
  (.note (.rem "\nw = z * R[j] - 1 = wh + zl, exactly.")
  <| .let_ "zr" (.mul64 (v# 1) (v# 0))
  -- zl: [zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "zl" (.fma64 (v# 2) (v# 1) (.neg64 (v# 0)))
  -- wh: [zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "wh" (.sub64 (v# 1) (.f64 wOne64))
  -- s0: [wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "s0 = k + Lh[j] is exact; Lh[j] + Ll[j] ~ -log2(R[j]).")
  <| .let_ "s0" (.add64 (.sub64 (.cvt64 (v# 6)) (v# 10)) (l64TabIR W.Lh (v# 5)))
  -- uu: [s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "\nP1 ~ log2(1 + w) / w = C1 + C2 * w + w^2 * (C3 + ... + C9 * w^6),")
    <| .note (.rem "as p1h + lo, with p1h the head of C1 + C2 * wh.")
  <| .let_ "uu" (.mul64 (.f64 W.wC2h) (v# 1))
  -- ul: [uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "ul" (.fma64 (.f64 W.wC2h) (v# 2) (.neg64 (v# 0)))
  -- p1h: [ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "p1h" (.add64 (.f64 W.wC1h) (v# 1))
  -- p1e: [p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "p1e" (.add64 (.sub64 (.f64 W.wC1h) (v# 0)) (v# 2))
  -- q: [p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "q" (.let_ "w2" (.mul64 (v# 5) (v# 5))
    -- [w2, p1e, p1h, ul, uu, s0, wh(6), ...]
    (.let_ "w4" (.mul64 (v# 0) (v# 0))
    -- [w4, w2, p1e, p1h, ul, uu, s0, wh(7), ...]
    (.fma64 (v# 7)
      (.fma64 (v# 0) (.fma64 (v# 7) (.f64 W.wC9) (.f64 W.wC8))
        (.fma64 (v# 1) (.fma64 (v# 7) (.f64 W.wC7) (.f64 W.wC6))
          (.fma64 (v# 7) (.f64 W.wC5) (.f64 W.wC4))))
      (.f64 W.wC3))))
  -- lo: [q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "lo" (.fma64 (.mul64 (v# 6) (.add64 (v# 6) (.add64 (v# 7) (v# 7)))) (v# 0)
    (.add64 (.add64 (.add64 (v# 1) (v# 3)) (.f64 W.wC1l))
      (.fma64 (.f64 W.wC2l) (v# 6) (.mul64 (.f64 W.wC2h) (v# 7)))))
  -- th: [lo, q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "\nth + tl ~ w * P1; then h = s0 + th and l = its error + tl + Ll[j].")
  <| .let_ "th" (.mul64 (v# 7) (v# 3))
  -- tl: [th, lo, q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "tl" (.add64 (.fma64 (v# 8) (v# 4) (.neg64 (v# 0)))
    (.fma64 (.add64 (v# 8) (v# 9)) (v# 1) (.mul64 (v# 9) (v# 4))))
  -- h: [tl, th, lo, q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "h" (.add64 (v# 8) (v# 1))
  -- e: [h, tl, th, lo, q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.let_ "e" (.add64 (.sub64 (v# 9) (v# 0)) (v# 2))
  -- [e, h, tl, th, lo, q, p1e, p1h, ul, uu, s0, wh, zl, zr, r, z, iw, kk, u, ix, x, a]
  (.tcons (v# 1) (.tcons (.add64 (.add64 (v# 0) (v# 2)) (l64TabIR W.Ll (v# 16))) .tnil)))))))))))))))))))))

theorem l64KerIR_eval (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty} (x a : Binary64)
    (ρ : Env Γ) :
    (l64KerIR W).evalP pool (.cons x (.cons a ρ)) = ((l64Ker W x a).1, (l64Ker W x a).2, ()) := by
  simp only [l64KerIR, l64TabIR, Exp.evalP, Env.get]
  rfl

/-- `cr`'s main path around a kernel program, for an accurate path program on the word on top of
the context. -/
def l64CRMainIRK (kerIR : Exp [.f64, .f64, .u64, .f64] (.tup [.f64, .f64]))
    (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.u64, .f64] .f64 :=
  .note (.rem "A subnormal x is scaled by 2^52 (exact); a,")
    <| .note (.rem "subtracted from the exponent, accounts for it.")
  <| .let_ "a" (.ite (.ult (v# 0) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  (.let_ "xp" (.ite (.ult (v# 1) (.word wMinN)) (.mul64 (v# 2)
      (.f64 w2p52)) (v# 2))
  -- [x', a, ux, x]
  (.unpack (names := ["h", "l"]) kerIR
  -- [l, h, x', a, ux, x]
  (.note (.rem "\nZiv's test: do both ends of h + l +- e, e = h * 2^-63, round to the same double?")
  <| .let_ "e" (.mul64 (v# 1) (.f64 wE63))
  -- [e, l, h, x', a, ux, x]
  (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  -- [lb, e, l, h, x', a, ux, x]
  (.let_ "ub" (.add64 (v# 3)
      (.add64 (v# 2) (v# 1)))
  -- [ub, lb, e, l, h, x', a, ux, x]
  (.note (.rem "If not: the accurate path on the word of x', its sign bit set if x was scaled.")
  <| .ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ "w" (.or (.bits64 (v# 5))
        (.ite (.ult (v# 7)
          (.word wMinN)) (.word 0x8000000000000000#64) (.word 0#64)))
      (acc _))
    (v# 1)))))))

/-- An accurate path program that computes `accF` of the word on top of its context. -/
def AccIR64 (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (accF : BitVec 64 → Binary64) : Prop :=
  ∀ (Γ : List Ty) (ρ : Env Γ) (w : BitVec 64),
    (acc Γ).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = accF w

/-- A kernel program that computes `ker` on the two values on top of `cr`'s context. -/
def L64KerIR (kerIR : Exp [.f64, .f64, .u64, .f64] (.tup [.f64, .f64]))
    (ker : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  ∀ (x a : Binary64) (ρ : Env [.u64, .f64]),
    kerIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons a ρ)) =
      ((ker x a).1, (ker x a).2, ())

private theorem l64CRMainIRK_eval {kerIR : Exp [.f64, .f64, .u64, .f64] (.tup [.f64, .f64])}
    {ker : Binary64 → Binary64 → Binary64 × Binary64} (hker : L64KerIR kerIR ker)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (x : Binary64) :
    (l64CRMainIRK kerIR acc).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      l64CRMainFK ker accF x := by
  unfold AccIR64 at hacc
  unfold L64KerIR at hker
  simp only [l64CRMainIRK, l64CRMainFK, l64Pre, Exp.evalP, hker, Env.pushT,
    List.reverseAux, Env.get, decide_eq_true_eq, hacc]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
    simp only [hs, ↓reduceIte] <;> rfl

/-- The whole program around a main path (on `[ux, x]`). -/
def l64ShellIR (main : Exp [.u64, .f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "Positive finite x: the main path. Else -inf at x = +-0,")
    <| .note (.rem "+inf at +inf, NaN for x < 0 and NaN.")
  <| .let_ "ux" (.bits64 (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7fefffffffffffff#64))
    main
    (.ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 1#64))
      (.flag .divByZero (v# 1) (.ofBits64 (.word 0xfff0000000000000#64)))
      (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
        (.ofBits64 (.word 0x7ff0000000000000#64))
        (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))))))

theorem l64ShellIR_eval {main : Exp [.u64, .f64] .f64} {mainF : Binary64 → Binary64}
    (hm : ∀ x : Binary64, main.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = mainF x)
    (x : Binary64) : (l64ShellIR main).eval (.cons x .nil) = l64Shell mainF x := by
  unfold l64ShellIR l64Shell Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hm]

/-- `cr` as a function, around a kernel program. -/
def l64CRFnK (kerIR : Exp [.f64, .f64, .u64, .f64] (.tup [.f64, .f64]))
    (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, l64ShellIR (l64CRMainIRK kerIR acc)⟩

theorem l64CRFnK_run {kerIR : Exp [.f64, .f64, .u64, .f64] (.tup [.f64, .f64])}
    {ker : Binary64 → Binary64 → Binary64 × Binary64} (hker : L64KerIR kerIR ker)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (name : String) (x : Binary64) :
    (l64CRFnK kerIR acc name).run x = l64CRFK ker accF x :=
  l64ShellIR_eval (fun x => l64CRMainIRK_eval hker hacc x) x

/-- `cr` as a function, with the kernel of FMA. -/
def l64CRFn (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  l64CRFnK (l64KerIR W) acc name

theorem l64KerIR_ok (W : L64Words) : L64KerIR (l64KerIR W) (l64Ker W) :=
  fun x a ρ => l64KerIR_eval W _ x a ρ

end Mathri.Log2
