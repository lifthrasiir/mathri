/-
The correctly rounded binary64 `exp10m1` (`mathri_exp10m1_cr`) as a MathriIR program, and its Lean
model, around a kernel of the binary64 `exp10` (`Mathri.Exp2.Ker64` on `X = x·log2 10`), a Horner
scheme and a product error of `expm1`'s polynomial path, the exact error `zlo` of `x·C1H`, and one
accurate path on the word of `x` (`Mathri.Exp2.AccIR`):

    ux = bits(x), ax = ux without its sign
    ax < 2^-480                       x = ±0: x;  else the accurate path, underflow when subnormal
    ax < 2^-55                        the tiny path, Ziv's test
    ax < 0x1.bp-6                     the polynomial path, Ziv's test
    x < 0x1.34413509f79ffp8           the exp path, Ziv's test             (the least binary64
                                                                             above 1024·log10 2)
    x ≥ 0x1.34413509f79ffp8, +∞       +∞                                    (overflow for finite x)
    -0x1.041704c068efp4 < x           the exp path, Ziv's test
    x ≤ -0x1.041704c068efp4           -1 + 2^-60, which is -1               (inexact)
    -∞, NaN                           -1, NaN

The small paths keep `z = x·log 10` as `zh + zl`, `zh = RN(x·C1H)`, `zl = (x·C1H - zh) + x·C1L`,
`C1H + C1L ≈ log 10`:

    tiny:   s = zh,  l = zl + zh·(zh/2),  w = |zh|·2^-100
    poly:   (s, l0, w0) = expm1's polynomial pair on zh (`Mathri.Expm1.emPolyP`)
            l = l0 + (zl + zl·s),  w = (w0 + w0) + |zh|·2^-100

since `e^z - 1 = (e^zh - 1) + e^zh·(e^zl - 1)` and `e^zh ≈ 1 + s`. The exp path is `expm1`'s
(`Mathri.Expm1.emExpP`) on the kernel of `exp10`, with `2^-ie` dropped from `x = 300` up.
Ziv's test returns `RN(s + (l - w))` when it equals `RN(s + (l + w))`, scaled back on the exp
path, and calls the accurate path otherwise.
-/
module

public import Mathri.Expm1.F64.Fn
public import Mathri.Exp10m1.Spec
public import Mathri.Exp10.F64.Fn

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 f64w)
open Mathri.Expm1 (emPolyP emPolyIR emPolyIR_eval emAbs emZiv emFin wordOf wHalfE wK62 mlo64)

/-! ## The words -/

/-- `C1H = RN(log 10)`. -/
def wL10H : Nat := 0x40026bb1bbb55516
/-- `C1L = RN(log 10 - C1H)`. -/
def wL10L : Nat := 0xbcaf48ad494ea3e9
/-- `2^-100`, the width of the small paths relative to `|zh|`. -/
def wK100 : Nat := 0x39b0000000000000
/-- `2^-55`: below it, the tiny path. -/
def wT55 : BitVec 64 := 0x3c80000000000000#64
/-- `0x1.bp-6 = 27/1024`: below it, the polynomial path (`|zh| < 1/16`). -/
def wXT : BitVec 64 := 0x3f9b000000000000#64
/-- `300`: from it up, the exp path drops `2^-ie`. -/
def w300 : BitVec 64 := 0x4072c00000000000#64
/-- The word of `-0x1.041704c068efp4`: from it up (negative words), `-1`. -/
def wLoN : BitVec 64 := 0xc03041704c068ef0#64
/-- The magnitude of `wLoN`: below it, the exp path whatever the sign. -/
def wALoN : BitVec 64 := 0x403041704c068ef0#64
/-- `2^-480`: below it, the accurate path (`zh·zh` and `|zh|·2^-100` stay normal from it up). -/
def wT0 : BitVec 64 := 0x21f0000000000000#64
/-- `2^1016`: `x·2^1016` overflows from `x ≥ 308` up. -/
def w2p1016 : Nat := 0x7f70000000000000

/-! ## The model -/

/-- `(zh, zl)`, with the exact error `zlo x zh = x·C1H - zh`. -/
def zPair (zlo : Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 × Binary64 :=
  let zh := x * d64 wL10H
  (zh, zlo x zh + x * d64 wL10L)

/-- The tiny path's `(s, l, w)`. -/
def tinyP (zlo : Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let p := zPair zlo x
  (p.1, p.2 + p.1 * (p.1 * d64 wHalfE), emAbs p.1 * d64 wK100)

/-- The polynomial path's `(s, l, w)`. -/
def polyP (hor : Binary64 → Binary64) (lo : Binary64 → Binary64 → Binary64 → Binary64)
    (zlo : Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let p := zPair zlo x
  let q := emPolyP hor lo p.1
  (q.1, q.2.1 + (p.2 + p.2 * q.1), q.2.2 + q.2.2 + emAbs p.1 * d64 wK100)

/-- The exp path's `(s, l, w, K)`: `Mathri.Expm1.emExpP` with `300` for `709`. -/
def expP (ker : Ker64) (x : Binary64) : Binary64 × Binary64 × Binary64 × BitVec 64 :=
  let r := ker x
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let K := (r.2.2 >>> 12) <<< 52
  let m : Binary64 := ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 - K).toNat
  let neg := (0x7fffffffffffffff#64).toNat < ux.toNat
  let A := if neg then m else r.1
  let B := if neg then r.1 else if ux.toNat < w300.toNat then m else d64 0
  let F := if neg then -r.2.1 else r.2.1
  let s := A - B
  (s, A - s - B + F, A * d64 wK62, K)

/-- The tiny path with Ziv's test. -/
def crTinyF (zlo : Binary64 → Binary64 → Binary64) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 :=
  let p := tinyP zlo x
  emZiv id acc (wordOf x) p.1 p.2.1 p.2.2

/-- The polynomial path with Ziv's test. -/
def crPolyF (hor : Binary64 → Binary64) (lo : Binary64 → Binary64 → Binary64 → Binary64)
    (zlo : Binary64 → Binary64 → Binary64) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  let p := polyP hor lo zlo x
  emZiv id acc (wordOf x) p.1 p.2.1 p.2.2

/-- The exp path with Ziv's test. -/
def crExpF (ker : Ker64) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  let p := expP ker x
  emZiv (emFin x p.2.2.2) acc (wordOf x) p.1 p.2.1 p.2.2.1

/-- The whole function around the paths. -/
def crG (tiny poly ex : Binary64 → Binary64) (acc : BitVec 64 → Binary64)
    (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < wT0.toNat then (if ax = 0#64 then x else acc ux)
  else if ax.toNat < wXT.toNat then (if ax.toNat < wT55.toNat then tiny x else poly x)
  else if ux.toNat < Exp10.wHiT64.toNat then ex x
  else if ux.toNat < (0x8000000000000000#64).toNat then
    if ux.toNat < (0x7ff0000000000001#64).toNat then ExecFloat.Binary.ofNatBits 0x7ff0000000000000
    else ExecFloat.Binary.ofNatBits 0x7ff8000000000000
  else if ux.toNat < wLoN.toNat then ex x
  else if ux.toNat < (0xfff0000000000000#64).toNat then mlo64
  else if ux.toNat < (0xfff0000000000001#64).toNat then mone64
  else ExecFloat.Binary.ofNatBits 0x7ff8000000000000

/-- `cr`. -/
def crF (ker : Ker64) (hor : Binary64 → Binary64)
    (lo : Binary64 → Binary64 → Binary64 → Binary64) (zlo : Binary64 → Binary64 → Binary64)
    (acc : BitVec 64 → Binary64) : Binary64 → Binary64 :=
  crG (crTinyF zlo acc) (crPolyF hor lo zlo acc) (crExpF ker acc) acc

/-! ## The program -/

/-- The small paths' context: `zl, zh, ax, ux, x`. -/
abbrev SmCtx : List Ty := [.f64, .f64, .u64, .u64, .f64]

/-- Ziv's test on a triple `(s, l, w)` of the small paths, with the accurate path on `ux`. -/
def smZivIR (t : Exp SmCtx (.tup [.f64, .f64, .f64])) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp SmCtx .f64 :=
  .unpack (names := ["s", "l", "w"]) t
  -- [w, l, s, zl, zh, ax, ux, x]
  (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  -- [lb, w, l, s, zl, zh, ax, ux, x]
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
  -- [ub, lb, w, l, s, zl, zh, ax, ux, x]
  (.note (.rem "Ziv test: lb = s + (l - w) and ub = s + (l + w) bound the result.") <|
    .note (.rem "If they differ, the accurate path decides; otherwise return lb.") <|
    .ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ "ux" (v# 8) (acc _))
    (v# 1))))

/-- `|a|` through the word. -/
def absIR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.and (.bits64 a) (.word 0x7fffffffffffffff#64))

/-- The tiny path's triple. -/
def tinyTupIR : Exp SmCtx (.tup [.f64, .f64, .f64]) :=
  .tcons (v# 1)
    (.tcons (.add64 (v# 0) (.mul64 (v# 1) (.mul64 (v# 1) (.f64 wHalfE))))
      (.tcons (.mul64 (absIR (v# 1)) (.f64 wK100)) .tnil))

/-- The polynomial path's triple. -/
def polyTupIR (horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
    (loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64) :
    Exp SmCtx (.tup [.f64, .f64, .f64]) :=
  .unpack (names := ["s", "l0", "w0"]) (.let_ "zh" (v# 1) (emPolyIR horIR loIR))
  -- [w0, l0, s, zl, zh, ax, ux, x]
  (.tcons (v# 2)
    (.tcons (.add64 (v# 1) (.add64 (v# 3) (.mul64 (v# 3) (v# 2))))
      (.tcons (.add64 (.add64 (v# 0) (v# 0)) (.mul64 (absIR (v# 4)) (.f64 wK100))) .tnil)))

/-- The small paths, in the context `[ax, ux, x]`, with `zloIR` on `[zh, x, …]`. -/
def smallIR (zloIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: Γ) .f64)
    (horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
    (loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64)
    (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.u64, .u64, .f64] .f64 :=
  -- zh: [zh, ax, ux, x]
  .note (.rem "Small arguments: z = x*log(10) as zh + zl, with zh = x*C1H") <|
  .note (.rem "rounded and zl = (x*C1H - zh) + x*C1L, C1H + C1L = log(10).") <|
  .let_ "zh" (.mul64 (v# 2) (.f64 wL10H))
  -- zl: [zl, zh, ax, ux, x]
  (.let_ "zl" (.add64 (.let_ "x" (v# 3) (.let_ "zh" (v# 1) zloIR)) (.mul64 (v# 3) (.f64 wL10L)))
  (.note (.rem "|x| < 2^-55: e^z - 1 = zh + zl + zh^2/2 is enough (tiny path).") <|
    .note (.rem "Else the polynomial path of expm1 on zh, corrected by zl.") <|
    .ite (.ult (v# 2) (.word wT55)) (smZivIR tinyTupIR acc) (smZivIR (polyTupIR horIR loIR) acc)))

/-- The exp path's tuple `(s, l, w, K)` on `x` on top of the context (`Mathri.Expm1.emExpIR` with
`300`). -/
def expIR (kerIR : Ker64IR) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .f64, .u64]) :=
  -- [sb, fl, th, x]
  .unpack (names := ["th", "fl", "sb"]) kerIR
  -- K: [K, sb, fl, th, x]
  (.note (.rem "\nExp path: 10^x = 2^ie * (th + fl), and 10^x - 1 = 2^ie * (th + fl -") <|
    .note (.rem "2^-ie). K = ie*2^52 is the exponent as a word increment; m = 2^-ie.") <|
    .let_ "K" (.shl (.shr (v# 0) 12) 52)
  -- m: [m, K, sb, fl, th, x]
  (.let_ "m" (.ofBits64 (.isub (.word 0x3ff0000000000000#64) (v# 0)))
  -- ux: [ux, m, K, sb, fl, th, x]
  (.let_ "ux" (.bits64 (v# 5))
  -- A: [A, ux, m, K, sb, fl, th, x]
  (.note (.rem "Order the subtraction A - B: th - m for x > 0 (m dropped from x") <|
    .note (.rem "= 300 up), m - th for x < 0 (the sign is restored at the end).") <|
    .let_ "A" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 0)) (v# 1) (v# 5))
  -- B: [B, A, ux, m, K, sb, fl, th, x]
  (.let_ "B" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 1)) (v# 6)
      (.ite (.ult (v# 1) (.word w300)) (v# 2) (.f64 0)))
  -- F: [F, B, A, ux, m, K, sb, fl, th, x]
  (.let_ "F" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 2)) (.neg64 (v# 6)) (v# 6))
  -- s: [s, F, B, A, …]
  (.note (.rem "s + l: s = A - B rounded, l = its rounding error plus the") <|
    .note (.rem "low part of the kernel; w = width of the error bound.") <|
    .let_ "s" (.sub64 (v# 2) (v# 1))
  (.tcons (v# 0)
    (.tcons (.add64 (.sub64 (.sub64 (v# 3) (v# 0)) (v# 2)) (v# 1))
      (.tcons (.mul64 (v# 3) (.f64 wK62))
        (.tcons (v# 6) .tnil)))))))))))

/-- The exp path with Ziv's test, on `x` on top of the context. -/
def expCRIR (kerIR : Ker64IR) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.f64 :: Γ) .f64 :=
  -- [K, w, l, s, x, …]
  .note (.rem "Ziv test on the exp path: lb = s + (l - w), ub = s + (l + w).") <|
  .unpack (names := ["s", "l", "w", "K"]) (expIR kerIR)
  -- [lb, K, w, l, s, x, …]
  (.let_ "lb" (.add64 (v# 3) (.sub64 (v# 2) (v# 1)))
  -- [ub, lb, K, w, l, s, x, …]
  (.let_ "ub" (.add64 (v# 4) (.add64 (v# 3) (v# 2)))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ "ux" (.bits64 (v# 6)) (acc _))
    -- [r, ub, lb, K, w, l, s, x, …]
    (.note (.rem "Both bounds round alike: add K to the exponent and restore the sign of x.") <|
      .let_ "r" (.ofBits64 (.iadd (.bits64 (v# 1)) (v# 2)))
      (.ite (.ult (.bits64 (v# 7)) (.word 0x8000000000000000#64)) (v# 0) (.neg64 (v# 0)))))))

/-- The whole program around the paths. -/
def crIRG (small : Exp [.u64, .u64, .f64] .f64)
    (ex : Exp [.f64, .u64, .u64, .f64] .f64) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] .f64 :=
  .note (.rem "exp10m1(x) = 10^x - 1, correctly rounded. Dispatch on") <|
  .note (.rem "the word ux of x and on ax = ux without the sign bit.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, x]
  (.note (.rem "\n|x| < 2^-480: x = +-0 returns x; otherwise the accurate path.") <|
    .ite (.ult (v# 0) (.word wT0))
    (.ite (.eq (v# 0) (.word 0#64)) (v# 2)
      -- the result is subnormal below `2^-1022·log10 e`: underflow
      (.let_ "y" (.let_ "ux" (v# 1) (acc _)) (.flag .underflow (v# 0) (v# 0))))
    (.note (.rem "\n|x| < 27/1024: the small paths (tiny or polynomial).") <|
      .ite (.ult (v# 0) (.word wXT)) small
      -- `|x|` below `0x1.041704c068efp4` first, so that the branch does not depend on the sign
      (.note (.rem "\nThe exp path, up to the overflow threshold 1024*log10(2) for x > 0.") <|
        .ite (.ult (v# 0) (.word wALoN)) (.let_ "x" (v# 2) ex)
      (.ite (.ult (v# 1) (.word Exp10.wHiT64)) (.let_ "x" (v# 2) ex)
        (.note (.rem "\nx at or above the overflow threshold, +inf, NaN.") <|
          .ite (.ult (v# 1) (.word 0x8000000000000000#64))
          (.ite (.ult (v# 1) (.word 0x7ff0000000000001#64))
            -- `x·2^1016` overflows for a finite `x ≥ 308`, not for `+∞`
            (.flag .overflow (.mul64 (v# 2) (.f64 w2p1016))
              (.ofBits64 (.word 0x7ff0000000000000#64)))
            (.ofBits64 (.word 0x7ff8000000000000#64)))
          (.note (.rem "\nNegative x: the exp path down to -0x1.041704c068efp4,") <|
            .note (.rem "below it the result rounds to -1.") <|
            .ite (.ult (v# 1) (.word wLoN)) (.let_ "x" (v# 2) ex)
            -- `-1 + 2^-60` is inexact on a finite `x`, and rounds to `-1`
            (.ite (.ult (v# 1) (.word 0xfff0000000000000#64))
              (.add64 (.f64 0xbff0000000000000) (.opq64 (.f64 0x3c30000000000000)))
              (.ite (.ult (v# 1) (.word 0xfff0000000000001#64))
                (.ofBits64 (.word 0xbff0000000000000#64))
                (.ofBits64 (.word 0x7ff8000000000000#64)))))))))))

/-- Below `|x| < 0x1.041704c068efp4` the shell takes the exp path whatever the sign. -/
theorem wALoN_skip (u : BitVec 64) (h : (u &&& 0x7fffffffffffffff#64).toNat < wALoN.toNat) :
    u.toNat < Exp10.wHiT64.toNat ∨
      (¬ u.toNat < (0x8000000000000000#64).toNat ∧ u.toNat < wLoN.toNat) := by
  have hm : (u &&& 0x7fffffffffffffff#64).toNat = u.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 by rfl]
    exact Nat.and_two_pow_sub_one_eq_mod _ 63
  have hu := u.isLt
  simp only [wALoN, Exp10.wHiT64, wLoN, BitVec.toNat_ofNat, hm] at h ⊢
  omega

/-- `cr` as a program. -/
def crFn (kerIR : Ker64IR) (horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
    (loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64)
    (zloIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: Γ) .f64)
    (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, crIRG (smallIR zloIR horIR loIR acc) (expCRIR kerIR acc) acc⟩

/-! ## The program is the model -/

section
variable {kerIR : Ker64IR} {ker : Ker64} (hk : Ker64IR.Eval kerIR ker)
  {horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64} {hor : Binary64 → Binary64}
  (hh : ∀ {Γ : List Ty} (x : Binary64) (ρ : Env Γ),
    (horIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = hor x)
  {loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64}
  {lo : Binary64 → Binary64 → Binary64 → Binary64}
  (hl : ∀ {Γ : List Ty} (x hx x2h : Binary64) (ρ : Env Γ),
    (loIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x2h (.cons hx (.cons x ρ))) =
      lo x hx x2h)
  {zloIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: Γ) .f64} {zlo : Binary64 → Binary64 → Binary64}
  (hz : ∀ {Γ : List Ty} (x zh : Binary64) (ρ : Env Γ),
    (zloIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons zh (.cons x ρ)) = zlo x zh)
  {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64} (ha : AccIR acc accF)

include hk in
private theorem expIR_eval {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (expIR kerIR).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) =
      ((expP ker x).1, (expP ker x).2.1, (expP ker x).2.2.1, (expP ker x).2.2.2, ()) := by
  unfold Ker64IR.Eval at hk
  simp only [expIR, expP, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq]

include hk ha in
private theorem expCRIR_eval {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (expCRIR kerIR acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = crExpF ker accF x := by
  unfold AccIR at ha
  simp only [expCRIR, crExpF, emZiv, Exp.evalP, expIR_eval hk, Env.pushT, List.reverseAux, Env.get,
    decide_eq_true_eq, ha]
  rfl

include hh hl hz ha in
private theorem smallIR_eval (x : Binary64) :
    (smallIR zloIR horIR loIR acc).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wT55.toNat
      then crTinyF zlo accF x else crPolyF hor lo zlo accF x := by
  unfold AccIR at ha
  simp only [smallIR, smZivIR, tinyTupIR, polyTupIR, absIR, Exp.evalP, Env.get, decide_eq_true_eq,
    hz, emPolyIR_eval hh hl, Env.pushT, List.reverseAux, ha]
  by_cases h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
    wT55.toNat
  · simp only [h, ite_true]; rfl
  · simp only [h, ite_false]; rfl

include hk hh hl hz ha in
theorem crFn_run (name : String) (x : Binary64) :
    (crFn kerIR horIR loIR zloIR acc name).run x = crF ker hor lo zlo accF x := by
  have hs := smallIR_eval hh hl hz ha x
  have he := fun (ρ : Env [.u64, .u64, .f64]) => expCRIR_eval hk ha (Γ := [.u64, .u64, .f64]) x ρ
  unfold AccIR at ha
  unfold crFn Fn1D.run crIRG crF crG Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, ha, hs, he]
  rw [Mathri.Expm1.ite_skip (wALoN_skip _)]
  rfl

end

end Mathri.Exp10m1
