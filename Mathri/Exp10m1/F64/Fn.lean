/-
The binary64 `exp10m1` (`mathri_exp10m1_p0`) as a MathriIR program around a kernel of the binary64
`exp10` (`Mathri.Exp2.Ker64`: `(th, fl, sb)` with `th + fl ≈ 2^(x·log2 10 - ie)`, `ie` in the
word `sb`; `Mathri.Exp10.e10Ker64` with FMA, `Mathri.Exp10.e10nKer64` without), and its Lean model
in round-to-nearest (`shellE`):

    x = ±0:               y = x
    |x| < 2^-8:           s = |x| < 2^-60 ? 2^200 : 1,  xs = x·s   (exact)
                          xh = hi(xs, 28),  S = C1L + x·(c₂ + … + c₇·x^5)
                          y = (xh·C1H + ((xs - xh)·C1H + xs·S))/s  xh·C1H exact
    -54 ≤ x·log2 10 < 60: the main path of `exp2m1` (`Mathri.Exp2m1.mainD`) on the kernel
    60 ≤ x·log2 10:       its large path (`Mathri.Exp2m1.bigD`), up to the overflow threshold
    x·log2 10 < -54:      -1
    x ≥ 0x1.34413509f79ffp8 (the least binary64 above 1024·log10 2), ±∞, NaN:
                          +∞ (overflow), +∞, -1, NaN

The scaling by `2^200` keeps every product of the tiny path in the normal range, so that its
roundings are relative, and the last product rounds once more only on the subnormal grid. The main and the large paths
share the kernel; the program computes both and selects. In the other rounding modes the C guard
runs this program in round-to-nearest.
-/
module

public import Mathri.Exp10m1.Horner
public import Mathri.Exp2m1.F64.Fn
public import Mathri.Exp10.F64.Fn

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (Ker64 Ker64IR scaleF scaleIR)
open Mathri.NoFma (hi hiIR)

/-- The words of the tiny path. -/
structure T64Words where
  /-- `C1H`, the head of `log 10`, 28 bits. -/
  wC1H : Nat
  /-- `S`: `C1L, c₂, …, c₇`, `S(x) = C1L + x·(c₂ + … + x·c₇)`. -/
  S : List Nat

/-! ## The words of the shell -/

/-- `2^-60`: below it, the tiny path scales by `2^200`. -/
def wT60 : BitVec 64 := 0x3c30000000000000#64
/-- `2^-8`: below it, the tiny path. -/
def wT8 : BitVec 64 := 0x3f70000000000000#64
/-- `0x1.20fd21b95826p4`, the least binary64 `c` with `c·log2 10 ≥ 60`. -/
def wP60 : BitVec 64 := 0x40320fd21b958260#64
/-- `2^63 - wP60`, for the test `wP60 ≤ ux < 2^63`. -/
def wP60c : BitVec 64 := 0x3fcdf02de46a7da0#64
/-- `0x1.041704c068efp4`, the least binary64 `c` with `c·log2 10 > 54`. -/
def wM54 : BitVec 64 := 0x403041704c068ef0#64
/-- `2^200`. -/
def w2p200 : Nat := 0x4c70000000000000
/-- `2^-200`. -/
def w2m200 : Nat := 0x3370000000000000

/-! ## The model in round-to-nearest -/

/-- Round-to-nearest. -/
abbrev RN : Mode := .nearest

/-- The scale of the tiny path: `2^200` (`big`) or `1`. -/
def tScale (big : Bool) : Binary64 := if big then f64w w2p200 else f64w wOne64

/-- Its inverse. -/
def tScaleInv (big : Bool) : Binary64 := if big then f64w w2m200 else f64w wOne64

/-- The tiny path, before its last product: `xh·C1H + ((xs - xh)·C1H + xs·S(x))`. -/
noncomputable def tinyZ (m : Mode) (W : T64Words) (big : Bool) (x : Binary64) : Binary64 :=
  let xs := mul64M m x (tScale big)
  let xh := hi xs 28
  add64M m (mul64M m xh (f64w W.wC1H))
    (add64M m (mul64M m (sub64M m xs xh) (f64w W.wC1H)) (mul64M m xs (hornerM m x W.S)))

/-- The tiny path. -/
noncomputable def tinyE (m : Mode) (W : T64Words) (big : Bool) (x : Binary64) : Binary64 :=
  mul64M m (tinyZ m W big x) (tScaleInv big)

/-- The whole function around a kernel. -/
noncomputable def shellE (W : T64Words) (ker : Ker64) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  let pos := decide (ux.toNat < (0x8000000000000000#64).toNat)
  if ax.toNat < wT8.toNat then
    if ax = 0#64 then x
    else tinyE RN W (decide (ax.toNat < wT60.toNat)) x
  else if ax.toNat < (0x7ff0000000000000#64).toNat then
    if (if pos then ux.toNat < Exp10.wHiT64.toNat else ax.toNat < wM54.toNat) then
      if ux.toNat < wP60.toNat then Exp2m1.mainD pos (ker x)
      else if pos then Exp2m1.bigD (ker x) else Exp2m1.mainD pos (ker x)
    else if pos then ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
    else f64w Exp2m1.wM1
  else
    if ux = 0x7ff0000000000000#64 then ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
    else if ux = 0xfff0000000000000#64 then f64w Exp2m1.wM1
    else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-! ## The program -/

/-- The tiny path, in the context `[ax, ux, x]`. -/
def tinyEIR (W : T64Words) : Exp [.u64, .u64, .f64] .f64 :=
  -- big: [big, ax, ux, x]
  .note (.rem "Tiny path, |x| < 2^-8: exp10m1(x) = x*(C1H + S(x)). Below") <|
  .note (.rem "2^-60 x is scaled by 2^200 so that all products stay normal.") <|
  .let_ "big" (.ult (v# 0) (.word wT60))
  -- sc, isc: [isc, sc, big, ax, ux, x]
  (.let_ "sc" (.ite (v# 0) (.f64 w2p200) (.f64 wOne64))
  (.let_ "isc" (.ite (v# 1) (.f64 w2m200) (.f64 wOne64))
  -- xs: [xs, isc, sc, big, ax, ux, x]
  (.let_ "xs" (.mul64 (v# 5) (v# 1))
  -- xh: [xh, xs, isc, sc, big, ax, ux, x]
  (.note (.rem "xh = high part of xs (low 28 bits cleared),") <|
    .note (.rem "so that xh*C1H is exact (C1H has 28 bits).") <|
    .let_ "xh" (hiIR (v# 0) 28)
  -- S: [S, xh, xs, isc, sc, big, ax, ux, x]
  (.let_ "S" (hornerIR (v# 7) W.S)
  (.note (.rem "y = (xh*C1H + ((xs - xh)*C1H + xs*S)) / sc.") <|
    .mul64
    (.add64 (.mul64 (v# 1) (.f64 W.wC1H))
      (.add64 (.mul64 (.sub64 (v# 2) (v# 1)) (.f64 W.wC1H)) (.mul64 (v# 2) (v# 0))))
    (v# 3)))))))

/-- The main and the large paths, in the context `[sb, fl, th, x, ax, ux, x]`: both, selected
(`Mathri.Exp2m1.mainDIR` with the threshold `wP60`). -/
def mainEIR : Exp [.u64, .f64, .f64, .f64, .u64, .u64, .f64] .f64 :=
  -- sc: [sc, sb, fl, th, x, ax, ux, x]
  .note (.rem "Main path: the kernel gives 10^x = 2^ie *") <|
  .note (.rem "(th + fl). T + f = 10^x with sc = 2^ie.") <|
  .let_ "sc" (.ofBits64 (.iadd (.shl (.shr (v# 0) 12) 52) (.word 0x3ff0000000000000#64)))
  -- T: [T, sc, sb, fl, th, ...]
  (.let_ "T" (.mul64 (v# 3) (v# 0))
  -- f: [f, T, sc, sb, fl, th, x, ax, ux, x]
  (.let_ "f" (.mul64 (v# 3) (v# 1))
  -- pos: [pos, f, T, sc, sb, fl, th, x, ax, ux, x]
  (.let_ "pos" (.ult (v# 8) (.word 0x8000000000000000#64))
  -- m1: [m1, pos, f, T, ...]
  (.let_ "m1" (.f64 Exp2m1.wM1)
  -- big: [big, m1, pos, f, T, ...]
  (.note (.rem "T - 1 by a two-sum: big and small are T and -1 in order of magnitude.") <|
    .let_ "big" (.ite (v# 1) (v# 3) (v# 0))
  -- small: [small, big, m1, pos, f, T, ...]
  (.let_ "small" (.ite (v# 2) (v# 1) (v# 4))
  -- h: [h, small, big, m1, pos, f, T, sc, sb, fl, th, x, ax, ux, x]
  (.let_ "h" (.add64 (v# 1) (v# 0))
  -- mv: [mv, h, small, big, m1, pos, f, T, sc, sb, fl, th, x, ax, ux, x]
  (.let_ "mv" (.add64 (v# 0) (.add64 (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) (v# 5)))
  -- one test for `wP60 ≤ ux < 2^63`, the rare large results
  (.note (.rem "Large results (x*log2(10) >= 60): the -1 is below") <|
    .note (.rem "the rounding, so just scale th + fl by 2^ie.") <|
    .ite (.expect (.ult (.isub (v# 14) (.word wP60)) (.word wP60c)) false)
    (scaleIR (.add64 (v# 11) (v# 10)) (v# 9)) (v# 0))))))))))

/-- The whole program around a kernel program. -/
def shellEIR (W : T64Words) (kerIR : Ker64IR) : Exp [.f64] .f64 :=
  .note (.rem "exp10m1(x) = 10^x - 1. Dispatch on the word") <|
  .note (.rem "ux of x and on ax = ux without the sign bit.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, x]
  (.note (.rem "\n|x| < 2^-8: x = +-0 returns x, else the tiny path.") <|
    .ite (.ult (v# 0) (.word wT8))
    (.ite (.eq (v# 0) (.word 0#64)) (v# 2) (tinyEIR W))
    (.note (.rem "\nFinite x: the kernel range is x <") <|
      .note (.rem "0x1.34413509f79ffp8 and x > -0x1.041704c068efp4.") <|
      .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.ult (v# 1) (.word Exp10.wHiT64))
          (.ult (v# 0) (.word wM54)))
        (.let_ "x" (v# 2) (.unpack (names := ["th", "fl", "sb"]) kerIR mainEIR))
        (.note (.rem "Outside: overflow to +inf, or -1.") <|
          .ite (.ult (v# 1) (.word 0x8000000000000000#64))
          (.flag .overflow (.f64 0x7fe0000000000000) (.ofBits64 (.word 0x7ff0000000000000#64)))
          (.f64 Exp2m1.wM1)))
      (.note (.rem "\n+inf, -inf, NaN.") <|
        .ite (.eq (v# 1) (.word 0x7ff0000000000000#64))
        (.ofBits64 (.word 0x7ff0000000000000#64))
        (.ite (.eq (v# 1) (.word 0xfff0000000000000#64))
          (.f64 Exp2m1.wM1)
          (.ofBits64 (.word 0x7ff8000000000000#64)))))))

/-- `mathri_exp10m1_p0` around a kernel program. -/
def p0EFn (W : T64Words) (kerIR : Ker64IR) (name : String) : Fn1D := ⟨name, shellEIR W kerIR⟩

/-! ## The program is the model -/

private theorem tinyEIR_eval (pool : Nat → Binary32) (W : T64Words) (x : Binary64) (ax ux : BitVec 64) :
    (tinyEIR W).evalP pool (.cons ax (.cons ux (.cons x .nil))) =
      tinyE RN W (decide (ax.toNat < wT60.toNat)) x := by
  simp only [tinyEIR, hiIR, Exp.evalP, Env.get, hornerIR_evalP]
  by_cases h : ax.toNat < wT60.toNat <;>
  simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> rfl

private theorem wP60_test (u : BitVec 64) :
    (u - wP60).toNat < wP60c.toNat ↔ ¬ u.toNat < wP60.toNat ∧ u.toNat < (0x8000000000000000#64).toNat := by
  have h := u.isLt
  rw [BitVec.toNat_sub, show wP60.toNat = 0x40320fd21b958260 from rfl, show wP60c.toNat = 0x3fcdf02de46a7da0 from rfl,
    show (0x8000000000000000#64).toNat = 0x8000000000000000 from rfl]
  omega

private theorem mainEIR_eval (pool : Nat → Binary32) (r : Binary64 × Binary64 × BitVec 64)
    (x : Binary64) (ax : BitVec 64) :
    mainEIR.evalP pool (.cons r.2.2 (.cons r.2.1 (.cons r.1 (.cons x (.cons ax
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))))))) =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wP60.toNat then
        Exp2m1.mainD (decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat <
          (0x8000000000000000#64).toNat)) r
      else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat <
          (0x8000000000000000#64).toNat then Exp2m1.bigD r
      else Exp2m1.mainD (decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat <
          (0x8000000000000000#64).toNat)) r := by
  simp only [mainEIR, scaleIR, Exp.evalP, Env.get, decide_eq_true_eq, wP60_test]
  by_cases h1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wP60.toNat <;>
  by_cases h2 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat <
    (0x8000000000000000#64).toNat <;>
  simp only [h1, h2, ↓reduceIte, decide_true, decide_false] <;> rfl

theorem p0EFn_run (W : T64Words) {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker)
    (name : String) (x : Binary64) : (p0EFn W kerIR name).run x = shellE W ker x := by
  unfold Ker64IR.Eval at hk
  unfold p0EFn Fn1D.run shellEIR shellE Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hk, Env.pushT, List.reverseAux, tinyEIR_eval]
  rw [mainEIR_eval]
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = ux
  by_cases h1 : ux.toNat < (0x8000000000000000#64).toNat <;>
  by_cases h2 : ux.toNat < Exp10.wHiT64.toNat <;>
  by_cases h3 : (ux &&& 0x7fffffffffffffff#64).toNat < wM54.toNat <;>
  simp only [h1, h2, h3, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true]

end Mathri.Exp10m1
