/-
The binary64 `2^x - 1` (`mathri_exp2m1_p0`) as a MathriIR program around the kernel of `exp2`
(`Mathri.Exp2.Ker64`: `(th, fl, sb)` with `th + fl ≈ 2^(x - ie)`, `ie` in the word `sb`), with FMA
(`e64Ker`) or without (`e64nKer`), and its Lean model in round-to-nearest (`shellD`):

    |x| < 2^-60:     y = x·C1                                   C1 = RN(log 2)
    |x| < 2^-7:      y = xh·C1H + (xl·C1H + x·(C1L + x·P2(x)))   xh = hi(x, 28), xh·C1H exact
    -54 ≤ x < 60:    T = th·2^ie,  f = fl·2^ie                  (T exact)
                     (big, small) = x > 0 ? (T, -1) : (-1, T)
                     h = big + small,  e = small - (h - big)     (Fast2Sum: h + e = T - 1)
                     y = h + (e + f)
    60 ≤ x < 1024:   y = (th + fl)·2^ie                          (`-1` is below 2^-60·2^x)
    x < -54:         -1
    x ≥ 1024, ±∞, NaN:   +∞ (overflow), +∞, -1, NaN

`P2` and the coefficients are those of the binary32 programs (`Mathri.Exp2m1.Poly`). The main and
the large paths share the kernel; the program computes both and selects. In the other rounding
modes the C guard runs this program in round-to-nearest.
-/
module

public import Mathri.Exp2m1.Poly
public import Mathri.Exp2.F64.Fn
public import Mathri.F64.Split

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (Ker64 Ker64IR scaleF scaleIR)
open Mathri.NoFma (hi hiIR)

/-! ## The words -/

/-- `2^-60`: below it, `x·C1`. -/
def wT60 : BitVec 64 := 0x3c30000000000000#64
/-- `2^-7`: below it, the tiny path. -/
def wT7 : BitVec 64 := 0x3f80000000000000#64
/-- `60`: from it up, `(th + fl)·2^ie`. -/
def w60 : BitVec 64 := 0x404e000000000000#64
/-- `2^63 - w60`, for the test `w60 ≤ ux < 2^63`. -/
def w60c : BitVec 64 := 0x3fb2000000000000#64
/-- `54`: below `-54`, `-1`. -/
def w54 : BitVec 64 := 0x404b000000000000#64

/-! ## The model in round-to-nearest -/

/-- Round-to-nearest. -/
abbrev RN : Mode := .nearest

/-- `x·C1`, below `2^-60`. -/
noncomputable def superD (x : Binary64) : Binary64 := mul64M RN x (f64w wC1)

/-- The tiny path. -/
noncomputable def tinyD (x : Binary64) : Binary64 :=
  add64M RN (mul64M RN (hi x 28) (f64w wC1H))
    (add64M RN (mul64M RN (sub64M RN x (hi x 28)) (f64w wC1H))
      (mul64M RN x (add64M RN (f64w wC1L) (mul64M RN x (p2M RN x)))))

/-- `2^ie`, from the word `sb` of the kernel. -/
def scW (sb : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (((sb >>> 12) <<< 52) + 0x3ff0000000000000#64).toNat

/-- The main path, `pos` the sign of `x` (`true` for `x > 0`), on the kernel's result `r`. -/
noncomputable def mainD (pos : Bool) (r : Binary64 × Binary64 × BitVec 64) : Binary64 :=
  let T := mul64M RN r.1 (scW r.2.2)
  let f := mul64M RN r.2.1 (scW r.2.2)
  let big := if pos then T else f64w wM1
  let small := if pos then f64w wM1 else T
  let h := add64M RN big small
  add64M RN h (add64M RN (sub64M RN small (sub64M RN h big)) f)

/-- The large path, on the kernel's result `r`. -/
noncomputable def bigD (r : Binary64 × Binary64 × BitVec 64) : Binary64 :=
  scaleF (add64M RN r.1 r.2.1) r.2.2

/-- The whole function around a kernel. -/
noncomputable def shellD (ker : Ker64) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  let pos := decide (ux.toNat < (0x8000000000000000#64).toNat)
  if ax.toNat < wT7.toNat then
    if ax.toNat < wT60.toNat then superD x else tinyD x
  else if ax.toNat < (0x7ff0000000000000#64).toNat then
    if (if pos then ux.toNat < Exp2.wHi64.toNat else ax.toNat < w54.toNat) then
      if ux.toNat < w60.toNat then mainD pos (ker x)
      else if pos then bigD (ker x) else mainD pos (ker x)
    else if pos then ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
    else f64w wM1
  else
    if ux = 0x7ff0000000000000#64 then ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
    else if ux = 0xfff0000000000000#64 then f64w wM1
    else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-! ## The program -/

/-- The tiny path, in the context `[x, ax, ux, x]`. -/
def tinyDIR : Exp [.f64, .u64, .u64, .f64] .f64 :=
  .note (.rem "|x| < 2^-7: xh = high part of x (28 bits), so that xh*C1H is exact; y =") <|
  .note (.rem "xh*C1H + ((x - xh)*C1H + x*(C1L + x*P2(x)))") <|
  .let_ "xh" (hiIR (v# 0) 28)
  -- [xh, x, ax, ux, x]
  (.add64 (.mul64 (v# 0) (.f64 wC1H))
    (.add64 (.mul64 (.sub64 (v# 1) (v# 0)) (.f64 wC1H))
      (.mul64 (v# 1) (.add64 (.f64 wC1L) (.mul64 (v# 1) (.let_ "x" (v# 1) p2IR))))))

/-- The main and the large paths, in the context `[sb, fl, th, x, ax, ux, x]`: both, selected. -/
def mainDIR : Exp [.u64, .f64, .f64, .f64, .u64, .u64, .f64] .f64 :=
  -- sc: [sc, sb, fl, th, x, ax, ux, x]
  .note (.rem "Kernel: 2^x = 2^ie * (th + fl). Scale: T = th*2^ie (exact), f = fl*2^ie") <|
  .let_ "sc" (.ofBits64 (.iadd (.shl (.shr (v# 0) 12) 52) (.word 0x3ff0000000000000#64)))
  -- T: [T, sc, sb, fl, th, ...]
  (.let_ "T" (.mul64 (v# 3) (v# 0))
  -- f: [f, T, sc, sb, fl, th, x, ax, ux, x]
  (.let_ "f" (.mul64 (v# 3) (v# 1))
  -- pos: [pos, f, T, sc, sb, fl, th, x, ax, ux, x]
  (.note (.rem "\n2^x - 1 = T - 1 + f; order by magnitude: (T, -1) for x > 0, else (-1, T)") <|
    .let_ "pos" (.ult (v# 8) (.word 0x8000000000000000#64))
  -- m1: [m1, pos, f, T, ...]
  (.let_ "m1" (.f64 wM1)
  -- big: [big, m1, pos, f, T, ...]
  (.let_ "big" (.ite (v# 1) (v# 3) (v# 0))
  -- small: [small, big, m1, pos, f, T, ...]
  (.let_ "small" (.ite (v# 2) (v# 1) (v# 4))
  -- h: [h, small, big, m1, pos, f, T, sc, sb, fl, th, x, ax, ux, x]
  (.note (.rem "h + e = big + small = T - 1 (Fast2Sum), then y = h + (e + f)") <|
    .let_ "h" (.add64 (v# 1) (v# 0))
  -- y: [y, h, small, big, m1, pos, f, T, sc, sb, fl, th, x, ax, ux, x]
  (.let_ "y" (.add64 (v# 0) (.add64 (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) (v# 5)))
  -- one test for `w60 ≤ ux < 2^63`, the rare large results
  (.note (.rem "60 <= x < 1024: -1 is negligible, return (th + fl) * 2^ie") <|
    .ite (.expect (.ult (.isub (v# 14) (.word w60)) (.word w60c)) false)
    (scaleIR (.add64 (v# 11) (v# 10)) (v# 9)) (v# 0))))))))))

/-- The whole program around a kernel program. -/
def shellDIR (kerIR : Ker64IR) : Exp [.f64] .f64 :=
  .note (.rem "2^x - 1 for double: tiny |x| by series, then exp2 kernel minus 1, then") <|
  .note (.rem "special cases") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, x]
  (.note (.rem "|x| < 2^-7: x*log 2 below 2^-60, else the polynomial") <|
    .ite (.ult (v# 0) (.word wT7))
    (.ite (.ult (v# 0) (.word wT60)) (.mul64 (v# 2) (.f64 wC1)) (.let_ "x" (v# 2) tinyDIR))
    (.note (.rem "\nx finite with -54 <= x < 1024: kernel") <|
      .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.ult (v# 1) (.word Exp2.wHi64))
          (.ult (v# 0) (.word w54)))
        (.let_ "x" (v# 2) (.unpack (names := ["th", "fl", "sb"]) kerIR mainDIR))
        (.note (.rem "x >= 1024: overflow to +inf; x < -54: -1") <|
          .ite (.ult (v# 1) (.word 0x8000000000000000#64))
          (.flag .overflow (.f64 0x7fe0000000000000) (.ofBits64 (.word 0x7ff0000000000000#64)))
          (.f64 wM1)))
      (.note (.rem "+inf -> +inf, -inf -> -1, NaN -> NaN") <|
        .ite (.eq (v# 1) (.word 0x7ff0000000000000#64))
        (.ofBits64 (.word 0x7ff0000000000000#64))
        (.ite (.eq (v# 1) (.word 0xfff0000000000000#64))
          (.f64 wM1)
          (.ofBits64 (.word 0x7ff8000000000000#64)))))))

/-- `mathri_exp2m1_p0` around a kernel program. -/
def p0DFn (kerIR : Ker64IR) (name : String) : Fn1D := ⟨name, shellDIR kerIR⟩

/-! ## The program is the model -/

private theorem tinyDIR_eval (pool : Nat → Binary32) (x : Binary64) (ax ux : BitVec 64) :
    tinyDIR.evalP pool (.cons x (.cons ax (.cons ux (.cons x .nil)))) = tinyD x := by
  simp only [tinyDIR, hiIR, Exp.evalP, Env.get, p2IR_evalP]
  rfl

private theorem w60_test (u : BitVec 64) :
    (u - w60).toNat < w60c.toNat ↔ ¬ u.toNat < w60.toNat ∧ u.toNat < (0x8000000000000000#64).toNat := by
  have h := u.isLt
  rw [BitVec.toNat_sub, show w60.toNat = 0x404e000000000000 from rfl, show w60c.toNat = 0x3fb2000000000000 from rfl,
    show (0x8000000000000000#64).toNat = 0x8000000000000000 from rfl]
  omega

private theorem mainDIR_eval (pool : Nat → Binary32) (r : Binary64 × Binary64 × BitVec 64)
    (x : Binary64) (ax : BitVec 64) :
    mainDIR.evalP pool (.cons r.2.2 (.cons r.2.1 (.cons r.1 (.cons x (.cons ax
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))))))) =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < w60.toNat then
        mainD (decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat <
          (0x8000000000000000#64).toNat)) r
      else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat <
          (0x8000000000000000#64).toNat then bigD r
      else mainD (decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat <
          (0x8000000000000000#64).toNat)) r := by
  simp only [mainDIR, scaleIR, Exp.evalP, Env.get, decide_eq_true_eq, w60_test]
  by_cases h1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < w60.toNat <;>
  by_cases h2 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat <
    (0x8000000000000000#64).toNat <;>
  simp only [h1, h2, ↓reduceIte, decide_true, decide_false] <;> rfl

theorem p0DFn_run {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) (name : String)
    (x : Binary64) : (p0DFn kerIR name).run x = shellD ker x := by
  unfold Ker64IR.Eval at hk
  unfold p0DFn Fn1D.run shellDIR shellD Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hk, Env.pushT, List.reverseAux, tinyDIR_eval]
  rw [mainDIR_eval]
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = ux
  by_cases h1 : ux.toNat < (0x8000000000000000#64).toNat <;>
  by_cases h2 : ux.toNat < Exp2.wHi64.toNat <;>
  by_cases h3 : (ux &&& 0x7fffffffffffffff#64).toNat < w54.toNat <;>
  simp only [h1, h2, h3, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true] <;> rfl

end Mathri.Exp2m1
