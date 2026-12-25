/-
The binary32 `expm1` correctly rounded in every rounding mode with one polynomial (CellPoly,
docs/cellpoly.md and docs/expm1f.md), as a MathriIR program and its Lean model in the mode `m`.
With `ux` the word of `x` and `ax = ux & 0x7fffffff`:

    ax < 2^-25                 rnd(x·(1 + 2^-28)) for x ≥ 0, rnd(x·(1 - 2^-28)) for x < 0
    ax < 2^-10                 rnd(y),  y = x + x²·(1/2 + x·(S3 + x·(S4 + x·S5)))
    -18 < x < 0x1.62e43p6      rnd(y),  y = em (x > 0) or -em/(em + 1) (x < 0)
                               (but y = z at the one word `wEx`)
    x ≤ -18 finite             rnd(-(1 - 2^-27))
    x ≥ 0x1.62e43p6 finite     rnd(2^200)
    +∞: +∞,  -∞: -1,  NaN: NaN

`S3 = RN(1/6)`, `S4 = RN(1/24)`, `S5 = RN(1/120)`; `em ≈ e^|x| - 1` is the kernel of the CellPoly `sinhf`
(`Mathri.Sinh.hcpRedM`, `Mathri.Sinh.hcpEmOf`) on `|x|`, with its words `W`. Every operation is in
the mode `m`, and so is the last rounding `rnd` (`rndM`).
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.Ker
public import Mathri.Expm1.Spec
import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Sinh FloatLib.Floats

/-! ## The words -/

/-- `S3 = RN(1/6)`, `S4 = RN(1/24)` and `S5 = RN(1/120)`. -/
def wS3 : Nat := 0x3fc5555555555555
def wS4 : Nat := 0x3fa5555555555555
def wS5 : Nat := 0x3f81111111111111

/-- `2^-25`, `2^-10` (binary32 words): the ends of the tiny path and of the polynomial. -/
def wCTiny : Nat := 0x33000000
def wCSmall : Nat := 0x3a800000

/-- The one exception (the word of `x ≈ 0.0949`): there the kernel's `y` falls on the midpoint
that ends the cell of `e^x - 1` in `RN` and `RA`; the program returns `y = z` inside the cell. -/
def wEx : Nat := 0x3dc252dd
def wEz : Nat := 0x3fb97aed6fffffff

/-- `18` and `0x1.62e43p6` (binary32 words): the ends of the kernel's range. -/
def wCM18 : Nat := 0x41900000
def wCHi : Nat := 0x42b17218

/-! ## The model -/

section
variable (m : Mode)

/-- The polynomial on `xd = x`: `x + x²·(1/2 + x·(S3 + x·(S4 + x·S5)))`. -/
def crSmallM (xd : Binary64) : Binary64 :=
  add64M m xd (mul64M m (mul64M m xd xd) (add64M m (f64w wHHalf)
    (mul64M m xd (add64M m (f64w wS3) (mul64M m xd (add64M m (f64w wS4) (mul64M m xd (f64w wS5))))))))

/-- The kernel on the word `ux`: `em` on `|x|`, then `-em/(em + 1)` for a negative `x`. -/
def crKerM (W : HCPWords) (ux : BitVec 32) : Binary64 :=
  let neg := decide ((0x7fffffff#32).toNat < ux.toNat)
  let ad := extM m (ExecFloat.Binary.ofNatBits (ux &&& 0x7fffffff#32).toNat)
  let kr := hcpRedM m .sinh ad
  let em := hcpEmOf m W kr.1 kr.2
  if neg then div64M m (-em) (add64M m em (f64w wH1)) else em

/-- The binary64 `y` of the inputs from `2^-25` up to the ends of the kernel's range. -/
def crYM (W : HCPWords) (ux : BitVec 32) : Binary64 :=
  let y := if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wCSmall).toNat then
    crSmallM m (extM m (ExecFloat.Binary.ofNatBits ux.toNat))
  else crKerM m W ux
  if ux = BitVec.ofNat 32 wEx then f64w wEz else y

/-- **The model of the program** in the mode `m`. -/
def crF (W : HCPWords) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let neg := decide ((0x7fffffff#32).toNat < ux.toNat)
  if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wCTiny).toNat then
    rndM m (mul64M m (extM m x) (if neg then f64w wHDn else f64w wHUp))
  else if (ux &&& 0x7fffffff#32).toNat <
      (if neg then BitVec.ofNat 32 wCM18 else BitVec.ofNat 32 wCHi).toNat then
    rndM m (crYM m W ux)
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    rndM m (if neg then f64w wHNSat else f64w wHBig)
  else if ux &&& 0x7fffffff#32 = 0x7f800000#32 then
    (if neg then ExecFloat.Binary.ofNatBits (0xbf800000#32).toNat else x)
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

end

/-! ## The MathriIR -/

/-- The polynomial, in the context `[ux, x]`. -/
def crSmallIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "|x| < 2^-10: y = x + x^2*(1/2 + x*(S3 + x*(S4 + x*S5)))") <|
  .let_ "xd" (.ext (v# 1))
    (.add64 (v# 0) (.mul64 (.mul64 (v# 0) (v# 0)) (.add64 (.f64 wHHalf)
      (.mul64 (v# 0) (.add64 (.f64 wS3) (.mul64 (v# 0) (.add64 (.f64 wS4) (.mul64 (v# 0) (.f64 wS5)))))))))

/-- The core, in the context `[r, k, neg, …]`: `em`, then `-em/(em + 1)` for a negative `x`,
both computed and selected. -/
def crCoreIR {Γ : List Ty} (W : HCPWords) : Exp (.f64 :: .u64 :: .bool :: Γ) .f64 :=
  -- q
  .note (.rem "q ~ 2^r - 1 (polynomial)") <|
  .let_ "q" (hcpPolyIR W)
  -- sc: [q, r, k, neg, …]
  (.note (.rem "\nsc = 2^floor(k/64); te = 2^(k/64) from the table of 2^(j/64) - 1") <|
    .let_ "sc" (.ofBits64 (.iadd (.shl (.shr (v# 2) 6) 52) (.word 0x3ff0000000000000#64)))
  -- tm: [sc, q, r, k, neg, …]
  (.let_ "tm" (.mul64 (.ofBits64 (.table "" W.M (.trunc (.and (v# 3) (.word 63#64))))) (v# 0))
  -- te: [tm, sc, q, r, k, neg, …]
  (.let_ "te" (.add64 (v# 0) (v# 1))
  -- tq: [te, tm, sc, q, r, k, neg, …]
  (.note (.rem "\nem = te*(1 + q) - 1 = e^|x| - 1, keeping tm + (sc - 1) apart from tq =") <|
  .note (.rem "te*q") <|
    .let_ "tq" (.mul64 (v# 0) (v# 3))
  -- em: [tq, te, tm, sc, q, r, k, neg, …]
  (.let_ "em" (.add64 (.add64 (v# 2) (.sub64 (v# 3) (.f64 wH1))) (v# 0))
  -- yn: [em, tq, te, tm, sc, q, r, k, neg, …]
  (.note (.rem "For x < 0: e^x - 1 = -em / (em + 1); both are computed and selected") <|
    .let_ "yn" (.div64 (.neg64 (v# 0)) (.add64 (v# 0) (.f64 wH1)))
  -- [yn, em, tq, te, tm, sc, q, r, k, neg, …]
    (.ite (v# 9) (v# 0) (v# 1))))))))

/-- The kernel, in the context `[ux, x]` (the reduction of `Mathri.Sinh.hcpKerIR`). -/
def crKerIR (W : HCPWords) : Exp [.u32, .f32] .f64 :=
  -- neg
  .note (.rem "Kernel: em = e^|x| - 1, then negate for x < 0") <|
  .let_ "neg" (.ult (.word 0x7fffffff#32) (v# 0))
  -- ad: [neg, ux, x]
  (.let_ "ad" (.ext (.ofBits (.and (v# 1) (.word 0x7fffffff#32))))
  -- t: [ad, neg, …]
  (.note (.rem "\nReduction: |x|/log 2 = k/64 + r, with t = ad/log 2 (29-bit part) and r in") <|
  .note (.rem "[0, 2^-6)") <|
    .let_ "t" (.mul64 (v# 0) (.f64 (hcpIH .sinh)))
  -- sx: [t, ad, neg, …]
  (.let_ "sx" (.add64 (v# 0) (.f64 wHSH))
  -- r0a: [sx, t, ad, neg, …]
  (.let_ "r0a" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wHSH)))
  -- k1: [r0a, sx, t, ad, neg, …]
  (.let_ "k1" (.isub (.and (.bits64 (v# 1)) (.word 0xfffffffffffff#64)) (.word 0x8000000000000#64))
  -- back: [k1, r0a, sx, t, ad, neg, …]
  (.note (.rem "If the rounding went up (r0 < 0), step one cell down") <|
    .let_ "back" (.lt64 (v# 1) (.f64 wH0))
  -- r0b: [back, k1, r0a, sx, t, ad, neg, …]
  (.let_ "r0b" (.let_ "r1" (.add64 (v# 2) (.f64 wH2m6)) (.ite (v# 1) (v# 0) (v# 3)))
  -- k2: [r0b, back, k1, r0a, sx, t, ad, neg, …]
  (.let_ "k2" (.let_ "kd" (.isub (v# 2) (.word 1#64)) (.ite (v# 2) (v# 0) (v# 3)))
  -- small: [k2, r0b, back, k1, r0a, sx, t, ad, neg, …]
  (.note (.rem "For t < 2^-6 use k = 0 and r0 = t, without rounding") <|
    .let_ "small" (.lt64 (v# 6) (.f64 wH2m6))
  -- r0: [small, k2, r0b, back, k1, r0a, sx, t, ad, neg, …]
  (.let_ "r0" (.ite (v# 0) (v# 7) (v# 2))
  -- k: [r0, small, k2, r0b, back, k1, r0a, sx, t, ad, neg, …]
  (.let_ "k" (.ite (v# 1) (.word 0#64) (v# 2))
  -- neg': [k, r0, small, k2, r0b, back, k1, r0a, sx, t, ad, neg, …]
  (.let_ "neg" (v# 11)
  -- k': [neg', k, r0, …, ad (v# 11), …]
  (.let_ "k" (v# 1)
  -- r: [k', neg', k, r0, small, k2, r0b, back, k1, r0a, sx, t, ad, …]
  (.note (.rem "Add the low part of |x|/log 2") <|
    .let_ "r" (.add64 (v# 3) (.mul64 (v# 12) (.f64 (hcpIL .sinh))))
    (crCoreIR W)))))))))))))))

/-- `y`, in the context `[ux, x]`. -/
def crYIR (W : HCPWords) : Exp [.u32, .f32] .f64 :=
  .note (.rem "y: polynomial below 2^-10, else the kernel; one hard input is fixed up") <|
  .let_ "y" (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wCSmall)))
    crSmallIR (crKerIR W))
  (.ite (.eq (v# 1) (.word (BitVec.ofNat 32 wEx))) (.f64 wEz) (v# 0))

/-- The MathriIR of the program. -/
def crIR (W : HCPWords) : Exp [.f32] .f32 :=
  .note (.rem "e^x - 1, correctly rounded in the current rounding mode: every operation") <|
  .note (.rem "uses it") <|
  .let_ "ux" (.bits (v# 0))
  (.note (.rem "|x| < 2^-25: round x*(1 +- 2^-28), which lies in the same rounding cell as") <|
  .note (.rem "e^x - 1") <|
    .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wCTiny)))
    (.rnd (.mul64 (.ext (v# 1))
      (.ite (.ult (.word 0x7fffffff#32) (v# 0)) (.f64 wHDn) (.f64 wHUp))))
    (.note (.rem "\nkernel range -18 < x < 0x1.62e43p6") <|
      .ite (.ult (.and (v# 0) (.word 0x7fffffff#32))
        (.ite (.ult (.word 0x7fffffff#32) (v# 0)) (.word (BitVec.ofNat 32 wCM18))
          (.word (BitVec.ofNat 32 wCHi))))
      (.rnd (crYIR W))
      (.note (.rem "\nOther finite x: -(1 - 2^-27) for x <= -18, else 2^200 (overflow in the") <|
      .note (.rem "rounding mode)") <|
        .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
        (.rnd (.opq64 (.ite (.ult (.word 0x7fffffff#32) (v# 0)) (.f64 wHNSat) (.f64 wHBig))))
        (.note (.rem "+inf -> +inf, -inf -> -1, NaN -> NaN") <|
          .ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
          (.ite (.ult (.word 0x7fffffff#32) (v# 0)) (.ofBits (.word 0xbf800000#32)) (v# 1))
          (.ofBits (.word 0x7fc00000#32))))))

/-- The program. -/
def crFn (W : HCPWords) (name : String) : Fn1 := ⟨name, crIR W⟩

/-! ## The program is the model -/

private theorem crKerIR_evalM (m : Mode) (W : HCPWords) (ux : BitVec 32) (x : Binary32) :
    (crKerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      crKerM m W ux := by
  cases hW : W.fma <;>
  · simp only [crKerIR, crCoreIR, hcpPolyIR, crKerM, hcpEmOf, hcpPolyM, hcpPolyFM, hcpPolyNM, hW,
      Bool.false_eq_true, ite_true, ite_false, Exp.evalM, Env.get]
    rfl

private theorem crSmallIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    crSmallIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      crSmallM m (extM m x) := rfl

/-- **The program in the mode `m` is the model.** -/
theorem crFn_runM (m : Mode) (W : HCPWords) (name : String) (x : Binary32) :
    (crFn W name).runM m x = crF m W x := by
  have hx : (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat :
      Binary32) = x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x),
      ExecFloat.Binary.ofNatBits_toNatBits]
  unfold crFn Fn1.runM crIR crF crYM crYIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, crKerIR_evalM, crSmallIR_evalM, hx]
  rfl

end Mathri.Expm1
