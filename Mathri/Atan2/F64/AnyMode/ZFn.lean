/-
The binary64 `atan2` rounded in the caller's mode, or NaN, on the rows of `mathri_atan2_cr` with one division: the first
stage of `Mathri.Atan2.F64.CR.ZInst` in its frame, with the kernel `zmK` and the ending `Mathri.F64.zivDD`. On the row `t`,
`h + l = σ·arctan t`, the constant `c + cl` and the operands, `b` in `[1/2, 1]`:

    p + e = t·b,  nh = a - p,  D + Dl = σ·(b + t·a)           nh - e = a - t·b exactly
    R = 1/D,  z = nh·R,  r = ((nh - z·D) - e) - z·Dl          z + R·r is the quotient
    fh = c + h,  fl = (cl + l) + ((c - fh) + h)
    s = fh + z,  L = z³·P(z²) + (R·r + fl) + ((fh - s) + z)

Outside the frame it is one step off `±π/2` or `±π` in the mode (`farCV`), or else `aoCRFn`.
-/
module

public import Mathri.Atan2.F64.AnyMode.Fn
public import Mathri.Atan2.F64.AnyMode.RowFn
public import Mathri.Atan2.F64.CR.ZEnd
public import Mathri.Atan2.F64.CR.ZInst
public import Mathri.F64.ModeOut

@[expose] public section

namespace Mathri.Atan2.F64.AnyMode

open Mathri.IR Mathri.Atan Mathri.Atan2 Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

noncomputable section

/-- `(z, R, r)` on the row and the operands. -/
def zmQuot (m : Mode) (t as bs a b : Binary64) : Binary64 × Binary64 × Binary64 :=
  let p := ExecFloat.Binary.mul t b m
  let e := ExecFloat.Binary.fma t b (-p) m
  let nh := ExecFloat.Binary.sub a p m
  let D := ExecFloat.Binary.fma t as bs m
  let Dl := ExecFloat.Binary.fma t as (ExecFloat.Binary.sub bs D m) m
  let R := ExecFloat.Binary.div (d64 wOne64) D m
  let z := ExecFloat.Binary.mul nh R m
  (z, R, ExecFloat.Binary.fma (-z) Dl (ExecFloat.Binary.sub (ExecFloat.Binary.fma (-z) D nh m) e m) m)

/-- The polynomial. -/
def zmP (W : A64CRWords) (m : Mode) (s : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.mul s s m) (ExecFloat.Binary.fma s (d64 W.wC9) (d64 W.wC7) m)
    (ExecFloat.Binary.fma s (d64 W.wC5) (d64 W.wC3) m) m

/-- `(fh, fl)`, the angle of the row and the constant. -/
def zmFront (m : Mode) (h l c cl : Binary64) : Binary64 × Binary64 :=
  let fh := ExecFloat.Binary.add c h m
  (fh, ExecFloat.Binary.add (ExecFloat.Binary.add cl l m)
    (ExecFloat.Binary.add (ExecFloat.Binary.sub c fh m) h m) m)

/-- `(s, L)` from `fh`, `z` and the small terms `x1`. -/
def zmEnd (W : A64CRWords) (m : Mode) (fh z x1 : Binary64) : Binary64 × Binary64 :=
  let s2 := ExecFloat.Binary.mul z z m
  let s := ExecFloat.Binary.add fh z m
  (s, ExecFloat.Binary.add (ExecFloat.Binary.fma (ExecFloat.Binary.mul z s2 m) (zmP W m s2) x1 m)
    (ExecFloat.Binary.add (ExecFloat.Binary.sub fh s m) z m) m)

/-- The kernel: `s + L` close to `atan2(y, x)`. -/
def zmK (W : A64CRWords) (m : Mode) : Z2Ker := fun t h l c cl as bs a b =>
  let q := zmQuot m t as bs a b
  let f := zmFront m h l c cl
  zmEnd W m f.1 q.1 (ExecFloat.Binary.fma q.2.1 q.2.2 f.2 m)

end

/-- `zmK`, on `[cl, c, l, h, t, bs, as, b, a, …]`. -/
def zmKIR (W : A64CRWords) {Γ : List Ty} : Exp (Z2Ctx Γ) (.tup [.f64, .f64]) :=
  .note (.rem "p + pe = t*b, nh - pe = a - t*b exactly; D + Dl = b + t*a, with the sign.") <|
  .let_ "p" (.mul64 (v# 4) (v# 7))
  -- [p, cl, c, l, h, t, bs, as, b, a]
  (.let_ "pe" (.fma64 (v# 5) (v# 8) (.neg64 (v# 0)))
  -- [pe, p, cl, c, l, h, t, bs, as, b, a]
  (.let_ "nh" (.sub64 (v# 10) (v# 1))
  -- [nh, pe, p, cl, c, l, h, t, bs, as, b, a]
  (.let_ "D" (.fma64 (v# 7) (v# 9) (v# 8))
  -- [D, nh, pe, p, cl, c, l, h, t, bs, as, b, a]
  (.let_ "Dl" (.fma64 (v# 8) (v# 10) (.sub64 (v# 9) (v# 0)))
  -- [Dl, D, nh, pe, p, cl, c, l, h, t, …]
  (.note (.rem "z + R*r = (a - t*b)/(b + t*a): the tangent left after t.") <|
   .let_ "R" (.div64 (.f64 wOne64) (v# 1))
  (.let_ "z" (.mul64 (v# 3) (v# 0))
  -- [z, R, Dl, D, nh, pe, p, cl, c, l, h, t, …]
  (.let_ "r" (.fma64 (.neg64 (v# 0)) (v# 2) (.sub64 (.fma64 (.neg64 (v# 0)) (v# 3) (v# 4)) (v# 5)))
  -- [r, z, R, Dl, D, nh, pe, p, cl, c, l, h, t, …]
  (.note (.rem "fh + fl: the constant c + cl plus atan(t) = h + l.") <|
   .let_ "fh" (.add64 (v# 9) (v# 11))
  -- [fh, r, z, R, Dl, D, nh, pe, p, cl, c, l, h, t, …]
  (.let_ "fl" (.add64 (.add64 (v# 9) (v# 11)) (.add64 (.sub64 (v# 10) (v# 0)) (v# 12)))
  -- [fl, fh, r, z, R, …]
  (.let_ "x1" (.fma64 (v# 4) (v# 2) (v# 0))
  -- [x1, fl, fh, r, z, R, …]
  (.let_ "s2" (.mul64 (v# 4) (v# 4))
  (.note (.rem "Result s + L = fh + fl + atan(z) + R*r; atan(z) ~ z + z^3*P(z^2).") <|
   .let_ "s" (.add64 (v# 3) (v# 5))
  -- [s, s2, x1, fl, fh, r, z, R, …]
  (.let_ "P" (.fma64 (.mul64 (v# 1) (v# 1)) (.fma64 (v# 1) (.f64 W.wC9) (.f64 W.wC7))
      (.fma64 (v# 1) (.f64 W.wC5) (.f64 W.wC3)))
  -- [P, s, s2, x1, fl, fh, r, z, R, …]
  (.tcons (v# 1) (.tcons (.add64 (.fma64 (.mul64 (v# 7) (v# 2)) (v# 0) (v# 3))
    (.add64 (.sub64 (v# 5) (v# 1)) (v# 7))) .tnil)))))))))))))))

theorem zmKIR_evalM (W : A64CRWords) {Γ : List Ty} (m : Mode) (pool : Nat → Binary32)
    (t h l c cl as bs a b : Binary64) (ρ : Env Γ) :
    (zmKIR W).evalM m pool (.cons cl (.cons c (.cons l (.cons h (.cons t (.cons bs (.cons as
      (.cons b (.cons a ρ))))))))) = ((zmK W m t h l c cl as bs a b).1, (zmK W m t h l c cl as bs a b).2, ()) := by
  simp only [zmKIR, Exp.evalM, Env.get]
  rfl

/-- The width of the rounding test, `3·2^-63`. -/
def wZmE : Nat := 0x3c18000000000000

/-! ## Outside the frame -/

/-- `2^-60`. -/
def wZmT : Nat := 0x3c30000000000000

/-- The sign is clear for `farMT`'s far quotients with `x < 0` or `|x| < |y|`. -/
def farCT (y x : Binary64) : BitVec 64 :=
  farMT (flatLo y x) (flatHi y x) ||| ((bits64 x ||| (absW x - absW y)) ^^^ 0xffffffffffffffff#64)

/-- One step off `π/2` or `π`, with the sign of `y`, in the mode. -/
noncomputable def farCV (m : Mode) (y x : Binary64) : Binary64 :=
  let c := a64Sgn (if (absW x).toNat < (absW y).toNat then d64 wPI2h else d64 wPIh) y
  ExecFloat.Binary.fma c (d64 wZmT) c m

/-- The far quotients near `±π/2` and `±π`, and `aoCRFn` for the rest. -/
def farCIR : Exp Flat .f64 :=
  -- [hi, lo, inv, ax, ay, ux, uy, x, y]
  .ite (.ult (.or (.or (.or (.isub (v# 1) (.word 1#64)) (.isub (v# 0) (.word 0x0380000000000000#64)))
      (.isub (.word 0x7fefffffffffffff#64) (v# 0)))
      (.xor (.or (v# 5) (.isub (v# 3) (v# 4))) (.word 0xffffffffffffffff#64))) (.word 0x8000000000000000#64))
    (.note (.rem "|y/x| below about 2^-55 or above 2^55, and x < 0 or |y| > |x|: one step above pi or pi/2.") <|
     .let_ "c" (aoSgnIR (.ofBits64 (.ite (v# 2) (.word (BitVec.ofNat 64 wPI2h)) (.word (BitVec.ofNat 64 wPIh)))) (v# 6))
      (.fma64 (v# 0) (.f64 wZmT) (v# 0)))
    (restIR aoCRFn.body "atan2_cr_any_rest")

theorem farCIR_evalM (m : Mode) (y x : Binary64) :
    farCIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (flatEnv y x) =
      if (farCT y x).toNat < (0x8000000000000000#64).toNat then farCV m y x else aoCRFn.runM m y x := by
  have e2 : (BitVec.ofNat 64 wPI2h).toNat = wPI2h := by decide
  have e1 : (BitVec.ofNat 64 wPIh).toNat = wPIh := by decide
  have hr : (restIR aoCRFn.body "atan2_cr_any_rest").evalM m (fun w => ExecFloat.Binary.ofNatBits w) (flatEnv y x) =
      aoCRFn.runM m y x := rfl
  rw [← hr]
  unfold farCIR farCT farMT farCV flatEnv a64Sgn wSgn64
  generalize restIR aoCRFn.body "atan2_cr_any_rest" = r
  simp only [Exp.evalM, Env.get, aoSgnIR, decide_eq_true_eq]
  by_cases hi : (absW x).toNat < (absW y).toNat
  · simp only [hi, ↓reduceIte, e2]
  · simp only [hi, ↓reduceIte, e1]

/-- `atan2` rounded in the caller's mode, or NaN. -/
def zmCRFn : Fn2D := ⟨"mathri_atan2_cr_any",
  flatIR (z2NearIR CR.ZInst.W (zmKIR Mathri.Atan.F64.XData.W) (zivDDIR wZmE)) farCIR⟩

end Mathri.Atan2.F64.AnyMode
