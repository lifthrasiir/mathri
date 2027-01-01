/-
The kernel of the binary64 `atan2` on the rows of `Mathri.Atan2.Row` in every directed mode, with one
division. With `a <= b` the operands, `b` in `[1/2, 1]`, `c, t` the row, `C + C·kl`, `g` the constant and the sign:

    p + e = c·b,  nh = a - p,  dh + dl = c·a + b             nh - e = a - c·b exactly
    R = 1/(g·dh),  z = nh·R,  r = ((nh - z·g·dh) - e) - z·g·dl        z + R·r is the quotient
    fh = g·t + C,  fl = C·kl + (g·t + (C - fh))
    s = fh + z,    the result s + ((z³·q(z²) + (R·r + fl)) + (N/4 + ((fh - s) + z)))

`atan2pi` shares the quotient (`kmQuot`) and the sum (`kmEnd`). `N` is the nudge of `Mathri.F64.nudgeN`. Of round-to-nearest's kernel (`Mathri.Atan2.F64.P0.RowFn`) it keeps what the
numerator and the denominator lose, as a rounding in a directed mode is twice as far off.
-/
module

public import Mathri.Atan2.F64.P0.RowFn
public import Mathri.F64.Nudge
public import Mathri.F64.Mode
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

noncomputable section

/-- `(z, R, r)` on the operands and the row. -/
def kmQuot (m : Mode) (a b c g : Binary64) : Binary64 × Binary64 × Binary64 :=
  let p := ExecFloat.Binary.mul c b m
  let e := ExecFloat.Binary.fma c b (-p) m
  let nh := ExecFloat.Binary.sub a p m
  let dh := ExecFloat.Binary.fma c a b m
  let dl := ExecFloat.Binary.fma c a (ExecFloat.Binary.sub b dh m) m
  let D := ExecFloat.Binary.mul g dh m
  let R := ExecFloat.Binary.div (d64 wOne64) D m
  let z := ExecFloat.Binary.mul nh R m
  (z, R, ExecFloat.Binary.fma (-z) (ExecFloat.Binary.mul g dl m)
    (ExecFloat.Binary.sub (ExecFloat.Binary.fma (-z) D nh m) e m) m)

/-- `q(s)`. -/
def kmQ (W : KcW) (m : Mode) (s : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.mul s s m) (ExecFloat.Binary.fma s (d64 W.p3) (d64 W.p2) m)
    (ExecFloat.Binary.fma s (d64 W.p1) (d64 W.p0) m) m

/-- `(fh, fl)` but for `C·kl`. -/
def kmFront (m : Mode) (t C g : Binary64) : Binary64 × Binary64 :=
  let fh := ExecFloat.Binary.fma g t C m
  (fh, ExecFloat.Binary.fma g t (ExecFloat.Binary.sub C fh m) m)

/-- The sum, from `fh`, the head `ph` of the scaled `z` and the small terms `x1`. -/
def kmEnd (W : KcW) (m : Mode) (fh ph z x1 : Binary64) : Binary64 :=
  let s2 := ExecFloat.Binary.mul z z m
  let s := ExecFloat.Binary.add fh ph m
  let B := ExecFloat.Binary.add (ExecFloat.Binary.sub fh s m) ph m
  ExecFloat.Binary.add s (ExecFloat.Binary.add
    (ExecFloat.Binary.fma (ExecFloat.Binary.mul ph s2 m) (kmQ W m s2) x1 m)
    (ExecFloat.Binary.fma (nudgeN m s) (ExecFloat.Binary.ofNatBits wQuarter) B m) m) m

/-- The kernel of `atan2`. -/
def kmF (W : KcW) (kl : Nat) (m : Mode) (a b c t C g : Binary64) : Binary64 :=
  let q := kmQuot m a b c g
  let f := kmFront m t C g
  kmEnd W m f.1 q.1 q.1
    (ExecFloat.Binary.fma q.2.1 q.2.2 (ExecFloat.Binary.fma C (d64 kl) f.2 m) m)

end

section
variable {Γ : List Ty}

/-- `kmQuot`, on `[g, C, t, c, b, a, …]`. -/
def kmQuotIR : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  .note (.rem "p + pe = c*b, nh - pe = a - c*b exactly; dh + dl = c*a + b.") <|
  .let_ "p" (.mul64 (v# 3) (v# 4))
  (.let_ "pe" (.fma64 (v# 4) (v# 5) (.neg64 (v# 0)))
  (.let_ "nh" (.sub64 (v# 7) (v# 1))
  -- [nh, pe, p, g, C, t, c, b, a]
  (.let_ "dh" (.fma64 (v# 6) (v# 8) (v# 7))
  (.let_ "dl" (.fma64 (v# 7) (v# 9) (.sub64 (v# 8) (v# 0)))
  -- [dl, dh, nh, pe, p, g, …]
  (.note (.rem "z + R*r = (a - c*b)/(g*(c*a + b)): the tangent left after the centre c, with the sign g.") <|
   .let_ "D" (.mul64 (v# 5) (v# 1))
  (.let_ "R" (.div64 (.f64 wOne64) (v# 0))
  (.let_ "z" (.mul64 (v# 4) (v# 0))
  -- [z, R, D, dl, dh, nh, pe, p, g, …]
  (.tcons (v# 0) (.tcons (v# 1) (.tcons
    (.fma64 (.neg64 (v# 0)) (.mul64 (v# 8) (v# 3))
      (.sub64 (.fma64 (.neg64 (v# 0)) (v# 2) (v# 5)) (v# 6))) .tnil))))))))))

theorem kmQuotIR_evalM (m : Mode) (pool : Nat → Binary32) (a b c t C g : Binary64) (ρ : Env Γ) :
    kmQuotIR.evalM m pool (.cons g (.cons C (.cons t (.cons c (.cons b (.cons a ρ)))))) =
      ((kmQuot m a b c g).1, (kmQuot m a b c g).2.1, (kmQuot m a b c g).2.2, ()) := by
  simp only [kmQuotIR, Exp.evalM, Env.get, kmQuot]

/-- `kmQ`, on `[s, …]`. -/
def kmQIR (W : KcW) : Exp (.f64 :: Γ) .f64 :=
  .fma64 (.mul64 (v# 0) (v# 0)) (.fma64 (v# 0) (.f64 W.p3) (.f64 W.p2)) (.fma64 (v# 0) (.f64 W.p1) (.f64 W.p0))

/-- `kmEnd`, on `[x1, z, ph, fh, …]`. -/
def kmEndIR (W : KcW) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "s2" (.mul64 (v# 1) (v# 1))
  (.let_ "s" (.add64 (v# 4) (v# 3))
  -- [s, s2, x1, z, ph, fh]
  (.let_ "B" (.add64 (.sub64 (v# 5) (v# 0)) (v# 4))
  (.let_ "q" (.let_ "s2" (v# 2) (kmQIR W))
  (.let_ "N" (.note (.rem "N: about a unit of s, against the direction in which the mode rounds. A quarter of it puts")
      (.note (.rem "the sum beyond the value, which makes the last rounding faithful.") (.let_ "s" (v# 2) nudgeNIR)))
  -- [N, q, B, s, s2, x1, z, ph, fh]
  (.add64 (v# 3) (.add64 (.fma64 (.mul64 (v# 7) (v# 4)) (v# 1) (v# 5))
    (.fma64 (v# 0) (.f64 wQuarter) (v# 2))))))))

theorem kmEndIR_evalM (W : KcW) (m : Mode) (pool : Nat → Binary32) (fh ph z x1 : Binary64) (ρ : Env Γ) :
    (kmEndIR W).evalM m pool (.cons x1 (.cons z (.cons ph (.cons fh ρ)))) = kmEnd W m fh ph z x1 := by
  simp only [kmEndIR, kmQIR, Exp.evalM, Env.get, nudgeNIR_evalM, kmEnd, kmQ]

/-- `kmF`, on `[g, C, t, c, b, a, …]`. -/
def kmIR (W : KcW) (kl : Nat) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .unpack (ts := [.f64, .f64, .f64]) (names := ["z", "R", "r"]) kmQuotIR
  -- [r, R, z, g, C, t, …]
  (.let_ "fh" (.note (.rem "fh + fl = g*t + C*(1 + kl), the angle of the centre and the constant.") <|
      .fma64 (v# 3) (v# 5) (v# 4))
  (.let_ "x1" (.fma64 (v# 2) (v# 1) (.fma64 (v# 5) (.f64 kl) (.fma64 (v# 4) (v# 6) (.sub64 (v# 5) (v# 0)))))
  -- [x1, fh, r, R, z, …]
  (.let_ "fh1" (v# 1) (.let_ "ph" (v# 5) (.let_ "z1" (v# 6) (.let_ "x" (v# 3) (kmEndIR W)))))))

theorem kmIR_evalM (W : KcW) (kl : Nat) (m : Mode) (pool : Nat → Binary32) (a b c t C g : Binary64)
    (ρ : Env Γ) : (kmIR W kl).evalM m pool (.cons g (.cons C (.cons t (.cons c (.cons b (.cons a ρ)))))) =
      kmF W kl m a b c t C g := by
  simp only [kmIR, Exp.evalM, Env.pushT, List.reverseAux, Env.get, kmQuotIR_evalM, kmEndIR_evalM]
  rfl

end

end Mathri.Atan2.Row
