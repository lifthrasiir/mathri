/-
The kernel of the binary64 `mathri_atan2_p0` on the rows of `Mathri.Atan2.Row` (docs/atan2.md): one
division, whose remainder and the low parts of the sum are carried along, so that the error before the
last rounding is below half an ulp. With `a ≤ b` the operands, `c, t ≈ arctan c` the row and
`C + C·kl`, `g` the constant and the sign of the quadrant and octant:

    nh = a - c·b,  D = g·(c·a + b),  R = 1/D,  z = nh·R,  r = nh - z·D
    fh = g·t + C,  fl = C·kl + (g·t + (C - fh))
    s = fh + z,    e = (fh - s) + z,   the result s + (z³·q(z²) + (R·r + fl) + e)

`nh` is rounded once, and `r` is exact with FMA; without, both split an operand
(`Mathri.Atan2.F64.CR.ZOps`).
-/
module

public import Mathri.Atan2.F64.CR.ZKFn
public import Mathri.Atan2.Row.PolyFn

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan2 (z2Nh z2Dh z2Rem1 z2RemIR)

/-- The words of `q`, degree 3 in `h²`, near `(arctan h - h)/h³`. -/
structure KcW where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat

/-- `q(s)`. -/
def kcQ (W : KcW) (fm : Bool) (s : Binary64) : Binary64 := rp3 W.p0 W.p1 W.p2 W.p3 s fm

/-- The denominator with the sign, `D`. -/
def kcD (fm : Bool) (a b c g : Binary64) : Binary64 := g * z2Dh c a b fm

/-- `z`. -/
def kcZ (fm : Bool) (a b c g : Binary64) : Binary64 := z2Nh c a b fm * (d64 wOne64 / kcD fm a b c g)

/-- `r`. -/
def kcR (fm : Bool) (a b c g : Binary64) : Binary64 :=
  z2Rem1 fm (kcZ fm a b c g) (z2Nh c a b fm) (kcD fm a b c g)

/-- What `fh` misses of `g·t + C`. -/
def kcL (fm : Bool) (t C g : Binary64) : Binary64 := ma fm g t (C - ma fm g t C)

/-- The kernel of `atan2`. -/
def kcF (W : KcW) (kl : Nat) (fm : Bool) (a b c t C g : Binary64) : Binary64 :=
  let z := kcZ fm a b c g
  let fh := ma fm g t C
  (fh + z) + (ma fm (z * (z * z)) (kcQ W fm (z * z))
    (ma fm (d64 wOne64 / kcD fm a b c g) (kcR fm a b c g) (ma fm C (d64 kl) (kcL fm t C g))) +
      ((fh - (fh + z)) + z))

section
variable {Γ : List Ty}

/-- `z2Nh`, on `[g, C, t, c, b, a, …]`. -/
def kcNhIR (fm : Bool) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  if fm then .fma64 (.neg64 (v# 3)) (v# 4) (v# 5)
  else .let_ "bH" (Mathri.NoFma.hiIR (v# 4) 27)
    (.sub64 (.sub64 (v# 6) (.mul64 (v# 4) (v# 0))) (.mul64 (v# 4) (.sub64 (v# 5) (v# 0))))

/-- `D`, on `[nh, g, C, t, c, b, a, …]`. -/
def kcDIR (fm : Bool) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .mul64 (v# 1) (if fm then .fma64 (v# 4) (v# 6) (v# 5) else .add64 (v# 5) (.mul64 (v# 4) (v# 6)))

/-- `n - z·d`, on `[d, n, z, …]`. -/
def kcRemIR (fm : Bool) : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  if fm then .fma64 (.neg64 (v# 2)) (v# 0) (v# 1) else z2RemIR

/-- The kernel of `atan2`, on `[g, C, t, c, b, a, …]`. -/
def kcIR (W : KcW) (kl : Nat) (fm : Bool) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "nh" (.note (.rem "z = nh/D, D = g*(c*a + b): the tangent left after the centre c, with the sign g.")
      (kcNhIR fm)) (.let_ "D" (kcDIR fm)
  -- [D, nh, g, C, t, c, b, a], [R, D, nh, …], [z, R, D, nh, …], [s2, z, R, D, nh, g, C, t, …]
  (.let_ "R" (.div64 (.f64 wOne64) (v# 0)) (.let_ "z" (.mul64 (v# 2) (v# 0))
      (.let_ "s2" (.mul64 (v# 0) (v# 0))
  -- [fh, s2, z, R, D, nh, g, C, t, …]
  (.let_ "fh" (.note (.rem "fh + fl = g*t + C*(1 + kl), the angle of the centre and the constant") <|
      maIR fm (v# 5) (v# 7) (v# 6))
  -- [fl, fh, s2, z, R, D, nh, g, C, t, …]
  (.let_ "fl" (maIR fm (v# 7) (.f64 kl) (maIR fm (v# 6) (v# 8) (.sub64 (v# 7) (v# 0))))
  -- [s, fl, fh, s2, z, R, D, nh, …]
  (.let_ "s" (.note (.rem "Result s + (fh - s + z) + fl + z^3*q(z^2) + R*r, r = nh - z*D.")
      (.add64 (v# 1) (v# 3)))
  -- [q, s, fl, fh, s2, z, R, D, nh, …]
  (.let_ "q" (.let_ "s2" (v# 3) (rp3IR W.p0 W.p1 W.p2 W.p3 fm))
  -- [r, q, s, fl, fh, s2, z, R, D, nh, …]
  (.let_ "r" (.let_ "z" (v# 5) (.let_ "nh" (v# 9) (.let_ "D" (v# 9) (kcRemIR fm))))
  (.add64 (v# 2) (.add64 (maIR fm (.mul64 (v# 6) (v# 5)) (v# 1) (maIR fm (v# 7) (v# 0) (v# 3)))
    (.add64 (.sub64 (v# 4) (v# 2)) (v# 6)))))))))))))

theorem kcIR_eval (W : KcW) (kl : Nat) (fm : Bool) (a b c t C g : Binary64) (ρ : Env Γ) :
    (kcIR W kl fm).eval (.cons g (.cons C (.cons t (.cons c (.cons b (.cons a ρ)))))) =
      kcF W kl fm a b c t C g := by
  cases fm <;> rfl

end

end Mathri.Atan2.Row
