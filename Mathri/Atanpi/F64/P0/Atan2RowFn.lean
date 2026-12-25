/-
The kernel of the binary64 `mathri_atan2pi_p0` on the rows of `Mathri.Atan2.Row` (docs/atan2pi.md): that
of `mathri_atan2_p0` (`Mathri.Atan2.F64.P0.RowFn`) on a table of `arctan(c)/π`. The quotient `z` is
multiplied by `K + Kl ≈ 1/π`, the product's low part kept (`Mathri.Atanpi.a2pZLow`); the constants `C`,
`±1/2` and `±1`, are exact:

    ph = z·K,   low = z·Kl + (g·t + (C - fh)) + (z·K - ph)
    s = fh + ph,  e = (fh - s) + ph,   the result s + (ph·z²·q(z²) + ((R·K)·r + low) + e)
-/
module

public import Mathri.Atan2.F64.P0.RowFn
public import Mathri.Atanpi.F64.CR.Atan2ZFn

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan2 (z2RemIR)
open Mathri.Atan2.Row

/-- The kernel of `atan2pi`. -/
def kcPiF (W : KcW) (fm : Bool) (a b c t C g : Binary64) : Binary64 :=
  let z := kcZ fm a b c g
  let fh := ma fm g t C
  let ph := z * d64 wIPh
  (fh + ph) + (ma fm (ph * (z * z)) (kcQ W fm (z * z))
    (ma fm (d64 wOne64 / kcD fm a b c g * d64 wIPh) (kcR fm a b c g) (a2pZLow fm z ph (kcL fm t C g))) +
      ((fh - (fh + ph)) + ph))

section
variable {Γ : List Ty}

/-- `a2pZLow`, on `[s, ph, fl, fh, s2, z, …]`. -/
def kcLowIR (fm : Bool) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  if fm then .add64 (.fma64 (v# 5) (.f64 wIPl) (v# 2)) (.fma64 (v# 5) (.f64 wIPh) (.neg64 (v# 1)))
  else .sub64 (.add64 (.mul64 (v# 5) (.f64 wIPl)) (v# 2))
    (.let_ "z" (v# 5) (.let_ "ph" (v# 2) (.let_ "K" (.f64 wIPh) z2RemIR)))

/-- The kernel of `atan2pi`, on `[g, C, t, c, b, a, …]`. -/
def kcPiIR (W : KcW) (fm : Bool) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "nh" (.note (.rem "z = nh/D, D = g*(c*a + b): the tangent left after the centre c, with the sign g.")
      (kcNhIR fm)) (.let_ "D" (kcDIR fm)
  -- [D, nh, g, C, t, c, b, a], [R, D, nh, …], [z, R, D, nh, …], [s2, z, R, D, nh, g, C, t, …]
  (.let_ "R" (.div64 (.f64 wOne64) (v# 0)) (.let_ "z" (.mul64 (v# 2) (v# 0))
      (.let_ "s2" (.mul64 (v# 0) (v# 0))
  -- [fh, s2, z, R, D, nh, g, C, t, …]
  (.let_ "fh" (.note (.rem "fh + fl = g*t + C, the angle of the centre and the constant, over pi") <|
      maIR fm (v# 5) (v# 7) (v# 6))
  -- [fl, fh, s2, z, R, D, nh, g, C, t, …]
  (.let_ "fl" (maIR fm (v# 6) (v# 8) (.sub64 (v# 7) (v# 0)))
  -- [ph, fl, fh, s2, z, R, D, nh, …]
  (.let_ "ph" (.note (.rem "ph = z/pi rounded; low: its rounding error, z times the low word of 1/pi, and fl")
      (.mul64 (v# 3) (.f64 wIPh)))
  -- [s, ph, fl, fh, s2, z, R, D, nh, …]
  (.let_ "s" (.note (.rem "Result s + (fh - s + ph) + low + z^3*q(z^2) + r*R/pi, r = nh - z*D.")
      (.add64 (v# 2) (v# 0)))
  -- [low, s, ph, fl, fh, s2, z, R, D, nh, …]
  (.let_ "low" (kcLowIR fm)
  -- [q, low, s, ph, fl, fh, s2, z, R, D, nh, …]
  (.let_ "q" (.let_ "s2" (v# 5) (rp3IR W.p0 W.p1 W.p2 W.p3 fm))
  -- [r, q, low, s, ph, fl, fh, s2, z, R, D, nh, …]
  (.let_ "r" (.let_ "z" (v# 7) (.let_ "nh" (v# 11) (.let_ "D" (v# 11) (kcRemIR fm))))
  (.add64 (v# 3) (.add64
    (maIR fm (.mul64 (v# 4) (v# 7)) (v# 1) (maIR fm (.mul64 (v# 9) (.f64 wIPh)) (v# 0) (v# 2)))
    (.add64 (.sub64 (v# 6) (v# 3)) (v# 4)))))))))))))))

theorem kcPiIR_eval (W : KcW) (fm : Bool) (a b c t C g : Binary64) (ρ : Env Γ) :
    (kcPiIR W fm).eval (.cons g (.cons C (.cons t (.cons c (.cons b (.cons a ρ)))))) =
      kcPiF W fm a b c t C g := by
  cases fm <;> rfl

end

end Mathri.Atanpi
