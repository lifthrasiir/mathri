/-
The kernel of the two-stage correctly rounded binary64 `atan2pi` with FMA (`Mathri.Atan2.Z2Ker`), as a
Lean model and as a MathriIR program: that of `atan2` (`Mathri.Atan2.atan2ZK`) with `1/π` folded into
its rows, constants and coefficients. With `K + Kl ≈ 1/π`:

    ph = zh·K,  pl = fma(zh, K, -ph),  s = fh + ph,  e = (fh - s) + ph
    low = fma(zh, Kl, fl) + pl,  L = fma(zh·S, P(S), fma((1/dh)·K, res, low)) + e
-/
module

public import Mathri.Atan2.F64.CR.ZFn
public import Mathri.Atan2.F64.CR.ZRed
public import Mathri.Atanpi.F64.Fn

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atan2 FloatLib.Floats

/-- The kernel of `atan2pi`. -/
def atan2piZK (W : A64CRWords) : Z2Ker := fun t h l c cl as bs a b =>
  let zh := z2Nh t as bs / z2Dh t a b
  let r := z2Res zh (z2Nh t as bs) (z2Nl t as bs) (z2Dh t a b) (z2Dl t a b)
  let fl := (cl + l) + ((c - (c + h)) + h)
  let ph := zh * d64 wIPh
  let low := ExecFloat.Binary.fma zh (d64 wIPl) fl + ExecFloat.Binary.fma zh (d64 wIPh) (-ph)
  ((c + h) + ph, ExecFloat.Binary.fma (zh * (zh * zh)) (a64ZP W (zh * zh))
    (ExecFloat.Binary.fma (d64 wOne64 / z2Dh t a b * d64 wIPh) r low) +
      (((c + h) - ((c + h) + ph)) + ph))

/-- The kernel of `atan2pi`. -/
def atan2piZKIR (W : A64CRWords) {Γ : List Ty} : Exp (Z2Ctx Γ) (.tup [.f64, .f64]) :=
  -- [cl, c, l, h, t, bs, as, b, a, …]
  .let_ "nh"
      (.note
        (.rem "atan2pi kernel: zh ~= (as - t*bs)/(b + t*a), the tangent left after table point t.")
      (.fma64 (.neg64 (v# 4)) (v# 5) (v# 6)))
  -- [nh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "p" (.mul64 (v# 5) (v# 6))
  -- [p, nh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "nl" (.sub64 (.sub64 (.sub64 (v# 8) (v# 0)) (v# 1)) (.fma64 (v# 6) (v# 7) (.neg64 (v# 0))))
  -- [nl, p, nh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "dh" (.note (.rem "dh + dl = the denominator t*a + b, nh + nl = the numerator as - t*bs.")
      (.fma64 (v# 7) (v# 11) (v# 10)))
  -- [dh, nl, p, nh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "dl" (.fma64 (v# 8) (v# 12) (.sub64 (v# 11) (v# 0)))
  -- [dl, dh, nl, p, nh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "zh" (.div64 (v# 4) (v# 1))
  -- [zh, dl, dh, nl, p, nh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "r" (.note (.rem "r = the remainder (nh + nl) - zh*(dh + dl) of the division.")
      (.add64 (.fma64 (.neg64 (v# 0)) (v# 2) (v# 5)) (.fma64 (.neg64 (v# 0)) (v# 1) (v# 3))))
  -- [r, zh, dl, dh, nl, p, nh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "s2" (.mul64 (v# 1) (v# 1))
  -- [s2, r, zh, dl, dh, nl, p, nh, cl, c, l, h, t, bs, as, b, …]
  (.let_ "fhi"
      (.note
        (.rem "\nfhi + flo = constant c plus table value h (low parts cl, l), already over pi.")
      (.add64 (v# 9) (v# 11)))
  -- [fhi, s2, r, zh, dl, dh, nl, p, nh, cl, c, l, h, t, bs, as, …]
  (.let_ "flo" (.add64 (.add64 (v# 9) (v# 11)) (.add64 (.sub64 (v# 10) (v# 0)) (v# 12)))
  -- [flo, fhi, s2, r, zh, dl, dh, nl, p, nh, cl, c, l, h, t, bs, …]
  (.let_ "ph" (.note (.rem "ph + pl = zh*K, K ~= 1/pi, then s = fhi + ph.")
      (.mul64 (v# 4) (.f64 wIPh)))
  -- [ph, flo, fhi, s2, r, zh, dl, dh, nl, p, nh, cl, c, l, h, t, …]
  (.let_ "pl" (.fma64 (v# 5) (.f64 wIPh) (.neg64 (v# 0)))
  -- [pl, ph, flo, fhi, s2, r, zh, dl, dh, nl, p, nh, cl, c, l, h, …]
  (.let_ "s" (.add64 (v# 3) (v# 1))
  -- [s, pl, ph, flo, fhi, s2, r, zh, dl, dh, nl, p, nh, cl, c, l, …]
  (.let_ "low" (.add64 (.fma64 (v# 7) (.f64 wIPl) (v# 3)) (v# 1))
  -- [low, s, pl, ph, flo, fhi, s2, r, zh, dl, dh, nl, p, nh, cl, c, …]
  (.let_ "P"
      (.note
        (.rem "\nResult s + L, L = zh^3*P(zh^2) plus r, the low parts and the rounding error of s.")
      (.fma64 (.mul64 (v# 6) (v# 6)) (.fma64 (v# 6) (.f64 W.wC9) (.f64 W.wC7))
      (.fma64 (v# 6) (.f64 W.wC5) (.f64 W.wC3))))
  -- [P, low, s, pl, ph, flo, fhi, s2, r, zh, dl, dh, nl, p, nh, cl, …]
  (.tcons (v# 2) (.tcons (.add64
      (.fma64 (.mul64 (v# 9) (v# 7)) (v# 0)
        (.fma64 (.mul64 (.div64 (.f64 wOne64) (v# 11)) (.f64 wIPh)) (v# 8) (v# 1)))
      (.add64 (.sub64 (v# 6) (v# 2)) (v# 4))) .tnil))))))))))))))))

theorem atan2piZKIR_ok (W : A64CRWords) : Z2KOK (atan2piZKIR W) (atan2piZK W) := by
  intro Γ t h l c cl as bs a b ρ
  unfold atan2piZKIR atan2piZK; rfl

end Mathri.Atanpi
