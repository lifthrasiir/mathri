/-
The kernel of the two-stage correctly rounded binary64 `atan2` with FMA (`Mathri.Atan2.Z2Ker`), as a
Lean model and as a MathriIR program. On the row `t`, `h = σ·Th`, `l = σ·Tl`, the constant `C + Cl` and
the operands:

    nh, nl, dh, dl, zh, R = 1/dh, res on t, σ·A, σ·B, A, B (`Mathri.Atan2.F64.CR.ZRed`),  S = zh·zh
    fh = C + h,  fl = (Cl + l) + ((C - fh) + h)
    s = fh + zh,  e = (fh - s) + zh,  L = fma(zh·S, P(S), fma(R, res, fl)) + e
-/
module

public import Mathri.Atan2.F64.CR.ZFn
public import Mathri.Atan2.F64.CR.ZRed

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-- The kernel of `atan2`. -/
def atan2ZK (W : A64CRWords) : Z2Ker := fun t h l c cl as bs a b =>
  let zh := z2Nh t as bs / z2Dh t a b
  let r := z2Res zh (z2Nh t as bs) (z2Nl t as bs) (z2Dh t a b) (z2Dl t a b)
  let fl := (cl + l) + ((c - (c + h)) + h)
  ((c + h) + zh, ExecFloat.Binary.fma (zh * (zh * zh)) (a64ZP W (zh * zh))
    (ExecFloat.Binary.fma (d64 wOne64 / z2Dh t a b) r fl) + (((c + h) - ((c + h) + zh)) + zh))

/-- The kernel of `atan2`. -/
def atan2ZKIR (W : A64CRWords) {Γ : List Ty} : Exp (Z2Ctx Γ) (.tup [.f64, .f64]) :=
  -- [cl, c, l, h, t, bs, as, b, a, …]
  .let_ "nh" (.note (.rem "zh = (A - t*B)/(B*t + A), as double-doubles nh + nl over dh + dl.")
      (.fma64 (.neg64 (v# 4)) (v# 5) (v# 6)))
  -- [nh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "p" (.mul64 (v# 5) (v# 6))
  -- [p, nh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "nl" (.sub64 (.sub64 (.sub64 (v# 8) (v# 0)) (v# 1)) (.fma64 (v# 6) (v# 7) (.neg64 (v# 0))))
  -- [nl, p, nh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "dh" (.fma64 (v# 7) (v# 11) (v# 10))
  -- [dh, nl, p, nh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "dl" (.fma64 (v# 8) (v# 12) (.sub64 (v# 11) (v# 0)))
  -- [dl, dh, nl, p, nh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "zh" (.div64 (v# 4) (v# 1))
  -- [zh, dl, dh, nl, p, nh, cl, c, l, h, t, bs, as, b, a]
  (.note (.rem "r: remainder of the division, (nh + nl) - zh*(dh + dl)") <|
  .let_ "r" (.add64 (.fma64 (.neg64 (v# 0)) (v# 2) (v# 5)) (.fma64 (.neg64 (v# 0)) (v# 1) (v# 3)))
  -- [r, zh, dl, dh, nl, p, nh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "s2" (.mul64 (v# 1) (v# 1))
  -- [s2, r, zh, dl, dh, nl, p, nh, cl, c, l, h, t, bs, as, b, …]
  (.note (.rem "fhi + flo: the constant c + cl plus atan(t) = h + l") <|
  .let_ "fhi" (.add64 (v# 9) (v# 11))
  -- [fhi, s2, r, zh, dl, dh, nl, p, nh, cl, c, l, h, t, bs, as, …]
  (.let_ "flo" (.add64 (.add64 (v# 9) (v# 11)) (.add64 (.sub64 (v# 10) (v# 0)) (v# 12)))
  -- [flo, fhi, s2, r, zh, dl, dh, nl, p, nh, cl, c, l, h, t, bs, …]
  (.note (.rem "\nResult s + L = fhi + flo + atan(zh) + r/dh; atan(z) ~ z + z^3*P(z^2).") <|
  .let_ "s" (.add64 (v# 1) (v# 4))
  -- [s, flo, fhi, s2, r, zh, dl, dh, nl, p, nh, cl, c, l, h, t, …]
  (.let_ "pp" (.fma64 (.mul64 (v# 3) (v# 3)) (.fma64 (v# 3) (.f64 W.wC9) (.f64 W.wC7))
      (.fma64 (v# 3) (.f64 W.wC5) (.f64 W.wC3)))
  -- [pp, s, flo, fhi, s2, r, zh, dl, dh, nl, p, nh, cl, c, l, h, …]
  (.tcons (v# 1) (.tcons (.add64
      (.fma64 (.mul64 (v# 6) (v# 4)) (v# 0) (.fma64 (.div64 (.f64 wOne64) (v# 8)) (v# 5) (v# 2)))
      (.add64 (.sub64 (v# 3) (v# 1)) (v# 6))) .tnil)))))))))))))

theorem atan2ZKIR_ok (W : A64CRWords) : Z2KOK (atan2ZKIR W) (atan2ZK W) := by
  intro Γ t h l c cl as bs a b ρ
  unfold atan2ZKIR atan2ZK
  simp only [Exp.evalP, Env.get, a64ZP]
  rfl

end Mathri.Atan2
