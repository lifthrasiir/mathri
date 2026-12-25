/-
The kernel of the two-stage correctly rounded binary64 `atan2` (`Mathri.Atan2.Z2Ker`), with FMA and
without, as a Lean model and as a MathriIR program. On the row `t`, `h = σ·Th`, `l = σ·Tl`, the constant `C + Cl` and
the operands:

    nh, nl, dh, dl, zh, R = 1/dh, res on t, σ·A, σ·B, A, B (`Mathri.Atan2.F64.CR.ZRed`),  S = zh·zh
    fh = C + h,  fl = (Cl + l) + ((C - fh) + h)
    s = fh + zh,  e = (fh - s) + zh,  L = fma(zh·S, P(S), fma(R, res, fl)) + e
-/
module

public import Mathri.Atan2.F64.CR.ZFn
public import Mathri.Atan2.F64.CR.ZRed
public import Mathri.Atan2.F32.CR.Row.Fn

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats
open Mathri.Atan2.Row (ma maIR)

/-- The polynomial of the first stage, `Mathri.Atan.a64ZP` with FMA. -/
def z2P (fm : Bool) (W : A64CRWords) (s : Binary64) : Binary64 :=
  ma fm (s * s) (ma fm s (d64 W.wC9) (d64 W.wC7)) (ma fm s (d64 W.wC5) (d64 W.wC3))

/-- The kernel of `atan2`, with FMA and without. -/
def atan2ZK (W : A64CRWords) (fm : Bool := true) : Z2Ker := fun t h l c cl as bs a b =>
  let zh := z2Nh t as bs fm / z2Dh t a b fm
  let r := z2Res zh (z2Nh t as bs fm) (z2Nl t as bs fm) (z2Dh t a b fm) (z2Dl t a b fm) fm
  let fl := (cl + l) + ((c - (c + h)) + h)
  ((c + h) + zh, ma fm (zh * (zh * zh)) (z2P fm W (zh * zh))
    (ma fm (d64 wOne64 / z2Dh t a b fm) r fl) + (((c + h) - ((c + h) + zh)) + zh))

/-- `Mathri.Atan2.z2Rem`, on `[d, n, z, …]`. -/
def z2RemIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- [zH, d, n, z], then [dH, zH, d, n, z]
  .let_ "zH" (Mathri.NoFma.hiIR (v# 2) 27) (.let_ "dH" (Mathri.NoFma.hiIR (v# 1) 27)
  (.sub64 (.sub64 (.sub64 (v# 3) (.mul64 (v# 1) (v# 0))) (.mul64 (v# 1) (.sub64 (v# 2) (v# 0))))
    (.mul64 (.sub64 (v# 4) (v# 1)) (v# 2))))

/-- `zh`, `res` and `dh` without FMA. -/
def z2RedNIR {Γ : List Ty} : Exp (Z2Ctx Γ) (.tup [.f64, .f64, .f64]) :=
  -- [cl, c, l, h, t, bs, as, b, a, …]
  .let_ "bh"
      (.note (.rem "zh = (A - t*B)/(B + t*A), as nh + nl over dh + dl; t has 24 bits, so its products by")
      (.note (.rem "the parts of a split operand are exact.") (Mathri.NoFma.hiIR (v# 5) 27)))
  -- [bh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "d1" (.sub64 (v# 7) (.mul64 (v# 5) (v# 0)))
  -- [d1, bh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "q" (.mul64 (v# 6) (.sub64 (v# 7) (v# 1)))
  -- [q, d1, bh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "nh" (.sub64 (v# 1) (v# 0))
  -- [nh, q, d1, bh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "nl" (.sub64 (.sub64 (v# 2) (v# 0)) (v# 1))
  -- [nl, nh, q, d1, bh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "dh" (.add64 (v# 12) (.mul64 (v# 9) (v# 13)))
  -- [dh, nl, nh, q, d1, bh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "ah" (Mathri.NoFma.hiIR (v# 14) 27)
  -- [ah, dh, nl, nh, q, d1, bh, cl, c, l, h, t, bs, as, b, a]
  (.let_ "dl" (.add64 (.add64 (.sub64 (v# 14) (v# 1)) (.mul64 (v# 11) (v# 0)))
      (.mul64 (v# 11) (.sub64 (v# 15) (v# 0))))
  -- [dl, ah, dh, nl, nh, …]
  (.let_ "zh" (.div64 (v# 4) (v# 2))
  -- [zh, dl, ah, dh, nl, nh, …]
  (.let_ "zH" (.note (.rem "r: remainder of the division, (nh + nl) - zh*(dh + dl)")
      (Mathri.NoFma.hiIR (v# 0) 27)) (.let_ "eH" (Mathri.NoFma.hiIR (v# 4) 27)
  -- [eH, zH, zh, dl, ah, dh, nl, nh, …]
  (.tcons (v# 2) (.tcons (.add64
      (.sub64 (.sub64 (.sub64 (v# 7) (.mul64 (v# 1) (v# 0))) (.mul64 (v# 1) (.sub64 (v# 5) (v# 0))))
        (.mul64 (.sub64 (v# 2) (v# 1)) (v# 5)))
      (.sub64 (v# 6) (.mul64 (v# 2) (v# 3)))) (.tcons (v# 5) .tnil)))))))))))))

/-- The kernel of `atan2` without FMA. -/
def atan2ZKNIR (W : A64CRWords) {Γ : List Ty} : Exp (Z2Ctx Γ) (.tup [.f64, .f64]) :=
  .unpack (names := ["zh", "r", "dh"]) z2RedNIR
  -- [dh, r, zh, cl, c, l, h, …]
  (.let_ "s2" (.mul64 (v# 2) (v# 2))
  -- [s2, dh, r, zh, cl, c, l, h, …]
  (.let_ "fh" (.note (.rem "fh + fl: the constant c + cl plus atan(t) = h + l") (.add64 (v# 5) (v# 7)))
  -- [fh, s2, dh, r, zh, cl, c, l, h, …]
  (.let_ "fl" (.add64 (.add64 (v# 5) (v# 7)) (.add64 (.sub64 (v# 6) (v# 0)) (v# 8)))
  -- [fl, fh, s2, dh, r, zh, …]
  (.let_ "s" (.note (.rem "\nResult s + L = fh + fl + atan(zh) + r/dh; atan(z) ~ z + z^3*P(z^2).")
      (.add64 (v# 1) (v# 5)))
  -- [s, fl, fh, s2, dh, r, zh, …]
  (.let_ "pp" (maIR false (.mul64 (v# 3) (v# 3)) (maIR false (v# 3) (.f64 W.wC9) (.f64 W.wC7))
      (maIR false (v# 3) (.f64 W.wC5) (.f64 W.wC3)))
  -- [pp, s, fl, fh, s2, dh, r, zh, …]
  (.tcons (v# 1) (.tcons (.add64
      (maIR false (.mul64 (v# 7) (v# 4)) (v# 0) (maIR false (.div64 (.f64 wOne64) (v# 5)) (v# 6) (v# 2)))
      (.add64 (.sub64 (v# 3) (v# 1)) (v# 7))) .tnil)))))))

/-- The kernel of `atan2` with FMA. -/
def atan2ZKFIR (W : A64CRWords) {Γ : List Ty} : Exp (Z2Ctx Γ) (.tup [.f64, .f64]) :=
  -- [cl, c, l, h, t, bs, as, b, a, …]
  .let_ "nh" (.note (.rem "zh = (A - t*B)/(B + t*A), as double-doubles nh + nl over dh + dl.")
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

/-- The kernel of `atan2`. -/
def atan2ZKIR (W : A64CRWords) (fm : Bool := true) {Γ : List Ty} : Exp (Z2Ctx Γ) (.tup [.f64, .f64]) :=
  if fm then atan2ZKFIR W else atan2ZKNIR W

theorem atan2ZKIR_ok (W : A64CRWords) (fm : Bool := true) : Z2KOK (atan2ZKIR W fm) (atan2ZK W fm) := by
  intro Γ t h l c cl as bs a b ρ
  cases fm
  · rfl
  · show (atan2ZKFIR W).evalP a64XPool _ = _
    unfold atan2ZKFIR atan2ZK
    rfl

end Mathri.Atan2
