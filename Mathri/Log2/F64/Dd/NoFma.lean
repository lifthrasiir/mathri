/-
**The FMA-free `ddLog2`** (`ddLog2N`), for the FMA-free ladders of `rootn`, `compoundn` and the
`pow` family. The same reduction, tables, coefficients and steps as
`Mathri.Log2.ddLog2`, with every FMA replaced:

* an exact error term `fma(a, b, -RN(ab))` by Dekker's product `dkP a b (a·b)`
  (`Mathri.F64.dkP`, `dkPCall`), which has the same value (`dkP_spec`; `dkP_near` within
  `2^-300` for tiny factors);
* any other `fma(a, b, c)` by `RN(RN(a·b) + c)`: `zl = al'·r + zl0`, the tail's Horner steps,
  `pl2 = z·l + pl` in each `ddStepN`, the final `pl2` and `pl3`. Each adds one rounding of a
  product far below the bound's slack: `|al'·r| ≤ 2^-52`, `|z·l| ≤ 2^-57`, the tail
  `|q·zh| ≤ 2^-9` scaled by `zh^6` later.

`Mathri.Log2.F64.Dd.NoFma.Spec` proves `ddLog2_spec`'s bound, `|y|·2^-100 + 2^-94`, for it
(measured: the same errors as the FMA program, at most `0.34` of the bound on the §9 sets).
-/
module

public import Mathri.Log2.F64.Dd.Fn
public import Mathri.F64.Dd.NoFma.Step
public import Mathri.F64.TwoProd

@[expose] public section

namespace Mathri.Log2


open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The Lean model -/

/-- `ddLogTail` without FMA: Horner's scheme, a product and a sum per step. -/
noncomputable def ddLogTailN (Q : DdWords) (zh : Binary64) : Binary64 :=
  ((((d64 Q.q12 * zh + d64 Q.q11) * zh + d64 Q.q10) * zh + d64 Q.q9) * zh + d64 Q.q8) * zh +
    d64 Q.q7

/-- `ddLogSeries` with `ddStepN`. -/
noncomputable def ddLogSeriesN (Q : DdWords) (zh q : Binary64) : Binary64 × Binary64 :=
  let s6 := ddStepN (d64 Q.q6h) (d64 Q.q6l) zh q (d64 0)
  let s5 := ddStepN (d64 Q.q5h) (d64 Q.q5l) zh s6.1 s6.2
  let s4 := ddStepN (d64 Q.q4h) (d64 Q.q4l) zh s5.1 s5.2
  let s3 := ddStepN (d64 Q.q3h) (d64 Q.q3l) zh s4.1 s4.2
  let s2 := ddStepN (d64 Q.q2h) (d64 Q.q2l) zh s3.1 s3.2
  ddStepN (d64 Q.q1h) (d64 Q.q1l) zh s2.1 s2.2

/-- **`log2(ah + al) + 1024 - a`** as `(H, L)`, without FMA. -/
noncomputable def ddLog2N (L : L64Words) (Q : DdWords) (ah al a : Binary64) :
    Binary64 × Binary64 :=
  let ix := word64 ah
  let u := ix + wAdd
  let kk := u >>> 52
  let iw := u >>> 45
  let z := ofW64 (ix - (kk <<< 52) + 0x4000000000000000#64)
  let r := l64Tab L.R iw
  let zr := z * r
  let zl0 := dkP z r zr
  let wh := zr - d64 wOne64
  let zl := (al * ofW64 ((0x5ff#64 - (kk >>> 1)) <<< 52)) *
    ofW64 ((0x5ff#64 + (kk >>> 1) - kk) <<< 52) * r + zl0
  let zh := wh + zl
  let zt := zl - (zh - wh)
  let s := ddLogSeriesN Q zh (ddLogTailN Q zh)
  let ph := zh * s.1
  let pl := dkP zh s.1 ph
  let pl2 := zh * s.2 + pl
  let pl3 := zt / (d64 wOne64 + zh) * d64 Q.q1h + pl2
  let t := (cvt64F kk - a) + l64Tab L.Lh iw
  let tl := l64Tab L.Ll iw
  let sh := t + ph
  let bb := sh - t
  let err := (t - (sh - bb)) + (ph - bb)
  let lo := err + (tl + pl3)
  let H := sh + lo
  (H, lo - (H - sh))

/-! ## The program -/

/-- **`ddLog2N`** on `[ah, al, a]`: the tuple `(H, L)`. -/
def ddLog2NIR (L : L64Words) (Q : DdWords) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- ix: [ah, al, a]
  .note (.rem "(H, L) = log2(ah + al) + 1024 - a as a double-double,")
    <| .note (.rem "to about 2^-100: ah = 2^(kk - 1024) * z")
    <| .note (.rem "with z in [0.7, 1.4), and j the table index.")
  <| .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, ah, al, a]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, ah, al, a]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, ah, al, a]
  (.let_ "iw" (.shr (v# 1) 45)
  -- z: [iw, kk, u, ix, ah, al, a]
  (.let_ "z" (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
  -- r: [z, iw, kk, u, ix, ah, al, a]
  (.let_ "r" (l64TabIR L.R (v# 1))
  -- zr: [r, z, iw, kk, u, ix, ah, al, a]
  (.note (.rem "\nz * r - 1 = wh + zl0 exactly, with r = R[j].")
  <| .let_ "zr" (.mul64 (v# 1) (v# 0))
  -- zl0: [zr, r, z, iw, kk, u, ix, ah, al, a]
  (.let_ "zl0" (dkPCall (v# 2) (v# 1) (v# 0))
  -- wh: [zl0, zr, r, z, iw, kk, u, ix, ah, al, a]
  (.let_ "wh" (.sub64 (v# 1) (.f64 wOne64))
  -- zl: [wh, zl0, zr, r, z, iw, kk, u, ix, ah, al, a]
  (.note (.rem "al, scaled as ah by 2^(1024 - kk) (in two factors, both normal), times r.")
    <| .note (.rem "Then w = (ah + al) / 2^(kk - 1024) * r - 1 = zh + zt.")
  <| .let_ "zl" (.add64 (.mul64 (.mul64 (.mul64 (v# 10)
      (.ofBits64 (.shl (.isub (.word 0x5ff#64) (.shr (v# 6) 1)) 52)))
      (.ofBits64 (.shl (.isub (.iadd (.word 0x5ff#64) (.shr (v# 6) 1)) (v# 6)) 52))) (v# 3))
    (v# 1))
  -- zh: [zl, wh, zl0, zr, r, z, iw, kk, u, ix, ah, al, a]
  (.let_ "zh" (.add64 (v# 1) (v# 0))
  -- zt: [zh, zl, wh, zl0, zr, r, z, iw, kk, u, ix, ah, al, a]
  (.let_ "zt" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  -- q: [zt, zh, zl, wh, zl0, zr, r, z, iw, kk, u, ix, ah, al, a]
  (.note (.rem "\nSeries of log2(1 + zh) / zh: terms c7..c12 in doubles, c1..c6 in double-doubles.")
  <| .let_ "q" (.add64 (.mul64 (.add64 (.mul64 (.add64 (.mul64 (.add64 (.mul64 (.add64
      (.mul64 (.f64 Q.q12) (v# 1)) (.f64 Q.q11)) (v# 1)) (.f64 Q.q10)) (v# 1)) (.f64 Q.q9))
      (v# 1)) (.f64 Q.q8)) (v# 1)) (.f64 Q.q7))
  -- l0: [q, zt, zh, …]
  (.let_ "l0" (.f64 0)
  -- [l0, q, zt, zh, …]: six steps, `zh` at 1, 3, …, 11 below the pair
  (.unpack (names := ["h6", "l6"]) (ddStepNIR Q.q6h Q.q6l (.succ .zero))
  (.unpack (names := ["h5", "l5"]) (ddStepNIR Q.q5h Q.q5l (.succ (.succ (.succ .zero))))
  (.unpack (names := ["h4", "l4"])
      (ddStepNIR Q.q4h Q.q4l (.succ (.succ (.succ (.succ (.succ .zero))))))
  (.unpack (names := ["h3", "l3"])
      (ddStepNIR Q.q3h Q.q3l (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  (.unpack (names := ["h2", "l2"]) (ddStepNIR Q.q2h Q.q2l
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  (.unpack (names := ["h1", "l1"]) (ddStepNIR Q.q1h Q.q1l
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
  -- ph: [l1, h1, l2, h2, l3, h3, l4, h4, l5, h5, l6, h6, l0, q, zt(14), zh(15), zl, wh, zl0, zr,
  -- r, z, iw(22), kk(23), u, ix, ah, al, a(28)]
  (.note (.rem "\np = zh * (h1, l1) + zt / (1 + zh) * c1 ~ log2(1 + w).")
  <| .let_ "ph" (.mul64 (v# 15) (v# 1))
  -- pl: [ph, l1, h1, …, zh(16)]
  (.let_ "pl" (dkPCall (v# 16) (v# 2) (v# 0))
  -- pl2: [pl, ph, l1, h1, …, zh(17)]
  (.let_ "pl2" (.add64 (.mul64 (v# 17) (v# 2)) (v# 0))
  -- pl3: [pl2, pl, ph, l1, …, zt(17), zh(18)]
  (.let_ "pl3" (.add64 (.mul64 (.div64 (v# 17) (.add64 (.f64 wOne64) (v# 18))) (.f64 Q.q1h)) (v# 0))
  -- t: [pl3, pl2, pl, ph, …, iw(26), kk(27), …, a(32)]
  (.note (.rem "\n(H, L) = t + p + Ll[j] with t = k + Lh[j] exact, by TwoSum and Fast2Sum.")
  <| .let_ "t" (.add64 (.sub64 (.cvt64 (v# 27)) (v# 32)) (l64TabIR L.Lh (v# 26)))
  -- tl: [t, pl3, pl2, pl, ph, …, iw(27)]
  (.let_ "tl" (l64TabIR L.Ll (v# 27))
  -- sh: [tl, t, pl3, pl2, pl, ph]
  (.let_ "sh" (.add64 (v# 1) (v# 5))
  -- bb: [sh, tl, t, pl3, pl2, pl, ph]
  (.let_ "bb" (.sub64 (v# 0) (v# 2))
  -- err: [bb, sh, tl, t, pl3, pl2, pl, ph]
  (.let_ "err" (.add64 (.sub64 (v# 3) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 7) (v# 0)))
  -- lo: [err, bb, sh, tl, t, pl3]
  (.let_ "lo" (.add64 (v# 0) (.add64 (v# 3) (v# 5)))
  -- H: [lo, err, bb, sh]
  (.let_ "H" (.add64 (v# 3) (v# 0))
  -- [H, lo, err, bb, sh]
  (.tcons (v# 0) (.tcons (.sub64 (v# 1) (.sub64 (v# 0) (v# 4))) .tnil))))))))))))))))))))))))
  ))))))))

/-! ## The program computes the model -/

theorem ddLog2NIR_eval (L : L64Words) (Q : DdWords) (pool : Nat → Binary32) {Γ : List Ty}
    (ah al a : Binary64) (ρ : Env Γ) :
    (ddLog2NIR L Q).evalP pool (.cons ah (.cons al (.cons a ρ))) =
      ((ddLog2N L Q ah al a).1, (ddLog2N L Q ah al a).2, ()) := by
  simp only [ddLog2NIR, ddStepNIR_eval, dkPCall_eval, l64TabIR, Exp.evalP, Env.get, Env.pushT,
    List.reverseAux]
  rfl

theorem ddLog2NIR_fails (L : L64Words) (Q : DdWords) (pool : Nat → Binary32) {Γ : List Ty}
    (ah al a : Binary64) (ρ : Env Γ) :
    (ddLog2NIR L Q).failsP pool (.cons ah (.cons al (.cons a ρ))) = false :=
  Exp.failsP_of_hasFail pool _ rfl _

end Mathri.Log2
