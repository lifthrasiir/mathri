/-
The kernel of `mathri_sinf_cr` (`Mathri.Sin.crKR`) with FMA, for the any-mode binary32 programs
(`KerImpl.fma`): as `Mathri.Sin.crKerIR`, with the two even polynomials and the two Horner steps
`sn + (sn·t²)·c` and `cst + (cst·t²)·s` one FMA each,

    t2 = t·t;  cst = cs·t
    r  = fma(sn·t2, fma(D1, t2, D0), sn) + fma(cst·t2, fma(S1, t2, S0), cst)

In any rounding mode its rounding error is within that of the FMA-free kernel
(`Mathri.Sin.crK_roundM`), with the absolute part `2^-190` (`crKFma_roundM`).
-/
module

public import Mathri.Sin.F32.P0.AnyKer
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The kernel with FMA, with the index at variable 0 and `t` at variable 1. -/
def crKerFmaIR {Γ : List Ty} (W : CRWords) : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "\nKernel: sin(2*pi*(i + t)/256), sn = sin, cs = cos*2*pi/256 at i, from tables.") <|
  .let_ "sn" (.ofBits64 (.table "" W.SN (v# 0)))
  (.let_ "cs" (.ofBits64 (.table "" W.CS (v# 1)))
  -- t2, cst: context [cst, t2, cs, sn, i, t, …]
  (.let_ "t2" (.mul64 (v# 3) (v# 3))
  (.let_ "cst" (.mul64 (v# 1) (v# 4))
  (.note (.rem "sn*cos(step*t) + cst*sin(step*t)/(step*t), step = 2*pi/256, one FMA per step.") <|
    .add64
      (.fma64 (.mul64 (v# 3) (v# 1)) (.fma64 (.f64 W.wD1) (v# 1) (.f64 W.wD0)) (v# 3))
      (.fma64 (.mul64 (v# 0) (v# 1)) (.fma64 (.f64 W.wS1) (v# 1) (.f64 W.wS0)) (v# 0))))))

/-- The kernel with FMA in the mode `m`. -/
def crKFmaM (m : Mode) (D0 D1 S0 S1 sn cs t : Binary64) : Binary64 :=
  let t2 := mul64M m t t
  let cst := mul64M m cs t
  add64M m (fma64M m (mul64M m sn t2) (fma64M m D1 t2 D0) sn)
    (fma64M m (mul64M m cst t2) (fma64M m S1 t2 S0) cst)

/-- An operation error in any mode with numerals. -/
private theorem weakenF {x z : ℝ} (h : |x - z| ≤ 2 * u * |z| + 2 * η) :
    |x - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 199 := by
  have := η_le; rw [u_eq] at h; linarith

set_option maxHeartbeats 1000000 in
/-- The rounding error of the kernel with FMA, on real numbers: each hypothesis is one
operation. -/
private theorem crKFma_real {T SN CS d0 d1 s0 s1 t2 cst c s a1 tc b1 ts r : ℝ}
    (hT : |T| ≤ 51 / 100) (hSN : |SN| ≤ 1) (hCS : |CS| ≤ 1 / 32)
    (hd0 : |d0| ≤ 1 / 2048) (hd1 : |d1| ≤ 1 / 2 ^ 25) (hs0 : |s0| ≤ 1 / 8192)
    (hs1 : |s1| ≤ 1 / 2 ^ 28)
    (et2 : |t2 - T * T| ≤ 1 / 4503599627370496 * |T * T| + 1 / 2 ^ 199)
    (ecst : |cst - CS * T| ≤ 1 / 4503599627370496 * |CS * T| + 1 / 2 ^ 199)
    (ec : |c - (d1 * t2 + d0)| ≤ 1 / 4503599627370496 * |d1 * t2 + d0| + 1 / 2 ^ 199)
    (es : |s - (s1 * t2 + s0)| ≤ 1 / 4503599627370496 * |s1 * t2 + s0| + 1 / 2 ^ 199)
    (ea1 : |a1 - SN * t2| ≤ 1 / 4503599627370496 * |SN * t2| + 1 / 2 ^ 199)
    (etc : |tc - (a1 * c + SN)| ≤ 1 / 4503599627370496 * |a1 * c + SN| + 1 / 2 ^ 199)
    (eb1 : |b1 - cst * t2| ≤ 1 / 4503599627370496 * |cst * t2| + 1 / 2 ^ 199)
    (ets : |ts - (b1 * s + cst)| ≤ 1 / 4503599627370496 * |b1 * s + cst| + 1 / 2 ^ 199)
    (er : |r - (tc + ts)| ≤ 1 / 4503599627370496 * |tc + ts| + 1 / 2 ^ 199) :
    |r - crKR d0 d1 s0 s1 SN CS T| ≤
      2 * u * (1 + 1 / 64) * |SN| + 2 * u * (2 + 1 / 64) * |CS * T| +
        2 * u * |crKR d0 d1 s0 s1 SN CS T| + 1 / 2 ^ 190 := by
  unfold crKR
  rw [show 2 * u = 1 / 4503599627370496 by rw [u_eq]; norm_num]
  generalize hηd : (1 : ℝ) / 2 ^ 199 = η' at *
  have hη0 : 0 < η' := by rw [← hηd]; positivity
  have hηs : η' ≤ 1 / 2 ^ 199 := hηd ▸ le_refl _
  have h190 : (1 : ℝ) / 2 ^ 190 = 512 * η' := by rw [← hηd]; norm_num
  rw [h190]
  set X2 := T * T with hX2
  set S := |SN| with hS
  set Q := |CS * T| with hQ
  have hX0 : 0 ≤ X2 := mul_self_nonneg T
  have hX : X2 ≤ 27 / 100 := by
    rw [hX2, ← abs_mul_abs_self]; nlinarith only [abs_nonneg T, hT]
  have hXa : |X2| = X2 := abs_of_nonneg hX0
  have hS0 : 0 ≤ S := abs_nonneg _
  have hQ0 : 0 ≤ Q := abs_nonneg _
  have hQ1 : Q ≤ 1 / 60 := by
    have := pm hCS hT; rw [hQ]; linarith only [this]
  rw [hXa] at et2
  have hu : (0 : ℝ) ≤ 1 / 4503599627370496 := by norm_num
  have ht2 : |t2| ≤ 28 / 100 := by
    have := abs_le_of_sub et2; rw [hXa] at this; linarith only [this, hX, hηs]
  -- the even polynomials, one FMA each
  have hCp : |d0 + d1 * X2| ≤ 1 / 2048 + 1 / 2 ^ 26 := by
    have : |d1 * X2| ≤ 1 / 2 ^ 25 * (27 / 100) := pm hd1 (by rw [hXa]; exact hX)
    exact (abs_add_le _ _).trans (by linarith only [this, hd0])
  have hc : |c - (d0 + d1 * X2)| ≤ 1 / 2 ^ 62 + 2 * η' := by
    have h1 : |(d1 * t2 + d0) - (d0 + d1 * X2)| ≤
        1 / 2 ^ 25 * (1 / 4503599627370496 * X2 + η') := by
      rw [show d1 * t2 + d0 - (d0 + d1 * X2) = d1 * (t2 - X2) by ring]; exact pm hd1 et2
    have := err_rnd hu ec h1
    linarith only [this, hCp, hX, hX0, hη0]
  have hc1 : |c| ≤ 1 / 1024 := by have := abs_le_of_sub hc; linarith only [this, hCp, hηs]
  have hSp : |s0 + s1 * X2| ≤ 1 / 8192 + 1 / 2 ^ 29 := by
    have : |s1 * X2| ≤ 1 / 2 ^ 28 * (27 / 100) := pm hs1 (by rw [hXa]; exact hX)
    exact (abs_add_le _ _).trans (by linarith only [this, hs0])
  have hs : |s - (s0 + s1 * X2)| ≤ 1 / 2 ^ 64 + 2 * η' := by
    have h1 : |(s1 * t2 + s0) - (s0 + s1 * X2)| ≤
        1 / 2 ^ 28 * (1 / 4503599627370496 * X2 + η') := by
      rw [show s1 * t2 + s0 - (s0 + s1 * X2) = s1 * (t2 - X2) by ring]; exact pm hs1 et2
    have := err_rnd hu es h1
    linarith only [this, hSp, hX, hX0, hη0]
  have hs1' : |s| ≤ 1 / 4096 := by have := abs_le_of_sub hs; linarith only [this, hSp, hηs]
  -- products with the scales `S` and `Q`
  have hSX : S * X2 ≤ 27 / 100 * S := by nlinarith only [hS0, hX]
  have hSη : S * η' ≤ η' := by nlinarith only [hSN, hη0]
  have hQX : Q * X2 ≤ 27 / 100 * Q := by nlinarith only [hQ0, hX]
  have hQη : Q * η' ≤ η' / 60 := by nlinarith only [hQ1, hη0]
  -- the sine-of-a part: `fma(sn·t2, c, sn)`
  have ha1 : |a1 - SN * X2| ≤ 6 / 10 * (1 / 4503599627370496) * S + 2 * η' := by
    have h1 : |SN * t2| ≤ S * (28 / 100) := pm (le_refl S) ht2
    have h2 : |SN * t2 - SN * X2| ≤ S * (1 / 4503599627370496 * X2 + η') := by
      rw [← mul_sub]; exact pm (le_refl S) et2
    have e : a1 - SN * X2 = (a1 - SN * t2) + (SN * t2 - SN * X2) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    nlinarith only [h1, h2, ea1, hSX, hSη, hS0]
  have hSNX : |SN * X2| ≤ 27 / 100 * S := by rw [abs_mul, hXa]; linarith only [hSX]
  have h4 : |SN * X2 * (d0 + d1 * X2)| ≤ S / 2048 := by
    have := pm hSNX hCp; linarith only [this, hS0]
  have htc : |tc - (SN + SN * X2 * (d0 + d1 * X2))| ≤
      1 / 4503599627370496 * (1 + 1 / 256) * S + 4 * η' := by
    have hm := err_mul ha1 hc hSNX hc1
    have hp : (6 / 10 * (1 / 4503599627370496) * S + 2 * η') * (1 / 1024) +
        27 / 100 * S * (1 / 2 ^ 62 + 2 * η') ≤ 1 / 4503599627370496 / 1024 * S + 2 * η' := by
      nlinarith only [hSη, hS0, hη0]
    have h1 : |(a1 * c + SN) - (SN + SN * X2 * (d0 + d1 * X2))| ≤
        1 / 4503599627370496 / 1024 * S + 2 * η' := by
      rw [show a1 * c + SN - (SN + SN * X2 * (d0 + d1 * X2)) =
        a1 * c - SN * X2 * (d0 + d1 * X2) by ring]
      linarith only [hm, hp]
    have := err_rnd hu etc h1
    have hTc : |SN + SN * X2 * (d0 + d1 * X2)| ≤ S * (1 + 1 / 2048) :=
      (abs_add_le _ _).trans (by linarith only [h4])
    linarith only [this, hTc, hS0, hη0]
  -- the cosine-of-a part: `fma(cst·t2, s, cst)`
  have hb1 : |b1 - CS * T * X2| ≤ 9 / 10 * (1 / 4503599627370496) * Q + 2 * η' := by
    have hm := err_mul ecst et2 (le_refl Q) ht2
    have := err_rnd hu eb1 hm
    have h2 : |CS * T * X2| ≤ 27 / 100 * Q := by rw [abs_mul, hXa]; linarith only [hQX]
    linarith only [this, h2, hQX, hQη, hQ0, hη0]
  have hCTX : |CS * T * X2| ≤ 27 / 100 * Q := by rw [abs_mul, hXa]; linarith only [hQX]
  have h5 : |CS * T * X2 * (s0 + s1 * X2)| ≤ Q / 8192 := by
    have := pm hCTX hSp; linarith only [this, hQ0]
  have hts : |ts - (CS * T + CS * T * X2 * (s0 + s1 * X2))| ≤
      1 / 4503599627370496 * (2 + 1 / 256) * Q + 4 * η' := by
    have hm := err_mul hb1 hs hCTX hs1'
    have hp : (9 / 10 * (1 / 4503599627370496) * Q + 2 * η') * (1 / 4096) +
        27 / 100 * Q * (1 / 2 ^ 64 + 2 * η') ≤ 1 / 4503599627370496 / 1024 * Q + η' := by
      nlinarith only [hQη, hQ0, hη0]
    have h1 : |(b1 * s + cst) - (CS * T + CS * T * X2 * (s0 + s1 * X2))| ≤
        1 / 4503599627370496 * (1 + 1 / 1024) * Q + 2 * η' := by
      rw [show b1 * s + cst - (CS * T + CS * T * X2 * (s0 + s1 * X2)) =
        (b1 * s - CS * T * X2 * (s0 + s1 * X2)) + (cst - CS * T) by ring]
      refine (abs_add_le _ _).trans ?_
      linarith only [hm, hp, ecst]
    have := err_rnd hu ets h1
    have hTs : |CS * T + CS * T * X2 * (s0 + s1 * X2)| ≤ Q * (1 + 1 / 8192) :=
      (abs_add_le _ _).trans (by linarith only [h5, hQ0])
    linarith only [this, hTs, hQ0, hη0]
  -- the sum
  have := err_rnd hu er
    (show |(tc + ts) - (SN + SN * X2 * (d0 + d1 * X2) + (CS * T + CS * T * X2 * (s0 + s1 * X2)))| ≤
        1 / 4503599627370496 * (1 + 1 / 256) * S +
          1 / 4503599627370496 * (2 + 1 / 256) * Q + 8 * η' by
      rw [show tc + ts - (SN + SN * X2 * (d0 + d1 * X2) + (CS * T + CS * T * X2 * (s0 + s1 * X2))) =
        (tc - (SN + SN * X2 * (d0 + d1 * X2))) + (ts - (CS * T + CS * T * X2 * (s0 + s1 * X2))) by
        ring]
      refine (abs_add_le _ _).trans ?_
      linarith only [htc, hts])
  linarith only [this, hS0, hQ0, hη0]

/-- **The rounding error of the kernel with FMA** in the mode `m`, with `2^-190`. -/
theorem crKFma_roundM (m : Mode) : KRoundOK (crKFmaM m) (1 / 2 ^ 190) := by
  intro D0 D1 S0 S1 sn cs t hD0 hD1 hS0 hS1 hsn hcs ht hT hSN hCS hd0 hd1 hs0 hs1
  have hT1 : |val t| ≤ 1 := hT.trans (by norm_num)
  have hD0' : |val D0| ≤ 1 := hd0.trans (by norm_num)
  have hD1' : |val D1| ≤ 1 := hd1.trans (by norm_num)
  have hS0' : |val S0| ≤ 1 := hs0.trans (by norm_num)
  have hS1' : |val S1| ≤ 1 := hs1.trans (by norm_num)
  have hCS' : |val cs| ≤ 1 := hCS.trans (by norm_num)
  obtain ⟨f1, e1, b1⟩ := rm_mul m ht ht hT1 hT1 (by norm_num)
  obtain ⟨f2, e2, b2⟩ := rm_mul m hcs ht hCS' hT1 (by norm_num)
  obtain ⟨f3, e3, b3⟩ := rm_fma m hD1 f1 hD0 hD1' b1 hD0' (by norm_num)
  obtain ⟨f4, e4, b4⟩ := rm_fma m hS1 f1 hS0 hS1' b1 hS0' (by norm_num)
  obtain ⟨f5, e5, b5⟩ := rm_mul m hsn f1 hSN b1 (by norm_num)
  obtain ⟨f6, e6, b6⟩ := rm_fma m f5 f3 hsn b5 b3 hSN (by norm_num)
  obtain ⟨f7, e7, b7⟩ := rm_mul m f2 f1 b2 b1 (by norm_num)
  obtain ⟨f8, e8, b8⟩ := rm_fma m f7 f4 f2 b7 b4 b2 (by norm_num)
  obtain ⟨f9, e9, -⟩ := rm_add m f6 f8 b6 b8 (by norm_num)
  exact ⟨f9, crKFma_real hT hSN hCS hd0 hd1 hs0 hs1 (weakenF e1) (weakenF e2) (weakenF e3)
    (weakenF e4) (weakenF e5) (weakenF e6) (weakenF e7) (weakenF e8) (weakenF e9)⟩

/-- The kernel with FMA (`crKerFmaIR`). -/
def KerImpl.fma : KerImpl where
  F := crKFmaM
  IR W _ := crKerFmaIR W
  evalM m W Γ pool i t ρ := by simp only [crKerFmaIR, Exp.evalM, Env.get, kerAt, crKFmaM]
  round m := (crKFma_roundM m).mono (by norm_num)

end Mathri.Sin
