/-
The binary64 kernel of the correctly rounded binary32 `sin` (`Mathri.Sin.F32.CR.Kernel`) with every
operation rounded in a mode `m`: each error doubles (`Mathri.F64.roundAtM_err`), so

    |r - F| ≤ 2u(1 + 2^-6)·|sn| + 2u(2 + 2^-6)·|cs·t| + 2u·|F| + 2^-189    (`crK_roundM`),

and with a reduced argument within `2u·|T| + δ` of the exact one, the kernel is within
`(2u + 4G)·|sin x| + 3(π/128)δ + 2^-189` of `sin x` (`crCoreM`): the table's per-entry budget
(`crTab_spec`) at four times its `G` absorbs the doubled coefficients.
-/
module

public import Mathri.Sin.F32.CR.Spec
public import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- An operation error in any mode with `η` replaced by a numeral. -/
private theorem weaken_ηM {x z : ℝ} (h : |x - z| ≤ 2 * u * |z| + 2 * η) :
    |x - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 199 := by
  have := η_le; rw [u_eq] at h; linarith

/-- The rounding error of the kernel, on real numbers: each hypothesis is one operation. -/
private theorem crK_realM {T SN CS d0 d1 s0 s1 t2 cst m1 c m2 s a1 a2 tc b1 b2 ts r : ℝ}
    (hT : |T| ≤ 51 / 100) (hSN : |SN| ≤ 1) (hCS : |CS| ≤ 1 / 32)
    (hd0 : |d0| ≤ 1 / 2048) (hd1 : |d1| ≤ 1 / 2 ^ 25) (hs0 : |s0| ≤ 1 / 8192)
    (hs1 : |s1| ≤ 1 / 2 ^ 28)
    (et2 : |t2 - T * T| ≤ 2 * u * |T * T| + 2 * η) (ecst : |cst - CS * T| ≤ 2 * u * |CS * T| + 2 * η)
    (em1 : |m1 - d1 * t2| ≤ 2 * u * |d1 * t2| + 2 * η) (ec : |c - (d0 + m1)| ≤ 2 * u * |d0 + m1| + 2 * η)
    (em2 : |m2 - s1 * t2| ≤ 2 * u * |s1 * t2| + 2 * η) (es : |s - (s0 + m2)| ≤ 2 * u * |s0 + m2| + 2 * η)
    (ea1 : |a1 - SN * t2| ≤ 2 * u * |SN * t2| + 2 * η) (ea2 : |a2 - a1 * c| ≤ 2 * u * |a1 * c| + 2 * η)
    (etc : |tc - (SN + a2)| ≤ 2 * u * |SN + a2| + 2 * η)
    (eb1 : |b1 - cst * t2| ≤ 2 * u * |cst * t2| + 2 * η) (eb2 : |b2 - b1 * s| ≤ 2 * u * |b1 * s| + 2 * η)
    (ets : |ts - (cst + b2)| ≤ 2 * u * |cst + b2| + 2 * η)
    (er : |r - (tc + ts)| ≤ 2 * u * |tc + ts| + 2 * η) :
    |r - (SN + SN * (T * T) * (d0 + d1 * (T * T)) + (CS * T + CS * T * (T * T) * (s0 + s1 * (T * T))))| ≤
      2 * u * (1 + 1 / 64) * |SN| + 2 * u * (2 + 1 / 64) * |CS * T| +
        2 * u * |SN + SN * (T * T) * (d0 + d1 * (T * T)) +
          (CS * T + CS * T * (T * T) * (s0 + s1 * (T * T)))| + 1 / 2 ^ 189 := by
  replace et2 := weaken_ηM et2; replace ecst := weaken_ηM ecst; replace em1 := weaken_ηM em1
  replace ec := weaken_ηM ec; replace em2 := weaken_ηM em2; replace es := weaken_ηM es
  replace ea1 := weaken_ηM ea1; replace ea2 := weaken_ηM ea2; replace etc := weaken_ηM etc
  replace eb1 := weaken_ηM eb1; replace eb2 := weaken_ηM eb2; replace ets := weaken_ηM ets
  replace er := weaken_ηM er
  rw [show 2 * u = 1 / 4503599627370496 by rw [u_eq]; norm_num]
  generalize hηd : (1 : ℝ) / 2 ^ 199 = η' at *
  have hη0 : 0 < η' := by rw [← hηd]; positivity
  have hηs : η' ≤ 1 / 2 ^ 199 := hηd ▸ le_refl _
  have h990 : (1 : ℝ) / 2 ^ 189 = 1024 * η' := by rw [← hηd]; norm_num
  rw [h990]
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
  -- t2
  have ht2 : |t2| ≤ 28 / 100 := by have := abs_le_of_sub et2; rw [hXa] at this; linarith only [this, hX, hηs]
  -- the even polynomials
  have hm1 : |m1 - d1 * X2| ≤ 1 / 2 ^ 77 + 2 * η' := by
    have h1 : |d1 * t2| ≤ 1 / 2 ^ 25 * (28 / 100) := pm hd1 ht2
    have h2 : |d1 * t2 - d1 * X2| ≤ 1 / 2 ^ 25 * (1 / 4503599627370496 * X2 + η') := by
      rw [← mul_sub]; exact pm hd1 et2
    have e : m1 - d1 * X2 = (m1 - d1 * t2) + (d1 * t2 - d1 * X2) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [em1, h1, h2, hX, hη0]
  have hCp : |d0 + d1 * X2| ≤ 1 / 2048 + 1 / 2 ^ 26 := by
    have : |d1 * X2| ≤ 1 / 2 ^ 25 * (27 / 100) := pm hd1 (by rw [hXa]; exact hX)
    exact (abs_add_le _ _).trans (by linarith only [this, hd0])
  have hc : |c - (d0 + d1 * X2)| ≤ 1 / 2 ^ 62 + 4 * η' := by
    have := err_rnd hu ec
      (show |(d0 + m1) - (d0 + d1 * X2)| ≤ 1 / 2 ^ 77 + 2 * η' by
        rw [show d0 + m1 - (d0 + d1 * X2) = m1 - d1 * X2 by ring]; exact hm1)
    linarith only [this, hCp, hη0]
  have hc1 : |c| ≤ 1 / 1024 := by have := abs_le_of_sub hc; linarith only [this, hCp, hηs]
  have hm2 : |m2 - s1 * X2| ≤ 1 / 2 ^ 80 + 2 * η' := by
    have h1 : |s1 * t2| ≤ 1 / 2 ^ 28 * (28 / 100) := pm hs1 ht2
    have h2 : |s1 * t2 - s1 * X2| ≤ 1 / 2 ^ 28 * (1 / 4503599627370496 * X2 + η') := by
      rw [← mul_sub]; exact pm hs1 et2
    have e : m2 - s1 * X2 = (m2 - s1 * t2) + (s1 * t2 - s1 * X2) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [em2, h1, h2, hX, hη0]
  have hSp : |s0 + s1 * X2| ≤ 1 / 8192 + 1 / 2 ^ 29 := by
    have : |s1 * X2| ≤ 1 / 2 ^ 28 * (27 / 100) := pm hs1 (by rw [hXa]; exact hX)
    exact (abs_add_le _ _).trans (by linarith only [this, hs0])
  have hs : |s - (s0 + s1 * X2)| ≤ 1 / 2 ^ 64 + 4 * η' := by
    have := err_rnd hu es
      (show |(s0 + m2) - (s0 + s1 * X2)| ≤ 1 / 2 ^ 80 + 2 * η' by
        rw [show s0 + m2 - (s0 + s1 * X2) = m2 - s1 * X2 by ring]; exact hm2)
    linarith only [this, hSp, hη0]
  have hs1' : |s| ≤ 1 / 4096 := by have := abs_le_of_sub hs; linarith only [this, hSp, hηs]
  -- products with the scales `S` and `Q`
  have hSX : S * X2 ≤ 27 / 100 * S := by nlinarith only [hS0, hX]
  have hSη : S * η' ≤ η' := by nlinarith only [hSN, hη0]
  have hQX : Q * X2 ≤ 27 / 100 * Q := by nlinarith only [hQ0, hX]
  have hQη : Q * η' ≤ η' / 60 := by nlinarith only [hQ1, hη0]
  -- the sine-of-a part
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
  have ha2 : |a2 - SN * X2 * (d0 + d1 * X2)| ≤ 1 / 4503599627370496 / 256 * S + 6 * η' := by
    have hm := err_mul ha1 hc hSNX hc1
    have := err_rnd hu ea2 hm
    linarith only [this, h4, hSη, hS0, hη0]
  have hTc : |SN + SN * X2 * (d0 + d1 * X2)| ≤ S * (1 + 1 / 2048) :=
    (abs_add_le _ _).trans (by linarith only [h4])
  have htc : |tc - (SN + SN * X2 * (d0 + d1 * X2))| ≤
      1 / 4503599627370496 * (1 + 1 / 128) * S + 8 * η' := by
    have := err_rnd hu etc
      (show |(SN + a2) - (SN + SN * X2 * (d0 + d1 * X2))| ≤
          1 / 4503599627370496 / 256 * S + 6 * η' by
        rw [show SN + a2 - (SN + SN * X2 * (d0 + d1 * X2)) = a2 - SN * X2 * (d0 + d1 * X2) by ring]
        exact ha2)
    linarith only [this, hTc, hS0, hη0]
  -- the cosine-of-a part
  have hb1 : |b1 - CS * T * X2| ≤ 9 / 10 * (1 / 4503599627370496) * Q + 2 * η' := by
    have hm := err_mul ecst et2 (le_refl Q) ht2
    have := err_rnd hu eb1 hm
    have h2 : |CS * T * X2| ≤ 27 / 100 * Q := by rw [abs_mul, hXa]; linarith only [hQX]
    linarith only [this, h2, hQX, hQη, hQ0, hη0]
  have hCTX : |CS * T * X2| ≤ 27 / 100 * Q := by rw [abs_mul, hXa]; linarith only [hQX]
  have h5 : |CS * T * X2 * (s0 + s1 * X2)| ≤ Q / 8192 := by
    have := pm hCTX hSp; linarith only [this, hQ0]
  have hb2 : |b2 - CS * T * X2 * (s0 + s1 * X2)| ≤ 1 / 4503599627370496 / 256 * Q + 6 * η' := by
    have hm := err_mul hb1 hs hCTX hs1'
    have := err_rnd hu eb2 hm
    linarith only [this, h5, hQ0, hη0, hQη]
  have hts : |ts - (CS * T + CS * T * X2 * (s0 + s1 * X2))| ≤
      1 / 4503599627370496 * (2 + 1 / 128) * Q + 10 * η' := by
    have := err_rnd hu ets
      (show |(cst + b2) - (CS * T + CS * T * X2 * (s0 + s1 * X2))| ≤
          1 / 4503599627370496 * (1 + 1 / 256) * Q + 7 * η' by
        rw [show cst + b2 - (CS * T + CS * T * X2 * (s0 + s1 * X2)) =
          (cst - CS * T) + (b2 - CS * T * X2 * (s0 + s1 * X2)) by ring]
        refine (abs_add_le _ _).trans ?_
        linarith only [ecst, hb2, hQ0, hη0])
    have hTs : |CS * T + CS * T * X2 * (s0 + s1 * X2)| ≤ Q * (1 + 1 / 8192) :=
      (abs_add_le _ _).trans (by linarith only [h5, hQ0])
    linarith only [this, hTs, hQ0, hη0]
  -- the sum
  have := err_rnd hu er
    (show |(tc + ts) - (SN + SN * X2 * (d0 + d1 * X2) + (CS * T + CS * T * X2 * (s0 + s1 * X2)))| ≤
        1 / 4503599627370496 * (1 + 1 / 128) * S +
          1 / 4503599627370496 * (2 + 1 / 128) * Q + 18 * η' by
      rw [show tc + ts - (SN + SN * X2 * (d0 + d1 * X2) + (CS * T + CS * T * X2 * (s0 + s1 * X2))) =
        (tc - (SN + SN * X2 * (d0 + d1 * X2))) + (ts - (CS * T + CS * T * X2 * (s0 + s1 * X2))) by ring]
      refine (abs_add_le _ _).trans ?_
      linarith only [htc, hts])
  linarith only [this, hS0, hQ0, hη0]

/-! ## The binary64 program in a mode -/

/-- The kernel as a binary64 program with every operation rounded in `m`. -/
def crKFM (m : Mode) (D0 D1 S0 S1 sn cs t : Binary64) : Binary64 :=
  let t2 := ExecFloat.Binary.mul t t m
  let cst := ExecFloat.Binary.mul cs t m
  let c := ExecFloat.Binary.add D0 (ExecFloat.Binary.mul D1 t2 m) m
  let s := ExecFloat.Binary.add S0 (ExecFloat.Binary.mul S1 t2 m) m
  ExecFloat.Binary.add
    (ExecFloat.Binary.add sn (ExecFloat.Binary.mul (ExecFloat.Binary.mul sn t2 m) c m) m)
    (ExecFloat.Binary.add cst (ExecFloat.Binary.mul (ExecFloat.Binary.mul cst t2 m) s m) m) m

/-- The rounding error of the kernel program in the mode `m`. -/
theorem crK_roundM (m : Mode) {D0 D1 S0 S1 sn cs t : Binary64} (hD0 : Fin64 D0) (hD1 : Fin64 D1)
    (hS0 : Fin64 S0) (hS1 : Fin64 S1) (hsn : Fin64 sn) (hcs : Fin64 cs) (ht : Fin64 t)
    (hT : |val t| ≤ 51 / 100) (hSN : |val sn| ≤ 1) (hCS : |val cs| ≤ 1 / 32)
    (hd0 : |val D0| ≤ 1 / 2048) (hd1 : |val D1| ≤ 1 / 2 ^ 25) (hs0 : |val S0| ≤ 1 / 8192)
    (hs1 : |val S1| ≤ 1 / 2 ^ 28) :
    Fin64 (crKFM m D0 D1 S0 S1 sn cs t) ∧
      |val (crKFM m D0 D1 S0 S1 sn cs t) -
          crKR (val D0) (val D1) (val S0) (val S1) (val sn) (val cs) (val t)| ≤
        2 * u * (1 + 1 / 64) * |val sn| + 2 * u * (2 + 1 / 64) * |val cs * val t| +
          2 * u * |crKR (val D0) (val D1) (val S0) (val S1) (val sn) (val cs) (val t)| +
            1 / 2 ^ 189 := by
  have hT1 : |val t| ≤ 1 := hT.trans (by norm_num)
  have hD0' : |val D0| ≤ 1 := hd0.trans (by norm_num)
  have hD1' : |val D1| ≤ 1 := hd1.trans (by norm_num)
  have hS0' : |val S0| ≤ 1 := hs0.trans (by norm_num)
  have hS1' : |val S1| ≤ 1 := hs1.trans (by norm_num)
  have hCS' : |val cs| ≤ 1 := hCS.trans (by norm_num)
  obtain ⟨f1, e1, b1⟩ := rm_mul m ht ht hT1 hT1 (by norm_num)
  obtain ⟨f2, e2, b2⟩ := rm_mul m hcs ht hCS' hT1 (by norm_num)
  obtain ⟨f3, e3, b3⟩ := rm_mul m hD1 f1 hD1' b1 (by norm_num)
  obtain ⟨f4, e4, b4⟩ := rm_add m hD0 f3 hD0' b3 (by norm_num)
  obtain ⟨f5, e5, b5⟩ := rm_mul m hS1 f1 hS1' b1 (by norm_num)
  obtain ⟨f6, e6, b6⟩ := rm_add m hS0 f5 hS0' b5 (by norm_num)
  obtain ⟨f7, e7, b7⟩ := rm_mul m hsn f1 hSN b1 (by norm_num)
  obtain ⟨f8, e8, b8⟩ := rm_mul m f7 f4 b7 b4 (by norm_num)
  obtain ⟨f9, e9, b9⟩ := rm_add m hsn f8 hSN b8 (by norm_num)
  obtain ⟨f10, e10, b10⟩ := rm_mul m f2 f1 b2 b1 (by norm_num)
  obtain ⟨f11, e11, b11⟩ := rm_mul m f10 f6 b10 b6 (by norm_num)
  obtain ⟨f12, e12, b12⟩ := rm_add m f2 f11 b2 b11 (by norm_num)
  obtain ⟨f13, e13, -⟩ := rm_add m f9 f12 b9 b12 (by norm_num)
  exact ⟨f13, crK_realM hT hSN hCS hd0 hd1 hs0 hs1 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13⟩

/-- The coefficient of `|sin a|`. -/
noncomputable def crKaV (v c0 εt εc : ℝ) : ℝ :=
  v * (1 + 1 / 64) * c0 * (1 + εt) + (1 + v) * (εt * (1 + εc) + εc)

/-- The coefficient of `|cos a|·|θ|`. -/
noncomputable def crKbV (v s0 εt εs : ℝ) : ℝ :=
  v * (2 + 1 / 64) * s0 * (1 + εt) + (1 + v) * (εt * (1 + εs) + εs)

theorem crK_sinV {v E : ℝ} (hv : 0 ≤ v) {d0 d1 e0 e1 sn cs t r c0 s0 εt εc εs a k : ℝ}
    (hc0 : 0 < c0) (hs0 : 0 < s0) (hk : 0 < k) (hεt : 0 ≤ εt) (hεc : 0 ≤ εc) (hεs : 0 ≤ εs)
    (hcθ : 0 ≤ Real.cos (k * t)) (htS : |sn - c0 * Real.sin a| ≤ εt * c0 * |Real.sin a|)
    (htC : |cs - s0 * k * Real.cos a| ≤ εt * s0 * k * |Real.cos a|)
    (hpc : |c0 * (1 + t * t * (d0 + d1 * (t * t))) - Real.cos (k * t)| ≤ εc * Real.cos (k * t))
    (hps : |s0 * k * t * (1 + t * t * (e0 + e1 * (t * t))) - Real.sin (k * t)| ≤
      εs * |Real.sin (k * t)|)
    (hr : |r - crKR d0 d1 e0 e1 sn cs t| ≤ v * (1 + 1 / 64) * |sn| + v * (2 + 1 / 64) * |cs * t| +
      v * |crKR d0 d1 e0 e1 sn cs t| + E) :
    |r - Real.sin (a + k * t)| ≤ v * |Real.sin (a + k * t)| + crKaV v c0 εt εc * |Real.sin a| +
      crKbV v s0 εt εs * (|Real.cos a| * |k * t|) + E := by
  set A := Real.sin a
  set C := Real.cos a
  set θ := k * t
  set Pc := 1 + t * t * (d0 + d1 * (t * t))
  set Ps := 1 + t * t * (e0 + e1 * (t * t))
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hsin : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
  have hu := hv
  -- the two polynomials, scaled
  have hP1 : |c0 * Pc| ≤ 1 + εc := by
    have := abs_le_of_sub hpc; rw [abs_of_nonneg hcθ] at this
    have := mul_le_mul_of_nonneg_left hcos hεc
    linarith only [this, ‹|c0 * Pc| ≤ _›, hcos]
  have hP2 : |s0 * k * t * Ps| ≤ (1 + εs) * |θ| := by
    have h := abs_le_of_sub hps
    have := mul_le_mul_of_nonneg_left hsin hεs
    linarith only [this, h, hsin]
  have eF : crKR d0 d1 e0 e1 sn cs t = sn * Pc + cs * t * Ps := by unfold crKR; ring
  have e : crKR d0 d1 e0 e1 sn cs t - Real.sin (a + θ) =
      (sn - c0 * A) * Pc + A * (c0 * Pc - Real.cos θ) + (cs - s0 * k * C) * t * Ps +
        C * (s0 * k * t * Ps - Real.sin θ) := by
    rw [eF, Real.sin_add]; ring
  -- each term
  have h1 : |(sn - c0 * A) * Pc| ≤ εt * (1 + εc) * |A| := by
    have : |(sn - c0 * A) * Pc| * c0 = |sn - c0 * A| * |c0 * Pc| := by
      rw [abs_mul, abs_mul, abs_of_pos hc0]; ring
    have h2 : |sn - c0 * A| * |c0 * Pc| ≤ (εt * c0 * |A|) * (1 + εc) :=
      mul_le_mul htS hP1 (abs_nonneg _) (by positivity)
    have h3 : |(sn - c0 * A) * Pc| * c0 ≤ (εt * (1 + εc) * |A|) * c0 := by
      linarith only [this, h2]
    exact le_of_mul_le_mul_right h3 hc0
  have h2 : |A * (c0 * Pc - Real.cos θ)| ≤ εc * |A| := by
    rw [abs_mul]
    calc |A| * |c0 * Pc - Real.cos θ| ≤ |A| * (εc * 1) :=
          mul_le_mul_of_nonneg_left (hpc.trans (mul_le_mul_of_nonneg_left hcos hεc)) (abs_nonneg _)
      _ = εc * |A| := by ring
  have h3 : |(cs - s0 * k * C) * t * Ps| ≤ εt * (1 + εs) * (|C| * |θ|) := by
    have : |(cs - s0 * k * C) * t * Ps| * (s0 * k) = |cs - s0 * k * C| * |s0 * k * t * Ps| := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hs0, abs_of_pos hk]; ring
    have h4 : |cs - s0 * k * C| * |s0 * k * t * Ps| ≤ (εt * s0 * k * |C|) * ((1 + εs) * |θ|) :=
      mul_le_mul htC hP2 (abs_nonneg _) (by positivity)
    have h5 : |(cs - s0 * k * C) * t * Ps| * (s0 * k) ≤ (εt * (1 + εs) * (|C| * |θ|)) * (s0 * k) := by
      linarith only [this, h4]
    exact le_of_mul_le_mul_right h5 (mul_pos hs0 hk)
  have h4 : |C * (s0 * k * t * Ps - Real.sin θ)| ≤ εs * (|C| * |θ|) := by
    rw [abs_mul]
    calc |C| * |s0 * k * t * Ps - Real.sin θ| ≤ |C| * (εs * |θ|) :=
          mul_le_mul_of_nonneg_left (hps.trans (mul_le_mul_of_nonneg_left hsin hεs)) (abs_nonneg _)
      _ = εs * (|C| * |θ|) := by ring
  have hFs : |crKR d0 d1 e0 e1 sn cs t - Real.sin (a + θ)| ≤
      (εt * (1 + εc) + εc) * |A| + (εt * (1 + εs) + εs) * (|C| * |θ|) := by
    rw [e]
    refine (abs_add4 _ _ _ _).trans ?_
    linarith only [h1, h2, h3, h4]
  -- the table entries themselves
  have hsn : |sn| ≤ c0 * (1 + εt) * |A| := by
    have := abs_le_of_sub htS; rw [abs_mul, abs_of_pos hc0] at this; linarith
  have hcs : |cs * t| ≤ s0 * (1 + εt) * (|C| * |θ|) := by
    have := abs_le_of_sub htC
    rw [abs_mul, abs_mul, abs_of_pos hs0, abs_of_pos hk] at this
    have hθ : |θ| = k * |t| := by rw [abs_mul, abs_of_pos hk]
    rw [abs_mul, hθ]
    have := mul_le_mul_of_nonneg_right this (abs_nonneg t)
    linarith only [this]
  have hF := abs_le_of_sub hFs
  have hr' := hr
  rw [show (2 + 1 / 64 : ℝ) = 129 / 64 by norm_num] at hr'
  have hS0 : 0 ≤ |A| := abs_nonneg _
  have hV0 : 0 ≤ |C| * |θ| := by positivity
  have k1 : v * (1 + 1 / 64) * |sn| ≤ v * (1 + 1 / 64) * (c0 * (1 + εt) * |A|) :=
    mul_le_mul_of_nonneg_left hsn (by positivity)
  have k2 : v * (129 / 64) * |cs * t| ≤ v * (129 / 64) * (s0 * (1 + εt) * (|C| * |θ|)) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have k3 : v * |crKR d0 d1 e0 e1 sn cs t| ≤ v * (|Real.sin (a + θ)| +
      ((εt * (1 + εc) + εc) * |A| + (εt * (1 + εs) + εs) * (|C| * |θ|))) :=
    mul_le_mul_of_nonneg_left hF hu
  have e2 : r - Real.sin (a + θ) = (r - crKR d0 d1 e0 e1 sn cs t) +
      (crKR d0 d1 e0 e1 sn cs t - Real.sin (a + θ)) := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  unfold crKaV crKbV
  have : |r - crKR d0 d1 e0 e1 sn cs t| + |crKR d0 d1 e0 e1 sn cs t - Real.sin (a + θ)| ≤
      v * (1 + 1 / 64) * (c0 * (1 + εt) * |A|) + v * (129 / 64) * (s0 * (1 + εt) * (|C| * |θ|)) +
        v * (|Real.sin (a + θ)| + ((εt * (1 + εc) + εc) * |A| + (εt * (1 + εs) + εs) * (|C| * |θ|))) +
        E + ((εt * (1 + εc) + εc) * |A| + (εt * (1 + εs) + εs) * (|C| * |θ|)) :=
    (add_le_add hr' hFs).trans (add_le_add (add_le_add (add_le_add (add_le_add k1 k2) k3) le_rfl) le_rfl)
  refine this.trans (le_of_eq ?_)
  ring

/-! ## From the computed to the exact reduced argument, and to a relative error

The program reduces `x` to `a + θ` with `θ = k·t`, `t` computed; the exact `T` differs from `t` by
at most `ρ·|T| + δ`. Then the kernel bound at `θ_T = k·T` reads
`v·|s| + Ka·|sin a| + Kb·|cos a|·|θ_T| + Kc·|θ_T| + (B + 2)·kδ` with `Kc = ρ·(Kb + 2)`,
`s = sin(a + θ_T)` and `Kb ≤ B`. A per-entry rational inequality turns this into `G·|s|` (`crK_rel`). -/

theorem crK_shiftV {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {r a k t T Ka Kb ρ δ z : ℝ} (hk : 0 < k) (hKb : 0 ≤ Kb)
    {B : ℝ} (hKb1 : Kb ≤ B) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (hC : |Real.cos a| ≤ 1)
    (hr : |r - Real.sin (a + k * t)| ≤ v * |Real.sin (a + k * t)| + Ka * |Real.sin a| +
      Kb * (|Real.cos a| * |k * t|) + z)
    (htT : |t - T| ≤ ρ * |T| + δ) :
    |r - Real.sin (a + k * T)| ≤ v * |Real.sin (a + k * T)| + Ka * |Real.sin a| +
      Kb * (|Real.cos a| * |k * T|) + ρ * (Kb + 2) * |k * T| + (B + 2) * (k * δ) + z := by
  have hu := hv1
  have hu0 := hv0
  -- `|sin(a + kt) - sin(a + kT)| ≤ k·|t - T|`
  have hd : |Real.sin (a + k * t) - Real.sin (a + k * T)| ≤ k * (ρ * |T| + δ) := by
    have := Real.abs_sin_sub_sin_le (a + k * t) (a + k * T)
    rw [show a + k * t - (a + k * T) = k * (t - T) by ring, abs_mul, abs_of_pos hk] at this
    exact this.trans (mul_le_mul_of_nonneg_left htT hk.le)
  have hkT : |k * T| = k * |T| := by rw [abs_mul, abs_of_pos hk]
  have hθ : |k * t| ≤ k * |T| + k * (ρ * |T| + δ) := by
    rw [abs_mul, abs_of_pos hk]
    have := mul_le_mul_of_nonneg_left (abs_le_of_sub htT) hk.le
    linarith only [this]
  have hs := abs_le_of_sub hd
  have h1 : v * |Real.sin (a + k * t)| ≤ v * (|Real.sin (a + k * T)| + k * (ρ * |T| + δ)) :=
    mul_le_mul_of_nonneg_left hs hu0
  have h2 : Kb * (|Real.cos a| * |k * t|) ≤ Kb * (|Real.cos a| * (k * |T|)) +
      Kb * (k * (ρ * |T| + δ)) := by
    have h3 : |Real.cos a| * |k * t| ≤ |Real.cos a| * (k * |T|) + (k * (ρ * |T| + δ)) := by
      have := mul_le_mul_of_nonneg_left hθ (abs_nonneg (Real.cos a))
      have := mul_le_mul_of_nonneg_right hC
        (mul_nonneg hk.le (add_nonneg (mul_nonneg hρ (abs_nonneg T)) hδ))
      linarith only [this, ‹|Real.cos a| * |k * t| ≤ _›]
    have := mul_le_mul_of_nonneg_left h3 hKb
    linarith only [this]
  have e : r - Real.sin (a + k * T) = (r - Real.sin (a + k * t)) +
      (Real.sin (a + k * t) - Real.sin (a + k * T)) := by ring
  rw [e, hkT]
  refine (abs_add_le _ _).trans ?_
  have hkρ : 0 ≤ k * (ρ * |T|) := by positivity
  have hkδ : 0 ≤ k * δ := by positivity
  have h4 : v * (k * (ρ * |T| + δ)) ≤ k * (ρ * |T|) + k * δ := by
    have := mul_le_mul_of_nonneg_right hu (add_nonneg hkρ hkδ)
    linarith only [this]
  have h5 : Kb * (k * (ρ * |T| + δ)) ≤ Kb * (k * (ρ * |T|)) + B * (k * δ) := by
    have := mul_le_mul_of_nonneg_right hKb1 hkδ
    linarith only [this]
  linarith only [hr, hd, h1, h2, h4, h5]

end Mathri.Sin
