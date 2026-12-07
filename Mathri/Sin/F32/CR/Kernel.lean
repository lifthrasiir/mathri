/-
The binary64 kernel of the correctly rounded binary32 `sin`: with a table entry `sn ≈ c₀·sin a`,
`cs ≈ s₀·(π/128)·cos a` and the reduced argument `t` (`|t| ≤ 0.51`),

    t2 = t·t;  cst = cs·t
    c = D0 + D1·t2;  s = S0 + S1·t2
    tc = sn + (sn·t2)·c;  ts = cst + (cst·t2)·s
    r = tc + ts

computes `F(t) = sn·(1 + t²(D0 + D1t²)) + cs·t·(1 + t²(S0 + S1t²))` with every operation rounded
to binary64. This module bounds the rounding error:

    |r - F| ≤ u(1 + 2^-6)·|sn| + u(2 + 2^-6)·|cs·t| + u·|F| + 2^-190.

The bound is proved on real numbers from the error of each operation (`crK_real`), then for the
binary64 program (`crK_round`). With `u` and `η` as numerals every intermediate bound is linear in
`|sn|`, `|cs·t|` and `|F|`, which is what `linarith` needs.
-/
import Mathri.F64.Ops

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats

/-! ## Error propagation on real numbers -/

theorem err_mul {x x' y y' a b X Y : ℝ} (hx : |x - x'| ≤ a) (hy : |y - y'| ≤ b) (hX : |x'| ≤ X)
    (hY : |y| ≤ Y) : |x * y - x' * y'| ≤ a * Y + X * b := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hx hY (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hX hy (abs_nonneg _) ((abs_nonneg _).trans hX))

theorem err_rnd {r z z' a U E : ℝ} (hU : 0 ≤ U) (h : |r - z| ≤ U * |z| + E) (hz : |z - z'| ≤ a) :
    |r - z'| ≤ a + U * (|z'| + a) + E := by
  have h1 : |z| ≤ |z'| + a := by have := abs_sub_abs_le_abs_sub z z'; linarith
  have h2 : U * |z| ≤ U * (|z'| + a) := mul_le_mul_of_nonneg_left h1 hU
  have e : r - z' = (r - z) + (z - z') := by ring
  rw [e]; exact (abs_add_le _ _).trans (by linarith)

theorem pm {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem abs_le_of_sub {x y a : ℝ} (h : |x - y| ≤ a) : |x| ≤ |y| + a := by
  have := abs_sub_abs_le_abs_sub x y; linarith

theorem abs_add4 (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := abs_add_le (a + b + c) d
  have h2 := abs_add_le (a + b) c
  have h3 := abs_add_le a b
  linarith

theorem u_eq : u = 1 / 9007199254740992 := by norm_num
theorem η_le : η ≤ 1 / 2 ^ 200 := by
  rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- An operation error with `η` replaced by the numeral `2^-200`. -/
theorem weaken_η {x z : ℝ} (h : |x - z| ≤ u * |z| + η) :
    |x - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200 := by
  have := η_le; rw [u_eq] at h; linarith

/-- The rounding error of the kernel, on real numbers: each hypothesis is one operation. -/
theorem crK_real {T SN CS d0 d1 s0 s1 t2 cst m1 c m2 s a1 a2 tc b1 b2 ts r : ℝ}
    (hT : |T| ≤ 51 / 100) (hSN : |SN| ≤ 1) (hCS : |CS| ≤ 1 / 32)
    (hd0 : |d0| ≤ 1 / 2048) (hd1 : |d1| ≤ 1 / 2 ^ 25) (hs0 : |s0| ≤ 1 / 8192)
    (hs1 : |s1| ≤ 1 / 2 ^ 28)
    (et2 : |t2 - T * T| ≤ u * |T * T| + η) (ecst : |cst - CS * T| ≤ u * |CS * T| + η)
    (em1 : |m1 - d1 * t2| ≤ u * |d1 * t2| + η) (ec : |c - (d0 + m1)| ≤ u * |d0 + m1| + η)
    (em2 : |m2 - s1 * t2| ≤ u * |s1 * t2| + η) (es : |s - (s0 + m2)| ≤ u * |s0 + m2| + η)
    (ea1 : |a1 - SN * t2| ≤ u * |SN * t2| + η) (ea2 : |a2 - a1 * c| ≤ u * |a1 * c| + η)
    (etc : |tc - (SN + a2)| ≤ u * |SN + a2| + η)
    (eb1 : |b1 - cst * t2| ≤ u * |cst * t2| + η) (eb2 : |b2 - b1 * s| ≤ u * |b1 * s| + η)
    (ets : |ts - (cst + b2)| ≤ u * |cst + b2| + η)
    (er : |r - (tc + ts)| ≤ u * |tc + ts| + η) :
    |r - (SN + SN * (T * T) * (d0 + d1 * (T * T)) + (CS * T + CS * T * (T * T) * (s0 + s1 * (T * T))))| ≤
      u * (1 + 1 / 64) * |SN| + u * (2 + 1 / 64) * |CS * T| +
        u * |SN + SN * (T * T) * (d0 + d1 * (T * T)) +
          (CS * T + CS * T * (T * T) * (s0 + s1 * (T * T)))| + 1 / 2 ^ 190 := by
  replace et2 := weaken_η et2; replace ecst := weaken_η ecst; replace em1 := weaken_η em1
  replace ec := weaken_η ec; replace em2 := weaken_η em2; replace es := weaken_η es
  replace ea1 := weaken_η ea1; replace ea2 := weaken_η ea2; replace etc := weaken_η etc
  replace eb1 := weaken_η eb1; replace eb2 := weaken_η eb2; replace ets := weaken_η ets
  replace er := weaken_η er
  rw [u_eq]
  generalize hηd : (1 : ℝ) / 2 ^ 200 = η' at *
  have hη0 : 0 < η' := by rw [← hηd]; positivity
  have hηs : η' ≤ 1 / 2 ^ 200 := hηd ▸ le_refl _
  have h990 : (1 : ℝ) / 2 ^ 190 = 1024 * η' := by rw [← hηd]; norm_num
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
  have hu : (0 : ℝ) ≤ 1 / 9007199254740992 := by norm_num
  -- t2
  have ht2 : |t2| ≤ 28 / 100 := by have := abs_le_of_sub et2; rw [hXa] at this; linarith only [this, hX, hηs]
  -- the even polynomials
  have hm1 : |m1 - d1 * X2| ≤ 1 / 2 ^ 77 + 2 * η' := by
    have h1 : |d1 * t2| ≤ 1 / 2 ^ 25 * (28 / 100) := pm hd1 ht2
    have h2 : |d1 * t2 - d1 * X2| ≤ 1 / 2 ^ 25 * (1 / 9007199254740992 * X2 + η') := by
      rw [← mul_sub]; exact pm hd1 et2
    have e : m1 - d1 * X2 = (m1 - d1 * t2) + (d1 * t2 - d1 * X2) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [em1, h1, h2, hX, hη0]
  have hCp : |d0 + d1 * X2| ≤ 1 / 2048 + 1 / 2 ^ 26 := by
    have : |d1 * X2| ≤ 1 / 2 ^ 25 * (27 / 100) := pm hd1 (by rw [hXa]; exact hX)
    exact (abs_add_le _ _).trans (by linarith only [this, hd0])
  have hc : |c - (d0 + d1 * X2)| ≤ 1 / 2 ^ 63 + 4 * η' := by
    have := err_rnd hu ec
      (show |(d0 + m1) - (d0 + d1 * X2)| ≤ 1 / 2 ^ 77 + 2 * η' by
        rw [show d0 + m1 - (d0 + d1 * X2) = m1 - d1 * X2 by ring]; exact hm1)
    linarith only [this, hCp, hη0]
  have hc1 : |c| ≤ 1 / 1024 := by have := abs_le_of_sub hc; linarith only [this, hCp, hηs]
  have hm2 : |m2 - s1 * X2| ≤ 1 / 2 ^ 80 + 2 * η' := by
    have h1 : |s1 * t2| ≤ 1 / 2 ^ 28 * (28 / 100) := pm hs1 ht2
    have h2 : |s1 * t2 - s1 * X2| ≤ 1 / 2 ^ 28 * (1 / 9007199254740992 * X2 + η') := by
      rw [← mul_sub]; exact pm hs1 et2
    have e : m2 - s1 * X2 = (m2 - s1 * t2) + (s1 * t2 - s1 * X2) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [em2, h1, h2, hX, hη0]
  have hSp : |s0 + s1 * X2| ≤ 1 / 8192 + 1 / 2 ^ 29 := by
    have : |s1 * X2| ≤ 1 / 2 ^ 28 * (27 / 100) := pm hs1 (by rw [hXa]; exact hX)
    exact (abs_add_le _ _).trans (by linarith only [this, hs0])
  have hs : |s - (s0 + s1 * X2)| ≤ 1 / 2 ^ 65 + 4 * η' := by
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
  have ha1 : |a1 - SN * X2| ≤ 6 / 10 * (1 / 9007199254740992) * S + 2 * η' := by
    have h1 : |SN * t2| ≤ S * (28 / 100) := pm (le_refl S) ht2
    have h2 : |SN * t2 - SN * X2| ≤ S * (1 / 9007199254740992 * X2 + η') := by
      rw [← mul_sub]; exact pm (le_refl S) et2
    have e : a1 - SN * X2 = (a1 - SN * t2) + (SN * t2 - SN * X2) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    nlinarith only [h1, h2, ea1, hSX, hSη, hS0]
  have hSNX : |SN * X2| ≤ 27 / 100 * S := by rw [abs_mul, hXa]; linarith only [hSX]
  have h4 : |SN * X2 * (d0 + d1 * X2)| ≤ S / 2048 := by
    have := pm hSNX hCp; linarith only [this, hS0]
  have ha2 : |a2 - SN * X2 * (d0 + d1 * X2)| ≤ 1 / 9007199254740992 / 256 * S + 6 * η' := by
    have hm := err_mul ha1 hc hSNX hc1
    have := err_rnd hu ea2 hm
    linarith only [this, h4, hSη, hS0, hη0]
  have hTc : |SN + SN * X2 * (d0 + d1 * X2)| ≤ S * (1 + 1 / 2048) :=
    (abs_add_le _ _).trans (by linarith only [h4])
  have htc : |tc - (SN + SN * X2 * (d0 + d1 * X2))| ≤
      1 / 9007199254740992 * (1 + 1 / 128) * S + 8 * η' := by
    have := err_rnd hu etc
      (show |(SN + a2) - (SN + SN * X2 * (d0 + d1 * X2))| ≤
          1 / 9007199254740992 / 256 * S + 6 * η' by
        rw [show SN + a2 - (SN + SN * X2 * (d0 + d1 * X2)) = a2 - SN * X2 * (d0 + d1 * X2) by ring]
        exact ha2)
    linarith only [this, hTc, hS0, hη0]
  -- the cosine-of-a part
  have hb1 : |b1 - CS * T * X2| ≤ 9 / 10 * (1 / 9007199254740992) * Q + 2 * η' := by
    have hm := err_mul ecst et2 (le_refl Q) ht2
    have := err_rnd hu eb1 hm
    have h2 : |CS * T * X2| ≤ 27 / 100 * Q := by rw [abs_mul, hXa]; linarith only [hQX]
    linarith only [this, h2, hQX, hQη, hQ0, hη0]
  have hCTX : |CS * T * X2| ≤ 27 / 100 * Q := by rw [abs_mul, hXa]; linarith only [hQX]
  have h5 : |CS * T * X2 * (s0 + s1 * X2)| ≤ Q / 8192 := by
    have := pm hCTX hSp; linarith only [this, hQ0]
  have hb2 : |b2 - CS * T * X2 * (s0 + s1 * X2)| ≤ 1 / 9007199254740992 / 256 * Q + 6 * η' := by
    have hm := err_mul hb1 hs hCTX hs1'
    have := err_rnd hu eb2 hm
    linarith only [this, h5, hQ0, hη0, hQη]
  have hts : |ts - (CS * T + CS * T * X2 * (s0 + s1 * X2))| ≤
      1 / 9007199254740992 * (2 + 1 / 128) * Q + 10 * η' := by
    have := err_rnd hu ets
      (show |(cst + b2) - (CS * T + CS * T * X2 * (s0 + s1 * X2))| ≤
          1 / 9007199254740992 * (1 + 1 / 256) * Q + 7 * η' by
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
        1 / 9007199254740992 * (1 + 1 / 128) * S +
          1 / 9007199254740992 * (2 + 1 / 128) * Q + 18 * η' by
      rw [show tc + ts - (SN + SN * X2 * (d0 + d1 * X2) + (CS * T + CS * T * X2 * (s0 + s1 * X2))) =
        (tc - (SN + SN * X2 * (d0 + d1 * X2))) + (ts - (CS * T + CS * T * X2 * (s0 + s1 * X2))) by ring]
      refine (abs_add_le _ _).trans ?_
      linarith only [htc, hts])
  linarith only [this, hS0, hQ0, hη0]

/-! ## The binary64 program -/

theorem two64_le : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- One rounded multiplication: finite, within `u·|z| + η`, and at most `2|z| + 1`. -/
theorem rn_mul {a b : Binary64} {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A)
    (hB : |val b| ≤ B) (hAB : A * B ≤ 2 ^ 64) :
    Fin64 (a * b) ∧ |val (a * b) - val a * val b| ≤ u * |val a * val b| + η ∧
      |val (a * b)| ≤ 2 * (A * B) + 1 := by
  have hp := pm hA hB
  have hf : Fin64 (a * b) := mul_fin ha hb (hp.trans (hAB.trans two64_le))
  have he : |val (a * b) - val a * val b| ≤ u * |val a * val b| + η := by
    rw [mul_val hf]; exact roundAt_err _
  refine ⟨hf, he, ?_⟩
  have := abs_le_of_sub he
  have h1 : u * |val a * val b| ≤ A * B := by
    have : u ≤ 1 := by norm_num
    nlinarith [abs_nonneg (val a * val b)]
  have h2 : η ≤ 1 := η_le.trans (by norm_num)
  linarith

/-- One rounded addition: finite, within `u·|z| + η`, and at most `2|z| + 1`. -/
theorem rn_add {a b : Binary64} {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A)
    (hB : |val b| ≤ B) (hAB : A + B ≤ 2 ^ 64) :
    Fin64 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ u * |val a + val b| + η ∧
      |val (a + b)| ≤ 2 * (A + B) + 1 := by
  have hp : |val a + val b| ≤ A + B := (abs_add_le _ _).trans (add_le_add hA hB)
  have hf : Fin64 (a + b) := add_fin ha hb (hp.trans (hAB.trans two64_le))
  have he : |val (a + b) - (val a + val b)| ≤ u * |val a + val b| + η := by
    rw [add_val hf]; exact roundAt_err _
  refine ⟨hf, he, ?_⟩
  have := abs_le_of_sub he
  have h1 : u * |val a + val b| ≤ A + B := by
    have : u ≤ 1 := by norm_num
    nlinarith [abs_nonneg (val a + val b)]
  have h2 : η ≤ 1 := η_le.trans (by norm_num)
  linarith

/-- The kernel as a binary64 program. -/
def crKF (D0 D1 S0 S1 sn cs t : Binary64) : Binary64 :=
  let t2 := t * t
  let cst := cs * t
  let c := D0 + D1 * t2
  let s := S0 + S1 * t2
  (sn + (sn * t2) * c) + (cst + (cst * t2) * s)

/-- The exact polynomial the kernel evaluates. -/
noncomputable def crKR (d0 d1 s0 s1 sn cs t : ℝ) : ℝ :=
  sn + sn * (t * t) * (d0 + d1 * (t * t)) + (cs * t + cs * t * (t * t) * (s0 + s1 * (t * t)))

/-- The rounding error of the kernel program. -/
theorem crK_round {D0 D1 S0 S1 sn cs t : Binary64} (hD0 : Fin64 D0) (hD1 : Fin64 D1)
    (hS0 : Fin64 S0) (hS1 : Fin64 S1) (hsn : Fin64 sn) (hcs : Fin64 cs) (ht : Fin64 t)
    (hT : |val t| ≤ 51 / 100) (hSN : |val sn| ≤ 1) (hCS : |val cs| ≤ 1 / 32)
    (hd0 : |val D0| ≤ 1 / 2048) (hd1 : |val D1| ≤ 1 / 2 ^ 25) (hs0 : |val S0| ≤ 1 / 8192)
    (hs1 : |val S1| ≤ 1 / 2 ^ 28) :
    Fin64 (crKF D0 D1 S0 S1 sn cs t) ∧
      |val (crKF D0 D1 S0 S1 sn cs t) - crKR (val D0) (val D1) (val S0) (val S1) (val sn) (val cs) (val t)| ≤
        u * (1 + 1 / 64) * |val sn| + u * (2 + 1 / 64) * |val cs * val t| +
          u * |crKR (val D0) (val D1) (val S0) (val S1) (val sn) (val cs) (val t)| + 1 / 2 ^ 190 := by
  have hT1 : |val t| ≤ 1 := hT.trans (by norm_num)
  have hD0' : |val D0| ≤ 1 := hd0.trans (by norm_num)
  have hD1' : |val D1| ≤ 1 := hd1.trans (by norm_num)
  have hS0' : |val S0| ≤ 1 := hs0.trans (by norm_num)
  have hS1' : |val S1| ≤ 1 := hs1.trans (by norm_num)
  have hCS' : |val cs| ≤ 1 := hCS.trans (by norm_num)
  obtain ⟨f1, e1, b1⟩ := rn_mul ht ht hT1 hT1 (by norm_num)
  obtain ⟨f2, e2, b2⟩ := rn_mul hcs ht hCS' hT1 (by norm_num)
  obtain ⟨f3, e3, b3⟩ := rn_mul hD1 f1 hD1' b1 (by norm_num)
  obtain ⟨f4, e4, b4⟩ := rn_add hD0 f3 hD0' b3 (by norm_num)
  obtain ⟨f5, e5, b5⟩ := rn_mul hS1 f1 hS1' b1 (by norm_num)
  obtain ⟨f6, e6, b6⟩ := rn_add hS0 f5 hS0' b5 (by norm_num)
  obtain ⟨f7, e7, b7⟩ := rn_mul hsn f1 hSN b1 (by norm_num)
  obtain ⟨f8, e8, b8⟩ := rn_mul f7 f4 b7 b4 (by norm_num)
  obtain ⟨f9, e9, b9⟩ := rn_add hsn f8 hSN b8 (by norm_num)
  obtain ⟨f10, e10, b10⟩ := rn_mul f2 f1 b2 b1 (by norm_num)
  obtain ⟨f11, e11, b11⟩ := rn_mul f10 f6 b10 b6 (by norm_num)
  obtain ⟨f12, e12, b12⟩ := rn_add f2 f11 b2 b11 (by norm_num)
  obtain ⟨f13, e13, -⟩ := rn_add f9 f12 b9 b12 (by norm_num)
  exact ⟨f13, crK_real hT hSN hCS hd0 hd1 hs0 hs1 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13⟩

/-! ## Against the sine

The table holds `sn ≈ c₀·sin a` and `cs ≈ s₀·k·cos a` (`k = π/128`) to a relative `εt`; the two
polynomials approximate `c₀·cos θ` and `s₀·sin θ` (`θ = k·t`) to relative `εc` and `εs`. Then the
kernel is within `u·|sin(a+θ)| + Ka·|sin a| + Kb·|cos a|·|θ|` of `sin(a + θ)`. -/

/-- The coefficient of `|sin a|`. -/
noncomputable def crKa (c0 εt εc : ℝ) : ℝ :=
  u * (1 + 1 / 64) * c0 * (1 + εt) + (1 + u) * (εt * (1 + εc) + εc)

/-- The coefficient of `|cos a|·|θ|`. -/
noncomputable def crKb (s0 εt εs : ℝ) : ℝ :=
  u * (2 + 1 / 64) * s0 * (1 + εt) + (1 + u) * (εt * (1 + εs) + εs)

theorem crK_sin {d0 d1 e0 e1 sn cs t r c0 s0 εt εc εs a k : ℝ}
    (hc0 : 0 < c0) (hs0 : 0 < s0) (hk : 0 < k) (hεt : 0 ≤ εt) (hεc : 0 ≤ εc) (hεs : 0 ≤ εs)
    (hcθ : 0 ≤ Real.cos (k * t)) (htS : |sn - c0 * Real.sin a| ≤ εt * c0 * |Real.sin a|)
    (htC : |cs - s0 * k * Real.cos a| ≤ εt * s0 * k * |Real.cos a|)
    (hpc : |c0 * (1 + t * t * (d0 + d1 * (t * t))) - Real.cos (k * t)| ≤ εc * Real.cos (k * t))
    (hps : |s0 * k * t * (1 + t * t * (e0 + e1 * (t * t))) - Real.sin (k * t)| ≤
      εs * |Real.sin (k * t)|)
    (hr : |r - crKR d0 d1 e0 e1 sn cs t| ≤ u * (1 + 1 / 64) * |sn| + u * (2 + 1 / 64) * |cs * t| +
      u * |crKR d0 d1 e0 e1 sn cs t| + 1 / 2 ^ 190) :
    |r - Real.sin (a + k * t)| ≤ u * |Real.sin (a + k * t)| + crKa c0 εt εc * |Real.sin a| +
      crKb s0 εt εs * (|Real.cos a| * |k * t|) + 1 / 2 ^ 190 := by
  set A := Real.sin a
  set C := Real.cos a
  set θ := k * t
  set Pc := 1 + t * t * (d0 + d1 * (t * t))
  set Ps := 1 + t * t * (e0 + e1 * (t * t))
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hsin : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
  have hu : (0 : ℝ) ≤ u := by positivity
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
  have k1 : u * (1 + 1 / 64) * |sn| ≤ u * (1 + 1 / 64) * (c0 * (1 + εt) * |A|) :=
    mul_le_mul_of_nonneg_left hsn (by positivity)
  have k2 : u * (129 / 64) * |cs * t| ≤ u * (129 / 64) * (s0 * (1 + εt) * (|C| * |θ|)) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have k3 : u * |crKR d0 d1 e0 e1 sn cs t| ≤ u * (|Real.sin (a + θ)| +
      ((εt * (1 + εc) + εc) * |A| + (εt * (1 + εs) + εs) * (|C| * |θ|))) :=
    mul_le_mul_of_nonneg_left hF hu
  have e2 : r - Real.sin (a + θ) = (r - crKR d0 d1 e0 e1 sn cs t) +
      (crKR d0 d1 e0 e1 sn cs t - Real.sin (a + θ)) := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  unfold crKa crKb
  have : |r - crKR d0 d1 e0 e1 sn cs t| + |crKR d0 d1 e0 e1 sn cs t - Real.sin (a + θ)| ≤
      u * (1 + 1 / 64) * (c0 * (1 + εt) * |A|) + u * (129 / 64) * (s0 * (1 + εt) * (|C| * |θ|)) +
        u * (|Real.sin (a + θ)| + ((εt * (1 + εc) + εc) * |A| + (εt * (1 + εs) + εs) * (|C| * |θ|))) +
        1 / 2 ^ 190 + ((εt * (1 + εc) + εc) * |A| + (εt * (1 + εs) + εs) * (|C| * |θ|)) :=
    (add_le_add hr' hFs).trans (add_le_add (add_le_add (add_le_add (add_le_add k1 k2) k3) le_rfl) le_rfl)
  refine this.trans (le_of_eq ?_)
  ring

/-! ## From the computed to the exact reduced argument, and to a relative error

The program reduces `x` to `a + θ` with `θ = k·t`, `t` computed; the exact `T` differs from `t` by
at most `ρ·|T| + δ`. Then the kernel bound at `θ_T = k·T` reads
`u·|s| + Ka·|sin a| + Kb·|cos a|·|θ_T| + Kc·|θ_T| + 3kδ` with `Kc = ρ·(Kb + 2)`, `s = sin(a + θ_T)`.
A per-entry rational inequality turns this into `G·|s|` (`crK_rel`). -/

theorem crK_shift {r a k t T Ka Kb ρ δ z : ℝ} (hk : 0 < k) (hKb : 0 ≤ Kb)
    (hKb1 : Kb ≤ 1) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (hC : |Real.cos a| ≤ 1)
    (hr : |r - Real.sin (a + k * t)| ≤ u * |Real.sin (a + k * t)| + Ka * |Real.sin a| +
      Kb * (|Real.cos a| * |k * t|) + z)
    (htT : |t - T| ≤ ρ * |T| + δ) :
    |r - Real.sin (a + k * T)| ≤ u * |Real.sin (a + k * T)| + Ka * |Real.sin a| +
      Kb * (|Real.cos a| * |k * T|) + ρ * (Kb + 2) * |k * T| + 3 * (k * δ) + z := by
  have hu : u ≤ 1 := by norm_num
  have hu0 : (0 : ℝ) ≤ u := by positivity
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
  have h1 : u * |Real.sin (a + k * t)| ≤ u * (|Real.sin (a + k * T)| + k * (ρ * |T| + δ)) :=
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
  have h4 : u * (k * (ρ * |T| + δ)) ≤ k * (ρ * |T|) + k * δ := by
    have := mul_le_mul_of_nonneg_right hu (add_nonneg hkρ hkδ)
    linarith only [this]
  have h5 : Kb * (k * (ρ * |T| + δ)) ≤ Kb * (k * (ρ * |T|)) + k * δ := by
    have := mul_le_mul_of_nonneg_right hKb1 hkδ
    linarith only [this]
  linarith only [hr, hd, h1, h2, h4, h5]

/-- Rational facts about one table entry `a`: `Alo ≤ |sin a| ≤ Aup`, `|cos a| ≤ Cup`, and the
budget inequality; or `sin a = 0`. With the small-angle facts on `θ`, the kernel bound becomes
`G·|sin(a + θ)|`. -/
theorem crK_rel {a θ θm cm sm Ka Kb Kc G Alo Aup Cup : ℝ} (hθ : |θ| ≤ θm) (hcm : cm ≤ Real.cos θ)
    (hsm : sm * |θ| ≤ |Real.sin θ|) (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb) (hKc : 0 ≤ Kc) (hG : 0 ≤ G)
    (hcases : (Real.sin a = 0 ∧ |Real.cos a| = 1 ∧ Kb + Kc ≤ G * sm) ∨
      (Alo ≤ |Real.sin a| ∧ |Real.sin a| ≤ Aup ∧ |Real.cos a| ≤ Cup ∧ Ka ≤ G * cm ∧
        Ka * Aup + (Kb + G) * Cup * θm + Kc * θm ≤ G * cm * Alo)) :
    Ka * |Real.sin a| + Kb * (|Real.cos a| * |θ|) + Kc * |θ| ≤ G * |Real.sin (a + θ)| := by
  rw [Real.sin_add]
  rcases hcases with ⟨hA, hC, hK⟩ | ⟨hAlo, hAup, hCup, hKcm, hK⟩
  · rw [hA, zero_mul, zero_add, abs_zero, mul_zero, zero_add, abs_mul, hC, one_mul, one_mul]
    have : (Kb + Kc) * |θ| ≤ G * sm * |θ| := mul_le_mul_of_nonneg_right hK (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left hsm hG
    linarith only [this, ‹(Kb + Kc) * |θ| ≤ _›]
  · have hsθ : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
    have hlow : |Real.sin a| * cm - |Real.cos a| * |θ| ≤
        |Real.sin a * Real.cos θ + Real.cos a * Real.sin θ| := by
      have h1 : |Real.sin a| * cm ≤ |Real.sin a * Real.cos θ| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hcm.trans (le_abs_self _)) (abs_nonneg _)
      have h2 : |Real.cos a * Real.sin θ| ≤ |Real.cos a| * |θ| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsθ (abs_nonneg _)
      have := abs_sub_abs_le_abs_sub (Real.sin a * Real.cos θ) (-(Real.cos a * Real.sin θ))
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
    have hCθ : |Real.cos a| * |θ| ≤ Cup * θm :=
      mul_le_mul hCup hθ (abs_nonneg _) ((abs_nonneg _).trans hCup)
    have hS := abs_nonneg (Real.sin a)
    have hT := abs_nonneg θ
    -- `Ka·|A| ≤ Ka·Aup` and `G·cm·Alo ≤ G·cm·|A|` would lose the direction; instead compare
    -- `(G·cm - Ka)·|A| ≥ (G·cm - Ka)·Alo`
    have h1 : (G * cm - Ka) * Alo ≤ (G * cm - Ka) * |Real.sin a| :=
      mul_le_mul_of_nonneg_left hAlo (by linarith)
    have h2 : Kb * (|Real.cos a| * |θ|) ≤ Kb * (Cup * θm) := mul_le_mul_of_nonneg_left hCθ hKb
    have h3 : Kc * |θ| ≤ Kc * θm := mul_le_mul_of_nonneg_left hθ hKc
    have h4 : G * (|Real.sin a| * cm - |Real.cos a| * |θ|) ≤
        G * |Real.sin a * Real.cos θ + Real.cos a * Real.sin θ| := mul_le_mul_of_nonneg_left hlow hG
    have h5 : G * (|Real.cos a| * |θ|) ≤ G * (Cup * θm) := mul_le_mul_of_nonneg_left hCθ hG
    have h6 : Ka * Alo ≤ Ka * Aup := mul_le_mul_of_nonneg_left (hAlo.trans hAup) hKa
    linarith only [h1, h2, h3, h4, h5, h6, hK]

end Mathri.Sin
