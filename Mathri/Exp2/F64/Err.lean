/-
The error of the binary64 `exp2` kernel (`Mathri.Exp2.e64Ker`), on real numbers.

* `rnd_binade`: below `2^(E+1)` rounding moves a real by at most `2^(E-53)` (and `η`); the kernel
  uses it where the relative bound `u·|v|` is too coarse.
* `e64P_real`: the inner sum `z·C2 + z²·(C3 + z·C4)` of `P` is within `2^-66` of the exact one.
* `e64Tl_real`: the low part `tl` of `T0·T1` is at most `(1 + 2·th)·2^-53`, and `th + tl` is within
  `2^-100` of the product of the double-doubles.
* `e64Main_real`: `th + fl` is within `37·2^-69` of `T·2^z`, relative. The largest terms are the
  roundings of `th·z`, `P`, `(th·z)·P` and `fl` (about `0.69·2^-66` each, relative) and
  `tl·(2^z - 1)` (up to `2.1·2^-66`); they cannot all be large at once: for `th < 1.44` the
  products `(th·z)·P` and `fl` are below `2^-13`, and for `th ≥ 1.44` the rounding of `th·z` and
  `tl` are smaller relative to `th`.
-/
module

public import Mathri.F64.EFT
public import Mathri.Sin.F32.CR.Kernel

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- Rounding below `2^(E+1)`: at most `2^(E-53)`, and `η`. -/
theorem rnd_binade (v : ℝ) (E : ℤ) (hE : -1021 ≤ E) (h : |v| ≤ 2 ^ (E + 1)) :
    |Model.roundAt fmt v - v| ≤ 2 ^ (E - 53) + η := by
  have hη : (0 : ℝ) ≤ η := by positivity
  have hu : u * (2 : ℝ) ^ E = 2 ^ (E - 53) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  rcases lt_or_ge |v| (2 ^ E) with h1 | h1
  · have := round_err v
    have : u * |v| ≤ u * 2 ^ E := mul_le_mul_of_nonneg_left h1.le (by positivity)
    linarith
  rcases lt_or_eq_of_le h with h2 | h2
  · have := (round_near v E hE h1 h2).1
    linarith
  · have hg : OnGrid v := by
      have hp : OnGrid ((2 : ℝ) ^ (E + 1)) :=
        ⟨1, E + 1, by simp, by norm_num, by omega⟩
      rcases abs_eq (by positivity : (0 : ℝ) ≤ 2 ^ (E + 1)) |>.1 h2 with hv | hv
      · rw [hv]; exact hp
      · rw [hv]; exact onGrid_neg hp
    rw [roundAt_of_onGrid hg, sub_self, abs_zero]
    positivity

/-- `rnd_binade` with numerals: below `2^-12`. -/
theorem rnd_m12 {v : ℝ} (h : |v| ≤ 1 / 4096) :
    |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 66 + 1 / 2 ^ 200 := by
  have := rnd_binade v (-13) (by norm_num) (by norm_num; norm_num at h; exact h)
  have := η_le
  norm_num at *; linarith

/-- `rnd_binade` with numerals: below `2^-13`. -/
theorem rnd_m13 {v : ℝ} (h : |v| ≤ 1 / 8192) :
    |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 67 + 1 / 2 ^ 200 := by
  have := rnd_binade v (-14) (by norm_num) (by norm_num; norm_num at h; exact h)
  have := η_le
  norm_num at *; linarith

/-- `rnd_binade` with numerals: below `1`. -/
theorem rnd_0 {v : ℝ} (h : |v| ≤ 1) :
    |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 200 := by
  have := rnd_binade v (-1) (by norm_num) (by norm_num; exact h)
  have := η_le
  norm_num at *; linarith

/-- `rnd_binade` with numerals: below `2`. -/
theorem rnd_1 {v : ℝ} (h : |v| ≤ 2) :
    |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 200 := by
  have := rnd_binade v 0 (by norm_num) (by norm_num; exact h)
  have := η_le
  norm_num at *; linarith

/-! ## The polynomial -/

/-- The inner sum of `P = C1 + (z·C2 + z·z·(C3 + z·C4))`: each hypothesis is one operation. -/
theorem e64P_real {z c2 c3 c4 q4 q3 zz q2 q1 s : ℝ}
    (hz : |z| ≤ 1 / 8192) (hc2 : |c2| ≤ 1 / 4) (hc3 : |c3| ≤ 1 / 16) (hc4 : |c4| ≤ 1 / 64)
    (e4 : |q4 - z * c4| ≤ 1 / 9007199254740992 * |z * c4| + 1 / 2 ^ 200)
    (e3 : |q3 - (c3 + q4)| ≤ 1 / 9007199254740992 * |c3 + q4| + 1 / 2 ^ 200)
    (ezz : |zz - z * z| ≤ 1 / 9007199254740992 * |z * z| + 1 / 2 ^ 200)
    (e2 : |q2 - zz * q3| ≤ 1 / 9007199254740992 * |zz * q3| + 1 / 2 ^ 200)
    (e1 : |q1 - z * c2| ≤ 1 / 9007199254740992 * |z * c2| + 1 / 2 ^ 200)
    (es : |s - (q1 + q2)| ≤ 1 / 9007199254740992 * |q1 + q2| + 1 / 2 ^ 200) :
    |s - (c2 * z + c3 * z ^ 2 + c4 * z ^ 3)| ≤ 1 / 2 ^ 66 ∧ |s| ≤ 1 / 2 ^ 15 + 1 / 2 ^ 27 := by
  have hzc4 : |z * c4| ≤ 1 / 8192 * (1 / 64) := pm hz hc4
  have hq4 : |q4| ≤ 1 / 2 ^ 18 := by
    have := abs_le_of_sub e4; linarith only [this, hzc4]
  have h3a : |c3 + q4| ≤ 1 / 16 + 1 / 2 ^ 18 :=
    (abs_add_le _ _).trans (by linarith only [hc3, hq4])
  have hq3a : |q3| ≤ 1 / 15 := by have := abs_le_of_sub e3; linarith only [this, h3a]
  have hq3 : |q3 - (c3 + z * c4)| ≤ 1 / 2 ^ 56 := by
    have e : q3 - (c3 + z * c4) = (q3 - (c3 + q4)) + (q4 - z * c4) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [e3, e4, h3a, hzc4]
  have hzz : |z * z| ≤ 1 / 8192 * (1 / 8192) := pm hz hz
  have hzza : |zz| ≤ 1 / 2 ^ 25 := by have := abs_le_of_sub ezz; linarith only [this, hzz]
  have hzzq : |zz * q3| ≤ 1 / 2 ^ 25 * (1 / 15) := pm hzza hq3a
  have hq2a : |q2| ≤ 1 / 2 ^ 28 := by have := abs_le_of_sub e2; linarith only [this, hzzq]
  have hc34 : |c3 + z * c4| ≤ 1 / 15 := (abs_add_le _ _).trans (by linarith only [hc3, hzc4])
  have hq2 : |q2 - z * z * (c3 + z * c4)| ≤ 1 / 2 ^ 70 := by
    have h1 : |(zz - z * z) * q3| ≤
        (1 / 2 ^ 53 * (1 / 8192 * (1 / 8192)) + 1 / 2 ^ 200) * (1 / 15) :=
      pm (by linarith only [ezz, hzz]) hq3a
    have h2 : |z * z * (q3 - (c3 + z * c4))| ≤ 1 / 8192 * (1 / 8192) * (1 / 2 ^ 56) := pm hzz hq3
    have e : q2 - z * z * (c3 + z * c4) =
        (q2 - zz * q3) + (zz - z * z) * q3 + z * z * (q3 - (c3 + z * c4)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _)) le_rfl) |>.trans ?_
    linarith only [e2, hzzq, h1, h2]
  have hzc2 : |z * c2| ≤ 1 / 8192 * (1 / 4) := pm hz hc2
  have hq1a : |q1| ≤ 1 / 2 ^ 15 + 1 / 2 ^ 60 := by
    have := abs_le_of_sub e1; linarith only [this, hzc2]
  have h12 : |q1 + q2| ≤ 1 / 2 ^ 15 + 1 / 2 ^ 60 + 1 / 2 ^ 28 :=
    (abs_add_le _ _).trans (by linarith only [hq1a, hq2a])
  constructor
  · have e : s - (c2 * z + c3 * z ^ 2 + c4 * z ^ 3) =
        (s - (q1 + q2)) + (q1 - z * c2) + (q2 - z * z * (c3 + z * c4)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _)) le_rfl) |>.trans ?_
    linarith only [es, e1, hq2, h12, hzc2]
  · have := abs_le_of_sub es; linarith only [this, h12]

/-! ## The low part of the table product -/

/-- `tl = fma(a, b, -th) + (a·bl + al·b)` for the double-doubles `a + al`, `b + bl`. -/
theorem e64Tl_real {a al b bl th e1 m1 m2 mm tl : ℝ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 19785 / 10000) (hb1 : 1 ≤ b) (hb2 : b ≤ 101072 / 100000)
    (hal : |al| ≤ a / 2 ^ 53) (hbl : |bl| ≤ b / 2 ^ 53)
    (eth : |th - a * b| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 200)
    (ee1 : |e1 - (a * b + -th)| ≤ 1 / 9007199254740992 * |a * b + -th| + 1 / 2 ^ 200)
    (em1 : |m1 - a * bl| ≤ 1 / 9007199254740992 * |a * bl| + 1 / 2 ^ 200)
    (em2 : |m2 - al * b| ≤ 1 / 9007199254740992 * |al * b| + 1 / 2 ^ 200)
    (emm : |mm - (m1 + m2)| ≤ 1 / 9007199254740992 * |m1 + m2| + 1 / 2 ^ 200)
    (etl : |tl - (e1 + mm)| ≤ 1 / 9007199254740992 * |e1 + mm| + 1 / 2 ^ 200) :
    |tl| ≤ (1 + 2 * th) / 2 ^ 53 + 1 / 2 ^ 100 ∧
      |th + tl - (a + al) * (b + bl)| ≤ 1 / 2 ^ 100 := by
  have hab : a * b ≤ 19785 / 10000 * (101072 / 100000) :=
    mul_le_mul ha2 hb2 (by linarith only [hb1]) (by norm_num)
  have hab1 : 1 ≤ a * b := by nlinarith only [ha1, hb1]
  have hd : |a * b + -th| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [show a * b + -th = -(th - a * b) by ring, abs_neg]; exact eth
  have he1a : |e1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 105 := by
    have := abs_le_of_sub ee1; linarith only [this, hd]
  have habl : |a * bl| ≤ a * b / 2 ^ 53 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < a by linarith only [ha1])]
    calc a * |bl| ≤ a * (b / 2 ^ 53) := mul_le_mul_of_nonneg_left hbl (by linarith only [ha1])
      _ = a * b / 2 ^ 53 := by ring
  have halb : |al * b| ≤ a * b / 2 ^ 53 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < b by linarith only [hb1])]
    calc |al| * b ≤ a / 2 ^ 53 * b := mul_le_mul_of_nonneg_right hal (by linarith only [hb1])
      _ = a * b / 2 ^ 53 := by ring
  have hm1a : |m1| ≤ a * b / 2 ^ 53 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub em1; linarith only [this, habl]
  have hm2a : |m2| ≤ a * b / 2 ^ 53 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub em2; linarith only [this, halb]
  have hm12 : |m1 + m2| ≤ 2 * (a * b / 2 ^ 53 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200) :=
    (abs_add_le _ _).trans (by linarith only [hm1a, hm2a])
  have hmma : |mm| ≤ 2 * (a * b / 2 ^ 53 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200) * (1 + 1 / 2 ^ 53) +
      1 / 2 ^ 200 := by
    have := abs_le_of_sub emm; linarith only [this, hm12]
  have hs : |e1 + mm| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 105 +
      (2 * (a * b / 2 ^ 53 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200) :=
    (abs_add_le _ _).trans (by linarith only [he1a, hmma])
  have halbl : |al * bl| ≤ a / 2 ^ 53 * (b / 2 ^ 53) := pm hal hbl
  constructor
  · have := abs_le_of_sub etl
    have hth : a * b ≤ th + 1 / 2 ^ 53 + 1 / 2 ^ 200 := by
      have := (abs_le.1 eth).1; linarith only [this]
    linarith only [this, hs, hth, hab]
  · have e : th + tl - (a + al) * (b + bl) = (tl - (e1 + mm)) + (e1 - (a * b + -th)) +
        (mm - (m1 + m2)) + (m1 - a * bl) + (m2 - al * b) - al * bl := by ring
    rw [e]
    have := abs_add4 ((tl - (e1 + mm)) + (e1 - (a * b + -th))) (mm - (m1 + m2)) (m1 - a * bl)
      (m2 - al * b)
    have h2 := abs_add_le (tl - (e1 + mm)) (e1 - (a * b + -th))
    have h3 := abs_sub ((tl - (e1 + mm)) + (e1 - (a * b + -th)) + (mm - (m1 + m2)) +
      (m1 - a * bl) + (m2 - al * b)) (al * bl)
    linarith only [this, h2, h3, etl, ee1, emm, em1, em2, hs, hd, hm12, habl, halb, halbl, hab]

/-! ## The kernel -/

/-- **The kernel's error**, on real numbers: `T` is `T0·T1`, `Ez` is `2^z - 1`, `Pex` the exact
polynomial; each other hypothesis is one operation. -/
theorem e64Main_real {th tl T z P Pex Ez tz m fl : ℝ}
    (h1 : 1 ≤ th)
    (htl : |tl| ≤ (1 + 2 * th) / 2 ^ 53 + 1 / 2 ^ 100)
    (hH : |th + tl - T| ≤ 1 / 2 ^ 70)
    (hz : |z| ≤ 1 / 8192)
    (hPP : |P - Pex| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 65)
    (hPa : |Pex| ≤ 69318 / 100000)
    (hE : |z * Pex - Ez| ≤ 1 / 2 ^ 68)
    (eA : |tz - th * z| ≤ 1 / 9007199254740992 * |th * z| + 1 / 2 ^ 200)
    (eA' : |tz - th * z| ≤ 1 / 2 ^ 66 + 1 / 2 ^ 200)
    (eC : |m - tz * P| ≤ 1 / 9007199254740992 * |tz * P| + 1 / 2 ^ 200)
    (eC' : |tz * P| ≤ 1 / 8192 → |m - tz * P| ≤ 1 / 2 ^ 67 + 1 / 2 ^ 200)
    (eD : |fl - (m + tl)| ≤ 1 / 9007199254740992 * |m + tl| + 1 / 2 ^ 200)
    (eD' : |m + tl| ≤ 1 / 8192 → |fl - (m + tl)| ≤ 1 / 2 ^ 67 + 1 / 2 ^ 200) :
    |th + fl - T * (1 + Ez)| ≤ 37 / 2 ^ 69 * (T * (1 + Ez)) ∧
      |fl| ≤ T * (1 + Ez) / 2 ^ 12 := by
  have hzth : |th * z| ≤ th / 8192 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < th by linarith only [h1])]
    calc th * |z| ≤ th * (1 / 8192) := mul_le_mul_of_nonneg_left hz (by linarith only [h1])
      _ = th / 8192 := by ring
  have hzP : |z * Pex| ≤ 1 / 8192 * (69318 / 100000) := pm hz hPa
  have hEz : |Ez| ≤ 1 / 11817 := by
    have := abs_le_of_sub (show |Ez - z * Pex| ≤ 1 / 2 ^ 68 by rw [abs_sub_comm]; exact hE)
    linarith only [this, hzP]
  have hPa' : |P| ≤ 6932 / 10000 := by have := abs_le_of_sub hPP; linarith only [this, hPa]
  have htz : |tz| ≤ th / 8192 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eA; linarith only [this, hzth]
  have htzP : |tz * P| ≤ (th / 8192 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200) * (6932 / 10000) :=
    pm htz hPa'
  have hma : |m| ≤ (th / 8192 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200) * (6932 / 10000) *
      (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eC; linarith only [this, htzP]
  have hmtl : |m + tl| ≤ (th / 8192 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200) * (6932 / 10000) *
      (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 + ((1 + 2 * th) / 2 ^ 53 + 1 / 2 ^ 100) :=
    (abs_add_le _ _).trans (by linarith only [hma, htl])
  -- the terms of the error
  have X1 : |(tz - th * z) * P| ≤ (1 / 2 ^ 53 * (th / 8192) + 1 / 2 ^ 200) * (6932 / 10000) :=
    pm (by linarith only [eA, hzth]) hPa'
  have X1' : |(tz - th * z) * P| ≤ (1 / 2 ^ 66 + 1 / 2 ^ 200) * (6932 / 10000) := pm eA' hPa'
  have X2 : |th * z * (P - Pex)| ≤ th / 8192 * (1 / 2 ^ 54 + 1 / 2 ^ 65) := pm hzth hPP
  have X3 : |th * (z * Pex - Ez)| ≤ th * (1 / 2 ^ 68) := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < th by linarith only [h1])]
    exact mul_le_mul_of_nonneg_left hE (by linarith only [h1])
  have hEz1 : |1 + Ez| ≤ 1 + 1 / 11817 := (abs_add_le _ _).trans (by norm_num; linarith only [hEz])
  have X4 : |(th + tl - T) * (1 + Ez)| ≤ 1 / 2 ^ 70 * (1 + 1 / 11817) := pm hH hEz1
  have X5 : |tl * Ez| ≤ ((1 + 2 * th) / 2 ^ 53 + 1 / 2 ^ 100) * (1 / 11817) := pm htl hEz
  have e : th + fl - T * (1 + Ez) = (fl - (m + tl)) + (m - tz * P) + (tz - th * z) * P +
      th * z * (P - Pex) + th * (z * Pex - Ez) + (th + tl - T) * (1 + Ez) - tl * Ez := by ring
  -- `T·(1 + Ez)` against `th`
  have hT : th - (1 + 2 * th) / 2 ^ 53 - 1 / 2 ^ 100 - 1 / 2 ^ 70 ≤ T := by
    have a1 := (abs_le.1 hH).2; have a2 := (abs_le.1 htl).1; linarith only [a1, a2]
  have hT0 : 0 ≤ T := by linarith only [hT, h1]
  have hTE : T * (1 - 1 / 11817) ≤ T * (1 + Ez) := by
    apply mul_le_mul_of_nonneg_left _ hT0
    have := (abs_le.1 hEz).1; linarith only [this]
  have hsum : |th + fl - T * (1 + Ez)| ≤ |fl - (m + tl)| + |m - tz * P| + |(tz - th * z) * P| +
      |th * z * (P - Pex)| + |th * (z * Pex - Ez)| + |(th + tl - T) * (1 + Ez)| + |tl * Ez| := by
    rw [e]
    have a1 := abs_sub ((fl - (m + tl)) + (m - tz * P) + (tz - th * z) * P + th * z * (P - Pex) +
      th * (z * Pex - Ez) + (th + tl - T) * (1 + Ez)) (tl * Ez)
    have a2 := abs_add_le ((fl - (m + tl)) + (m - tz * P) + (tz - th * z) * P +
      th * z * (P - Pex) + th * (z * Pex - Ez)) ((th + tl - T) * (1 + Ez))
    have a3 := abs_add_le ((fl - (m + tl)) + (m - tz * P) + (tz - th * z) * P +
      th * z * (P - Pex)) (th * (z * Pex - Ez))
    have a4 := abs_add4 (fl - (m + tl)) (m - tz * P) ((tz - th * z) * P) (th * z * (P - Pex))
    linarith only [a1, a2, a3, a4]
  constructor
  · rcases le_or_gt th (36 / 25) with hs | hs
    · -- small `th`: the products are below `2^-13`
      have hC := eC' (by linarith only [htzP, hs])
      have hD := eD' (by linarith only [hmtl, hs])
      linarith only [hsum, hC, hD, X1, X2, X3, X4, X5, hTE, hT, h1, hs]
    · -- large `th`
      linarith only [hsum, eC, htzP, eD, hmtl, X1', X2, X3, X4, X5, hTE, hT, h1, hs]
  · have := abs_le_of_sub eD
    linarith only [this, hmtl, hTE, hT, h1]

end Mathri.Exp2
