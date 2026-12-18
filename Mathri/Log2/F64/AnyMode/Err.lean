/-
The error of the body of the binary64 `log2` program of every rounding mode
(`Mathri.Log2.l2mBody`), on real numbers: `Mathri.Log2.l64p_lo`, `l64p_q` and `l64p_err` with
every rounding in a mode `m`, `|x - X| ≤ 2^-52·|X| + 2^-199` (`RD`), and the Fast2Sum's `e` no
longer exact but the rounding of the exact `s0 + th - h`.

* `l2m_lo`: `lo` within `2^-58·|wh| + 2^-49·|zl|` of its exact value.
* `l2m_q`: Estrin's `q` within `2^-51`.
* `l2m_err`: `h + l` within `9·2^-58·|w| + |zl|/2^47 + |s0 + th|/2^101 + |Ll|/2^51 + …` of
  `s0 + Ll + log2(1 + w)`, given `w·P(w)` within `3·2^-57·|w|` of `log2(1 + w)`.
-/
module

public import Mathri.F64.Err
import Mathri.Sin.F64.CR.FastKernel

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin

set_option exponentiation.threshold 2000

/-- One rounding in any mode. -/
abbrev RD (x X : ℝ) : Prop := |x - X| ≤ 1 / 4503599627370496 * |X| + 1 / 2 ^ 199

theorem rd_err {x X M : ℝ} (h : RD x X) (hM : |X| ≤ M) :
    |x - X| ≤ 1 / 4503599627370496 * M + 1 / 2 ^ 199 ∧
      |x| ≤ M + 1 / 4503599627370496 * M + 1 / 2 ^ 199 := by
  have h1 : |x - X| ≤ 1 / 4503599627370496 * M + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith
  exact ⟨h1, by have := abs_le_of_sub h1; linarith⟩

/-- The low part `lo = RM(RM(wh·C1l + RM(zl·C1h)) + RM(RM(wh·RM(wh + 2zl))·q))`. -/
theorem l2m_lo {wh zl q C1h C1l m f g2 m1 b lo : ℝ}
    (hwh : |wh| ≤ 1 / 255) (hq : |q| ≤ 76 / 100)
    (hC1h : |C1h| ≤ 1443 / 1000) (hC1l : |C1l| ≤ 1 / 2 ^ 54)
    (em : RD m (zl * C1h)) (ef : RD f (wh * C1l + m)) (eg2 : RD g2 (wh + (zl + zl)))
    (em1 : RD m1 (wh * g2)) (eb : RD b (m1 * q)) (elo : RD lo (f + b)) :
    |lo - (wh * C1l + zl * C1h + wh * (wh + (zl + zl)) * q)| ≤
        1 / 2 ^ 58 * |wh| + 1 / 2 ^ 49 * |zl| + 1 / 2 ^ 188 ∧
      |lo| ≤ 3 / 1000 * |wh| + 146 / 100 * |zl| + 1 / 2 ^ 188 := by
  set V := |wh| with hVd
  set Z := |zl| with hZd
  have hV0 : 0 ≤ V := abs_nonneg wh
  have hZ0 : 0 ≤ Z := abs_nonneg zl
  -- `m`
  have hM : |zl * C1h| ≤ 1443 / 1000 * Z := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hC1h hZ0
  obtain ⟨em', bm⟩ := rd_err em hM
  -- `f`
  have hF : |wh * C1l + m| ≤ 1 / 2 ^ 54 * V + (1443 / 1000 * Z + 1 / 4503599627370496 *
      (1443 / 1000 * Z) + 1 / 2 ^ 199) := by
    refine fk_abs_add ?_ bm
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hC1l hV0
  obtain ⟨ef', bf⟩ := rd_err ef hF
  -- `g2`, `m1`, `b`
  have hG : |wh + (zl + zl)| ≤ V + 2 * Z := by
    have := fk_abs_add (le_refl V) (fk_abs_add (le_refl Z) (le_refl Z)); linarith only [this]
  obtain ⟨eg', bg⟩ := rd_err eg2 hG
  have hWG : |wh * g2| ≤ 1 / 255 * (V + 2 * Z + 1 / 4503599627370496 * (V + 2 * Z) +
      1 / 2 ^ 199) := pm hwh bg
  obtain ⟨em1', bm1⟩ := rd_err em1 hWG
  have hMQ : |m1 * q| ≤ (1 / 255 * (V + 2 * Z + 1 / 4503599627370496 * (V + 2 * Z) +
      1 / 2 ^ 199) + 1 / 4503599627370496 * (1 / 255 * (V + 2 * Z + 1 / 4503599627370496 *
        (V + 2 * Z) + 1 / 2 ^ 199)) + 1 / 2 ^ 199) * (76 / 100) := pm bm1 hq
  obtain ⟨eb', bb⟩ := rd_err eb hMQ
  -- `lo`
  have hLo := fk_abs_add bf bb
  obtain ⟨elo', blo⟩ := rd_err elo hLo
  -- the products by `q` and `wh`
  have p1 : |(m1 - wh * g2) * q| ≤ (1 / 4503599627370496 * (1 / 255 * (V + 2 * Z +
      1 / 4503599627370496 * (V + 2 * Z) + 1 / 2 ^ 199)) + 1 / 2 ^ 199) * (76 / 100) := pm em1' hq
  have p2 : |wh * (g2 - (wh + (zl + zl))) * q| ≤
      1 / 255 * (1 / 4503599627370496 * (V + 2 * Z) + 1 / 2 ^ 199) * (76 / 100) :=
    pm (pm hwh eg') hq
  have e : lo - (wh * C1l + zl * C1h + wh * (wh + (zl + zl)) * q) =
      (lo - (f + b)) + (f - (wh * C1l + m)) + (m - zl * C1h) + (b - m1 * q) +
        (m1 - wh * g2) * q + wh * (g2 - (wh + (zl + zl))) * q := by ring
  constructor
  · rw [e]
    have s1 := abs_add4 (lo - (f + b)) (f - (wh * C1l + m)) (m - zl * C1h) (b - m1 * q)
    have s2 := abs_add_le ((lo - (f + b)) + (f - (wh * C1l + m)) + (m - zl * C1h) + (b - m1 * q))
      ((m1 - wh * g2) * q)
    have s3 := abs_add_le ((lo - (f + b)) + (f - (wh * C1l + m)) + (m - zl * C1h) + (b - m1 * q) +
      (m1 - wh * g2) * q) (wh * (g2 - (wh + (zl + zl))) * q)
    linarith only [s1, s2, s3, elo', ef', em', eb', p1, p2, hV0, hZ0, hwh]
  · linarith only [blo, hV0, hZ0, hwh]

/-- **The body's error**: `h + l` against `s0 + Ll + log2(1 + w)`, and `|l|`, `|th|`. Unlike
round-to-nearest, `e` is the rounding of `s0 + th - h` (exact) and not that exact value. -/
theorem l2m_err {wh zl q C1h C1l C2 R1 R2 lo th t1 s0 h e f1 f2 l ll A : ℝ}
    (hwh : |wh| ≤ 1 / 255) (hzl : |zl| ≤ 1 / 2 ^ 51) (hw : |wh + zl| ≤ 1 / 256)
    (hC1h : |C1h| ≤ 1443 / 1000) (hC1l : |C1l| ≤ 1 / 2 ^ 54) (hC2 : |C2| ≤ 3 / 4)
    (hR2 : |R2| ≤ 51 / 100) (hRR : |R1 - R2| ≤ 52 / 100 * |zl|)
    (hq : |q - (C2 + wh * R1)| ≤ 1 / 2 ^ 51)
    (hlo : |lo - (wh * C1l + zl * C1h + wh * (wh + (zl + zl)) * q)| ≤
      1 / 2 ^ 58 * |wh| + 1 / 2 ^ 49 * |zl| + 1 / 2 ^ 188)
    (blo : |lo| ≤ 3 / 1000 * |wh| + 146 / 100 * |zl| + 1 / 2 ^ 188)
    (hth : th + t1 = wh * C1h) (eth : RD th (wh * C1h))
    (eh : RD h (s0 + th)) (ee : RD e (s0 + th - h))
    (ef1 : RD f1 (e + t1)) (ef2 : RD f2 (f1 + lo)) (el : RD l (f2 + ll))
    (hA : |(wh + zl) * ((C1h + C1l) + (wh + zl) * (C2 + (wh + zl) * R2)) -
      Real.logb 2 (1 + (wh + zl))| ≤ A * |wh + zl|) (hA0 : A ≤ 3 / 2 ^ 57) :
    |h + l - (s0 + ll + Real.logb 2 (1 + (wh + zl)))| ≤
        9 / 2 ^ 58 * |wh + zl| + |zl| / 2 ^ 47 + |s0 + th| / 2 ^ 101 + |ll| / 2 ^ 51 +
          1 / 2 ^ 185 ∧
      |l| ≤ |s0 + th| / 2 ^ 51 + 1 / 256 * |wh + zl| + 7 * |zl| + 2 * |ll| + 1 / 2 ^ 180 ∧
      |th| ≤ 29 / 20 * (|wh + zl| + |zl|) + 1 / 2 ^ 199 := by
  set V := |wh| with hVd
  set Z := |zl| with hZd
  set W := |wh + zl| with hWd
  set S := |s0 + th| with hSd
  set Λ := |ll| with hΛd
  have hV0 : 0 ≤ V := abs_nonneg wh
  have hZ0 : 0 ≤ Z := abs_nonneg zl
  have hW0 : 0 ≤ W := abs_nonneg _
  have hS0 : 0 ≤ S := abs_nonneg _
  have hΛ0 : 0 ≤ Λ := abs_nonneg ll
  have hVW : V ≤ W + Z := by
    have := abs_sub (wh + zl) zl
    rw [show wh + zl - zl = wh by ring] at this; exact this
  -- `th`, `t1`, `e`
  have hWC : |wh * C1h| ≤ 1443 / 1000 * V := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hC1h hV0
  obtain ⟨eth', bth⟩ := rd_err eth hWC
  have bt1 : |t1| ≤ 1 / 4503599627370496 * (1443 / 1000 * V) + 1 / 2 ^ 199 := by
    rw [show t1 = -(th - wh * C1h) by linarith only [hth], abs_neg]; exact eth'
  obtain ⟨eh', -⟩ := rd_err eh (le_refl S)
  have bex : |s0 + th - h| ≤ 1 / 4503599627370496 * S + 1 / 2 ^ 199 := by
    rw [show s0 + th - h = -(h - (s0 + th)) by ring, abs_neg]; exact eh'
  obtain ⟨ee', be⟩ := rd_err ee bex
  -- `f1`, `f2`, `l`
  obtain ⟨ef1', bf1⟩ := rd_err ef1 (fk_abs_add be bt1)
  obtain ⟨ef2', bf2⟩ := rd_err ef2 (fk_abs_add bf1 blo)
  obtain ⟨el', bl⟩ := rd_err el (fk_abs_add bf2 (le_refl Λ))
  -- the terms of `w·P(w)` that are not computed
  have hG : |wh * (wh + (zl + zl))| ≤ 1 / 255 * (V + 2 * Z) := by
    refine pm hwh ?_
    have := fk_abs_add (le_refl V) (fk_abs_add (le_refl Z) (le_refl Z)); linarith only [this]
  have hQ : |q - (C2 + (wh + zl) * R2)| ≤ 1 / 2 ^ 51 + (1 / 255 * (52 / 100 * Z) + Z * (51 / 100)) := by
    have e : q - (C2 + (wh + zl) * R2) = (q - (C2 + wh * R1)) + (wh * (R1 - R2) - zl * R2) := by
      ring
    rw [e]
    exact fk_abs_add hq (fk_abs_sub (pm hwh hRR) (pm (le_refl Z) hR2))
  have hD1 := pm hG hQ
  have hVZ : V * Z ≤ V * (1 / 2 ^ 51) := mul_le_mul_of_nonneg_left hzl hV0
  have hZZ : Z * Z ≤ 1 / 2 ^ 51 * Z := mul_le_mul_of_nonneg_right hzl hZ0
  have hP2 : |C2 + (wh + zl) * R2| ≤ 3 / 4 + 1 / 255 * (51 / 100) := by
    exact fk_abs_add hC2 (pm (hw.trans (by norm_num)) hR2)
  have hD2 : |zl * zl * (C2 + (wh + zl) * R2)| ≤ Z * Z * (3 / 4 + 1 / 255 * (51 / 100)) :=
    pm (pm (le_refl Z) (le_refl Z)) hP2
  have hD3 : |zl * C1l| ≤ Z * (1 / 2 ^ 54) := pm (le_refl Z) hC1l
  have eD : wh * C1l + zl * C1h + wh * (wh + (zl + zl)) * q + wh * C1h -
      (wh + zl) * ((C1h + C1l) + (wh + zl) * (C2 + (wh + zl) * R2)) =
      wh * (wh + (zl + zl)) * (q - (C2 + (wh + zl) * R2)) - zl * zl * (C2 + (wh + zl) * R2) -
        zl * C1l := by ring
  have hD : |wh * C1l + zl * C1h + wh * (wh + (zl + zl)) * q + wh * C1h -
      (wh + zl) * ((C1h + C1l) + (wh + zl) * (C2 + (wh + zl) * R2))| ≤
      1 / 255 * (V + 2 * Z) * (1 / 2 ^ 51 + (1 / 255 * (52 / 100 * Z) + Z * (51 / 100))) +
        Z * Z * (3 / 4 + 1 / 255 * (51 / 100)) + Z * (1 / 2 ^ 54) := by
    rw [eD]
    exact fk_abs_sub (fk_abs_sub hD1 hD2) hD3
  have hAW : A * W ≤ 3 / 2 ^ 57 * W := mul_le_mul_of_nonneg_right hA0 hW0
  -- the sum
  have eT : h + l - (s0 + ll + Real.logb 2 (1 + (wh + zl))) =
      (l - (f2 + ll)) + (f2 - (f1 + lo)) + (f1 - (e + t1)) + (e - (s0 + th - h)) +
        (lo - (wh * C1l + zl * C1h + wh * (wh + (zl + zl)) * q)) +
        (wh * C1l + zl * C1h + wh * (wh + (zl + zl)) * q + wh * C1h -
          (wh + zl) * ((C1h + C1l) + (wh + zl) * (C2 + (wh + zl) * R2))) +
        ((wh + zl) * ((C1h + C1l) + (wh + zl) * (C2 + (wh + zl) * R2)) -
          Real.logb 2 (1 + (wh + zl))) := by
    linear_combination hth
  refine ⟨?_, ?_, ?_⟩
  · rw [eT]
    have s1 := abs_add4 (l - (f2 + ll)) (f2 - (f1 + lo)) (f1 - (e + t1)) (e - (s0 + th - h))
    have s2 := abs_add_le ((l - (f2 + ll)) + (f2 - (f1 + lo)) + (f1 - (e + t1)) +
      (e - (s0 + th - h))) (lo - (wh * C1l + zl * C1h + wh * (wh + (zl + zl)) * q))
    have s3 := abs_add_le ((l - (f2 + ll)) + (f2 - (f1 + lo)) + (f1 - (e + t1)) +
      (e - (s0 + th - h)) + (lo - (wh * C1l + zl * C1h + wh * (wh + (zl + zl)) * q)))
      (wh * C1l + zl * C1h + wh * (wh + (zl + zl)) * q + wh * C1h -
        (wh + zl) * ((C1h + C1l) + (wh + zl) * (C2 + (wh + zl) * R2)))
    have s4 := abs_add_le ((l - (f2 + ll)) + (f2 - (f1 + lo)) + (f1 - (e + t1)) +
      (e - (s0 + th - h)) + (lo - (wh * C1l + zl * C1h + wh * (wh + (zl + zl)) * q)) +
      (wh * C1l + zl * C1h + wh * (wh + (zl + zl)) * q + wh * C1h -
        (wh + zl) * ((C1h + C1l) + (wh + zl) * (C2 + (wh + zl) * R2))))
      ((wh + zl) * ((C1h + C1l) + (wh + zl) * (C2 + (wh + zl) * R2)) -
        Real.logb 2 (1 + (wh + zl)))
    linarith only [s1, s2, s3, s4, el', ef2', ef1', ee', hlo, hD, hA, hAW, hVZ, hZZ, hVW, hV0,
      hZ0, hW0, hS0, hΛ0, hwh, hzl, be, bex, bt1, bf1, bf2, blo]
  · linarith only [bl, bf2, bf1, blo, be, bex, bt1, hVW, hV0, hZ0, hW0, hS0, hΛ0, hwh, hzl]
  · linarith only [bth, hVW, hV0, hZ0]

/-- **Estrin's scheme** `q = RM(w2·RM(w2·a3 + a2) + a1)`, `w2 = RM(wh²)`, `aᵢ = RM(wh·C + C')`,
within `2^-51` of `C2 + wh·(C3 + wh·(C4 + wh·(C5 + wh·(C6 + wh·C7))))`. -/
theorem l2m_q {wh C2 C3 C4 C5 C6 C7 a1 a2 a3 w2 b q : ℝ} (hwh : |wh| ≤ 1 / 255)
    (hC2 : |C2| ≤ 3 / 4) (hC3 : |C3| ≤ 1 / 2) (hC4 : |C4| ≤ 1 / 2) (hC5 : |C5| ≤ 1 / 2)
    (hC6 : |C6| ≤ 1 / 2) (hC7 : |C7| ≤ 1 / 2)
    (ea1 : RD a1 (wh * C3 + C2)) (ea2 : RD a2 (wh * C5 + C4)) (ea3 : RD a3 (wh * C7 + C6))
    (ew2 : RD w2 (wh * wh)) (eb : RD b (w2 * a3 + a2)) (eq : RD q (w2 * b + a1)) :
    |q - (C2 + wh * (C3 + wh * (C4 + wh * (C5 + wh * (C6 + wh * C7)))))| ≤ 1 / 2 ^ 51 ∧
      |q| ≤ 76 / 100 := by
  obtain ⟨ea1', ba1⟩ := rd_err ea1 (fk_abs_add (pm hwh hC3) hC2)
  obtain ⟨ea2', ba2⟩ := rd_err ea2 (fk_abs_add (pm hwh hC5) hC4)
  obtain ⟨ea3', ba3⟩ := rd_err ea3 (fk_abs_add (pm hwh hC7) hC6)
  obtain ⟨ew2', bw2⟩ := rd_err ew2 (pm hwh hwh)
  obtain ⟨eb', bb⟩ := rd_err eb (fk_abs_add (pm bw2 ba3) ba2)
  obtain ⟨eq', bq⟩ := rd_err eq (fk_abs_add (pm bw2 bb) ba1)
  -- `b` against `C4 + wh·C5 + wh²·(C6 + wh·C7)`
  have hb : |b - (wh * C5 + C4 + wh * wh * (wh * C7 + C6))| ≤ 1 / 2 ^ 51 := by
    have e : b - (wh * C5 + C4 + wh * wh * (wh * C7 + C6)) = (b - (w2 * a3 + a2)) +
        (a2 - (wh * C5 + C4)) + w2 * (a3 - (wh * C7 + C6)) + (w2 - wh * wh) * (wh * C7 + C6) := by
      ring
    rw [e]
    have := abs_add4 (b - (w2 * a3 + a2)) (a2 - (wh * C5 + C4)) (w2 * (a3 - (wh * C7 + C6)))
      ((w2 - wh * wh) * (wh * C7 + C6))
    have p1 := pm bw2 ea3'
    have p2 := pm ew2' (fk_abs_add (pm hwh hC7) hC6)
    linarith only [this, eb', ea2', p1, p2]
  have e : q - (C2 + wh * (C3 + wh * (C4 + wh * (C5 + wh * (C6 + wh * C7))))) = (q - (w2 * b + a1)) +
      (a1 - (wh * C3 + C2)) + w2 * (b - (wh * C5 + C4 + wh * wh * (wh * C7 + C6))) +
      (w2 - wh * wh) * (wh * C5 + C4 + wh * wh * (wh * C7 + C6)) := by ring
  have hB : |wh * C5 + C4 + wh * wh * (wh * C7 + C6)| ≤ 1 / 255 * (1 / 2) + 1 / 2 +
      1 / 255 * (1 / 255) * (1 / 255 * (1 / 2) + 1 / 2) :=
    fk_abs_add (fk_abs_add (pm hwh hC5) hC4) (pm (pm hwh hwh) (fk_abs_add (pm hwh hC7) hC6))
  refine ⟨?_, by linarith only [bq]⟩
  rw [e]
  have := abs_add4 (q - (w2 * b + a1)) (a1 - (wh * C3 + C2))
    (w2 * (b - (wh * C5 + C4 + wh * wh * (wh * C7 + C6))))
    ((w2 - wh * wh) * (wh * C5 + C4 + wh * wh * (wh * C7 + C6)))
  have p1 := pm bw2 hb
  have p2 := pm ew2' hB
  linarith only [this, eq', ea1', p1, p2]

end Mathri.Log2
