/-
The error of the body of the FMA-free binary64 `log2_p0` (`Mathri.Log2.l64nBody`), on real numbers,
as `Mathri.Log2.F64.P0.Err` for the FMA body. Each FMA there is a product and a sum here, and
`wh·C1h` is split with `C1h = c1 + c2` (`c1` of 23 bits): `th + t1 = wh·c1` exactly, and the rest
goes to `lo` through `cl ≈ c2 + C1l`. With `w = wh + ζ = z·R - 1` exactly, `zl ≈ ζ`:

    lo ≈ wh·(c2 + C1l) + ζ·C1h + wh·(wh + 2ζ)·q

* `rf_two`: a product rounded before its sum is within `u·|X + c| + 2^-59` of the exact `X + c`
  (`RF`) when `|X| ≤ 2^-8`;
* `l64n_q`: Estrin's scheme with such steps, within `2^-52` of `C2 + wh·R(wh)`;
* `l64n_lo`, `l64n_err`: as `l64p_lo` and `l64p_err`.
-/
module

public import Mathri.Log2.F64.P0.Err
import Mathri.Log2.F64.P1.NoFma.Err
import Mathri.F64.Err
import Mathri.Sin.F64.CR.FastKernel

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin

set_option exponentiation.threshold 2000

/-- One step of at most two roundings: `|x - X| ≤ u·|X| + 2^-59`. -/
abbrev RF (x X : ℝ) : Prop := |x - X| ≤ 1 / 9007199254740992 * |X| + 1 / 2 ^ 59

theorem rf_err {x X M : ℝ} (h : RF x X) (hM : |X| ≤ M) :
    |x - X| ≤ 1 / 9007199254740992 * M + 1 / 2 ^ 59 ∧
      |x| ≤ M + 1 / 9007199254740992 * M + 1 / 2 ^ 59 := by
  have h1 : |x - X| ≤ 1 / 9007199254740992 * M + 1 / 2 ^ 59 := by
    have := mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [h, this]
  exact ⟨h1, by have := abs_le_of_sub h1; linarith only [this, hM]⟩

private theorem rf_of_re {x X : ℝ} (h : RE x X) : RF x X := by
  unfold RE at h; unfold RF; linarith only [h, show (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 59 by norm_num]

/-- **A product rounded before its sum**, `m = RN(X)`, `a = RN(m + c)`, `|X| ≤ 2^-8`. -/
theorem rf_two {m a X c : ℝ} (hm : RE m X) (ha : RE a (m + c)) (hX : |X| ≤ 1 / 2 ^ 8) :
    RF a (X + c) := by
  have := two_step (by norm_num) (by norm_num) (by norm_num) hm ha
  unfold RF
  have h2 := mul_le_mul_of_nonneg_left hX (by norm_num : (0 : ℝ) ≤ 2 * (1 / 9007199254740992))
  linarith only [this, h2]

/-- **Estrin's scheme** without FMA: `q = RN(RN(w2·b) + a1)`, `b = RN(RN(w2·a3) + a2)`,
`w2 = RN(wh²)`, `aᵢ = RN(RN(wh·C) + C')`; within `2^-52` of
`C2 + wh·(C3 + wh·(C4 + wh·(C5 + wh·(C6 + wh·C7))))`. -/
theorem l64n_q {wh C2 C3 C4 C5 C6 C7 a1 a2 a3 w2 b q : ℝ} (hwh : |wh| ≤ 1 / 255)
    (hC2 : |C2| ≤ 3 / 4) (hC3 : |C3| ≤ 1 / 2) (hC4 : |C4| ≤ 1 / 2) (hC5 : |C5| ≤ 1 / 2)
    (hC6 : |C6| ≤ 1 / 2) (hC7 : |C7| ≤ 1 / 2)
    (ea1 : RF a1 (wh * C3 + C2)) (ea2 : RF a2 (wh * C5 + C4)) (ea3 : RF a3 (wh * C7 + C6))
    (ew2 : RE w2 (wh * wh)) (eb : RF b (w2 * a3 + a2)) (eq : RF q (w2 * b + a1)) :
    |q - (C2 + wh * (C3 + wh * (C4 + wh * (C5 + wh * (C6 + wh * C7)))))| ≤ 1 / 2 ^ 52 ∧
      |q| ≤ 76 / 100 := by
  obtain ⟨ea1', ba1⟩ := rf_err ea1 (fk_abs_add (pm hwh hC3) hC2)
  obtain ⟨ea2', ba2⟩ := rf_err ea2 (fk_abs_add (pm hwh hC5) hC4)
  obtain ⟨ea3', ba3⟩ := rf_err ea3 (fk_abs_add (pm hwh hC7) hC6)
  obtain ⟨ew2', bw2⟩ := fk_err ew2 (pm hwh hwh)
  obtain ⟨eb', bb⟩ := rf_err eb (fk_abs_add (pm bw2 ba3) ba2)
  obtain ⟨eq', bq⟩ := rf_err eq (fk_abs_add (pm bw2 bb) ba1)
  have hb : |b - (wh * C5 + C4 + wh * wh * (wh * C7 + C6))| ≤ 1 / 2 ^ 52 := by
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

set_option maxHeartbeats 1000000 in
/-- The low part `lo = RN(RN(RN(wh·cl) + RN(zl·C1h)) + RN(RN(wh·RN(wh + 2zl))·q))`, against
`wh·K + ζ·C1h + wh·(wh + 2ζ)·q`, for `cl ≈ K` and `zl ≈ ζ`. -/
theorem l64n_lo {wh zl ζ q C1h K cl m0 m f g2 m1 b lo : ℝ}
    (hwh : |wh| ≤ 1 / 255) (hq : |q| ≤ 76 / 100) (hC1h : |C1h| ≤ 1443 / 1000)
    (hK : |K| ≤ 1 / 2 ^ 21) (ezl : RE zl ζ) (ecl : RE cl K)
    (em0 : RE m0 (wh * cl)) (em : RE m (zl * C1h)) (ef : RE f (m0 + m))
    (eg2 : RE g2 (wh + (zl + zl))) (em1 : RE m1 (wh * g2)) (eb : RE b (m1 * q))
    (elo : RE lo (f + b)) :
    |lo - (wh * K + ζ * C1h + wh * (wh + (ζ + ζ)) * q)| ≤
        1 / 2 ^ 59 * |wh| + 1 / 2 ^ 49 * |ζ| + 1 / 2 ^ 189 ∧
      |lo| ≤ 3 / 1000 * |wh| + 3 / 2 * |ζ| + 1 / 2 ^ 189 := by
  set V := |wh| with hVd
  set Z := |ζ| with hZd
  have hV0 : 0 ≤ V := abs_nonneg wh
  have hZ0 : 0 ≤ Z := abs_nonneg ζ
  -- `zl`, `cl`
  obtain ⟨ezl', bzl⟩ := fk_err ezl (le_refl Z)
  obtain ⟨ecl', bcl⟩ := fk_err ecl hK
  -- `m0`, `m`, `f`
  obtain ⟨em0', bm0⟩ := fk_err em0 (pm (le_refl V) bcl)
  obtain ⟨em', bm⟩ := fk_err em (pm bzl hC1h)
  obtain ⟨ef', bf⟩ := fk_err ef (fk_abs_add bm0 bm)
  -- `g2`, `m1`, `b`
  obtain ⟨eg', bg⟩ := fk_err eg2 (fk_abs_add (le_refl V) (fk_abs_add bzl bzl))
  obtain ⟨em1', bm1⟩ := fk_err em1 (pm hwh bg)
  obtain ⟨eb', bb⟩ := fk_err eb (pm bm1 hq)
  obtain ⟨elo', blo⟩ := fk_err elo (fk_abs_add bf bb)
  have p1 := pm (le_refl V) ecl'
  have p2 := pm ezl' hC1h
  have p3 := pm em1' hq
  have p4 := pm (pm hwh eg') hq
  have p5 := pm (pm hwh (fk_abs_add ezl' ezl')) hq
  have e : lo - (wh * K + ζ * C1h + wh * (wh + (ζ + ζ)) * q) =
      ((lo - (f + b)) + (f - (m0 + m)) + (m0 - wh * cl) + (b - m1 * q)) +
        ((wh * (cl - K) + (m - zl * C1h)) + ((zl - ζ) * C1h + (m1 - wh * g2) * q)) +
        (wh * (g2 - (wh + (zl + zl))) * q + wh * ((zl - ζ) + (zl - ζ)) * q) := by ring
  constructor
  · rw [e]
    have s1 := abs_add4 (lo - (f + b)) (f - (m0 + m)) (m0 - wh * cl) (b - m1 * q)
    have s2 := abs_add_le (wh * (cl - K)) (m - zl * C1h)
    have s3 := abs_add_le ((zl - ζ) * C1h) ((m1 - wh * g2) * q)
    have s4 := abs_add_le (wh * (g2 - (wh + (zl + zl))) * q) (wh * ((zl - ζ) + (zl - ζ)) * q)
    have s5 := abs_add_le (wh * (cl - K) + (m - zl * C1h)) ((zl - ζ) * C1h + (m1 - wh * g2) * q)
    have s6 := abs_add_le ((lo - (f + b)) + (f - (m0 + m)) + (m0 - wh * cl) + (b - m1 * q))
      ((wh * (cl - K) + (m - zl * C1h)) + ((zl - ζ) * C1h + (m1 - wh * g2) * q))
    have s7 := abs_add_le (((lo - (f + b)) + (f - (m0 + m)) + (m0 - wh * cl) + (b - m1 * q)) +
      ((wh * (cl - K) + (m - zl * C1h)) + ((zl - ζ) * C1h + (m1 - wh * g2) * q)))
      (wh * (g2 - (wh + (zl + zl))) * q + wh * ((zl - ζ) + (zl - ζ)) * q)
    linarith only [s1, s2, s3, s4, s5, s6, s7, elo', ef', em0', eb', p1, em', p2, p3, p4, p5,
      hV0, hZ0, hwh]
  · linarith only [blo, hV0, hZ0, hwh]

set_option maxHeartbeats 1000000 in
/-- **The body's error**: `h + l` against `s0 + Ll + log2(1 + w)`, `w = wh + ζ`, and `|l|`, `|th|`,
with `th + t1 = wh·c1` exactly and `c1 + c2 = C1h`. -/
theorem l64n_err {wh ζ q c1 c2 C1h C1l C2 R1 R2 lo th t1 s0 h e f1 f2 l ll A : ℝ}
    (hwh : |wh| ≤ 1 / 255) (hzl : |ζ| ≤ 1 / 2 ^ 52) (hw : |wh + ζ| ≤ 1 / 256)
    (hC1l : |C1l| ≤ 1 / 2 ^ 54) (hC2 : |C2| ≤ 3 / 4) (hc : c1 + c2 = C1h)
    (hR2 : |R2| ≤ 51 / 100) (hRR : |R1 - R2| ≤ 52 / 100 * |ζ|)
    (hq : |q - (C2 + wh * R1)| ≤ 1 / 2 ^ 52)
    (hlo : |lo - (wh * (c2 + C1l) + ζ * C1h + wh * (wh + (ζ + ζ)) * q)| ≤
      1 / 2 ^ 59 * |wh| + 1 / 2 ^ 49 * |ζ| + 1 / 2 ^ 189)
    (blo : |lo| ≤ 3 / 1000 * |wh| + 3 / 2 * |ζ| + 1 / 2 ^ 189)
    (hth : th + t1 = wh * c1) (bth : |th| ≤ 1443 / 1000 * |wh|) (bt1 : |t1| ≤ 1 / 2 ^ 24 * |wh|)
    (hhe : h + e = s0 + th) (eh : RE h (s0 + th))
    (ef1 : RE f1 (e + t1)) (ef2 : RE f2 (f1 + lo)) (el : RE l (f2 + ll))
    (hA : |(wh + ζ) * ((C1h + C1l) + (wh + ζ) * (C2 + (wh + ζ) * R2)) -
      Real.logb 2 (1 + (wh + ζ))| ≤ A * |wh + ζ|) (hA0 : A ≤ 3 / 2 ^ 57) :
    |h + l - (s0 + ll + Real.logb 2 (1 + (wh + ζ)))| ≤
        1 / 2 ^ 55 * |wh + ζ| + |ζ| / 2 ^ 48 + |s0 + th| / 2 ^ 104 + |ll| / 2 ^ 52 +
          1 / 2 ^ 188 ∧
      |l| ≤ |s0 + th| / 2 ^ 52 + 1 / 256 * |wh + ζ| + 7 * |ζ| + 2 * |ll| + 1 / 2 ^ 180 ∧
      |th| ≤ 29 / 20 * (|wh + ζ| + |ζ|) + 1 / 2 ^ 200 := by
  set V := |wh| with hVd
  set Z := |ζ| with hZd
  set W := |wh + ζ| with hWd
  set S := |s0 + th| with hSd
  set Λ := |ll| with hΛd
  have hV0 : 0 ≤ V := abs_nonneg wh
  have hZ0 : 0 ≤ Z := abs_nonneg ζ
  have hW0 : 0 ≤ W := abs_nonneg _
  have hS0 : 0 ≤ S := abs_nonneg _
  have hΛ0 : 0 ≤ Λ := abs_nonneg ll
  have hVW : V ≤ W + Z := by
    have := abs_sub (wh + ζ) ζ
    rw [show wh + ζ - ζ = wh by ring] at this; exact this
  -- `e`
  obtain ⟨eh', -⟩ := fk_err eh (le_refl S)
  have be : |e| ≤ 1 / 9007199254740992 * S + 1 / 2 ^ 200 := by
    rw [show e = -(h - (s0 + th)) by linarith only [hhe], abs_neg]; exact eh'
  -- `f1`, `f2`, `l`
  obtain ⟨ef1', bf1⟩ := fk_err ef1 (fk_abs_add be bt1)
  obtain ⟨ef2', bf2⟩ := fk_err ef2 (fk_abs_add bf1 blo)
  obtain ⟨el', bl⟩ := fk_err el (fk_abs_add bf2 (le_refl Λ))
  -- the terms of `w·P(w)` that are not computed
  have hG : |wh * (wh + (ζ + ζ))| ≤ 1 / 255 * (V + 2 * Z) := by
    refine pm hwh ?_
    have := fk_abs_add (le_refl V) (fk_abs_add (le_refl Z) (le_refl Z)); linarith only [this]
  have hQ : |q - (C2 + (wh + ζ) * R2)| ≤ 1 / 2 ^ 52 + (1 / 255 * (52 / 100 * Z) + Z * (51 / 100)) := by
    have e : q - (C2 + (wh + ζ) * R2) = (q - (C2 + wh * R1)) + (wh * (R1 - R2) - ζ * R2) := by
      ring
    rw [e]
    exact fk_abs_add hq (fk_abs_sub (pm hwh hRR) (pm (le_refl Z) hR2))
  have hD1 := pm hG hQ
  have hVZ : V * Z ≤ V * (1 / 2 ^ 52) := mul_le_mul_of_nonneg_left hzl hV0
  have hZZ : Z * Z ≤ 1 / 2 ^ 52 * Z := mul_le_mul_of_nonneg_right hzl hZ0
  have hP2 : |C2 + (wh + ζ) * R2| ≤ 3 / 4 + 1 / 255 * (51 / 100) :=
    fk_abs_add hC2 (pm (hw.trans (by norm_num)) hR2)
  have hD2 : |ζ * ζ * (C2 + (wh + ζ) * R2)| ≤ Z * Z * (3 / 4 + 1 / 255 * (51 / 100)) :=
    pm (pm (le_refl Z) (le_refl Z)) hP2
  have hD3 : |ζ * C1l| ≤ Z * (1 / 2 ^ 54) := pm (le_refl Z) hC1l
  have eD : wh * (c2 + C1l) + ζ * C1h + wh * (wh + (ζ + ζ)) * q + wh * c1 -
      (wh + ζ) * ((C1h + C1l) + (wh + ζ) * (C2 + (wh + ζ) * R2)) =
      wh * (wh + (ζ + ζ)) * (q - (C2 + (wh + ζ) * R2)) - ζ * ζ * (C2 + (wh + ζ) * R2) -
        ζ * C1l := by linear_combination wh * hc
  have hD : |wh * (c2 + C1l) + ζ * C1h + wh * (wh + (ζ + ζ)) * q + wh * c1 -
      (wh + ζ) * ((C1h + C1l) + (wh + ζ) * (C2 + (wh + ζ) * R2))| ≤
      1 / 255 * (V + 2 * Z) * (1 / 2 ^ 52 + (1 / 255 * (52 / 100 * Z) + Z * (51 / 100))) +
        Z * Z * (3 / 4 + 1 / 255 * (51 / 100)) + Z * (1 / 2 ^ 54) := by
    rw [eD]
    exact fk_abs_sub (fk_abs_sub hD1 hD2) hD3
  have hAW : A * W ≤ 3 / 2 ^ 57 * W := mul_le_mul_of_nonneg_right hA0 hW0
  -- the sum
  set T := wh * (c2 + C1l) + ζ * C1h + wh * (wh + (ζ + ζ)) * q with hTd
  set P := (wh + ζ) * ((C1h + C1l) + (wh + ζ) * (C2 + (wh + ζ) * R2)) with hPd
  have eT : h + l - (s0 + ll + Real.logb 2 (1 + (wh + ζ))) =
      (l - (f2 + ll)) + (f2 - (f1 + lo)) + (f1 - (e + t1)) + (lo - T) + (T + wh * c1 - P) +
        (P - Real.logb 2 (1 + (wh + ζ))) := by
    linear_combination hhe + hth
  refine ⟨?_, ?_, ?_⟩
  · rw [eT]
    have s1 := abs_add4 (l - (f2 + ll)) (f2 - (f1 + lo)) (f1 - (e + t1)) (lo - T)
    have s2 := abs_add_le ((l - (f2 + ll)) + (f2 - (f1 + lo)) + (f1 - (e + t1)) + (lo - T))
      (T + wh * c1 - P)
    have s3 := abs_add_le ((l - (f2 + ll)) + (f2 - (f1 + lo)) + (f1 - (e + t1)) + (lo - T) +
      (T + wh * c1 - P)) (P - Real.logb 2 (1 + (wh + ζ)))
    linarith only [s1, s2, s3, el', ef2', ef1', hlo, hD, hA, hAW, hVZ, hZZ, hVW, hV0, hZ0, hW0,
      hS0, hΛ0, hwh, hzl, be, bt1, bf1, bf2, blo]
  · linarith only [bl, bf2, bf1, blo, be, bt1, hVW, hV0, hZ0, hW0, hS0, hΛ0, hwh, hzl]
  · linarith only [bth, hVW, hV0, hZ0]

end Mathri.Log2
