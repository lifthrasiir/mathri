/-
The error of the binary64 `log2` kernel (`Mathri.Log2.l64Ker`), on real numbers. Each hypothesis
`|x - X| ≤ 2^-53·|X| + 2^-200` is one rounded operation.

With `w = wh + zl = z·R - 1` (exactly), `C1 = C1h + C1l`, `C2 = C2h + C2l` and
`P(w) = C1 + C2·w + w²·Q(w)`, `Q = C3 + w·(C4 + …)`:

* `l64_lo`: `lo` is within `2^-67` of `p1e + ul + C1l + C2l·wh + C2h·zl + wh·(wh + 2zl)·q`, the
  roundings of the products by `q` being the largest (about `3·2^-53·w²·q`).
* `l64_P`: with `p1h + p1e = C1h + uu` and `uu + ul = C2h·wh` (both exact), `p1h` plus that sum is
  `P(w)` up to `-C2l·zl + w²·(q - Q(w)) - zl²·q`: the only differences are that `Q` is evaluated at
  `wh` with roundings, and the terms in `zl` that are too small to compute.
* `l64_tl`: `tl` is within `|w|·2^-67 + |zl|·2^-51` of `(wh·p1h - th) + w·lo + zl·p1h`.
* `hornR_lip`: Horner's scheme with coefficients up to `1/2` moves by at most `0.52·|a - b|` between
  `a` and `b` in `[-1/128, 1/128]`; `Q(wh)` is then within `0.52·|zl|` of `Q(w)`.
-/
module

public import Mathri.Log2.F64.Table
public import Mathri.Sin.F64.CR.FastKernel

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin

/-- One rounding, in numerals. -/
abbrev RE (x X : ℝ) : Prop := |x - X| ≤ 1 / 9007199254740992 * |X| + 1 / 2 ^ 200

/-! ## Horner's scheme -/

/-- Horner's scheme with coefficients up to `1/2` stays below `0.51` on `[-1/128, 1/128]`. -/
theorem hornR_le {x : ℝ} (hx : |x| ≤ 1 / 128) : ∀ cs : List ℝ, (∀ c ∈ cs, |c| ≤ 1 / 2) →
    |hornR cs x| ≤ 51 / 100
  | [], _ => by simp [hornR]; norm_num
  | c :: cs, h => by
      simp only [hornR]
      have ih := hornR_le hx cs (fun c hc => h c (List.mem_cons_of_mem _ hc))
      have hc := h c List.mem_cons_self
      have := fk_abs_add hc (pm hx ih)
      linarith

/-- **Horner's scheme is Lipschitz** with constant `0.52` there. -/
theorem hornR_lip {a b : ℝ} (ha : |a| ≤ 1 / 128) (hb : |b| ≤ 1 / 128) :
    ∀ cs : List ℝ, (∀ c ∈ cs, |c| ≤ 1 / 2) → |hornR cs a - hornR cs b| ≤ 52 / 100 * |a - b|
  | [], _ => by simp [hornR]
  | c :: cs, h => by
      simp only [hornR]
      have hcs : ∀ c ∈ cs, |c| ≤ 1 / 2 := fun c hc => h c (List.mem_cons_of_mem _ hc)
      have ih := hornR_lip ha hb cs hcs
      have hA := hornR_le ha cs hcs
      have e : c + a * hornR cs a - (c + b * hornR cs b) =
          (a - b) * hornR cs a + b * (hornR cs a - hornR cs b) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 : |a - b| * |hornR cs a| ≤ |a - b| * (51 / 100) :=
        mul_le_mul_of_nonneg_left hA (abs_nonneg _)
      have h2 : |b| * |hornR cs a - hornR cs b| ≤ 1 / 128 * (52 / 100 * |a - b|) :=
        mul_le_mul hb ih (abs_nonneg _) (by norm_num)
      have := abs_nonneg (a - b)
      linarith

/-! ## The low part of the polynomial -/

private theorem l64_lo {wh zl q p1e ul C1l C2l C2h g m1 b a1 a2 a3 a4 a5 a6 lo : ℝ}
    (hwh : |wh| ≤ 1 / 250) (hzl : |zl| ≤ 1 / 2 ^ 52) (hq : |q| ≤ 52 / 100)
    (hp1e : |p1e| ≤ 1 / 2 ^ 52) (hul : |ul| ≤ 1 / 2 ^ 60) (hC1l : |C1l| ≤ 1 / 2 ^ 54)
    (hC2l : |C2l| ≤ 1 / 2 ^ 54) (hC2h : |C2h| ≤ 3 / 4)
    (eg : RE g (wh + (zl + zl))) (em : RE m1 (wh * g)) (eb : RE b (m1 * q))
    (e1 : RE a1 (p1e + ul)) (e2 : RE a2 (a1 + C1l)) (e3 : RE a3 (C2l * wh)) (e4 : RE a4 (C2h * zl))
    (e5 : RE a5 (a3 + a4)) (e6 : RE a6 (a2 + a5)) (elo : RE lo (a6 + b)) :
    |lo - (p1e + ul + C1l + C2l * wh + C2h * zl + wh * (wh + (zl + zl)) * q)| ≤ 1 / 2 ^ 67 ∧
      |lo| ≤ 1 / 2 ^ 16 := by
  -- the product by `q`
  have hG : |wh + (zl + zl)| ≤ 1 / 250 + 2 / 2 ^ 52 := by
    have := fk_abs_add hwh (fk_abs_add hzl hzl); linarith
  obtain ⟨eg', bg⟩ := fk_err eg hG
  have hWG : |wh * g| ≤ 1 / 250 * (1 / 250 + 2 / 2 ^ 51) := by
    have := pm hwh bg; refine this.trans ?_; norm_num
  obtain ⟨em', bm⟩ := fk_err em hWG
  have hMQ : |m1 * q| ≤ 1 / 250 * (1 / 250 + 2 / 2 ^ 51) * (1 + 1 / 2 ^ 52) * (52 / 100) := by
    have := pm bm hq; refine this.trans ?_
    apply mul_le_mul_of_nonneg_right _ (by norm_num); norm_num
  obtain ⟨eb', bb⟩ := fk_err eb hMQ
  -- the exact product and its error
  have hX : |wh * (wh + (zl + zl)) * q - b| ≤ 1 / 2 ^ 68 := by
    have e : wh * (wh + (zl + zl)) * q - b = (wh * (wh + (zl + zl)) - m1) * q + (m1 * q - b) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_sub_comm (m1 * q) b]
    have h1 : |wh * (wh + (zl + zl)) - m1| ≤ |wh| * |wh + (zl + zl) - g| + |wh * g - m1| := by
      rw [show wh * (wh + (zl + zl)) - m1 = wh * (wh + (zl + zl) - g) + (wh * g - m1) by ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul]
    rw [abs_sub_comm (wh + (zl + zl)) g, abs_sub_comm (wh * g) m1] at h1
    have h2 : |wh| * |g - (wh + (zl + zl))| ≤ 1 / 250 * (1 / 9007199254740992 * (1 / 250 + 2 / 2 ^ 52) +
        1 / 2 ^ 200) := mul_le_mul hwh eg' (abs_nonneg _) (by norm_num)
    have h3 : |wh * (wh + (zl + zl)) - m1| * |q| ≤
        (1 / 250 * (1 / 9007199254740992 * (1 / 250 + 2 / 2 ^ 52) + 1 / 2 ^ 200) +
          (1 / 9007199254740992 * (1 / 250 * (1 / 250 + 2 / 2 ^ 51)) + 1 / 2 ^ 200)) * (52 / 100) :=
      mul_le_mul (by linarith) hq (abs_nonneg _) (by positivity)
    linarith
  -- the sum of the small terms
  have hA1 : |p1e + ul| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 60 := fk_abs_add hp1e hul
  obtain ⟨e1', b1⟩ := fk_err e1 hA1
  have hA2 : |a1 + C1l| ≤ 1 / 2 ^ 51 := by have := fk_abs_add b1 hC1l; linarith
  obtain ⟨e2', b2⟩ := fk_err e2 hA2
  have hA3 : |C2l * wh| ≤ 1 / 2 ^ 54 * (1 / 250) := pm hC2l hwh
  obtain ⟨e3', b3⟩ := fk_err e3 hA3
  have hA4 : |C2h * zl| ≤ 3 / 4 * (1 / 2 ^ 52) := pm hC2h hzl
  obtain ⟨e4', b4⟩ := fk_err e4 hA4
  have hA5 : |a3 + a4| ≤ 1 / 2 ^ 52 := by have := fk_abs_add b3 b4; linarith
  obtain ⟨e5', b5⟩ := fk_err e5 hA5
  have hA6 : |a2 + a5| ≤ 1 / 2 ^ 50 := by have := fk_abs_add b2 b5; linarith
  obtain ⟨e6', b6⟩ := fk_err e6 hA6
  have hA7 : |a6 + b| ≤ 1 / 2 ^ 50 + 1 / 2 ^ 16 * (99 / 100) := by
    have := fk_abs_add b6 bb; linarith
  obtain ⟨elo', blo⟩ := fk_err elo hA7
  constructor
  · have e : lo - (p1e + ul + C1l + C2l * wh + C2h * zl + wh * (wh + (zl + zl)) * q) =
        (lo - (a6 + b)) + (a6 - (a2 + a5)) + (a2 - (a1 + C1l)) + (a1 - (p1e + ul)) +
          (a5 - (a3 + a4)) + (a3 - C2l * wh) + (a4 - C2h * zl) - (wh * (wh + (zl + zl)) * q - b) := by
      ring
    rw [e]
    have s := abs_add_le ((lo - (a6 + b)) + (a6 - (a2 + a5)) + (a2 - (a1 + C1l)) + (a1 - (p1e + ul)) +
      (a5 - (a3 + a4)) + (a3 - C2l * wh) + (a4 - C2h * zl)) (-(wh * (wh + (zl + zl)) * q - b))
    rw [← sub_eq_add_neg, abs_neg] at s
    refine s.trans ?_
    have s7 := abs_add4 (lo - (a6 + b)) (a6 - (a2 + a5)) (a2 - (a1 + C1l)) (a1 - (p1e + ul))
    have s8 := abs_add4 ((lo - (a6 + b)) + (a6 - (a2 + a5)) + (a2 - (a1 + C1l)) + (a1 - (p1e + ul)))
      (a5 - (a3 + a4)) (a3 - C2l * wh) (a4 - C2h * zl)
    linarith
  · linarith

/-! ## The low part of `w·P` -/

private theorem l64_tl {wh zl lo p1h t1 g2 m2 m3 s3 tl : ℝ}
    (hlo : |lo| ≤ 1 / 2 ^ 16) (hp1h : |p1h| ≤ 3 / 2)
    (ht1 : |t1| ≤ 1 / 2 ^ 52 * |wh| + 1 / 2 ^ 200)
    (eg2 : RE g2 (wh + zl)) (em2 : RE m2 (g2 * lo)) (em3 : RE m3 (zl * p1h)) (es3 : RE s3 (m2 + m3))
    (etl : RE tl (t1 + s3)) :
    |tl - (t1 + (wh + zl) * lo + zl * p1h)| ≤
        |wh + zl| / 2 ^ 66 + |zl| / 2 ^ 50 + |wh| / 2 ^ 104 + 1 / 2 ^ 190 ∧
      |tl| ≤ |wh + zl| / 2 ^ 15 + 3 * |zl| + 1 / 2 ^ 189 := by
  have hwhW : |wh| ≤ |wh + zl| + |zl| := by
    have := abs_sub (wh + zl) zl; rwa [show wh + zl - zl = wh by ring] at this
  set W := |wh + zl| with hWd
  have hW0 : 0 ≤ W := abs_nonneg _
  have hz0 := abs_nonneg zl
  have hh0 := abs_nonneg wh
  obtain ⟨eg', bg⟩ := fk_err eg2 (le_refl W)
  have hGL : |g2 * lo| ≤ (W + 1 / 9007199254740992 * W + 1 / 2 ^ 200) * (1 / 2 ^ 16) := pm bg hlo
  obtain ⟨em2', bm2⟩ := fk_err em2 hGL
  have hZP : |zl * p1h| ≤ |zl| * (3 / 2) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp1h hz0
  obtain ⟨em3', bm3⟩ := fk_err em3 hZP
  have hS : |m2 + m3| ≤ ((W + 1 / 9007199254740992 * W + 1 / 2 ^ 200) * (1 / 2 ^ 16) +
      1 / 9007199254740992 * ((W + 1 / 9007199254740992 * W + 1 / 2 ^ 200) * (1 / 2 ^ 16)) +
      1 / 2 ^ 200) + (|zl| * (3 / 2) + 1 / 9007199254740992 * (|zl| * (3 / 2)) + 1 / 2 ^ 200) :=
    fk_abs_add bm2 bm3
  obtain ⟨es3', bs3⟩ := fk_err es3 hS
  have hT := fk_abs_add ht1 bs3
  obtain ⟨etl', btl⟩ := fk_err etl hT
  -- the product `g2·lo` against `w·lo`
  have hgl : |g2 * lo - (wh + zl) * lo| ≤ (1 / 9007199254740992 * W + 1 / 2 ^ 200) * (1 / 2 ^ 16) := by
    rw [← sub_mul, abs_mul]; exact mul_le_mul eg' hlo (abs_nonneg _) (by positivity)
  constructor
  · have e : tl - (t1 + (wh + zl) * lo + zl * p1h) = (tl - (t1 + s3)) + (s3 - (m2 + m3)) +
        (m2 - g2 * lo) + (g2 * lo - (wh + zl) * lo) + (m3 - zl * p1h) := by ring
    rw [e]
    have := abs_add4 ((tl - (t1 + s3)) + (s3 - (m2 + m3))) (m2 - g2 * lo) (g2 * lo - (wh + zl) * lo)
      (m3 - zl * p1h)
    have := abs_add_le (tl - (t1 + s3)) (s3 - (m2 + m3))
    linarith
  · linarith

/-! ## `p1h + lo` against the polynomial -/

private theorem l64_P {C1h C1l C2h C2l wh zl q Q Qh uu ul p1h p1e : ℝ}
    (hp1 : p1h + p1e = C1h + uu) (hul : uu + ul = C2h * wh)
    (hw : |wh + zl| ≤ 1 / 256) (hzl : |zl| ≤ 1 / 2 ^ 52) (hq : |q| ≤ 52 / 100)
    (hC2l : |C2l| ≤ 1 / 2 ^ 54) (hQh : |q - Qh| ≤ 1 / 2 ^ 53) (hQ : |Qh - Q| ≤ 52 / 100 * |zl|) :
    |(wh + zl) * (p1h + (p1e + ul + C1l + C2l * wh + C2h * zl + wh * (wh + (zl + zl)) * q)) -
      (wh + zl) * (C1h + C1l + (C2h + C2l) * (wh + zl) + (wh + zl) ^ 2 * Q)| ≤
      3 * |wh + zl| / 2 ^ 69 := by
  have e : (wh + zl) * (p1h + (p1e + ul + C1l + C2l * wh + C2h * zl + wh * (wh + (zl + zl)) * q)) -
      (wh + zl) * (C1h + C1l + (C2h + C2l) * (wh + zl) + (wh + zl) ^ 2 * Q) =
      (wh + zl) * (-(C2l * zl) + (wh + zl) ^ 2 * ((q - Qh) + (Qh - Q)) - zl * zl * q) := by
    linear_combination (wh + zl) * hp1 + (wh + zl) * hul
  rw [e, abs_mul]
  set W := |wh + zl| with hWd
  have hW0 : 0 ≤ W := abs_nonneg _
  have hz0 := abs_nonneg zl
  have hw2 : |(wh + zl) ^ 2| ≤ 1 / 256 * W := by
    rw [abs_pow, sq]; exact mul_le_mul_of_nonneg_right hw hW0
  have hD1 : |C2l * zl| ≤ 1 / 2 ^ 54 * |zl| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hC2l hz0
  have hD2 : |(q - Qh) + (Qh - Q)| ≤ 1 / 2 ^ 53 + 52 / 100 * |zl| := fk_abs_add hQh hQ
  have hD3 : |(wh + zl) ^ 2 * ((q - Qh) + (Qh - Q))| ≤ 1 / 256 * W * (1 / 2 ^ 53 + 52 / 100 * |zl|) :=
    pm hw2 hD2
  have hD4 : |zl * zl * q| ≤ 1 / 2 ^ 52 * |zl| * (52 / 100) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hzl hz0) hq (abs_nonneg _) (by positivity)
  have hD : |-(C2l * zl) + (wh + zl) ^ 2 * ((q - Qh) + (Qh - Q)) - zl * zl * q| ≤
      1 / 2 ^ 54 * |zl| + 1 / 256 * W * (1 / 2 ^ 53 + 52 / 100 * |zl|) + 1 / 2 ^ 52 * |zl| * (52 / 100) := by
    have hn : |-(C2l * zl)| ≤ 1 / 2 ^ 54 * |zl| := by rw [abs_neg]; exact hD1
    have := fk_abs_sub (fk_abs_add hn hD3) hD4
    linarith
  have hWz : W * |zl| ≤ 1 / 256 * (1 / 2 ^ 52) := mul_le_mul hw hzl hz0 (by norm_num)
  have hDc : 1 / 2 ^ 54 * |zl| + 1 / 256 * W * (1 / 2 ^ 53 + 52 / 100 * |zl|) +
      1 / 2 ^ 52 * |zl| * (52 / 100) ≤ 3 / 2 ^ 69 := by
    have e : 1 / 2 ^ 54 * |zl| + 1 / 256 * W * (1 / 2 ^ 53 + 52 / 100 * |zl|) +
        1 / 2 ^ 52 * |zl| * (52 / 100) = 1 / 2 ^ 54 * |zl| + 1 / 256 / 2 ^ 53 * W +
          1 / 256 * (52 / 100) * (W * |zl|) + 1 / 2 ^ 52 * (52 / 100) * |zl| := by ring
    rw [e]
    linarith
  have hm := mul_le_mul_of_nonneg_left (hD.trans hDc) hW0
  linarith

/-! ## The last sums -/

private theorem l64_sum {s0 th tl h e f l ll : ℝ} (hhe : h + e = s0 + th)
    (he : |e| ≤ 1 / 9007199254740992 * |s0 + th| + 1 / 2 ^ 200) (ef : RE f (e + tl))
    (el : RE l (f + ll)) :
    |h + l - (s0 + th + tl + ll)| ≤ |s0 + th| / 2 ^ 104 + |tl| / 2 ^ 51 + |ll| / 2 ^ 52 + 1 / 2 ^ 198 ∧
      |l| ≤ |s0 + th| / 2 ^ 52 + 2 * |tl| + 2 * |ll| + 1 / 2 ^ 198 := by
  have hET := fk_abs_add he (le_refl |tl|)
  obtain ⟨ef', bf⟩ := fk_err ef hET
  have hFL := fk_abs_add bf (le_refl |ll|)
  obtain ⟨el', bl⟩ := fk_err el hFL
  have h0 := abs_nonneg (s0 + th)
  have h1 := abs_nonneg tl
  have h2 := abs_nonneg ll
  constructor
  · have e : h + l - (s0 + th + tl + ll) = (l - (f + ll)) + (f - (e + tl)) := by
      linear_combination hhe
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  · linarith

/-! ## Relative to `log2 x` -/

/-- The absolute error, from the pieces. -/
private theorem l64_abs {y k lam ell lh ll s0 th tl h l Pw W zl : ℝ} (hy : y = k + lam + ell)
    (hs0 : s0 = k + lh)
    (hsum : |h + l - (s0 + th + tl + ll)| ≤ |s0 + th| / 2 ^ 104 + |tl| / 2 ^ 51 + |ll| / 2 ^ 52 +
      1 / 2 ^ 198)
    (hthl : |th + tl - Pw| ≤ 16 * W / 2 ^ 69 + |zl| / 2 ^ 49 + 1 / 2 ^ 189)
    (hA : |Pw - ell| ≤ W / 2 ^ 69)
    (htl : |tl| ≤ W / 2 ^ 15 + 3 * |zl| + 1 / 2 ^ 189) :
    |h + l - y| ≤ |lh + ll - lam| + 25 * W / 2 ^ 69 + |zl| / 2 ^ 48 + |s0 + th| / 2 ^ 104 +
      |ll| / 2 ^ 52 + 1 / 2 ^ 188 := by
  have e : h + l - y = (h + l - (s0 + th + tl + ll)) + (th + tl - Pw) + (Pw - ell) +
      (lh + ll - lam) := by rw [hy, hs0]; ring
  rw [e]
  have := abs_add4 (h + l - (s0 + th + tl + ll)) (th + tl - Pw) (Pw - ell) (lh + ll - lam)
  have := abs_nonneg zl
  linarith

/-! ## The whole kernel -/

/-- **The kernel's error on real numbers**: each hypothesis one step of `l64Ker` after the exact
ones. `w = wh + zl`, `W = |w|`, and `ell` within `W/2^69` of `w·P(w)`. -/
theorem l64_err_real
    {C1h C1l C2h C2l C3 C4 C5 C6 C7 C8 C9 wh zl uu ul p1h p1e q g m1 b a1 a2 a3 a4 a5 a6 lo th t1 g2
      m2 m3 s3 tl s0 h e f l k lh ll lam ell : ℝ}
    (hw : |wh + zl| ≤ 1 / 256) (hzl : |zl| ≤ 1 / 2 ^ 52) (hwh : |wh| ≤ 1 / 255)
    (hC1h : |C1h| ≤ 1443 / 1000) (hC1l : |C1l| ≤ 1 / 2 ^ 54) (hC2h : |C2h| ≤ 3 / 4)
    (hC2l : |C2l| ≤ 1 / 2 ^ 54) (hCs : ∀ c ∈ [C3, C4, C5, C6, C7, C8, C9], |c| ≤ 1 / 2)
    (euu : RE uu (C2h * wh)) (hul : uu + ul = C2h * wh)
    (ep1 : RE p1h (C1h + uu)) (hp1 : p1h + p1e = C1h + uu)
    (hq : |q - hornR [C3, C4, C5, C6, C7, C8, C9] wh| ≤ 1 / 2 ^ 53)
    (eg : RE g (wh + (zl + zl))) (em : RE m1 (wh * g)) (eb : RE b (m1 * q))
    (e1 : RE a1 (p1e + ul)) (e2 : RE a2 (a1 + C1l)) (e3 : RE a3 (C2l * wh)) (e4 : RE a4 (C2h * zl))
    (e5 : RE a5 (a3 + a4)) (e6 : RE a6 (a2 + a5)) (elo : RE lo (a6 + b))
    (eth : RE th (wh * p1h)) (ht1 : t1 = wh * p1h - th)
    (eg2 : RE g2 (wh + zl)) (em2 : RE m2 (g2 * lo)) (em3 : RE m3 (zl * p1h))
    (es3 : RE s3 (m2 + m3)) (etl : RE tl (t1 + s3))
    (hhe : h + e = s0 + th) (eh : RE h (s0 + th)) (ef : RE f (e + tl)) (el : RE l (f + ll))
    (hs0 : s0 = k + lh)
    (hA : |(wh + zl) * hornR [C1h + C1l, C2h + C2l, C3, C4, C5, C6, C7, C8, C9] (wh + zl) - ell| ≤
      |wh + zl| / 2 ^ 69) :
    |h + l - (k + lam + ell)| ≤ |lh + ll - lam| + 25 * |wh + zl| / 2 ^ 69 + |zl| / 2 ^ 48 +
        |s0 + th| / 2 ^ 104 + |ll| / 2 ^ 52 + 1 / 2 ^ 188 ∧
      |l| ≤ |s0 + th| / 2 ^ 52 + |wh + zl| / 2 ^ 14 + 7 * |zl| + 2 * |ll| + 1 / 2 ^ 180 ∧
      |th| ≤ 29 / 20 * |wh| + 1 / 2 ^ 200 := by
  have hz0 := abs_nonneg zl
  have hh0 := abs_nonneg wh
  have hwhW : |wh| ≤ |wh + zl| + |zl| := by
    have := abs_sub (wh + zl) zl; rwa [show wh + zl - zl = wh by ring] at this
  -- `C1h + C2h·wh`, split
  have huu : |C2h * wh| ≤ 3 / 4 * (1 / 255) := pm hC2h hwh
  obtain ⟨euu', buu⟩ := fk_err euu huu
  have hul' : |ul| ≤ 1 / 2 ^ 60 := by
    rw [show ul = -(uu - C2h * wh) by linarith only [hul], abs_neg]; linarith only [euu']
  have hp1in : |C1h + uu| ≤ 1443 / 1000 + (3 / 4 * (1 / 255) + 1 / 9007199254740992 *
      (3 / 4 * (1 / 255)) + 1 / 2 ^ 200) := fk_abs_add hC1h buu
  obtain ⟨ep1', bp1⟩ := fk_err ep1 hp1in
  have hp1h : |p1h| ≤ 1447 / 1000 := by linarith only [bp1]
  have hp1e : |p1e| ≤ 1 / 2 ^ 52 := by
    rw [show p1e = -(p1h - (C1h + uu)) by linarith only [hp1], abs_neg]; linarith only [ep1']
  -- `q`
  have hwh128 : |wh| ≤ 1 / 128 := hwh.trans (by norm_num)
  have hw128 : |wh + zl| ≤ 1 / 128 := hw.trans (by norm_num)
  have hQh := hornR_le hwh128 _ hCs
  have hq' : |q| ≤ 52 / 100 := by
    have := abs_le_of_sub hq; linarith only [this, hQh]
  -- `lo`, `tl`
  obtain ⟨hlo, blo⟩ := l64_lo (hwh.trans (by norm_num)) hzl hq' hp1e hul' hC1l hC2l hC2h
    eg em eb e1 e2 e3 e4 e5 e6 elo
  have ht1b : |t1| ≤ 1 / 2 ^ 52 * |wh| + 1 / 2 ^ 200 := by
    have hwp : |wh * p1h| ≤ |wh| * (1447 / 1000) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp1h hh0
    rw [ht1, abs_sub_comm]; linarith only [eth, hwp, hh0]
  obtain ⟨htl, btl⟩ := l64_tl blo (hp1h.trans (by norm_num)) ht1b eg2 em2 em3 es3 etl
  -- `p1h + lo` against `P(w)`
  have hQ := hornR_lip hwh128 hw128 _ hCs
  rw [show wh - (wh + zl) = -zl by ring, abs_neg] at hQ
  have hP := l64_P (C1l := C1l) hp1 hul hw hzl hq' hC2l hq hQ
  set W := |wh + zl| with hWd
  have hW0 : 0 ≤ W := abs_nonneg _
  have hexp : (wh + zl) * hornR [C1h + C1l, C2h + C2l, C3, C4, C5, C6, C7, C8, C9] (wh + zl) =
      (wh + zl) * (C1h + C1l + (C2h + C2l) * (wh + zl) +
        (wh + zl) ^ 2 * hornR [C3, C4, C5, C6, C7, C8, C9] (wh + zl)) := by
    simp only [hornR]; ring
  set LO := p1e + ul + C1l + C2l * wh + C2h * zl + wh * (wh + (zl + zl)) * q with hLOd
  set Pw := (wh + zl) * hornR [C1h + C1l, C2h + C2l, C3, C4, C5, C6, C7, C8, C9] (wh + zl) with hPwd
  have hthl : |th + tl - Pw| ≤ 16 * W / 2 ^ 69 + |zl| / 2 ^ 49 + 1 / 2 ^ 189 := by
    have e : th + tl - Pw = (tl - (t1 + (wh + zl) * lo + zl * p1h)) + (wh + zl) * (lo - LO) +
        ((wh + zl) * (p1h + LO) - (wh + zl) * (C1h + C1l + (C2h + C2l) * (wh + zl) +
          (wh + zl) ^ 2 * hornR [C3, C4, C5, C6, C7, C8, C9] (wh + zl))) := by
      rw [hexp, ht1]; ring
    rw [e]
    have hm : |(wh + zl) * (lo - LO)| ≤ W * (1 / 2 ^ 67) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hlo hW0
    have := abs_add_le ((tl - (t1 + (wh + zl) * lo + zl * p1h)) + (wh + zl) * (lo - LO))
      ((wh + zl) * (p1h + LO) - (wh + zl) * (C1h + C1l + (C2h + C2l) * (wh + zl) +
          (wh + zl) ^ 2 * hornR [C3, C4, C5, C6, C7, C8, C9] (wh + zl)))
    have := abs_add_le (tl - (t1 + (wh + zl) * lo + zl * p1h)) ((wh + zl) * (lo - LO))
    linarith
  -- the last sums
  have he : |e| ≤ 1 / 9007199254740992 * |s0 + th| + 1 / 2 ^ 200 := by
    rw [show e = -(h - (s0 + th)) by linarith only [hhe], abs_neg]; exact eh
  obtain ⟨hsum, bl⟩ := l64_sum hhe he ef el
  have habs := l64_abs (y := k + lam + ell) rfl hs0 hsum hthl hA btl
  refine ⟨habs, by linarith, ?_⟩
  have hwp : |wh * p1h| ≤ |wh| * (1447 / 1000) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp1h hh0
  obtain ⟨-, bth⟩ := fk_err eth hwp
  linarith

end Mathri.Log2
