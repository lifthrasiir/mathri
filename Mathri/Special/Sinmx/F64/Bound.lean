/-
The error of the kernels of `sinmx` up to `|x| = 2`, over the reals: with `Z = X²`, `z ≈ Z` and
`D = polyD`,

* `co_fma`: the coefficient `s + sl ≈ D`, `s` its head;
* `fma_real`: the value before the last rounding is `X·Z·D(Z)` within `2^-53·(0.003 + 0.0095·Z)·|X|·Z`;
* `polyD_sinmx`: `X·Z·D(Z)` against `sin X - X`.

`E` stands for the absolute part of a rounding error.
-/
module

public import Mathri.Special.Sinmx.Data
public import Mathri.Special.Sinmx.Spec
import Mathri.Special.Sinmx.Real
import Mathri.F64.Err
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Special.Sinmx.F64

open Mathri.Special.Sinmx.Data
open Mathri.F64 (pm abs_le_of_sub)

/-! ## The polynomial -/

/-- The part `polyQ` is small. -/
theorem polyQ_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 5) : |polyQ z| ≤ 1 / 5000 := by
  have k : ∀ i : ℕ, 0 ≤ z ^ i ∧ z ^ i ≤ 5 ^ i := fun i => ⟨pow_nonneg h0 i, pow_le_pow_left₀ h0 h1 i⟩
  have a1 := k 1
  have a2 := k 2
  have a3 := k 3
  have a4 := k 4
  have a5 := k 5
  have a6 := k 6
  have a7 := k 7
  norm_num at a1 a2 a3 a4 a5 a6 a7
  unfold polyQ qQ0 qQ1 qQ2 qQ3 qQ4 qQ5 qQ6 qQ7
  push_cast
  rw [abs_le]
  constructor <;>
    linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2, a7.1, a7.2]

private theorem term_lip {a b q : ℝ} (n : ℕ) (B : ℝ) (ha : |a| ≤ 5) (hb : |b| ≤ 5)
    (hB : |q| * (n * 5 ^ (n - 1)) ≤ B) : |q * a ^ n - q * b ^ n| ≤ B * |a - b| := by
  rw [← mul_sub, abs_mul]
  have h := abs_pow_sub_pow_le a b n
  have hm : max |a| |b| ^ (n - 1) ≤ 5 ^ (n - 1) :=
    pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le ha hb) _
  have h2 : |a ^ n - b ^ n| ≤ |a - b| * n * 5 ^ (n - 1) :=
    h.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  calc |q| * |a ^ n - b ^ n| ≤ |q| * (|a - b| * n * 5 ^ (n - 1)) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = |q| * (n * 5 ^ (n - 1)) * |a - b| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (abs_nonneg _)

theorem polyQ_lip {a b : ℝ} (ha : |a| ≤ 5) (hb : |b| ≤ 5) :
    |polyQ a - polyQ b| ≤ 1 / 300000 * |a - b| := by
  have e : polyQ a - polyQ b = ((qQ1 : ℝ) * a ^ 1 - qQ1 * b ^ 1) + ((qQ2 : ℝ) * a ^ 2 - qQ2 * b ^ 2) +
      ((qQ3 : ℝ) * a ^ 3 - qQ3 * b ^ 3) + ((qQ4 : ℝ) * a ^ 4 - qQ4 * b ^ 4) +
      ((qQ5 : ℝ) * a ^ 5 - qQ5 * b ^ 5) + ((qQ6 : ℝ) * a ^ 6 - qQ6 * b ^ 6) +
      ((qQ7 : ℝ) * a ^ 7 - qQ7 * b ^ 7) := by unfold polyQ; ring
  have t1 := term_lip (q := qQ1) 1 (28 / 10 ^ 7) ha hb (by unfold qQ1; push_cast; norm_num [abs_of_pos, abs_of_neg])
  have t2 := term_lip (q := qQ2) 2 (26 / 10 ^ 8) ha hb (by unfold qQ2; push_cast; norm_num [abs_of_pos, abs_of_neg])
  have t3 := term_lip (q := qQ3) 3 (2 / 10 ^ 8) ha hb (by unfold qQ3; push_cast; norm_num [abs_of_pos, abs_of_neg])
  have t4 := term_lip (q := qQ4) 4 (2 / 10 ^ 8) ha hb (by unfold qQ4; push_cast; norm_num [abs_of_pos, abs_of_neg])
  have t5 := term_lip (q := qQ5) 5 (2 / 10 ^ 8) ha hb (by unfold qQ5; push_cast; norm_num [abs_of_pos, abs_of_neg])
  have t6 := term_lip (q := qQ6) 6 (2 / 10 ^ 8) ha hb (by unfold qQ6; push_cast; norm_num [abs_of_pos, abs_of_neg])
  have t7 := term_lip (q := qQ7) 7 (2 / 10 ^ 8) ha hb (by unfold qQ7; push_cast; norm_num [abs_of_pos, abs_of_neg])
  rw [e]
  have h0 := abs_nonneg (a - b)
  have s1 := abs_add_le ((qQ1 : ℝ) * a ^ 1 - qQ1 * b ^ 1) ((qQ2 : ℝ) * a ^ 2 - qQ2 * b ^ 2)
  have s2 := abs_add_le (((qQ1 : ℝ) * a ^ 1 - qQ1 * b ^ 1) + ((qQ2 : ℝ) * a ^ 2 - qQ2 * b ^ 2))
    ((qQ3 : ℝ) * a ^ 3 - qQ3 * b ^ 3)
  have s3 := abs_add_le (((qQ1 : ℝ) * a ^ 1 - qQ1 * b ^ 1) + ((qQ2 : ℝ) * a ^ 2 - qQ2 * b ^ 2) +
    ((qQ3 : ℝ) * a ^ 3 - qQ3 * b ^ 3)) ((qQ4 : ℝ) * a ^ 4 - qQ4 * b ^ 4)
  have s4 := abs_add_le (((qQ1 : ℝ) * a ^ 1 - qQ1 * b ^ 1) + ((qQ2 : ℝ) * a ^ 2 - qQ2 * b ^ 2) +
    ((qQ3 : ℝ) * a ^ 3 - qQ3 * b ^ 3) + ((qQ4 : ℝ) * a ^ 4 - qQ4 * b ^ 4)) ((qQ5 : ℝ) * a ^ 5 - qQ5 * b ^ 5)
  have s5 := abs_add_le (((qQ1 : ℝ) * a ^ 1 - qQ1 * b ^ 1) + ((qQ2 : ℝ) * a ^ 2 - qQ2 * b ^ 2) +
    ((qQ3 : ℝ) * a ^ 3 - qQ3 * b ^ 3) + ((qQ4 : ℝ) * a ^ 4 - qQ4 * b ^ 4) +
    ((qQ5 : ℝ) * a ^ 5 - qQ5 * b ^ 5)) ((qQ6 : ℝ) * a ^ 6 - qQ6 * b ^ 6)
  have s6 := abs_add_le (((qQ1 : ℝ) * a ^ 1 - qQ1 * b ^ 1) + ((qQ2 : ℝ) * a ^ 2 - qQ2 * b ^ 2) +
    ((qQ3 : ℝ) * a ^ 3 - qQ3 * b ^ 3) + ((qQ4 : ℝ) * a ^ 4 - qQ4 * b ^ 4) +
    ((qQ5 : ℝ) * a ^ 5 - qQ5 * b ^ 5) + ((qQ6 : ℝ) * a ^ 6 - qQ6 * b ^ 6)) ((qQ7 : ℝ) * a ^ 7 - qQ7 * b ^ 7)
  linarith only [t1, t2, t3, t4, t5, t6, t7, s1, s2, s3, s4, s5, s6, h0]

/-- `z²·polyQ z` for `z` near `Z`. -/
theorem zzQ_lip {z Z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 5) (H0 : 0 ≤ Z) (H1 : Z ≤ 4) (hz : z ≤ 1001 / 1000 * Z) :
    |Z * Z * polyQ Z - z * z * polyQ z| ≤ |Z - z| * (Z * (43 / 100000)) := by
  have hq := polyQ_le H0 (H1.trans (by norm_num))
  have hl := polyQ_lip (a := Z) (b := z) (by rw [abs_of_nonneg H0]; linarith only [H1])
    (by rw [abs_of_nonneg h0]; exact h1)
  rw [show Z * Z * polyQ Z - z * z * polyQ z = (Z - z) * ((Z + z) * polyQ Z) +
    (z * z) * (polyQ Z - polyQ z) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (Z - z), abs_mul (z * z), abs_mul (Z + z), abs_of_nonneg (add_nonneg H0 h0),
    abs_of_nonneg (mul_nonneg h0 h0)]
  have d0 := abs_nonneg (Z - z)
  have a1 : (Z + z) * |polyQ Z| ≤ 2001 / 1000 * Z * (1 / 5000) :=
    mul_le_mul (by linarith only [hz]) hq (abs_nonneg _) (by linarith only [H0])
  have a2 := mul_le_mul_of_nonneg_left a1 d0
  have a3 : z * z ≤ 401 / 100 * Z := by
    have := mul_le_mul hz (hz.trans (by linarith only [H1] : _ ≤ (4004 / 1000 : ℝ))) h0 (by linarith only [H0])
    linarith only [this, H0]
  have a4 := mul_le_mul a3 hl (abs_nonneg _) (by linarith only [H0])
  have a5 := mul_nonneg d0 H0
  linarith only [a2, a4, a5]

theorem polyD_eq (z : ℝ) : polyD z = (qC0h : ℝ) + qC0l + qC1 * z + z * z * polyQ z := by
  unfold polyD; ring

/-- `X·Z·D(Z)` against `sin X - X`, whose magnitude is at least `|X|·Z/8`. -/
theorem polyD_sinmx {X : ℝ} (h : X * X ≤ 4) :
    |X * (X * X * polyD (X * X)) - sinmxR X| ≤ 1 / 2 ^ 53 * (1 / 50 * (|X| * (X * X))) ∧
      |X| * (X * X) ≤ 8 * |sinmxR X| := by
  have h0 := mul_self_nonneg X
  obtain ⟨S, hS, hT⟩ := sinmx_S X
  have hp := polyD_tay h0 (h.trans (by norm_num))
  rw [sq] at hT
  have hr : (X * X) ^ 11 / 15511210043330985984000000 ≤ 28 / 100 / 10 ^ 18 := by
    have := pow_le_pow_left₀ h0 h 11
    rw [div_le_iff₀ (by norm_num)]; exact this.trans (by norm_num)
  have h1 : |polyD (X * X) - S| ≤ 1 / 2 ^ 53 * (1 / 50) := by
    have := abs_sub_le (polyD (X * X)) (tay (X * X)) S
    rw [abs_sub_comm (tay _) S] at this
    norm_num at hr hp ⊢
    linarith only [this, hp, hT, hr]
  have hpos := mul_nonneg (abs_nonneg X) h0
  have e : ∀ v : ℝ, |X * (X * X * v)| = |X| * (X * X) * |v| := fun v => by
    rw [abs_mul, abs_mul, abs_of_nonneg h0]; ring
  have hS' : sinmxR X = X * (X * X * S) := by rw [hS]; ring
  constructor
  · rw [hS', ← mul_sub, ← mul_sub, e]
    have := mul_le_mul_of_nonneg_left h1 hpos
    linarith only [this]
  · rw [hS', e]
    have hD : polyD (X * X) ≤ -(13 / 100) := by
      have q := (abs_le.1 (polyQ_le h0 (h.trans (by norm_num)))).2
      have q1 := mul_le_mul_of_nonneg_left q (mul_nonneg h0 h0)
      have q2 := mul_le_mul_of_nonneg_left h h0
      rw [polyD_eq]
      unfold qC0h qC0l qC1; push_cast
      linarith only [q1, q2, h, h0]
    have : 1 / 8 ≤ |S| := by
      have a := (abs_le.1 h1).1
      rw [abs_of_nonpos (by norm_num at a ⊢; linarith only [a, hD])]
      norm_num at a ⊢; linarith only [a, hD]
    have := mul_le_mul_of_nonneg_left this hpos
    linarith only [this]

/-! ## With FMA -/

/-- The bound of a rounding. -/
theorem rd {r v B E : ℝ} (h : |r - v| ≤ 1 / 2 ^ 53 * |v| + E) (hv : |v| ≤ B) :
    |r - v| ≤ 1 / 2 ^ 53 * B + E := by linarith only [h, hv]

/-- `z2·q ≈ z²·Q`. -/
theorem z2q {z z2 q Q E : ℝ} (z0 : 0 ≤ z) (hE : E ≤ 1 / 2 ^ 150)
    (hQ : |Q| ≤ 1 / 5000) (hq : |q - Q| ≤ 1 / 2 ^ 53 * (68 / 100000))
    (hz2 : |z2 - z * z| ≤ 1 / 2 ^ 53 * |z * z| + E) :
    |z2 * q - z * z * Q| ≤ 1 / 2 ^ 53 * (z * z * (89 / 100000)) + 1 / 2 ^ 150 := by
  have w0 := mul_nonneg z0 z0
  have hqb := abs_le_of_sub hq
  rw [abs_of_nonneg w0] at hz2
  rw [show z2 * q - z * z * Q = (z2 - z * z) * q + z * z * (q - Q) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg w0]
  have a1 := mul_le_mul hz2 (show |q| ≤ 201 / 1000000 by linarith only [hqb, hQ])
    (abs_nonneg _) ((abs_nonneg _).trans hz2)
  have a2 := mul_le_mul_of_nonneg_left hq w0
  linarith only [a1, a2, hE, w0]

theorem co_fma {z s d t1 t z2 q Q sl C0h C0l C1 E : ℝ} (z0 : 0 ≤ z) (z4 : z ≤ 5)
    (hE : E ≤ 1 / 2 ^ 150) (h0h : |C0h| ≤ 17 / 100) (h0l : |C0l| ≤ 1 / 2 ^ 56) (h1 : |C1| ≤ 1 / 100)
    (hQ : |Q| ≤ 1 / 5000) (hq : |q - Q| ≤ 1 / 2 ^ 53 * (68 / 100000))
    (hs : |s - (C1 * z + C0h)| ≤ 1 / 2 ^ 53 * |C1 * z + C0h| + E) (hd : d = C0h - s)
    (ht1 : |t1 - (C1 * z + d)| ≤ 1 / 2 ^ 53 * |C1 * z + d| + E)
    (ht : |t - (t1 + C0l)| ≤ 1 / 2 ^ 53 * |t1 + C0l| + E)
    (hz2 : |z2 - z * z| ≤ 1 / 2 ^ 53 * |z * z| + E)
    (hsl : |sl - (z2 * q + t)| ≤ 1 / 2 ^ 53 * |z2 * q + t| + E) :
    |s + sl - (C0h + C0l + C1 * z + z * z * Q)| ≤ 1 / 2 ^ 53 * (z * z * (110 / 100000)) + 1 / 2 ^ 100 ∧
      |sl| ≤ z * z * (201 / 1000000) + 1 / 2 ^ 52 ∧ |s - (C1 * z + C0h)| ≤ 1 / 2 ^ 54 ∧ |s| ≤ 1 / 4 := by
  have w0 := mul_nonneg z0 z0
  have hc : |C1 * z| ≤ 1 / 20 := (pm h1 (by rw [abs_of_nonneg z0]; exact z4)).trans (by norm_num : (1 : ℝ) / 100 * 5 ≤ 1 / 20)
  have b1 := abs_add_le (C1 * z) C0h
  have hs' : |s - (C1 * z + C0h)| ≤ 1 / 2 ^ 54 := by linarith only [hs, b1, hc, h0h, hE]
  have hs2 : |s| ≤ 1 / 4 := by
    have := abs_le_of_sub hs'; linarith only [this, b1, hc, h0h]
  have b2 : |C1 * z + d| ≤ 1 / 2 ^ 54 := by
    rw [hd, show C1 * z + (C0h - s) = -(s - (C1 * z + C0h)) by ring, abs_neg]; exact hs'
  have ht1' := rd ht1 b2
  have b3 : |t1 + C0l| ≤ 1 / 2 ^ 53 := by
    have k1 := abs_le_of_sub ht1'
    have k2 := abs_add_le t1 C0l
    linarith only [k1, k2, b2, h0l, hE]
  have ht' := rd ht b3
  have e1 := z2q z0 hE hQ hq hz2
  have hQ' : |z * z * Q| ≤ z * z * (1 / 5000) := by
    rw [abs_mul, abs_of_nonneg w0]; exact mul_le_mul_of_nonneg_left hQ w0
  have b4 := abs_le_of_sub e1
  have b5 := abs_add_le (z2 * q) t
  have b6 := abs_le_of_sub ht'
  have w5 : z * z ≤ 25 := (mul_le_mul z4 z4 z0 (by norm_num)).trans (by norm_num)
  have b7 : |z2 * q + t| ≤ z * z * (2005 / 10000000) + 1 / 2 ^ 53 * (101 / 100) := by
    linarith only [b4, b5, b6, b3, hE, hQ', w0]
  have hsl' := rd hsl b7
  refine ⟨?_, ?_, hs', hs2⟩
  · rw [show s + sl - (C0h + C0l + C1 * z + z * z * Q) = (sl - (z2 * q + t)) + (z2 * q - z * z * Q) +
      (t - (t1 + C0l)) + (t1 - (C1 * z + d)) by rw [hd]; ring]
    refine (Mathri.F64.abs_add4 _ _ _ _).trans ?_
    linarith only [hsl', e1, ht', ht1', hE, w0]
  · have := abs_le_of_sub hsl'
    linarith only [this, b4, b5, b6, b3, hE, hQ', w0]

/-- **The kernel with FMA**, before the last rounding. -/
theorem fma_real {X Z z ze s d sl p pe s2 e1 g y0 C0h C0l C1 E : ℝ} (hZ : Z = X * X) (hZ4 : Z ≤ 4)
    (z0 : 0 ≤ z) (hE : E ≤ 1 / 2 ^ 150) (hE1 : E ≤ 1 / 2 ^ 70 * Z)
    (hE2 : E ≤ 1 / 2 ^ 70 * (|X| * Z)) (h0h : |C0h| ≤ 17 / 100) (h0l : |C0l| ≤ 1 / 2 ^ 56)
    (h1 : |C1| ≤ 1 / 100) (hz : |z - Z| ≤ 1 / 2 ^ 53 * |Z| + E) (hze : ze = Z - z) (hd : d = C0h - s)
    (hco : |s + sl - (C0h + C0l + C1 * z + z * z * polyQ z)| ≤
      1 / 2 ^ 53 * (z * z * (110 / 100000)) + 1 / 2 ^ 100)
    (hslb : |sl| ≤ z * z * (201 / 1000000) + 1 / 2 ^ 52) (hs' : |s - (C1 * z + C0h)| ≤ 1 / 2 ^ 54)
    (hsb : |s| ≤ 1 / 4) (hp : |p - z * s| ≤ 1 / 2 ^ 53 * |z * s| + E) (hpe : pe = z * s - p)
    (hs2 : |s2 - (s - d)| ≤ 1 / 2 ^ 53 * |s - d| + E)
    (he1 : |e1 - (ze * s2 + pe)| ≤ 1 / 2 ^ 53 * |ze * s2 + pe| + E)
    (hg : |g - (z * sl + e1)| ≤ 1 / 2 ^ 53 * |z * sl + e1| + E)
    (hy : |y0 - X * g| ≤ 1 / 2 ^ 53 * |X * g| + E) :
    |X * p + y0 - X * (Z * (C0h + C0l + C1 * Z + Z * Z * polyQ Z))| ≤
      1 / 2 ^ 53 * (|X| * Z * (3 / 1000 + Z * (95 / 10000))) := by
  have Z0 : 0 ≤ Z := by rw [hZ]; exact mul_self_nonneg X
  rw [abs_of_nonneg Z0] at hz
  have dz : |Z - z| ≤ 1 / 2 ^ 53 * (Z * (1001 / 1000)) := by
    rw [abs_sub_comm]; linarith only [hz, hE1, Z0]
  have zZ : z ≤ 1001 / 1000 * Z := by
    have := (abs_le.1 dz).1; linarith only [this, Z0]
  have z5 : z ≤ 5 := by linarith only [zZ, hZ4]
  have w0 := mul_nonneg z0 z0
  have w1 : z * z ≤ 401 / 100 * Z := by
    have := mul_le_mul zZ (zZ.trans (by linarith only [hZ4] : _ ≤ (4004 / 1000 : ℝ))) z0 (by linarith only [Z0])
    linarith only [this, Z0]
  have ZZ : Z * Z ≤ 4 * Z := mul_le_mul_of_nonneg_right hZ4 Z0
  -- the small pieces
  have zs : |z * s| ≤ Z * (251 / 1000) := by
    rw [abs_mul, abs_of_nonneg z0]
    have := mul_le_mul zZ hsb (abs_nonneg _) (by linarith only [Z0]); linarith only [this, Z0]
  have pb : |pe| ≤ 1 / 2 ^ 53 * (Z * (252 / 1000)) := by
    rw [hpe, abs_sub_comm]; linarith only [hp, zs, hE1, Z0]
  have sd : |s - d| ≤ 7 / 10 := by
    rw [hd, show s - (C0h - s) = s + s - C0h by ring]
    have k1 := abs_sub (s + s) C0h
    have k2 := abs_add_le s s
    linarith only [k1, k2, hsb, h0h]
  have hs2' := rd hs2 sd
  have s2b : |s2| ≤ 1 := by have := abs_le_of_sub hs2'; linarith only [this, sd, hE]
  have s2e : |s2 - (C0h + 2 * (C1 * z))| ≤ 1 / 2 ^ 51 := by
    rw [show s2 - (C0h + 2 * (C1 * z)) = (s2 - (s - d)) + 2 * (s - (C1 * z + C0h)) by rw [hd]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith only [hs2', hs', hE]
  have zeb : |ze| ≤ 1 / 2 ^ 53 * (Z * (1001 / 1000)) := by rw [hze]; exact dz
  have zs2 := pm zeb s2b
  have b1 : |ze * s2 + pe| ≤ 1 / 2 ^ 53 * (Z * (1254 / 1000)) := by
    have := abs_add_le (ze * s2) pe; linarith only [this, zs2, pb, Z0]
  have he1' := rd he1 b1
  have e1b : |e1| ≤ 1 / 2 ^ 53 * (Z * (126 / 100)) := by
    have := abs_le_of_sub he1'; linarith only [this, b1, hE1, Z0]
  have zsl : |z * sl| ≤ Z * (z * z * (202 / 1000000)) + 1 / 2 ^ 53 * (Z * (2003 / 1000)) := by
    rw [abs_mul, abs_of_nonneg z0]
    have a := mul_le_mul zZ hslb (abs_nonneg _) (by linarith only [Z0])
    have b := mul_nonneg Z0 w0
    linarith only [a, b, Z0]
  have Zw : Z * (z * z) ≤ Z * (401 / 100 * Z) := mul_le_mul_of_nonneg_left w1 Z0
  have b2 : |z * sl + e1| ≤ Z * (Z * (82 / 100000)) + 1 / 2 ^ 53 * (Z * 4) := by
    have := abs_add_le (z * sl) e1
    linarith only [this, zsl, e1b, Zw, Z0, mul_nonneg Z0 Z0]
  have hg' := rd hg b2
  have gb : |g| ≤ Z * (Z * (83 / 100000)) + 1 / 2 ^ 53 * (Z * 5) := by
    have := abs_le_of_sub hg'
    linarith only [this, b2, hE1, Z0, mul_nonneg Z0 Z0]
  -- `p + g` against `Z·D(Z)`
  have lip := zzQ_lip z0 z5 Z0 hZ4 zZ
  have hQ := polyQ_le z0 z5
  have m1 : |z * (s + sl - (C0h + C0l + C1 * z + z * z * polyQ z))| ≤
      1 / 2 ^ 53 * (Z * (Z * (443 / 100000))) + 1 / 2 ^ 99 * Z := by
    rw [abs_mul, abs_of_nonneg z0]
    have a := mul_le_mul zZ hco (abs_nonneg _) (by linarith only [Z0])
    have b := mul_nonneg Z0 w0
    linarith only [a, b, Zw, Z0]
  have m2 := pm zeb s2e
  have m3 : |ze * (C0l + z * z * polyQ z + C1 * ze)| ≤
      1 / 2 ^ 53 * (Z * (Z * (81 / 100000))) + 1 / 2 ^ 105 * Z := by
    have c1 : |z * z * polyQ z| ≤ 401 / 100 * Z * (1 / 5000) := by
      rw [abs_mul, abs_of_nonneg w0]; exact mul_le_mul w1 hQ (abs_nonneg _) (by linarith only [Z0])
    have c2 := pm h1 zeb
    have c3 := abs_add_le (C0l + z * z * polyQ z) (C1 * ze)
    have c4 := abs_add_le C0l (z * z * polyQ z)
    have c5 : |C0l + z * z * polyQ z + C1 * ze| ≤ Z * (802 / 1000000) + 1 / 2 ^ 55 := by
      linarith only [c1, c2, c3, c4, h0l, Z0, hZ4]
    have c6 := pm zeb c5
    linarith only [c6, Z0, mul_nonneg Z0 Z0]
  have m4 : |Z * (Z * Z * polyQ Z - z * z * polyQ z)| ≤ 1 / 2 ^ 53 * (Z * (Z * (173 / 100000))) := by
    rw [abs_mul, abs_of_nonneg Z0]
    have a := mul_le_mul_of_nonneg_left (lip.trans (mul_le_mul_of_nonneg_right dz (by positivity))) Z0
    have b := mul_le_mul_of_nonneg_left ZZ Z0
    linarith only [a, b, mul_nonneg Z0 Z0]
  have G : |p + g - Z * (C0h + C0l + C1 * Z + Z * Z * polyQ Z)| ≤
      1 / 2 ^ 53 * (Z * (Z * (78 / 10000))) + 1 / 2 ^ 70 * (3 * Z) := by
    rw [show p + g - Z * (C0h + C0l + C1 * Z + Z * Z * polyQ Z) =
      (g - (z * sl + e1)) + (e1 - (ze * s2 + pe)) + z * (s + sl - (C0h + C0l + C1 * z + z * z * polyQ z)) +
      (ze * (s2 - (C0h + 2 * (C1 * z))) - ze * (C0l + z * z * polyQ z + C1 * ze) -
        Z * (Z * Z * polyQ Z - z * z * polyQ z)) by
      rw [hpe, show Z = z + ze by rw [hze]; ring]; ring]
    refine (Mathri.F64.abs_add4 _ _ _ _).trans ?_
    have a1 := abs_sub (ze * (s2 - (C0h + 2 * (C1 * z))) - ze * (C0l + z * z * polyQ z + C1 * ze))
      (Z * (Z * Z * polyQ Z - z * z * polyQ z))
    have a2 := abs_sub (ze * (s2 - (C0h + 2 * (C1 * z)))) (ze * (C0l + z * z * polyQ z + C1 * ze))
    linarith only [a1, a2, hg', he1', m1, m2, m3, m4, hE1, Z0, mul_nonneg Z0 Z0]
  -- times `X`
  have x0 := abs_nonneg X
  have Xg : |X * g| ≤ |X| * (Z * (Z * (83 / 100000)) + 1 / 2 ^ 53 * (Z * 5)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left gb x0
  have hy' := rd hy Xg
  rw [show X * p + y0 - X * (Z * (C0h + C0l + C1 * Z + Z * Z * polyQ Z)) =
    (y0 - X * g) + X * (p + g - Z * (C0h + C0l + C1 * Z + Z * Z * polyQ Z)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul X (p + g - _)]
  have a1 := mul_le_mul_of_nonneg_left G x0
  have a2 := mul_nonneg x0 Z0
  have a3 := mul_nonneg x0 (mul_nonneg Z0 Z0)
  linarith only [hy', a1, hE2, a2, a3]

end Mathri.Special.Sinmx.F64
