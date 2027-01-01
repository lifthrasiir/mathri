/-
The tiny exponents of the binary64 `powm1` with FMA in round-to-nearest (`tinyE_close`): `log |x|` as the head and tail that the kernel of
`log2` gives, not normalised (`natRaw_spec`), the quotient `(x^y - 1)/y` from it (`pairR_ok`), and its product with `y`,
scaled, within an ulp also where the result is subnormal (`prodUp_close`).
-/
module

public import Mathri.Special.Powm1.F64.EndsFn
import Mathri.Special.Powm1.F64.Tiny
import Mathri.Special.Powm1.F64.AnyPaths
import Mathri.Special.Powm1.F64.LogPair
import Mathri.Special.F64.XLogDdSpec
import Mathri.Log.F64.Spec
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Powm1.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow Mathri.Log
open Any (wUp wDn)

set_option exponentiation.threshold 2000

/-- **`log a`** from `log2 a ≈ h + l`, a head and a tail. -/
theorem natRaw_spec {h l : Binary64} {Y : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hk : |val h + val l - Y| ≤ 37 / 2 ^ 69 * |Y|) (hl : |val l| ≤ 1 / 2 ^ 12 * |Y|) (h1 : 1 / 2 ^ 53 ≤ |Y|)
    (h2 : |Y| ≤ 1074) :
    let g := h * d64 wLnH
    let d := ExecFloat.Binary.fma h (d64 wLnH) (-g) + (h * d64 wLnL + l * d64 wLnH)
    Fin64 g ∧ Fin64 d ∧ |val g + val d - Y * Real.log 2| ≤ 1 / 2 ^ 62 * |Y * Real.log 2| ∧
      |val d| ≤ 1 / 2 ^ 11 * |Y * Real.log 2| := by
  intro g d
  obtain ⟨fH, fL, hL, hLL, hH1, hH2⟩ := lnw64_spec
  have l0 := Mathri.Real.log2_pos
  have l2 : 6931 / 10000 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have t0 := abs_nonneg Y
  have aH : |val (d64 wLnH)| ≤ 7 / 10 := by rw [abs_of_nonneg (by linarith only [hH1])]; exact hH2
  have hb : |val h| ≤ 101 / 100 * |Y| := by
    have q := abs_add_three (val h + val l - Y) Y (-val l)
    rw [show val h + val l - Y + Y + -val l = val h by ring, abs_neg] at q
    linarith only [q, hk, hl, t0]
  have hlo : 1 / 2 ^ 54 ≤ |val h| := by
    have q := abs_add_three (-(val h + val l - Y)) (val h) (val l)
    rw [show -(val h + val l - Y) + val h + val l = Y by ring, abs_neg] at q
    linarith only [q, hk, hl, h1]
  have m1 : |val h * val (d64 wLnH)| ≤ 71 / 100 * |Y| := by
    rw [abs_mul]; have := mul_le_mul hb aH (abs_nonneg _) (by positivity); linarith only [this, t0]
  have big : ∀ {v : ℝ}, |v| ≤ 2000 → |v| ≤ 2 ^ (1023 : ℤ) := fun hv => hv.trans (by norm_num)
  have fp : Fin64 g := mul_fin fh fH (big (by linarith only [m1, h2, t0]))
  obtain ⟨fT, vT⟩ := Any.fmaX .nearest fh fH
    (le_trans (by
      rw [show (1 : ℝ) / 2 ^ 54 = 2 ^ (-54 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hlo)
    (by
      rw [abs_of_nonneg (by linarith only [hH1])]
      refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-484 : ℤ) ≤ -1)) ?_
      norm_num; linarith only [hH1])
    (le_trans (by linarith only [m1, h2, t0] : 4 * |val h * val (d64 wLnH)| ≤ 2 ^ 12)
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  change Fin64 (ExecFloat.Binary.fma h (d64 wLnH) (-g)) at fT
  change val (ExecFloat.Binary.fma h (d64 wLnH) (-g)) = val h * val (d64 wLnH) - val g at vT
  have m2 : |val h * val (d64 wLnL)| ≤ 102 / 100 / 2 ^ 55 * |Y| := by
    rw [abs_mul]; have := mul_le_mul hb hLL (abs_nonneg _) (by positivity); linarith only [this, t0]
  have m3 : |val l * val (d64 wLnH)| ≤ 7 / 10 / 2 ^ 12 * |Y| := by
    rw [abs_mul]; have := mul_le_mul hl aH (abs_nonneg _) (by positivity); linarith only [this]
  have f2 : Fin64 (h * d64 wLnL) := mul_fin fh fL (big (by linarith only [m2, h2, t0]))
  have f3 : Fin64 (l * d64 wLnH) := mul_fin fl fH (big (by linarith only [m3, h2, t0]))
  have r1 := rn_err' (val h * val (d64 wLnH)); rw [← mul_val fp] at r1
  have r2 := rn_err' (val h * val (d64 wLnL)); rw [← mul_val f2] at r2
  have r3 := rn_err' (val l * val (d64 wLnH)); rw [← mul_val f3] at r3
  change |val g - _| ≤ _ at r1
  set T := ExecFloat.Binary.fma h (d64 wLnH) (-g)
  set a := h * d64 wLnL
  set b := l * d64 wLnH
  have a2 : |val a| ≤ 103 / 100 / 2 ^ 55 * |Y| := by
    have := abs_sub_abs_le_abs_sub (val a) (val h * val (d64 wLnL)); linarith only [this, r2, m2, h1]
  have a3 : |val b| ≤ 71 / 100 / 2 ^ 12 * |Y| := by
    have := abs_sub_abs_le_abs_sub (val b) (val l * val (d64 wLnH)); linarith only [this, r3, m3, h1]
  have ab := abs_add_le (val a) (val b)
  have fab : Fin64 (a + b) := add_fin f2 f3 (big (by linarith only [ab, a2, a3, h2, t0]))
  have r4 := rn_err' (val a + val b); rw [← add_val fab] at r4
  have a4 : |val (a + b)| ≤ 72 / 100 / 2 ^ 12 * |Y| := by
    have := abs_sub_abs_le_abs_sub (val (a + b)) (val a + val b); linarith only [this, r4, ab, a2, a3, h1]
  have aT : |val T| ≤ 36 / 100 / 2 ^ 52 * |Y| := by
    rw [vT, abs_sub_comm]; linarith only [r1, m1, h1]
  have tab := abs_add_le (val T) (val (a + b))
  have fq : Fin64 (T + (a + b)) := add_fin fT fab (big (by linarith only [tab, a4, aT, h2, t0]))
  have r5 := rn_err' (val T + val (a + b)); rw [← add_val fq] at r5
  have yl : |Y * Real.log 2| = |Y| * Real.log 2 := by rw [abs_mul, abs_of_pos l0]
  have yl2 := mul_le_mul_of_nonneg_left l2 t0
  refine ⟨fp, fq, ?_, ?_⟩
  · have n1 : |val h * (val (d64 wLnH) + val (d64 wLnL) - Real.log 2)| ≤ 2 / 2 ^ 108 * |Y| := by
      rw [abs_mul]; have := mul_le_mul hb hL (abs_nonneg _) (by positivity); linarith only [this, t0]
    have n2 : |val l * (val (d64 wLnH) - Real.log 2)| ≤ 1 / 2 ^ 66 * |Y| := by
      have : |val (d64 wLnH) - Real.log 2| ≤ 1 / 2 ^ 54 := by
        have a := abs_le.1 hL; have b := abs_le.1 hLL
        rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2]
      rw [abs_mul]
      have := mul_le_mul hl this (abs_nonneg _) (by positivity); linarith only [this, t0]
    have n3 : |(val h + val l - Y) * Real.log 2| ≤ 37 / 2 ^ 69 * (|Y| * Real.log 2) := by
      rw [abs_mul, abs_of_pos l0, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hk l0.le
    have q := abs_le.1 n1; have q2 := abs_le.1 n2; have q3 := abs_le.1 n3
    have q5 := abs_le.1 r2; have q6 := abs_le.1 r3; have q7 := abs_le.1 r4; have q8 := abs_le.1 r5
    rw [yl]
    generalize |Y| * Real.log 2 = M at *
    rw [abs_le]
    constructor <;> linarith only [q.1, q.2, q2.1, q2.2, q3.1, q3.2, vT, q5.1, q5.2, q6.1, q6.2, q7.1, q7.2,
      q8.1, q8.2, m2, m3, ab, a2, a3, tab, a4, aT, h1, yl2, t0]
  · have := abs_sub_abs_le_abs_sub (val (T + (a + b))) (val T + val (a + b))
    rw [yl]
    linarith only [this, r5, tab, a4, aT, h1, yl2, t0]

/-- **The quotient** `(e^(y·G) - 1)/y` from `g + d ≈ G` and `γ`, `G` rounded. -/
theorem pairR_ok {g d γ y : Binary64} {G : ℝ} (fd : Fin64 d) (fγ : Fin64 γ) (fy : Fin64 y) (hy0 : val y ≠ 0)
    (e : |val g + val d - G| ≤ 1 / 2 ^ 62 * |G|) (hd : |val d| ≤ 1 / 2 ^ 11 * |G|) (hγ : |val γ - G| ≤ 1 / 2 ^ 49 * |G|)
    (h1 : 1 / 2 ^ 54 ≤ |G|) (h2 : |G| ≤ 800) (ht : |val y * G| ≤ 1 / 2 ^ 30) :
    let c := d + γ * ((y * d64 wHalf) * γ)
    Fin64 c ∧ |val c| ≤ |val g| / 2 ^ 10 ∧ 99 / 100 * |G| ≤ |val g| ∧ |val g| ≤ 101 / 100 * |G| ∧
      |val g + val c - (Real.exp (val y * G) - 1) / val y| ≤ |(Real.exp (val y * G) - 1) / val y| / 2 ^ 60 := by
  intro c
  obtain ⟨fH, vH⟩ : Fin64 (d64 wHalf) ∧ val (d64 wHalf) = 1 / 2 := by
    obtain ⟨f, v⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have t0 := abs_nonneg G
  have big : ∀ {v : ℝ}, |v| ≤ 2000 → |v| ≤ 2 ^ (1023 : ℤ) := fun hv => hv.trans (by norm_num)
  have gu : |val g| ≤ 101 / 100 * |G| := by
    have q := abs_add_three (val g + val d - G) G (-val d)
    rw [show val g + val d - G + G + -val d = val g by ring, abs_neg] at q
    linarith only [q, e, hd, t0]
  have gl : 99 / 100 * |G| ≤ |val g| := by
    have q := abs_add_three (-(val g + val d - G)) (val g) (val d)
    rw [show -(val g + val d - G) + val g + val d = G by ring, abs_neg] at q
    linarith only [q, e, hd, t0]
  have γu : |val γ| ≤ 101 / 100 * |G| := by
    have := abs_sub_abs_le_abs_sub (val γ) G; linarith only [this, hγ, t0]
  -- `y/2`
  have y24 : |val y| ≤ 2 ^ 24 := by
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (val y))
    rw [← abs_mul] at this
    linarith only [this, ht]
  have k0 : |val y * val (d64 wHalf)| ≤ 2 ^ 23 := by
    rw [vH, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [y24]
  have f1 : Fin64 (y * d64 wHalf) := mul_fin fy fH (k0.trans (by
    rw [show (2 : ℝ) ^ 23 = 2 ^ (23 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have r1 : |val (y * d64 wHalf) - val y / 2| ≤ |val y| / 2 ^ 53 + 1 / 2 ^ 130 := by
    have := rn_err' (val y * val (d64 wHalf)); rw [← mul_val f1, vH] at this
    rw [show val y * (1 / 2) = val y / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    linarith only [this, abs_nonneg (val y)]
  set H := y * d64 wHalf
  -- `w = y·G/2`
  have yG : |val y| * |G| = |val y * G| := (abs_mul _ _).symm
  have k1 : |val H * val γ - val y * G / 2| ≤ 1 / 2 ^ 78 := by
    have a1 := abs_add_le ((val H - val y / 2) * val γ) (val y / 2 * (val γ - G))
    rw [show (val H - val y / 2) * val γ + val y / 2 * (val γ - G) = val H * val γ - val y * G / 2 by ring,
      abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at a1
    have a2 := mul_le_mul r1 γu (abs_nonneg _) (by positivity)
    have a3 := mul_le_mul_of_nonneg_left hγ (by positivity : 0 ≤ |val y| / 2)
    have a4 : (|val y| / 2 ^ 53 + 1 / 2 ^ 130) * (101 / 100 * |G|) =
      101 / 100 / 2 ^ 53 * (|val y| * |G|) + 101 / 100 / 2 ^ 130 * |G| := by ring
    have a5 : |val y| / 2 * (1 / 2 ^ 49 * |G|) = 1 / 2 ^ 50 * (|val y| * |G|) := by ring
    rw [a4] at a2; rw [a5] at a3; rw [yG] at a2 a3
    linarith only [a1, a2, a3, ht, h2]
  have k1a : |val y * G / 2| ≤ 1 / 2 ^ 31 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [ht]
  have k1b : |val H * val γ| ≤ 51 / 100 / 2 ^ 30 := by
    have := abs_sub_abs_le_abs_sub (val H * val γ) (val y * G / 2); linarith only [this, k1, k1a]
  have f2 : Fin64 (H * γ) := mul_fin f1 fγ (big (by linarith only [k1b]))
  have r2 := rn_err' (val H * val γ); rw [← mul_val f2] at r2
  have b2 : |val (H * γ) - val y * G / 2| ≤ 1 / 2 ^ 77 := by
    have := abs_sub_le (val (H * γ)) (val H * val γ) (val y * G / 2); linarith only [this, r2, k1, k1b]
  have b2a : |val (H * γ)| ≤ 52 / 100 / 2 ^ 30 := by
    have := abs_sub_abs_le_abs_sub (val (H * γ)) (val y * G / 2); linarith only [this, b2, k1a]
  set w := H * γ
  have k3a : |val γ * val w| ≤ 53 / 100 / 2 ^ 30 * |G| := by
    rw [abs_mul]; have := mul_le_mul γu b2a (abs_nonneg _) (by positivity); linarith only [this, t0]
  have f3 : Fin64 (γ * w) := mul_fin fγ f2 (big (by linarith only [k3a, h2, t0]))
  have r3 := rn_err' (val γ * val w); rw [← mul_val f3] at r3
  have b3 : |val γ * val w - G * (val y * G / 2)| ≤ 1 / 2 ^ 75 * |G| := by
    have a1 := abs_add_le (val γ * (val w - val y * G / 2)) ((val γ - G) * (val y * G / 2))
    rw [show val γ * (val w - val y * G / 2) + (val γ - G) * (val y * G / 2) = val γ * val w - G * (val y * G / 2) by
      ring, abs_mul, abs_mul] at a1
    have a2 := mul_le_mul γu b2 (abs_nonneg _) (by positivity)
    have a4 := mul_le_mul hγ k1a (abs_nonneg _) (by positivity)
    linarith only [a1, a2, a4, t0]
  have b3a : |val (γ * w)| ≤ 54 / 100 / 2 ^ 30 * |G| := by
    have := abs_sub_abs_le_abs_sub (val (γ * w)) (val γ * val w); linarith only [this, r3, k3a, h1]
  have dw := abs_add_le (val d) (val (γ * w))
  have f4 : Fin64 c := add_fin fd f3 (big (by linarith only [dw, hd, b3a, h2, t0]))
  have r4 := rn_err' (val d + val (γ * w)); rw [← add_val f4] at r4
  change |val c - _| ≤ _ at r4
  have q := quot_real hy0 ht
  set Z := (Real.exp (val y * G) - 1) / val y
  have GZ : |G * (1 + val y * G / 2) - G| ≤ 1 / 2 ^ 31 * |G| := by
    rw [show G * (1 + val y * G / 2) - G = val y * G / 2 * G by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right k1a t0
  have Zl : 99 / 100 * |G| ≤ |Z| := by
    have a1 := abs_sub_le Z (G * (1 + val y * G / 2)) G
    have a2 := abs_sub_abs_le_abs_sub G Z
    rw [abs_sub_comm] at a2; linarith only [a1, a2, q, GZ, t0]
  refine ⟨f4, ?_, gl, gu, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val c) (val d + val (γ * w))
    linarith only [this, r4, dw, hd, b3a, gl, h1]
  · have q1 := abs_le.1 e; have q2 := abs_le.1 r3; have q3 := abs_le.1 b3; have q4 := abs_le.1 r4; have q5 := abs_le.1 q
    have e' : G * (1 + val y * G / 2) = G + G * (val y * G / 2) := by ring
    rw [e'] at q5
    generalize G * (val y * G / 2) = V at *
    have tot : |val g + val c - Z| ≤ 9 / 10 / 2 ^ 60 * |G| := by
      rw [abs_le]
      constructor <;> linarith only [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, k3a, dw, hd, b3a, h1]
    linarith only [tot, Zl, t0]

/-- **The product** with `y`, scaled, for a value of any size. -/
theorem prodUp_close {y g c : Binary64} {Z : ℝ} (fy : Fin64 y) (hy0 : val y ≠ 0) (hy : |val y| ≤ 2 ^ 64) (fg : Fin64 g)
    (fc : Fin64 c) (g0 : 1 / 2 ^ 58 ≤ |val g|) (g1 : |val g| ≤ 2 ^ 11) (hc : |val c| ≤ |val g| / 2 ^ 10)
    (e : |val g + val c - Z| ≤ |Z| / 2 ^ 60) (ht : |val y * Z| ≤ 1) :
    let Y := y * d64 wUp
    let p := Y * g
    Close64 ((p + ExecFloat.Binary.fma Y c (ExecFloat.Binary.fma Y g (-p))) * d64 wDn) (val y * Z) 0 := by
  intro Y p
  obtain ⟨fU, vU⟩ : Fin64 (d64 wUp) ∧ val (d64 wUp) = 2 ^ (600 : ℤ) := by
    obtain ⟨f, v⟩ := of_decodes (w := wUp) (q := 2 ^ (600 : ℤ)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fD, vD⟩ : Fin64 (d64 wDn) ∧ val (d64 wDn) = 2 ^ (-600 : ℤ) := by
    obtain ⟨f, v⟩ := of_decodes (w := wDn) (q := 2 ^ (-600 : ℤ)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have P0 : (0 : ℝ) < 2 ^ (600 : ℤ) := two_zpow_pos _
  have P1 : (2 : ℝ) ^ (600 : ℤ) = 2 ^ 600 := by norm_num
  have ymin : (2 : ℝ) ^ (-1074 : ℤ) ≤ |val y| := by
    obtain ⟨n, e, hn, -, he⟩ := onGrid_val fy
    have n0 : n ≠ 0 := by rintro rfl; exact hy0 (by rw [hn]; simp)
    rw [hn, abs_mul, abs_of_pos (two_zpow_pos e)]
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs n0
    exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left (two_zpow_pos _).le h1)
  have aY : |val y * 2 ^ (600 : ℤ)| = |val y| * 2 ^ (600 : ℤ) := by rw [abs_mul, abs_of_pos P0]
  obtain ⟨fY, vY⟩ := mulM_exact .nearest fy fU (by
      rw [vU, aY, P1]
      refine (mul_le_mul_of_nonneg_right hy (by positivity)).trans ?_
      rw [← pow_add]
      exact (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans Any.big1023) (by
      obtain ⟨M, e, hv, hM, he⟩ := onGrid_val fy
      refine ⟨M, e + 600, ?_, hM, by omega⟩
      rw [vU, hv, zpow_add₀ (by norm_num), mul_assoc])
  change Fin64 Y at fY
  rw [vU] at vY
  change val Y = _ at vY
  have Y0 : (2 : ℝ) ^ (-474 : ℤ) ≤ |val Y| := by
    rw [vY, aY, show (-474 : ℤ) = -1074 + 600 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_right ymin P0.le
  have Y1 : |val Y| ≤ 2 ^ 664 := by
    rw [vY, aY, P1, show (664 : ℕ) = 64 + 600 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right hy (by positivity)
  set T := |val Y * val g| with hT
  have eT : T = |val Y| * |val g| := abs_mul _ _
  have Tlo : 1 / 2 ^ 532 ≤ T := by
    rw [eT]
    refine le_trans (le_of_eq ?_) (mul_le_mul Y0 g0 (by positivity) (abs_nonneg _))
    rw [show (2 : ℝ) ^ (-474 : ℤ) = 1 / 2 ^ 474 by norm_num, div_mul_div_comm, one_mul, ← pow_add]
  have T0 : 0 < T := lt_of_lt_of_le (by positivity) Tlo
  have big : 4 * T ≤ 2 ^ 1000 := by
    have : T ≤ 2 ^ 675 := by rw [eT]; exact (mul_le_mul Y1 g1 (abs_nonneg _) (by positivity)).trans (by rw [← pow_add])
    refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have tiny : (1 : ℝ) / 2 ^ 1073 ≤ T / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right Tlo (by positivity))
    rw [div_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fp, ep⟩ := Any.mulE .nearest fY fg (by rw [← hT]; linarith only [big, T0])
  obtain ⟨fe, ve⟩ := Any.fmaX .nearest fY fg (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) Y0)
    (le_trans (by
      rw [show (1 : ℝ) / 2 ^ 58 = 2 ^ (-58 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) g0) (by rw [← hT]; exact big)
  rw [← hT] at ep
  change Fin64 p at fp
  change |val p - _| ≤ _ at ep
  change Fin64 (ExecFloat.Binary.fma Y g (-p)) at fe
  change val (ExecFloat.Binary.fma Y g (-p)) = val Y * val g - val p at ve
  set r := ExecFloat.Binary.fma Y g (-p)
  have be : |val r| ≤ T / 2 ^ 51 := by rw [ve, abs_sub_comm]; linarith only [ep, tiny, T0]
  have bc : |val Y * val c| ≤ T / 2 ^ 10 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hc (abs_nonneg (val Y))
    rw [eT]; linarith only [this]
  have b1 : |val Y * val c + val r| ≤ T * (11 / 10 / 2 ^ 10) := by
    refine (abs_add_le _ _).trans ?_; linarith only [be, bc, T0]
  obtain ⟨fq, eq⟩ := Any.fmaE' .nearest fY fc fe (by linarith only [b1, big, T0])
  change Fin64 (ExecFloat.Binary.fma Y c r) at fq
  change |val (ExecFloat.Binary.fma Y c r) - _| ≤ _ at eq
  set q := ExecFloat.Binary.fma Y c r
  have e4 := eq.trans (show _ ≤ T * (12 / 10 / 2 ^ 62) by linarith only [b1, tiny, T0])
  -- the sum
  have eZ : |val Y * (val g + val c - Z)| ≤ |val Y * Z| / 2 ^ 60 := by
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left e (abs_nonneg (val Y)); linarith only [this]
  have TZ : T * (99 / 100) ≤ |val Y * Z| := by
    have a := abs_add_three (val Y * Z) (val Y * (val g + val c - Z)) (-(val Y * val c))
    rw [show val Y * Z + val Y * (val g + val c - Z) + -(val Y * val c) = val Y * val g by ring, abs_neg, ← hT] at a
    linarith only [a, eZ, bc, T0]
  have ZT : |val Y * Z| ≤ T * (101 / 100) := by
    have a := abs_add_three (val Y * val g) (val Y * val c) (-(val Y * (val g + val c - Z)))
    rw [show val Y * val g + val Y * val c + -(val Y * (val g + val c - Z)) = val Y * Z by ring, abs_neg, ← hT] at a
    linarith only [a, eZ, bc, T0]
  have err : |val p + val q - val Y * Z| ≤ |val Y * Z| / 2 ^ 59 := by
    have id : val p + val q - val Y * Z = (val q - (val Y * val c + val r)) + val Y * (val g + val c - Z) := by
      rw [ve]; ring
    rw [id]
    refine (abs_add_le _ _).trans ((add_le_add e4 eZ).trans ?_)
    linarith only [TZ, T0]
  have sb : |val p + val q| ≤ T * 2 := by
    have := abs_sub_abs_le_abs_sub (val p + val q) (val Y * Z)
    linarith only [this, err, ZT, T0]
  have fs : Fin64 (p + q) := add_fin fp fq (le_trans (by linarith only [sb, big, T0]) Any.big1023)
  have vs := add_val fs
  have s0 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val Y * Z| := by
    refine le_trans ?_ TZ
    refine le_trans ?_ (mul_le_mul_of_nonneg_right Tlo (by norm_num : (0 : ℝ) ≤ 99 / 100))
    refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-900 : ℤ) ≤ -533)) ?_
    rw [show (2 : ℝ) ^ (-533 : ℤ) = 1 / 2 ^ 532 * (1 / 2) by
      rw [show (-533 : ℤ) = -532 + -1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  obtain ⟨w1, w2⟩ := Mathri.F64.XLog.round_scaled (k := -600) s0 err
  rw [← vs] at w1 w2
  have back : val Y * Z * 2 ^ (-600 : ℤ) = val y * Z := by
    rw [vY, show val y * 2 ^ (600 : ℤ) * Z * 2 ^ (-600 : ℤ) = val y * Z * (2 ^ (600 : ℤ) * 2 ^ (-600 : ℤ)) by ring,
      ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  rw [back] at w2
  have fo : Fin64 ((p + q) * d64 wDn) := mul_fin fs fD (by
    rw [vD, abs_mul, abs_of_pos (two_zpow_pos (-600))]
    have a : |val (p + q)| ≤ T * 3 := by
      have k := Any.addE .nearest fp fq (by linarith only [sb, big, T0])
      have k2 : |val (p + q) - (val p + val q)| ≤ _ := k.2
      have := abs_le_of_sub k2
      linarith only [this, sb, tiny, T0]
    have b : |val Y * Z| ≤ 2 ^ (600 : ℤ) := by
      rw [vY, show val y * 2 ^ (600 : ℤ) * Z = val y * Z * 2 ^ (600 : ℤ) by ring, abs_mul, abs_of_pos P0]
      exact mul_le_of_le_one_left P0.le ht
    have d : |val (p + q)| ≤ 4 * 2 ^ (600 : ℤ) := by linarith only [a, b, TZ, T0]
    refine (mul_le_mul_of_nonneg_right d (two_zpow_pos _).le).trans ?_
    rw [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
    norm_num)
  refine .inl ⟨fo, ?_⟩
  rw [mul_val fo, vD, zpow_zero, one_mul]
  exact w2

end Mathri.Special.Powm1.F64
