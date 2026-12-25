/-
The arms of the binary64 `ctgamma` for `|z| ≥ 12` right of 1/2 (`large_close`) and `|y| ≥ 12` left of
it (`rhigh_close`): one exponential, whose exponent errs by at most `(232 + 248 κ)·2^-53`.
-/
module

public import Mathri.Complex.Tgamma.F64.Expo
public import Mathri.Complex.Tgamma.Shift
public import Mathri.Complex.Tgamma.Spec
import Mathri.Complex.Tgamma.F64.Const
import Mathri.Complex.Tgamma.Trans
import Mathri.Complex.Tgamma.Kappa
import Mathri.Complex.Atanh.Core
import Mathri.F64.Ops
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Complex.Tgamma.F64

open FloatLib.Floats Formats.BinaryInterchange
open Mathri.F64 (Fin64 val d64)
open Mathri.Complex.Log (rn_err halfSub CLogSpec64 absF absF_spec)

set_option exponentiation.threshold 2000

/-- What the exponential promises: 8 ulp in each part. -/
def ExpOk (ex : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  ∀ a b, Fin64 a → Fin64 b → CClose64 (ex a b) (Complex.exp (c64 (a, b))) 3

theorem half_ok : Fin64 (d64 wHalf) ∧ val (d64 wHalf) = 1 / 2 := by
  have a := F64.of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  exact ⟨a.1, a.2.trans (by norm_num)⟩

theorem one_ok : Fin64 (d64 wOne) ∧ val (d64 wOne) = 1 := by
  have a := F64.of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact ⟨a.1, a.2.trans (by norm_num)⟩

theorem zero_ok : Fin64 (d64 0) ∧ val (d64 0) = 0 := F64.zero_of_magword (by decide)

theorem pi_ok : Fin64 (d64 piW) ∧ |val (d64 piW) - Real.pi| ≤ 36 / 100 * (1 / 2 ^ 53) * Real.pi ∧
    0 < val (d64 piW) := by
  have h := F64.of_decodes (w := piW) (q := 884279719003555 / 281474976710656) (by decide +kernel)
  have e : val (d64 piW) = 884279719003555 / 281474976710656 := h.2.trans (by norm_num)
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  refine ⟨h.1, ?_, by rw [e]; norm_num⟩
  rw [e, abs_le]; norm_num at p1 p2 ⊢
  constructor <;> linarith only [p1, p2]

/-! ## The arguments -/

section

variable {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y)

include hx hy

theorem arg_right (h : 1 / 2 ≤ val x) (hb : val x ≤ 2 ^ 50) : Arg x y (c64 (x, y)) ∧
    Fin64 (x - d64 wHalf) ∧ |val (x - d64 wHalf) - ((c64 (x, y)).re - 1 / 2)| ≤
      1 / 2 ^ 53 * |(c64 (x, y)).re - 1 / 2| := by
  refine ⟨⟨hx, hy, ?_, rfl, h⟩, ?_⟩
  · change |val x - val x| ≤ 1 / 2 ^ 53 * val x
    rw [sub_self, abs_zero]; have : 0 ≤ val x := by linarith only [h]
    positivity
  have := Atanh.sub_rel_grid hx half_ok.1 (by
    rw [half_ok.2, abs_of_nonneg (by linarith only [h])]; norm_num at hb ⊢; linarith only [hb])
  rw [half_ok.2] at this
  exact ⟨this.1, this.2.trans (le_of_eq (by change _ = 1 / 2 ^ 53 * |val x - 1 / 2|; norm_num))⟩

theorem arg_left (h : val x ≤ 1 / 2) (hb : -2 ^ 50 ≤ val x) :
    Arg (d64 wOne - x) (-y) (1 - c64 (x, y)) ∧
    Fin64 (d64 wHalf - x) ∧ |val (d64 wHalf - x) - ((1 - c64 (x, y)).re - 1 / 2)| ≤
      1 / 2 ^ 53 * |(1 - c64 (x, y)).re - 1 / 2| := by
  have e : (1 - c64 (x, y)).re = 1 - val x := by rw [Complex.sub_re, Complex.one_re]; rfl
  have e2 : (1 - c64 (x, y)).re - 1 / 2 = 1 / 2 - val x := by rw [e]; ring
  have a := Atanh.sub_rel_grid one_ok.1 hx (by
    rw [one_ok.2, abs_of_nonneg (by linarith only [h])]; norm_num at hb ⊢; linarith only [hb])
  have b := Atanh.sub_rel_grid half_ok.1 hx (by
    rw [half_ok.2, abs_of_nonneg (by linarith only [h])]; norm_num at hb ⊢; linarith only [hb])
  rw [one_ok.2] at a
  rw [half_ok.2] at b
  rw [e2]
  refine ⟨⟨a.1, F64.neg_fin hy, ?_, ?_, by rw [e]; linarith only [h]⟩, b.1, b.2.trans (le_of_eq (by norm_num))⟩
  · rw [e]; refine a.2.trans (le_of_eq ?_)
    rw [abs_of_nonneg (by linarith only [h])]; norm_num
  · rw [F64.val_neg hy, Complex.sub_im, Complex.one_im, zero_sub]; rfl

end

theorem log_64 {V : ℂ} (h : 0 < V.re) (h1 : 1 ≤ ‖V‖) (h2 : ‖V‖ ≤ 2 ^ 43) : ‖Complex.log V‖ ≤ 32 := by
  have a := log_le_right h h1
  have b := Real.log_le_log (by linarith only [h1]) h2
  rw [Real.log_pow] at b
  have := Real.log_two_lt_d9
  push_cast at b
  linarith only [a, b, this]

/-- Stirling's exponent without a shift, against `G + r`. -/
theorem expo_large {lg : Binary64 → Binary64 → Binary64 × Binary64} (hl : CLogSpec64 false 1 lg 3)
    {A u v : Binary64} {w : ℂ} (hw : Arg u v w) (hw' : ‖w‖ ≤ 2 ^ 42) (h0 : val v ≠ 0)
    (hA : Fin64 A ∧ |val A - (w.re - 1 / 2)| ≤ 1 / 2 ^ 53 * |w.re - 1 / 2|) (h1 : 12 ≤ ‖w‖) :
    Fin2 (expoF lg A u v u (d64 hlW)) ∧
      ‖c64 (expoF lg A u v u (d64 hlW)) - ((w - 1 / 2) * Complex.log w - w +
          ((Real.log (2 * Real.pi) / 2 : ℝ) + stirP w))‖ ≤
        1 / 2 ^ 53 * (2356 / 100 * (‖w‖ * ‖Complex.log w‖) + 4) ∧
      ‖(w - 1 / 2) * Complex.log w - w + ((Real.log (2 * Real.pi) / 2 : ℝ) + stirP w)‖ ≤
        2 * (‖w‖ * ‖Complex.log w‖) := by
  have re0 : 0 < w.re := by linarith only [hw.half]
  have hu : 0 < val u := by
    have a := (abs_le.1 hw.re).1
    norm_num at a; linarith only [a, re0]
  have l1 := log_64 re0 (by linarith only [h1]) (hw'.trans (by norm_num))
  obtain ⟨⟨c1, c2⟩, c3⟩ := hl_ok
  obtain ⟨f, e⟩ := expo_near hl hw hw' h0 hA (hw.rl.mono (by norm_num)) h1 (hw'.trans (by norm_num))
    re0 hu (l1.trans (by norm_num)) ⟨c1, c3.trans (by norm_num)⟩
  have g1 := sub_half_le hw.half
  obtain ⟨g2, g3⟩ := norm_le_12 h1
  have s := (stir_near (hw.rl.mono (by norm_num)) h1 (hw'.trans (by norm_num))).2.2
  have g4 := mul_le_mul_of_nonneg_right g1 (norm_nonneg (Complex.log w))
  generalize Real.log (2 * Real.pi) / 2 = H at *
  refine ⟨f, ?_, ?_⟩
  · have d1 := norm_sub_le_norm_sub_add_norm_sub (c64 (expoF lg A u v u (d64 hlW)))
      ((w - 1 / 2) * Complex.log w - w + (val (d64 hlW) + stirP w))
      ((w - 1 / 2) * Complex.log w - w + ((H : ℝ) + stirP w))
    rw [add_sub_add_left_eq_sub, add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at d1
    refine (d1.trans (add_le_add e c2)).trans ?_
    clear d1 e c2 s
    generalize ‖w - 1 / 2‖ = a at *
    norm_num at c3 g3 ⊢
    linarith only [c3, g1, g3, g4, h1]
  · have a1 := norm_add_le ((w - 1 / 2) * Complex.log w - w) ((H : ℝ) + stirP w)
    have a2 := norm_sub_le ((w - 1 / 2) * Complex.log w) w
    have a3 := norm_add_le ((H : ℝ) : ℂ) (stirP w)
    rw [Complex.norm_real, Real.norm_eq_abs] at a3
    rw [norm_mul] at a2
    have a4 := abs_sub_abs_le_abs_sub (H) (val (d64 hlW))
    rw [abs_sub_comm] at a4
    have a5 : ‖w‖ * ‖Complex.log w‖ ≥ 29 := by linarith only [g3, h1]
    generalize ‖w - 1 / 2‖ = a at *
    norm_num at c2 c3 a4 ⊢
    linarith only [a1, a2, a3, a4, c2, c3, g3, g4, s, a5]

/-- **Right of 1/2, `|z| ≥ 12`.** -/
theorem large_close {lg ex : Binary64 → Binary64 → Binary64 × Binary64} (hl : CLogSpec64 false 1 lg 3)
    (he : ExpOk ex) {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) (h0 : val y ≠ 0) (h1 : 1 / 2 ≤ val x)
    (h2 : 12 ≤ ‖c64 (x, y)‖) (hκ : kap (c64 (x, y)) ≤ 2 ^ 40) :
    NClose64 (largeF lg ex x y) (Complex.Gamma (c64 (x, y))) (2 ^ (8 : ℤ) * (1 + kap (c64 (x, y)))) := by
  obtain ⟨-, k2⟩ := norm_le_12 h2
  change _ ≤ kap _ at k2
  have nz : ‖c64 (x, y)‖ ≤ 2 ^ 39 := by norm_num at hκ ⊢; linarith only [k2, hκ]
  have hr := (le_abs_self _).trans ((Complex.abs_re_le_norm (c64 (x, y))).trans nz)
  obtain ⟨aw, aA⟩ := arg_right hx hy h1 (hr.trans (by norm_num))
  obtain ⟨f, e, -⟩ := expo_large hl aw (nz.trans (by norm_num)) h0 aA h2
  change _ ≤ 1 / 2 ^ 53 * (2356 / 100 * kap (c64 (x, y)) + 4) at e
  obtain ⟨r, rr, eq⟩ := gamma_stirling (z := c64 (x, y)) h1 h2
  have k0 : 0 ≤ kap (c64 (x, y)) := by unfold kap; positivity
  rw [eq]
  refine exp_nclose (T := c64 (expoF lg (x - d64 wHalf) x y x (d64 hlW))) k0 hκ ?_
    (he _ _ f.1 f.2)
  generalize c64 (expoF lg (x - d64 wHalf) x y x (d64 hlW)) = T at *
  generalize c64 (x, y) = z at *
  have d := norm_sub_le (T - ((z - 1 / 2) * Complex.log z - z + ((Real.log (2 * Real.pi) / 2 : ℝ) + stirP z))) r
  rw [show T - ((z - 1 / 2) * Complex.log z - z + ((Real.log (2 * Real.pi) / 2 : ℝ) + stirP z)) - r =
    T - ((z - 1 / 2) * Complex.log z - z + (Real.log (2 * Real.pi) / 2 : ℝ) + stirP z + r) by ring] at d
  refine d.trans ((add_le_add e rr).trans ?_)
  norm_num
  linarith only [k0]

/-! ## High in the plane -/

/-- `log(2π) - π|y| ∓ iπA` as computed. -/
private theorem refl_near {A Y P : Binary64} {a y p : ℝ} (hA : Fin64 A ∧ |val A - a| ≤ 1 / 2 ^ 53 * |a|)
    (hY : Fin64 Y ∧ val Y = |y|) (ha : |a| ≤ 2 ^ 42) (hy : |y| ≤ 2 ^ 42)
    (hP : (P = d64 piW * A ∧ p = Real.pi * a) ∨ (P = -(d64 piW * A) ∧ p = -(Real.pi * a))) :
    Fin2 (d64 l2W - d64 piW * Y, P) ∧
      ‖c64 (d64 l2W - d64 piW * Y, P) - ⟨Real.log (2 * Real.pi) - Real.pi * |y|, p⟩‖ ≤
        1 / 2 ^ 53 * (107 / 10 * ‖(⟨a, y⟩ : ℂ)‖ + 5) := by
  obtain ⟨fp, ep, p0⟩ := pi_ok
  obtain ⟨fl, el, l1, l0⟩ := l2_ok
  have pi1 := Real.pi_lt_d4
  have pi0 := Real.pi_pos
  have s := half_small.2.1
  have s0 := half_small.2.2
  have big : (2 : ℝ) ^ 60 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have vp : |val (d64 piW)| ≤ 32 / 10 := by
    have := abs_sub_abs_le_abs_sub (val (d64 piW)) Real.pi
    rw [abs_of_pos pi0] at this; norm_num at ep ⊢; linarith only [this, ep, pi1]
  -- a product with `π`
  have key : ∀ {B : Binary64} {b : ℝ}, Fin64 B → |val B - b| ≤ 1 / 2 ^ 53 * |b| → |b| ≤ 2 ^ 42 →
      Fin64 (d64 piW * B) ∧ |val (d64 piW * B) - Real.pi * b| ≤ 1 / 2 ^ 53 * (237 / 100 * (Real.pi * |b|) + 1 / 100) := by
    intro B b fB eB hb
    have b0 := abs_nonneg b
    have b1 := abs_sub_abs_le_abs_sub (val B) b
    have d : val (d64 piW) * val B - Real.pi * b = val (d64 piW) * (val B - b) + (val (d64 piW) - Real.pi) * b := by ring
    have q1 := mul_le_mul vp eB (abs_nonneg _) (by norm_num)
    have q2 := mul_le_mul_of_nonneg_right ep b0
    have q3 := abs_add_le (val (d64 piW) * (val B - b)) ((val (d64 piW) - Real.pi) * b)
    rw [← d, abs_mul, abs_mul] at q3
    have q1' : |val (d64 piW)| * |val B - b| ≤ 1001 / 1000 * Real.pi * (1 / 2 ^ 53 * |b|) := by
      refine mul_le_mul ?_ eB (abs_nonneg _) (by positivity)
      have := abs_sub_abs_le_abs_sub (val (d64 piW)) Real.pi
      rw [abs_of_pos pi0] at this; norm_num at ep ⊢; linarith only [this, ep, pi0]
    have q4 := abs_sub_abs_le_abs_sub (val (d64 piW) * val B) (Real.pi * b)
    rw [abs_mul Real.pi, abs_of_pos pi0] at q4
    have pb0 := mul_nonneg pi0.le b0
    have q5 : |val (d64 piW) * val B| ≤ 1001 / 1000 * (Real.pi * |b|) := by
      norm_num at q1' q2; linarith only [q3, q4, q1', q2, pb0]
    have pb1 : Real.pi * |b| ≤ 2 ^ 44 := by
      have := mul_le_mul pi1.le hb b0 (by norm_num); norm_num at this ⊢; linarith only [this]
    have f := F64.mul_fin fp fB (q5.trans (le_trans (by norm_num at pb1 ⊢; linarith only [pb1]) big))
    refine ⟨f, ?_⟩
    have r := rn_err (val (d64 piW) * val B)
    rw [← F64.mul_val f] at r
    have t := abs_sub_le (val (d64 piW * B)) (val (d64 piW) * val B) (Real.pi * b)
    norm_num at s q1' q2
    linarith only [t, r, s, q3, q1', q2, q5, pb0]
  obtain ⟨g1, g2⟩ := key hA.1 hA.2 ha
  obtain ⟨g3, g4⟩ := key (b := |y|) hY.1 (by rw [hY.2, sub_self, abs_zero]; positivity) (by rwa [abs_abs])
  rw [abs_abs] at g4
  have y0 := abs_nonneg y
  have py0 := mul_nonneg pi0.le y0
  have py1 : Real.pi * |y| ≤ 2 ^ 44 := by
    have := mul_le_mul pi1.le hy y0 (by norm_num); norm_num at this ⊢; linarith only [this]
  have h1 : |(val (d64 l2W) - val (d64 piW * Y)) - (Real.log (2 * Real.pi) - Real.pi * |y|)| ≤
      1 / 2 ^ 53 * (237 / 100 * (Real.pi * |y|) + 101 / 100) := by
    have := abs_sub (val (d64 l2W) - Real.log (2 * Real.pi)) (val (d64 piW * Y) - Real.pi * |y|)
    rw [show val (d64 l2W) - Real.log (2 * Real.pi) - (val (d64 piW * Y) - Real.pi * |y|) =
      (val (d64 l2W) - val (d64 piW * Y)) - (Real.log (2 * Real.pi) - Real.pi * |y|) by ring] at this
    linarith only [this, el, g4]
  have h2 : |val (d64 l2W) - val (d64 piW * Y)| ≤ Real.pi * |y| + 185 / 100 := by
    have a1 := abs_sub_abs_le_abs_sub (val (d64 l2W) - val (d64 piW * Y)) (Real.log (2 * Real.pi) - Real.pi * |y|)
    have a2 := abs_sub (Real.log (2 * Real.pi)) (Real.pi * |y|)
    rw [abs_of_nonneg py0, abs_of_nonneg (by linarith only [l0] : 0 ≤ Real.log (2 * Real.pi))] at a2
    norm_num at h1 py1; linarith only [a1, a2, h1, py1, l1]
  have f := F64.sub_fin fl g3 (h2.trans (le_trans (by norm_num at py1 ⊢; linarith only [py1]) big))
  have r := rn_err (val (d64 l2W) - val (d64 piW * Y))
  rw [← F64.sub_val f] at r
  have h3 := abs_sub_le (val (d64 l2W - d64 piW * Y)) (val (d64 l2W) - val (d64 piW * Y))
    (Real.log (2 * Real.pi) - Real.pi * |y|)
  have h4 : Fin64 P ∧ |val P - p| ≤ 1 / 2 ^ 53 * (237 / 100 * (Real.pi * |a|) + 1 / 100) := by
    rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨g1, g2⟩
    · refine ⟨F64.neg_fin g1, ?_⟩
      rw [F64.val_neg g1, neg_sub_neg, abs_sub_comm]; exact g2
  refine ⟨⟨f, h4.1⟩, ?_⟩
  have a0 := abs_nonneg a
  have pa0 := mul_nonneg pi0.le a0
  have := norm_parts (z := c64 (d64 l2W - d64 piW * Y, P) - ⟨Real.log (2 * Real.pi) - Real.pi * |y|, p⟩)
    (w := ⟨y, a⟩) (c := 1 / 2 ^ 53 * (3 : ℝ)) (k := 1 / 2 ^ 53 * (107 / 10)) (by positivity) (by positivity)
    (by
      rw [Complex.sub_re]; change |val (d64 l2W - d64 piW * Y) - _| ≤ _ + _ * |y|
      have pp := mul_le_mul_of_nonneg_right pi1.le y0
      norm_num at h1 h2 h3 r s pp ⊢; linarith only [h1, h2, h3, r, s, pp, y0])
    (by
      rw [Complex.sub_im]; change |val P - p| ≤ _ + _ * |a|
      have pp := mul_le_mul_of_nonneg_right pi1.le a0
      have := h4.2
      norm_num at this pp ⊢; linarith only [this, pp, a0])
  have sw : ‖(⟨y, a⟩ : ℂ)‖ = ‖(⟨a, y⟩ : ℂ)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]; ring
  rw [sw] at this
  refine this.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (b := 107 / 10 * ‖(⟨a, y⟩ : ℂ)‖ + 45 / 10)
    (by linarith only) (by positivity)))
  ring

/-- The last subtraction of an exponent. -/
theorem sub_final {Q T : Binary64 × Binary64} {q t : ℂ} {eq et : ℝ} (fQ : Fin2 Q) (fT : Fin2 T)
    (hQ : ‖c64 Q - q‖ ≤ 1 / 2 ^ 53 * eq) (hT : ‖c64 T - t‖ ≤ 1 / 2 ^ 53 * et) (h1 : eq ≤ 2 ^ 50)
    (h2 : et ≤ 2 ^ 50) (h3 : ‖q‖ ≤ 2 ^ 50) (h4 : ‖t‖ ≤ 2 ^ 50) :
    Fin2 (Q.1 - T.1, Q.2 - T.2) ∧ ‖c64 (Q.1 - T.1, Q.2 - T.2) - (q - t)‖ ≤
      1 / 2 ^ 53 * (eq + et + ‖q‖ + ‖t‖ + 1) := by
  have s := half_small.2.1
  have a := norm_sub_le (c64 Q - q) (c64 T - t)
  rw [show c64 Q - q - (c64 T - t) = c64 Q - c64 T - (q - t) by ring] at a
  have b := norm_sub_norm_le (c64 Q - c64 T) (q - t)
  have c := norm_sub_le q t
  have d : ‖c64 Q - c64 T‖ ≤ ‖q‖ + ‖t‖ + 1 := by
    norm_num at hQ hT h1 h2 ⊢; linarith only [a, b, c, hQ, hT, h1, h2]
  obtain ⟨f, e⟩ := csub_err fQ fT (d.trans (le_trans (by norm_num at h3 h4 ⊢; linarith only [h3, h4]) big60))
  refine ⟨f, ?_⟩
  have g := norm_sub_le_norm_sub_add_norm_sub (c64 (Q.1 - T.1, Q.2 - T.2)) (c64 Q - c64 T) (q - t)
  have a' := a.trans (add_le_add hQ hT)
  have d' : ‖c64 Q - c64 T‖ ≤ ‖q‖ + ‖t‖ + 1 / 2 := by
    norm_num at a' h1 h2 ⊢; linarith only [a', b, c, h1, h2]
  norm_num at a' e s ⊢
  linarith only [g, a', e, s, d']

/-- **Left of 1/2, `|y| ≥ 12`.** -/
theorem rhigh_close {lg ex : Binary64 → Binary64 → Binary64 × Binary64} (hl : CLogSpec64 false 1 lg 3)
    (he : ExpOk ex) {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) (h1 : val x ≤ 1 / 2)
    (h2 : 12 ≤ |val y|) (hκ : kap (c64 (x, y)) ≤ 2 ^ 40) :
    NClose64 (rhighF lg ex x y) (Complex.Gamma (c64 (x, y))) (2 ^ (8 : ℤ) * (1 + kap (c64 (x, y)))) := by
  have him : (c64 (x, y)).im = val y := rfl
  have hre : (c64 (x, y)).re = val x := rfl
  have n12 : 12 ≤ ‖c64 (x, y)‖ := h2.trans (Complex.abs_im_le_norm (c64 (x, y)))
  have h0 : val y ≠ 0 := by intro h; rw [h, abs_zero] at h2; linarith only [h2]
  obtain ⟨-, k2⟩ := norm_le_12 n12
  change _ ≤ kap _ at k2
  have nz : ‖c64 (x, y)‖ ≤ 2 ^ 39 := by norm_num at hκ ⊢; linarith only [k2, hκ]
  have nx := (Complex.abs_re_le_norm (c64 (x, y))).trans nz
  rw [hre] at nx
  have ny := (Complex.abs_im_le_norm (c64 (x, y))).trans nz
  rw [him] at ny
  obtain ⟨aw, aA⟩ := arg_left hx hy h1 (le_trans (by norm_num) (abs_le.1 nx).1)
  have nw : ‖1 - c64 (x, y)‖ ≤ 2 ^ 40 := by
    have := norm_sub_le 1 (c64 (x, y))
    rw [norm_one] at this; norm_num at nz ⊢; linarith only [this, nz]
  have w12' : 12 ≤ ‖1 - c64 (x, y)‖ := by
    have a := Complex.abs_im_le_norm (1 - c64 (x, y))
    rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at a
    exact h2.trans a
  have hv : val (-y) ≠ 0 := by rw [F64.val_neg hy]; exact neg_ne_zero.2 h0
  obtain ⟨f, e, g⟩ := expo_large hl aw (nw.trans (by norm_num)) hv aA w12'
  have r1 := reflect_le (z := c64 (x, y)) (by linarith only [n12]) (by rw [hre]; exact h1)
  change _ ≤ 19 / 10 * kap _ at r1
  obtain ⟨-, w2⟩ := norm_le_12 w12'
  have w3 := sub_half_le aw.half
  -- the sign of `y`
  obtain ⟨σ, hσ, sy, hP⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * val y = |val y| ∧
      ((if decide (d64 0 < y) = true then -(d64 piW * (d64 wHalf - x)) else d64 piW * (d64 wHalf - x)) =
          d64 piW * (d64 wHalf - x) ∧ σ * Real.pi * (val x - 1 / 2) = Real.pi * (1 / 2 - val x) ∨
        (if decide (d64 0 < y) = true then -(d64 piW * (d64 wHalf - x)) else d64 piW * (d64 wHalf - x)) =
          -(d64 piW * (d64 wHalf - x)) ∧ σ * Real.pi * (val x - 1 / 2) = -(Real.pi * (1 / 2 - val x))) := by
    by_cases h : d64 0 < y
    · have h' := (F64.lt_iff zero_ok.1 hy).1 h
      rw [zero_ok.2] at h'
      exact ⟨1, .inl rfl, by rw [one_mul, abs_of_pos h'],
        .inr ⟨by rw [ite_eq_left (decide_eq_true h)], by ring⟩⟩
    · have h' := not_lt.1 (fun k => h ((F64.lt_iff zero_ok.1 hy).2 k))
      rw [zero_ok.2] at h'
      exact ⟨-1, .inr rfl, by rw [abs_of_nonpos h']; ring,
        .inl ⟨by rw [ite_eq_right (fun k => h (of_decide_eq_true k))], by ring⟩⟩
  have ea : (1 - c64 (x, y)).re - 1 / 2 = 1 / 2 - val x := by
    rw [Complex.sub_re, Complex.one_re, hre]; ring
  rw [ea] at aA
  obtain ⟨sf, sv⟩ := absF_spec hy
  obtain ⟨fQ, eQ⟩ := refl_near (Y := absF y) aA ⟨sf, sv⟩
    (by rw [abs_le] at nx ⊢; norm_num at nx ⊢; constructor <;> linarith only [nx.1, nx.2])
    (ny.trans (by norm_num)) hP
  have na : ‖(⟨1 / 2 - val x, val y⟩ : ℂ)‖ = ‖1 - c64 (x, y) - 1 / 2‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply,
      show (1 - c64 (x, y) - 1 / 2).re = 1 / 2 - val x by rw [← ea]; simp,
      show (1 - c64 (x, y) - 1 / 2).im = -val y by simp [him]]
    ring
  rw [na] at eQ
  have nq : ‖(⟨Real.log (2 * Real.pi) - Real.pi * |val y|, σ * Real.pi * (val x - 1 / 2)⟩ : ℂ)‖ ≤
      3 + 32 / 10 * ‖1 - c64 (x, y) - 1 / 2‖ := by
    have p1 := Real.pi_lt_d4
    have p0 := Real.pi_pos
    obtain ⟨-, -, l1, l0⟩ := l2_ok
    have := norm_parts (z := ⟨Real.log (2 * Real.pi) - Real.pi * |val y|, σ * Real.pi * (val x - 1 / 2)⟩)
      (w := ⟨val y, 1 / 2 - val x⟩) (c := 2) (k := Real.pi) (by norm_num) p0.le
      (by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by linarith only [l0]), abs_mul, abs_of_pos p0, abs_abs]
        linarith only [l1])
      (by
        change |σ * Real.pi * (val x - 1 / 2)| ≤ 2 + Real.pi * |1 / 2 - val x|
        rw [abs_mul, abs_mul, abs_of_pos p0, abs_sub_comm (val x)]
        rcases hσ with h | h <;> · rw [h]; norm_num)
    have sw : ‖(⟨val y, 1 / 2 - val x⟩ : ℂ)‖ = ‖(⟨1 / 2 - val x, val y⟩ : ℂ)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]; ring
    rw [sw, na] at this
    have q := mul_le_mul_of_nonneg_right p1.le (norm_nonneg (1 - c64 (x, y) - 1 / 2))
    norm_num at this q ⊢; linarith only [this, q, norm_nonneg (1 - c64 (x, y) - 1 / 2)]
  have k0 : 0 ≤ kap (c64 (x, y)) := by unfold kap; positivity
  obtain ⟨F, E⟩ := sub_final fQ f eQ e (by norm_num at nw ⊢; linarith only [nw, w3])
    (by norm_num at hκ ⊢; linarith only [r1, hκ])
    (nq.trans (by norm_num at nw ⊢; linarith only [nw, w3])) (g.trans (by norm_num at hκ ⊢; linarith only [r1, hκ]))
  obtain ⟨r, rr, eq⟩ := gamma_high (z := c64 (x, y)) hσ (by rw [him, sy]; exact h2) (by rw [hre]; exact h1)
  rw [him, hre, sy] at eq
  rw [eq]
  refine exp_nclose (T := c64 (_, _)) k0 hκ ?_ (he _ _ F.1 F.2)
  have cq : ((Real.log (2 * Real.pi) - Real.pi * |val y| : ℝ) : ℂ) +
      (σ * Real.pi * (val x - 1 / 2) : ℝ) * Complex.I =
      ⟨Real.log (2 * Real.pi) - Real.pi * |val y|, σ * Real.pi * (val x - 1 / 2)⟩ := (Complex.mk_eq_add_mul_I _ _).symm
  rw [cq]
  generalize (⟨Real.log (2 * Real.pi) - Real.pi * |val y|, σ * Real.pi * (val x - 1 / 2)⟩ : ℂ) = q at *
  have d := norm_sub_le_of_le E rr
  rw [sub_sub] at d
  refine d.trans ?_
  clear d E cq eq e eQ
  generalize ‖(1 - c64 (x, y) - 1 / 2) * Complex.log (1 - c64 (x, y)) - (1 - c64 (x, y)) +
    ((Real.log (2 * Real.pi) / 2 : ℝ) + stirP (1 - c64 (x, y)))‖ = t at *
  generalize ‖1 - c64 (x, y) - 1 / 2‖ = a at *
  generalize ‖1 - c64 (x, y)‖ * ‖Complex.log (1 - c64 (x, y))‖ = l at *
  generalize ‖q‖ = q' at *
  rw [show (2 : ℝ) ^ (-48 : ℤ) = 32 * (1 / 2 ^ 53) by norm_num,
    show (1 : ℝ) / 2 ^ 90 = 1 / 2 ^ 37 * (1 / 2 ^ 53) by norm_num, mul_comm (1 / (2 : ℝ) ^ 53), ← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  norm_num
  linarith only [k0, r1, w2, w3, nq, g]

end Mathri.Complex.Tgamma.F64
