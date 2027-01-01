/-
The errors of `csqrt_pe2` in real numbers. In a directed mode every rounding errs to one side, and the
five in the root of `P + √(P² + Q²)` add up to more than 4 ulps of the smaller part. So the squares are
taken with a factor `k`, a little off 1 to the other side, which puts the errors in the middle
(`bias_cases`): what is left is at most `3.77·2^-53` (`chain_hi`, `chain_lo`).
-/
module

public import Mathri.F64.Mode
public import Mathri.Promise.Alt64
public import Mathri.F64.Result
import Mathri.F64.ModeDD
import Mathri.F64.EFT
import Mathri.Complex.Err

@[expose] public section

namespace Mathri.Complex.Sqrt.F64.PE2

open Mathri.IR FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.F64 (Fin64 val)

set_option exponentiation.threshold 2000

/-- The least and the largest relative error of a rounding in `m`, and the factor of the squares. -/
def BiasOk (m : Mode) (lo hi k : ℝ) : Prop :=
  (m = .nearest ∧ lo = -(1 / 2 ^ 53) ∧ hi = 1 / 2 ^ 53 ∧ k = 1) ∨
  ((m = .down ∨ m = .towardZero) ∧ lo = -(2 / 2 ^ 53) ∧ hi = 0 ∧ k = 1 + 8 / 2 ^ 53) ∨
  (m = .up ∧ lo = 0 ∧ hi = 2 / 2 ^ 53 ∧ k = 1 - 7 / 2 ^ 53)

/-- On which side of `z ≥ 0` a directed mode rounds. -/
theorem round_side (m : Mode) {z : ℝ} (hz : 0 ≤ z) :
    (m = .up → z ≤ Model.roundAt F64.fmt z m) ∧
      (m = .down ∨ m = .towardZero → Model.roundAt F64.fmt z m ≤ z) := by
  have down : Model.roundAt F64.fmt z .down ≤ z := by
    rw [Model.roundAt_eq_round]; exact round_floor_le _
  refine ⟨?_, ?_⟩
  · rintro rfl; rw [Model.roundAt_eq_round]; exact le_round_ceil _
  · rintro (rfl | rfl)
    · exact down
    have hs : 0 ≤ scaledMantissa binaryRadix (Model.fexpOf F64.fmt) z := by
      unfold scaledMantissa
      exact mul_nonneg hz (bpow.nonneg _ _)
    have e : Model.roundAt F64.fmt z .towardZero = Model.roundAt F64.fmt z .down := by
      rw [Model.roundAt_eq_round, Model.roundAt_eq_round]
      refine le_antisymm (round_le_round_of_le ?_) (round_le_round_of_le ?_) <;>
        simp only [roundingFunction, truncRound, floorRound, not_lt.2 hs, ite_false, le_refl]
    rw [e]; exact down

/-- A rounding of `z ≥ 0` in the normal range. -/
theorem round_n {m : Mode} {lo hi k : ℝ} (hb : BiasOk m lo hi k) {z : ℝ}
    (hz : (2 : ℝ) ^ (-1022 : ℤ) ≤ z) :
    (1 + lo) * z ≤ Model.roundAt F64.fmt z m ∧ Model.roundAt F64.fmt z m ≤ (1 + hi) * z := by
  have z0 : 0 ≤ z := le_trans (by positivity) hz
  have e := F64.roundAtM_relErr m (z := z) (by rwa [abs_of_nonneg z0])
  have hu : 2 * F64.u = 2 / 2 ^ 53 := by unfold F64.u; norm_num
  rw [abs_of_nonneg z0, hu, abs_le] at e
  obtain ⟨s1, s2⟩ := round_side m z0
  rcases hb with ⟨rfl, rfl, rfl, -⟩ | ⟨h, rfl, rfl, -⟩ | ⟨h, rfl, rfl, -⟩
  · have e' := rn_rel (v := z) (by rwa [abs_of_nonneg z0])
    rw [abs_of_nonneg z0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_le] at e'
    constructor
    · linarith only [e'.1]
    · linarith only [e'.2]
  · exact ⟨by linarith only [e.1], by linarith only [s2 h]⟩
  · exact ⟨by linarith only [s1 h], by linarith only [e.2]⟩

/-- A rounding is within an ulp. -/
theorem round_ulp (m : Mode) (z : ℝ) : |Model.roundAt F64.fmt z m - z| ≤ F64.ulp z := by
  rw [Model.roundAt_eq_round]
  exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf F64.fmt) _ z

private theorem small_ulp {z : ℝ} (h0 : 0 < z) (h : z < 2 ^ (-1021 : ℤ)) :
    F64.ulp z ≤ 2 ^ (-1074 : ℤ) := by
  have := F64.ulp_le_of_lt h0.ne' (E := -1021) (by norm_num) (by rwa [abs_of_pos h0])
  norm_num at this ⊢; exact this

/-- A rounding of any `z ≥ 0`. -/
theorem round_a {m : Mode} {lo hi k : ℝ} (hb : BiasOk m lo hi k) {z : ℝ} (z0 : 0 ≤ z) :
    (1 + lo) * z - 2 ^ (-1074 : ℤ) ≤ Model.roundAt F64.fmt z m ∧
      Model.roundAt F64.fmt z m ≤ (1 + hi) * z + 2 ^ (-1074 : ℤ) := by
  have p : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ z
  · have := round_n hb h
    generalize (2 : ℝ) ^ (-1074 : ℤ) = t at p ⊢
    exact ⟨by linarith only [this.1, p], by linarith only [this.2, p]⟩
  have l0 : lo ≤ 0 := by rcases hb with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> norm_num
  have h0 : 0 ≤ hi := by
    rcases hb with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> norm_num
  have a : |Model.roundAt F64.fmt z m - z| ≤ 2 ^ (-1074 : ℤ) := by
    rcases z0.eq_or_lt with rfl | zp
    · rw [F64.roundAtM_of_onGrid m F64.onGrid_zero, sub_self, abs_zero]; exact p.le
    · exact (round_ulp m z).trans (small_ulp zp ((not_le.1 h).trans
        (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))))
  have b1 := mul_nonneg_of_nonpos_of_nonpos l0 (neg_nonpos.2 z0)
  have b2 := mul_nonneg h0 z0
  rw [abs_le] at a
  generalize (2 : ℝ) ^ (-1074 : ℤ) = t at a ⊢
  constructor
  · linarith only [a.1, b1]
  · linarith only [a.2, b2]

/-! ## The chain -/

/-- The bounds of what `csqrt_pe2` computes for `P, Q ≥ 0`, with `D = √(P² + Q²)`; `e` bounds what an
underflow loses. -/
structure Steps (lo hi k e P Q D a a' b b' p q S r w s : ℝ) : Prop where
  P0 : 0 ≤ P
  Q0 : 0 ≤ Q
  D0 : 0 < D
  sq : D ^ 2 = P ^ 2 + Q ^ 2
  a0 : 0 ≤ a
  a0' : 0 ≤ a'
  b0 : 0 ≤ b
  b0' : 0 ≤ b'
  al : P - e * D ≤ a
  au : a ≤ P + e * D
  bl : Q - e * D ≤ b
  bu : b ≤ Q + e * D
  al' : (1 + lo) * (k * P) - e * D ≤ a'
  au' : a' ≤ (1 + hi) * (k * P) + e * D
  bl' : (1 + lo) * (k * Q) - e * D ≤ b'
  bu' : b' ≤ (1 + hi) * (k * Q) + e * D
  pl : (1 + lo) * (a * a') - e * D ^ 2 ≤ p
  pu : p ≤ (1 + hi) * (a * a') + e * D ^ 2
  ql : (1 + lo) * (b * b') - e * D ^ 2 ≤ q
  qu : q ≤ (1 + hi) * (b * b') + e * D ^ 2
  Sl : (1 + lo) * (p + q) - e * D ^ 2 ≤ S
  Su : S ≤ (1 + hi) * (p + q) + e * D ^ 2
  rl : (1 + lo) * √S ≤ r
  ru : r ≤ (1 + hi) * √S
  wl : (1 + lo) * (a + r) ≤ w
  wu : w ≤ (1 + hi) * (a + r)
  sl : (1 + lo) * √w ≤ s
  su : s ≤ (1 + hi) * √w

private theorem prod_hi {D P a a' κ e : ℝ} (D0 : 0 < D) (P0 : 0 ≤ P) (PD : P ≤ D) (e0 : 0 ≤ e)
    (e1 : e ≤ 1 / 4) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 2) (a0 : 0 ≤ a) (au : a ≤ P + e * D)
    (au' : a' ≤ κ * P + e * D) : a * a' ≤ κ * P ^ 2 + 4 * e * D ^ 2 := by
  have eD := mul_nonneg e0 D0.le
  have h1 := mul_le_mul_of_nonneg_left au' a0
  have h2 := mul_le_mul_of_nonneg_right au (add_nonneg (mul_nonneg κ0 P0) eD)
  have h3 := mul_le_mul_of_nonneg_left PD eD
  have h4 := mul_le_mul_of_nonneg_right κ1 (mul_nonneg eD P0)
  have h5 := mul_le_mul_of_nonneg_right e1 (mul_nonneg eD D0.le)
  have h7 := mul_nonneg eD D0.le
  linarith only [h1, h2, h3, h4, h5, h7]

private theorem prod_lo {D P a a' κ e : ℝ} (D0 : 0 < D) (P0 : 0 ≤ P) (PD : P ≤ D) (e0 : 0 ≤ e)
    (e1 : e ≤ 1 / 4) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 2) (a0 : 0 ≤ a) (al : P - e * D ≤ a)
    (au : a ≤ P + e * D) (al' : κ * P - e * D ≤ a') :
    κ * P ^ 2 - 4 * e * D ^ 2 ≤ a * a' := by
  have eD := mul_nonneg e0 D0.le
  have h1 := mul_le_mul_of_nonneg_left al' a0
  have h2 := mul_le_mul_of_nonneg_right al (mul_nonneg κ0 P0)
  have h3 := mul_le_mul_of_nonneg_left PD eD
  have h4 := mul_le_mul_of_nonneg_right κ1 (mul_nonneg eD P0)
  have h5 := mul_le_mul_of_nonneg_right e1 (mul_nonneg eD D0.le)
  have h6 := mul_le_mul_of_nonneg_right au eD
  have h7 := mul_nonneg eD D0.le
  linarith only [h1, h2, h3, h4, h5, h6, h7]

theorem sqrt_hi' {s S c : ℝ} (h : s ≤ c ^ 2 * S) (c0 : 0 ≤ c) : √s ≤ c * √S := by
  rw [← Real.sqrt_sq c0, ← Real.sqrt_mul (sq_nonneg c)]; exact Real.sqrt_le_sqrt h

theorem sqrt_lo' {s S c : ℝ} (h : c ^ 2 * S ≤ s) (c0 : 0 ≤ c) : c * √S ≤ √s := by
  rw [← Real.sqrt_sq c0, ← Real.sqrt_mul (sq_nonneg c)]; exact Real.sqrt_le_sqrt h

section

variable {lo hi k e P Q D a a' b b' p q S r w s : ℝ}

theorem Steps.PD (H : Steps lo hi k e P Q D a a' b b' p q S r w s) : P ≤ D ∧ Q ≤ D :=
  ⟨le_of_sq_le_sq (by rw [H.sq]; exact le_add_of_nonneg_right (sq_nonneg _)) H.D0.le,
    le_of_sq_le_sq (by rw [H.sq]; exact le_add_of_nonneg_left (sq_nonneg _)) H.D0.le⟩

/-- The upper bounds, for numbers `ρ`, `σ`, `ω` and `U` that bound the steps. -/
theorem Steps.hi_of (H : Steps lo hi k e P Q D a a' b b' p q S r w s) {ρ σ ω U : ℝ} (e0 : 0 ≤ e)
    (e1 : e ≤ 1 / 4) (h0 : 0 ≤ hi) (h1 : hi ≤ 1 / 8) (k0 : 0 ≤ (1 + hi) * k)
    (k1 : (1 + hi) * k ≤ 2) (ρ0 : 0 ≤ ρ) (σ0 : 1 ≤ σ) (ω0 : 0 ≤ ω)
    (n1 : (1 + hi) ^ 3 * k + 32 * e ≤ ρ ^ 2) (n2 : (1 + hi) * ρ + e ≤ σ)
    (n3 : (1 + hi) * σ ≤ ω ^ 2) (n4 : (1 + hi) * ω ≤ U) : s ≤ U * √(P + D) := by
  obtain ⟨PD, QD⟩ := H.PD
  have g0 : 0 ≤ 1 + hi := by linarith only [h0]
  have D2 : 0 ≤ e * D ^ 2 := mul_nonneg e0 (sq_nonneg D)
  have A := prod_hi H.D0 H.P0 PD e0 e1 k0 k1 H.a0 H.au (show a' ≤ (1 + hi) * k * P + e * D by
    have := H.au'; linarith only [this])
  have B := prod_hi H.D0 H.Q0 QD e0 e1 k0 k1 H.b0 H.bu (show b' ≤ (1 + hi) * k * Q + e * D by
    have := H.bu'; linarith only [this])
  have hS : S ≤ ρ ^ 2 * D ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right n1 (sq_nonneg D))
    have c1 := mul_le_mul_of_nonneg_left (add_le_add A B) g0
    have c2 := mul_le_mul_of_nonneg_left (add_le_add H.pu H.qu) g0
    have c3 := mul_le_mul_of_nonneg_left c1 g0
    have c4 := mul_le_mul_of_nonneg_right h1 D2
    have c5 := mul_le_mul_of_nonneg_left h1 h0
    have c6 := mul_le_mul_of_nonneg_right c5 D2
    have sq := H.sq
    have c7 : (1 + hi) * ((1 + hi) * ((1 + hi) * k * P ^ 2 + 4 * e * D ^ 2 +
        ((1 + hi) * k * Q ^ 2 + 4 * e * D ^ 2))) =
        (1 + hi) ^ 3 * k * D ^ 2 + 8 * (1 + 2 * hi + hi * hi) * (e * D ^ 2) := by rw [sq]; ring
    linarith only [H.Su, c2, c3, c4, c6, c7, D2]
  have hr : √S ≤ ρ * D := (sqrt_hi' hS ρ0).trans (by rw [Real.sqrt_sq H.D0.le])
  have hr' : r ≤ (1 + hi) * ρ * D := H.ru.trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr g0)
  have ha : a + r ≤ σ * (P + D) := by
    have := mul_le_mul_of_nonneg_right n2 H.D0.le
    have := mul_le_mul_of_nonneg_right σ0 H.P0
    linarith only [hr', H.au, mul_le_mul_of_nonneg_right n2 H.D0.le, this]
  have hw : w ≤ ω ^ 2 * (P + D) := by
    refine H.wu.trans ((mul_le_mul_of_nonneg_left ha g0).trans ?_)
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right n3 (add_nonneg H.P0 H.D0.le)
  refine H.su.trans ((mul_le_mul_of_nonneg_left (sqrt_hi' hw ω0) g0).trans ?_)
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right n4 (Real.sqrt_nonneg _)

/-- The lower bounds. -/
theorem Steps.lo_of (H : Steps lo hi k e P Q D a a' b b' p q S r w s) {ρ σ ω L : ℝ} (e0 : 0 ≤ e)
    (e1 : e ≤ 1 / 4) (h0 : lo ≤ 0) (h1 : -1 ≤ lo) (k0 : 0 ≤ (1 + lo) * k)
    (k1 : (1 + lo) * k ≤ 2) (ρ0 : 0 ≤ ρ) (σ0 : σ ≤ 1) (ω0 : 0 ≤ ω)
    (n1 : ρ ^ 2 ≤ (1 + lo) ^ 3 * k - 32 * e) (n2 : σ ≤ (1 + lo) * ρ - e)
    (n3 : ω ^ 2 ≤ (1 + lo) * σ) (n4 : L ≤ (1 + lo) * ω) :
    L * √(P + D) ≤ s ∧ ρ ^ 2 * D ^ 2 ≤ S ∧ ω ^ 2 * (P + D) ≤ w := by
  obtain ⟨PD, QD⟩ := H.PD
  have g0 : 0 ≤ 1 + lo := by linarith only [h1]
  have g1 : 1 + lo ≤ 1 := by linarith only [h0]
  have D2 : 0 ≤ e * D ^ 2 := mul_nonneg e0 (sq_nonneg D)
  have A := prod_lo H.D0 H.P0 PD e0 e1 k0 k1 H.a0 H.al H.au (show (1 + lo) * k * P - e * D ≤ a' by
    have := H.al'; linarith only [this])
  have B := prod_lo H.D0 H.Q0 QD e0 e1 k0 k1 H.b0 H.bl H.bu (show (1 + lo) * k * Q - e * D ≤ b' by
    have := H.bl'; linarith only [this])
  have hS : ρ ^ 2 * D ^ 2 ≤ S := by
    refine (mul_le_mul_of_nonneg_right n1 (sq_nonneg D)).trans ?_
    have c1 := mul_le_mul_of_nonneg_left (add_le_add A B) g0
    have c2 := mul_le_mul_of_nonneg_left (add_le_add H.pl H.ql) g0
    have c3 := mul_le_mul_of_nonneg_left c1 g0
    have c4 := mul_le_mul_of_nonneg_right g1 D2
    have c5 := mul_le_mul_of_nonneg_left g1 g0
    have c6 := mul_le_mul_of_nonneg_right c5 D2
    have sq := H.sq
    have c7 : (1 + lo) * ((1 + lo) * ((1 + lo) * k * P ^ 2 - 4 * e * D ^ 2 +
        ((1 + lo) * k * Q ^ 2 - 4 * e * D ^ 2))) =
        (1 + lo) ^ 3 * k * D ^ 2 - 8 * ((1 + lo) * (1 + lo)) * (e * D ^ 2) := by rw [sq]; ring
    linarith only [H.Sl, c2, c3, c4, c6, c7, D2]
  have hr : ρ * D ≤ √S := by
    have := sqrt_lo' hS ρ0
    rwa [Real.sqrt_sq H.D0.le] at this
  have hr' : (1 + lo) * ρ * D ≤ r := le_trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr g0) H.rl
  have ha : σ * (P + D) ≤ a + r := by
    have := mul_le_mul_of_nonneg_right σ0 H.P0
    linarith only [hr', H.al, mul_le_mul_of_nonneg_right n2 H.D0.le, this]
  have hw : ω ^ 2 * (P + D) ≤ w := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left ha g0).trans H.wl)
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right n3 (add_nonneg H.P0 H.D0.le)
  refine ⟨le_trans ?_ ((mul_le_mul_of_nonneg_left (sqrt_lo' hw ω0) g0).trans H.sl), hS, hw⟩
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right n4 (Real.sqrt_nonneg _)

/-- The bounds of the root in each mode, in units of `2^-53`. -/
def RootOk (m : Mode) (L U : ℝ) : Prop :=
  (m = .nearest ∧ L = 1 - 277 / 100 / 2 ^ 53 ∧ U = 1 + 277 / 100 / 2 ^ 53) ∨
  ((m = .down ∨ m = .towardZero) ∧ L = 1 - 352 / 100 / 2 ^ 53 ∧ U = 1 + 202 / 100 / 2 ^ 53) ∨
  (m = .up ∧ L = 1 - 177 / 100 / 2 ^ 53 ∧ U = 1 + 377 / 100 / 2 ^ 53)

/-- **The root**, `s` of `√(P + D)`. -/
theorem Steps.root {m : Mode} (hb : BiasOk m lo hi k)
    (H : Steps lo hi k (1 / 2 ^ 200) P Q D a a' b b' p q S r w s) :
    ∃ L U, RootOk m L U ∧ L * √(P + D) ≤ s ∧ s ≤ U * √(P + D) ∧ D ^ 2 / 2 ≤ S ∧
      (P + D) / 2 ≤ w := by
  have fin : ∀ {ρ ω : ℝ}, 1 / 2 ≤ ρ ^ 2 → 1 / 2 ≤ ω ^ 2 → ρ ^ 2 * D ^ 2 ≤ S →
      ω ^ 2 * (P + D) ≤ w → D ^ 2 / 2 ≤ S ∧ (P + D) / 2 ≤ w := fun h1 h2 h3 h4 => by
    have a1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg D)
    have a2 := mul_le_mul_of_nonneg_right h2 (add_nonneg H.P0 H.D0.le)
    exact ⟨by linarith only [a1, h3], by linarith only [a2, h4]⟩
  rcases hb with ⟨hm, rfl, rfl, rfl⟩ | ⟨hm, rfl, rfl, rfl⟩ | ⟨hm, rfl, rfl, rfl⟩
  · have u := H.hi_of (ρ := 1 + 1501 / 1000 / 2 ^ 53) (σ := 1 + 2502 / 1000 / 2 ^ 53)
      (ω := 1 + 1752 / 1000 / 2 ^ 53) (U := 1 + 277 / 100 / 2 ^ 53) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨l, h1, h2⟩ := H.lo_of (ρ := 1 - 1501 / 1000 / 2 ^ 53) (σ := 1 - 2502 / 1000 / 2 ^ 53)
      (ω := 1 - 1752 / 1000 / 2 ^ 53) (L := 1 - 277 / 100 / 2 ^ 53) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨f1, f2⟩ := fin (by norm_num) (by norm_num) h1 h2
    exact ⟨_, _, .inl ⟨hm, rfl, rfl⟩, l, u, f1, f2⟩
  · have u := H.hi_of (ρ := 1 + 4001 / 1000 / 2 ^ 53) (σ := 1 + 4002 / 1000 / 2 ^ 53)
      (ω := 1 + 2002 / 1000 / 2 ^ 53) (U := 1 + 202 / 100 / 2 ^ 53) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨l, h1, h2⟩ := H.lo_of (ρ := 1 + 999 / 1000 / 2 ^ 53) (σ := 1 - 1002 / 1000 / 2 ^ 53)
      (ω := 1 - 1502 / 1000 / 2 ^ 53) (L := 1 - 352 / 100 / 2 ^ 53) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨f1, f2⟩ := fin (by norm_num) (by norm_num) h1 h2
    exact ⟨_, _, .inr (.inl ⟨hm, rfl, rfl⟩), l, u, f1, f2⟩
  · have u := H.hi_of (ρ := 1 - 499 / 1000 / 2 ^ 53) (σ := 1 + 1502 / 1000 / 2 ^ 53)
      (ω := 1 + 1752 / 1000 / 2 ^ 53) (U := 1 + 377 / 100 / 2 ^ 53) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨l, h1, h2⟩ := H.lo_of (ρ := 1 - 3501 / 1000 / 2 ^ 53) (σ := 1 - 3502 / 1000 / 2 ^ 53)
      (ω := 1 - 1752 / 1000 / 2 ^ 53) (L := 1 - 177 / 100 / 2 ^ 53) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨f1, f2⟩ := fin (by norm_num) (by norm_num) h1 h2
    exact ⟨_, _, .inr (.inr ⟨hm, rfl, rfl⟩), l, u, f1, f2⟩

end

end Mathri.Complex.Sqrt.F64.PE2
