/-
The head of the sum of the two-stage binary64 `atan2` and `atan2pi`: Fast2Sum for either sign
(`z2_f2s`) and the angle of the quadrant and of the table point, `fh + flo` close to `Cs + σ·κ·θ`
(`z2_front`), with

    fh = C + h,   flo = (Cl + l) + ((C - fh) + h).
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Half of a binary64 value `c ≥ 2^-100` is one. -/
private theorem z2_half {c : ℝ} (hc : OnGrid c) (h : 1 / 2 ^ 100 ≤ c) : OnGrid (c / 2) := by
  obtain ⟨n, e, hn, hn1, he⟩ := hc
  have hem : -1073 ≤ e := by
    by_contra hx
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : |(n : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hn1
    have h3 : c ≤ 2 ^ 53 * 2 ^ (-1074 : ℤ) := by
      rw [hn]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_pos (two_zpow_pos e)]
      exact mul_le_mul h2.le h1 (two_zpow_pos e).le (by positivity)
    have h4 : (2 : ℝ) ^ 53 * 2 ^ (-1074 : ℤ) ≤ 2 ^ (-101 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h5 : (2 : ℝ) ^ (-101 : ℤ) = 1 / 2 ^ 101 := by norm_num
    have h6 := h3.trans h4
    rw [h5] at h6
    linarith only [h, h6]
  refine ⟨n, e - 1, ?_, hn1, by omega⟩
  rw [hn, zpow_sub₀ (by norm_num), zpow_one]; ring

/-- `c - RN(c + p)` is a binary64 value for `|p| ≤ c`. -/
private theorem z2_grid {c p : ℝ} (gc : OnGrid c) (gp : OnGrid p) (hc : 1 / 2 ^ 100 ≤ c)
    (hp : |p| ≤ c) : OnGrid (c - Model.roundAt fmt (c + p)) := by
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  rcases le_total p (-(c / 2)) with hb | hb
  · have hx := sterbenz gc (onGrid_neg gp) (by linarith only [hb]) (by linarith only [p1, hc0])
    rw [sub_neg_eq_add] at hx
    rw [hx, show c - (c + p) = -p by ring]
    exact onGrid_neg gp
  · have h1 := rn_ge (z := c + p) (z2_half gc hc) (by linarith only [hb])
    have h2 := rn_le (z := c + p) (onGrid_two_mul gc) (by linarith only [p2])
    have hx := sterbenz gc (onGrid_roundAt (c + p)) (by linarith only [h1]) h2
    rw [← hx]; exact onGrid_roundAt _

/-- **Fast2Sum** of `C` and `|p| ≤ |C|`, or of `0` and any `p`. -/
theorem z2_f2s {C p : Binary64} (fC : Fin64 C) (fp : Fin64 p) (hC1 : |val C| ≤ 8)
    (hp1 : |val p| ≤ 2) (h : val C = 0 ∨ (1 / 2 ^ 100 ≤ |val C| ∧ |val p| ≤ |val C|)) :
    Fin64 (C + p) ∧ Fin64 ((C - (C + p)) + p) ∧
      val (C + p) + val ((C - (C + p)) + p) = val C + val p ∧
      |val ((C - (C + p)) + p)| ≤ |val C + val p| / 2 ^ 53 + 1 / 2 ^ 200 ∧
      (val C = 0 → val (C + p) = val p ∧ val ((C - (C + p)) + p) = 0) := by
  have hab := abs_add_le (val C) (val p)
  obtain ⟨fs, vs⟩ := add_ok fC fp (by linarith only [hab, hC1, hp1])
  have hr := rn_err (val C + val p)
  rw [← vs] at hr
  have hS : |val (C + p)| ≤ 12 := by have := abs_le_of_sub hr; linarith only [this, hab, hC1, hp1]
  have hg : OnGrid (val C - val (C + p)) := by
    rw [vs]
    rcases h with h0 | ⟨hq, h⟩
    · rw [h0, zero_add, roundAt_of_onGrid (onGrid_val fp), zero_sub]
      exact onGrid_neg (onGrid_val fp)
    · rcases le_total 0 (val C) with h0 | h0
      · rw [abs_of_nonneg h0] at hq h
        exact z2_grid (onGrid_val fC) (onGrid_val fp) hq h
      · rw [abs_of_nonpos h0] at hq h
        have := z2_grid (onGrid_neg (onGrid_val fC)) (onGrid_neg (onGrid_val fp)) hq
          (by rwa [abs_neg])
        rw [show -val C + -val p = -(val C + val p) by ring, Model.roundAt_neg_nearest] at this
        have := onGrid_neg this
        rwa [show -(-val C - -Model.roundAt fmt (val C + val p)) =
          val C - Model.roundAt fmt (val C + val p) by ring] at this
  obtain ⟨fd, vd⟩ := sub_ex fC fs hg (by
    have := abs_sub (val C) (val (C + p)); linarith only [this, hC1, hS])
  have e : val (C - (C + p)) + val p = val C + val p - val (C + p) := by rw [vd]; ring
  obtain ⟨fe, ve⟩ := add_ex fd fp (by
    rw [e, vs]; exact add_err_onGrid (onGrid_val fC) (onGrid_val fp))
    (by rw [e, abs_sub_comm]; linarith only [hr, hab, hC1, hp1])
  rw [e] at ve
  have hz : val C = 0 → val (C + p) = val p := fun h0 => by
    rw [vs, h0, zero_add, roundAt_of_onGrid (onGrid_val fp)]
  exact ⟨fs, fe, by rw [ve]; ring, by rw [ve, abs_sub_comm]; exact hr,
    fun h0 => ⟨hz h0, by rw [ve, hz h0, h0]; ring⟩⟩

/-- The constant of a quadrant, `Cs`: `0`, or a double-double of at least `3κ/2`. -/
def Z2C (κ : ℝ) (C Cl : Binary64) (Cs : ℝ) : Prop :=
  Fin64 C ∧ Fin64 Cl ∧ ((val C = 0 ∧ val Cl = 0 ∧ Cs = 0) ∨
    (|val C + val Cl - Cs| ≤ 1 / 2 ^ 90 ∧ |val Cl| ≤ 1 / 2 ^ 50 ∧ 3 / 2 * κ ≤ |val C| ∧
      |val C| ≤ 4))

/-- **The angles** of the quadrant and of the table point. `G = σ·κ·θ`. -/
theorem z2_front {κ F θ G Cs : ℝ} {C Cl h l : Binary64} (hκ0 : 3 / 10 ≤ κ) (hκ1 : κ ≤ 1)
    (hC : Z2C κ C Cl Cs) (fh : Fin64 h) (fl : Fin64 l) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 79 / 100)
    (hG : |G| = κ * θ) (hT : |val h + val l - G| ≤ θ / 2 ^ 99) (hl : |val l| ≤ |val h| / 2 ^ 52)
    (hF : 1 / 2 ^ 100 ≤ F) (hθF : κ * θ ≤ 11 / 10 * F) (hCF : Cs = 0 ∨ 3 / 4 * κ ≤ F) :
    Fin64 (C + h) ∧ Fin64 ((Cl + l) + ((C - (C + h)) + h)) ∧
      |val ((Cl + l) + ((C - (C + h)) + h)) - (Cs + G - val (C + h))| ≤ F / 2 ^ 84 ∧
      |val ((Cl + l) + ((C - (C + h)) + h))| ≤ F / 2 ^ 44 ∧ |val (C + h)| ≤ 6 ∧
      ((val C = 0 ∧ val (C + h) = val h) ∨ 7 / 10 * κ ≤ |val (C + h)|) := by
  obtain ⟨fC, fCl, hC⟩ := hC
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF
  have hθκ : θ ≤ 367 / 100 * F := by
    have := mul_le_mul_of_nonneg_right hκ0 hθ0; linarith only [this, hθF, hF0]
  have hκθ : κ * θ ≤ 79 / 100 * κ := by
    have := mul_le_mul_of_nonneg_left hθ1 (show 0 ≤ κ by linarith only [hκ0]); linarith only [this]
  -- `|h| ≤ 1.0…·κθ`
  have hh : |val h| ≤ κ * θ + κ * θ / 2 ^ 48 := by
    have h1 := abs_sub (val h + val l - G) (val l - G)
    rw [show val h + val l - G - (val l - G) = val h by ring] at h1
    have h2 := abs_sub (val l) G
    have h3 := mul_le_mul_of_nonneg_right hκ0 hθ0
    linarith only [h1, h2, h3, hT, hl, hG, hθ0, abs_nonneg (val h)]
  have hh1 : |val h| ≤ 8 / 10 * κ := by linarith only [hh, hκθ, hκ0]
  have hhF : |val h| ≤ 111 / 100 * F := by linarith only [hh, hθF, hF0]
  have hlF : |val l| ≤ F / 2 ^ 51 := by linarith only [hl, hhF, hF0]
  have hl1 : |val l| ≤ 1 := by linarith only [hl, hh1, hκ1]
  -- the constant, against `F`
  have hc : |val C| ≤ 4 ∧ |val C + val Cl - Cs| ≤ F * (45 / 10) / 2 ^ 90 ∧ |val Cl| ≤ F * (45 / 10) / 2 ^ 50 ∧
      |val C| ≤ 18 * F ∧ (val C = 0 ∨ (1 / 2 ^ 100 ≤ |val C| ∧ |val h| ≤ |val C|)) ∧
      (val C = 0 ∨ 3 / 2 * κ ≤ |val C|) := by
    rcases hC with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3, c4⟩
    · rw [c1, c2, c3]; simp only [add_zero, sub_zero, abs_zero]
      exact ⟨by norm_num, by positivity, by positivity, by positivity, Or.inl trivial, Or.inl trivial⟩
    · have hF1 : 2 / 9 ≤ F := by
        rcases hCF with h0 | h0
        · rw [h0, sub_zero] at c1
          have := abs_sub (val C + val Cl) (val Cl)
          rw [show val C + val Cl - val Cl = val C by ring] at this
          linarith only [this, c1, c2, c3, hκ0]
        · linarith only [h0, hκ0]
      exact ⟨c4, by linarith only [c1, hF1], by linarith only [c2, hF1], by linarith only [c4, hF1],
        Or.inr ⟨by linarith only [c3, hκ0], by linarith only [hh1, c3, hκ0]⟩, Or.inr c3⟩
  obtain ⟨c4, c1, c2, cF, c5, c6⟩ := hc
  obtain ⟨fs, fe, hse, he, hz⟩ := z2_f2s fC fh (by linarith only [c4]) (by linarith only [hh1, hκ1]) c5
  have hsum := abs_add_le (val C) (val h)
  have he' : |val ((C - (C + h)) + h)| ≤ F / 2 ^ 47 := by linarith only [he, hsum, cF, hhF, hF]
  have hC1 : |val Cl| ≤ 1 := by
    rcases hC with ⟨-, h0, -⟩ | ⟨-, h0, -, -⟩
    · rw [h0]; norm_num
    · linarith only [h0]
  have he1 : |val ((C - (C + h)) + h)| ≤ 1 := by linarith only [he, hsum, c4, hh1, hκ1]
  obtain ⟨fa, ea, ba⟩ := rn_add fCl fl hC1 hl1 (by norm_num)
  obtain ⟨fb, eb, -⟩ := rn_add fa fe ba he1 (by norm_num)
  replace ea := weaken_η ea; replace eb := weaken_η eb
  generalize Cl + l = a at fa ea ba fb eb ⊢
  generalize (C - (C + h)) + h = e at fe hse he hz he' he1 fb eb ⊢
  have h1 := abs_add_le (val Cl) (val l)
  have h2 := abs_add_le (val a) (val e)
  have h3 := abs_le_of_sub ea
  have h4 := abs_le_of_sub eb
  refine ⟨fs, fb, ?_, by linarith only [h1, h2, h3, h4, c2, hlF, he', hF], ?_, ?_⟩
  · have e1 : val (a + e) - (Cs + G - val (C + h)) = (val (a + e) - (val a + val e)) +
        (val a - (val Cl + val l)) + (val C + val Cl - Cs) + (val h + val l - G) := by
      linear_combination hse
    rw [e1]
    have k := abs_add4 (val (a + e) - (val a + val e)) (val a - (val Cl + val l))
      (val C + val Cl - Cs) (val h + val l - G)
    linarith only [k, eb, ea, h1, h2, h3, c1, c2, hlF, he', hT, hθκ, hF]
  · have := abs_sub (val C + val h) (val e)
    rw [← hse, add_sub_cancel_right] at this
    rw [hse] at this
    linarith only [this, hsum, c4, hh1, hκ1, he1]
  · rcases c6 with h0 | h0
    · exact Or.inl ⟨h0, (hz h0).1⟩
    · right
      have k1 := abs_sub (val C + val h) (val h)
      rw [add_sub_cancel_right] at k1
      have k2 := abs_add_le (val (C + h)) (val e)
      rw [hse] at k2
      have hsF : |val e| ≤ 1 / 2 ^ 50 := by linarith only [he, hsum, c4, hh1, hκ1]
      linarith only [k1, k2, h0, hh, hκθ, hsF, hκ0]

end Mathri.Atan2
