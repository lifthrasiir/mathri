/-
The rounding error of Horner's scheme on the coefficients of `Mathri.Special.BesselI.serF`: they and `t ≥ 0` are
positive, so a step takes a relative error `ε` to at most `ε + 17/8·u`, `u = 2^-53`, with an
FMA or without (`step_err`), and `n + 1` terms are within `(n + 1)·17/8·u` (`horn_err`).
-/
module

public import Mathri.Special.BesselI.Real
public import Mathri.Special.BesselI.F32.Fn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathri.F64.Err
import Mathlib.Tactic.GCongr

@[expose] public section

namespace Mathri.Special.BesselI

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 3000

/-- `η ≤ 2^-60·c` for a coefficient `c ≥ 2^-1000`. -/
private theorem η_le_c {c : ℝ} (hc : 1 / 2 ^ 1000 ≤ c) : η ≤ 1 / 2 ^ 60 * c := by
  have h1 : η ≤ 1 / 2 ^ 1060 := by
    unfold η
    rw [show (1 : ℝ) / 2 ^ 1060 = 2 ^ (-1060 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h2 : (1 : ℝ) / 2 ^ 1060 = 1 / 2 ^ 60 * (1 / 2 ^ 1000) := by
    rw [one_div_mul_one_div, ← pow_add]
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hc (by positivity))

private theorem rn (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + η := by
  have := roundAt_err z; rwa [u_eq, show (1 : ℝ) / 9007199254740992 = 1 / 2 ^ 53 by norm_num] at this

private theorem big : (2 : ℝ) ^ 202 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- The exact sum of a step. -/
private theorem sum_bd {p w P c ε : ℝ} (p0 : 0 ≤ P) (c0 : 0 < c) (k1 : 1 / 2 ^ 53 * c ≤ ε * c)
    (k2 : ε * P ≤ 1 / 64 * P) (_ : ε * c ≤ 1 / 64 * c) (a1 : -(ε * P) ≤ p - P ∧ p - P ≤ ε * P)
    (a2 : -(1 / 2 ^ 53 * c) ≤ w - c ∧ w - c ≤ 1 / 2 ^ 53 * c) :
    |p + w - (P + c)| ≤ ε * (P + c) ∧ |p + w| ≤ 65 / 64 * (P + c) := by
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [p0, c0, k1, k2, a1.1, a1.2, a2.1, a2.2]

/-- One step. -/
theorem step_err (fm : Bool) {h t w : Binary64} {H c ε : ℝ} (fh : Fin64 h) (ft : Fin64 t)
    (fw : Fin64 w) (H0 : 0 ≤ H) (t0 : 0 ≤ val t) (hc : 1 / 2 ^ 1000 ≤ c) (hε : 1 / 2 ^ 53 ≤ ε)
    (hε1 : ε ≤ 1 / 64) (eh : |val h - H| ≤ ε * H) (ew : |val w - c| ≤ 1 / 2 ^ 53 * c)
    (hS : H * val t + c ≤ 2 ^ 200) :
    Fin64 (maF fm h t w) ∧
      |val (maF fm h t w) - (H * val t + c)| ≤ (ε + 17 / 2 ^ 56) * (H * val t + c) := by
  have c0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hη := η_le_c hc
  have p0 := mul_nonneg H0 t0
  have e1 : |val h * val t - H * val t| ≤ ε * (H * val t) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg t0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right eh t0
  have k1 : 1 / 2 ^ 53 * c ≤ ε * c := mul_le_mul_of_nonneg_right hε c0.le
  have k2 : ε * (H * val t) ≤ 1 / 64 * (H * val t) := mul_le_mul_of_nonneg_right hε1 p0
  have k3 : ε * c ≤ 1 / 64 * c := mul_le_mul_of_nonneg_right hε1 c0.le
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 ew
  have hb := big
  rw [show (2 : ℝ) ^ 202 = 4 * 2 ^ 200 by norm_num] at hb
  have hη0 : 0 ≤ η := by unfold η; positivity
  cases fm with
  | true =>
    unfold maF
    rw [ite_eq_left rfl]
    obtain ⟨b1, b2⟩ := sum_bd p0 c0 k1 k2 k3 a1 a2
    have ff := fma_fin fh ft fw (b2.trans (by linarith only [hS, hb, p0, c0]))
    refine ⟨ff, ?_⟩
    rw [fma_val ff]
    have r := rn (val h * val t + val w)
    have := abs_sub_le (Model.roundAt fmt (val h * val t + val w)) (val h * val t + val w)
      (H * val t + c)
    linarith only [this, r, b1, b2, hη, p0, c0]
  | false =>
    unfold maF
    rw [ite_eq_right (by decide)]
    have q1 : |val h * val t| ≤ 65 / 64 * (H * val t) := by
      rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, k2, p0]
    have fm := mul_fin fh ft (q1.trans (by linarith only [hS, hb, p0, c0]))
    have r1 := rn (val h * val t)
    rw [← mul_val fm] at r1
    have r1' := abs_le.1 r1
    have q2 : |val (h * t) + val w - (H * val t + c)| ≤ (ε + 33 / 2 ^ 58) * (H * val t + c) := by
      rw [abs_le]
      constructor <;> linarith only [r1'.1, r1'.2, q1, a1.1, a1.2, a2.1, a2.2, k1, hη, p0, c0]
    have q3 : |val (h * t) + val w| ≤ 33 / 32 * (H * val t + c) := by
      have := abs_le.1 q2
      rw [abs_le]; constructor <;> linarith only [this.1, this.2, k2, k3, p0, c0]
    have ff := add_fin fm fw (q3.trans (by linarith only [hS, hb, p0, c0]))
    refine ⟨ff, ?_⟩
    rw [add_val ff]
    have r := rn (val (h * t) + val w)
    have := abs_sub_le (Model.roundAt fmt (val (h * t) + val w)) (val (h * t) + val w)
      (H * val t + c)
    linarith only [this, r, q2, q3, hη, p0, c0]

/-- The check of the coefficients from the `j`-th on. -/
def wordsOK (ν : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, w :: ws =>
    (match ExecFloat.Binary.toRat? (f64w w) with
      | some q => decide (|q * bD ν j - 1| ≤ 1 / 2 ^ 53) && decide (bD ν j ≤ 2 ^ 1000)
      | none => false) && wordsOK ν (j + 1) ws

theorem wordsOK_head {ν j w : ℕ} {ws : List ℕ} (h : wordsOK ν j (w :: ws) = true) :
    (Fin64 (f64w w) ∧ |val (f64w w) - bC ν j| ≤ 1 / 2 ^ 53 * bC ν j ∧ 1 / 2 ^ 1000 ≤ bC ν j) ∧
      wordsOK ν (j + 1) ws = true := by
  rw [wordsOK, Bool.and_eq_true] at h
  refine ⟨?_, h.2⟩
  have h1 := h.1
  cases hq : ExecFloat.Binary.toRat? (f64w w) with
  | none => rw [hq] at h1; exact absurd h1 (by simp)
  | some q =>
    rw [hq] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨h1, h2⟩ := h1
    obtain ⟨f, v⟩ := of_decodes (w := w) (q := q) (by unfold decodes; rw [hq]; simp)
    have d0 : (0 : ℝ) < bD ν j := by exact_mod_cast bD_pos ν j
    refine ⟨f, ?_, ?_⟩
    · have h1' : |(q : ℝ) * bD ν j - 1| ≤ 1 / 2 ^ 53 := by
        have := (Rat.cast_le (K := ℝ)).2 h1
        push_cast at this; exact this
      rw [v]
      have e : (q : ℝ) - bC ν j = (q * bD ν j - 1) * bC ν j := by
        unfold bC; field_simp
      rw [e, abs_mul, abs_of_pos (bC_pos ν j)]
      exact mul_le_mul_of_nonneg_right h1' (bC_pos ν j).le
    · unfold bC
      exact one_div_le_one_div_of_le d0 (by exact_mod_cast h2)

theorem wordsOK_take {ν : ℕ} (n : ℕ) : ∀ {j : ℕ} {ws : List ℕ}, wordsOK ν j ws = true →
    wordsOK ν j (ws.take n) = true := by
  induction n with
  | zero => intro j ws _; rfl
  | succ n ih =>
    intro j ws h
    cases ws with
    | nil => rfl
    | cons w ws =>
      rw [List.take_succ_cons]
      rw [wordsOK, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih h.2⟩

/-- **Horner's scheme** on `n + 1` checked coefficients. -/
theorem horn_err (fm : Bool) {ν : ℕ} {t : Binary64} (ft : Fin64 t) (t0 : 0 ≤ val t)
    (hF : serF ν (val t) ≤ 2 ^ 200) :
    ∀ (ws : List ℕ) (w j : ℕ), wordsOK ν j (w :: ws) = true → ws.length ≤ 1000 →
      Fin64 (hornF fm t w ws) ∧ |val (hornF fm t w ws) - serS ν (val t) j ws.length| ≤
        ((ws.length + 1 : ℕ) : ℝ) * (17 / 2 ^ 56) * serS ν (val t) j ws.length
  | [], w, j, h, _ => by
    obtain ⟨⟨f, e, -⟩, -⟩ := wordsOK_head h
    refine ⟨f, e.trans ?_⟩
    rw [List.length_nil, serS]; push_cast
    have := (bC_pos ν j).le
    linarith only [this]
  | v :: ws, w, j, h, hn => by
    obtain ⟨⟨f, e, hc⟩, h'⟩ := wordsOK_head h
    rw [List.length_cons] at hn
    obtain ⟨fi, ei⟩ := horn_err fm ft t0 hF ws v (j + 1) h' (by omega)
    have hb := serS_le ν t0 j (ws.length + 1)
    have hp := (bC_pos ν (j + 1)).le.trans (bC_le_serS ν t0 ws.length (j + 1))
    have hn' : ((ws.length + 1 : ℕ) : ℝ) ≤ 1000 := by exact_mod_cast hn
    have hn0 : (1 : ℝ) ≤ ((ws.length + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    rw [serS] at hb
    have := step_err fm fi ft f hp t0 hc (by linarith only [hn0]) (by linarith only [hn']) ei e
      (hb.trans hF)
    rw [hornF, List.length_cons, serS]
    refine ⟨this.1, this.2.trans (le_of_eq ?_)⟩
    push_cast; ring

end Mathri.Special.BesselI
