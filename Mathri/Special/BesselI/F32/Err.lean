/-
The rounding error of the series of `Mathri.Special.BesselI.serF`, in every rounding mode. The coefficients
and `t ≥ 0` are positive, so that each rounding adds a relative error only, to the terms it holds. With `u =
2^-53`, a program `y` of the terms `bC ν (j + i)·tⁱ`, `i ≤ n`, is within `u·(a·S + 9/2·W)` of their sum `S`,
where `W` is their sum with the weights `i` (`serW`), and `7/2 ≤ a ≤ 11` (`Est`). A step of Horner's scheme
keeps `a`, with an FMA or without (`step_core`, `step_est`, `horn_est`). From the first term on, `W ≤ √t·S`
(`serW_le_sqrt`), so the error does not grow with the number of terms but with `√t = |x|/2`.
-/
module

public import Mathri.Special.BesselI.Real
public import Mathri.Special.BesselI.F32.Fn
public import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

@[expose] public section

namespace Mathri.Special.BesselI

open Mathri.IR (Mode)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 3000

/-! ## The weighted sum -/

/-- The terms of `serS ν t j n`, the `i`-th times `i`. -/
noncomputable def serW (ν : ℕ) (t : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (serW ν t (j + 1) n + serS ν t (j + 1) n) * t

theorem serS_nonneg (ν : ℕ) {t : ℝ} (t0 : 0 ≤ t) (j n : ℕ) : 0 ≤ serS ν t j n :=
  (bC_pos ν j).le.trans (bC_le_serS ν t0 n j)

theorem serW_eq (ν : ℕ) (t : ℝ) (n : ℕ) :
    ∀ j, serW ν t j n = ∑ i ∈ Finset.range (n + 1), (i : ℝ) * (bC ν (j + i) * t ^ i) := by
  induction n with
  | zero => intro j; simp [serW]
  | succ n ih =>
    intro j
    rw [serW, ih, serS_eq, ← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_range_succ' _ (n + 1),
      Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show j + 1 + i = j + (i + 1) by omega, pow_succ]; push_cast; ring

theorem serW_nonneg (ν : ℕ) {t : ℝ} (t0 : 0 ≤ t) (j n : ℕ) : 0 ≤ serW ν t j n := by
  rw [serW_eq]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg i) (mul_nonneg (bC_pos ν _).le (pow_nonneg t0 i))

theorem serW_le (ν : ℕ) {t : ℝ} (t0 : 0 ≤ t) (j n : ℕ) : serW ν t j n ≤ n * serS ν t j n := by
  rw [serW_eq, serS_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (bC_pos ν _).le (pow_nonneg t0 i))
  exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)

/-- The mean index of the terms is at most `√t`: `i²·bC ν i ≤ bC ν (i - 1)`. -/
theorem serW_le_sqrt (ν n : ℕ) {s : ℝ} (s0 : 0 ≤ s) : serW ν (s ^ 2) 0 n ≤ s * serS ν (s ^ 2) 0 n := by
  have t0 : 0 ≤ s ^ 2 := sq_nonneg s
  have hS := serS_nonneg ν t0 0 n
  rcases s0.eq_or_lt with h | h
  · rw [serW_eq, ← h]
    refine le_of_eq_of_le (Finset.sum_eq_zero fun i _ => ?_) (by simp)
    rcases i with _ | i <;> simp
  have key : ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 2 * (bC ν (0 + i) * (s ^ 2) ^ i) ≤
      s ^ 2 * serS ν (s ^ 2) 0 n := by
    rw [serS_eq, Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n, mul_add, Finset.mul_sum]
    have last : 0 ≤ s ^ 2 * (bC ν (0 + n) * (s ^ 2) ^ n) :=
      mul_nonneg t0 (mul_nonneg (bC_pos ν _).le (pow_nonneg t0 n))
    have : ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ 2 * (bC ν (0 + (k + 1)) * (s ^ 2) ^ (k + 1)) ≤
        ∑ k ∈ Finset.range n, s ^ 2 * (bC ν (0 + k) * (s ^ 2) ^ k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have := mul_le_mul_of_nonneg_right (bC_succ ν k) (pow_nonneg t0 (k + 1))
      rw [Nat.zero_add, Nat.zero_add]
      rw [pow_succ (s ^ 2) k] at this ⊢
      push_cast; linarith only [this]
    rw [Nat.cast_zero, zero_pow two_ne_zero, zero_mul, add_zero]
    linarith only [this, last]
  have h2 : 2 * s * serW ν (s ^ 2) 0 n ≤ s ^ 2 * serS ν (s ^ 2) 0 n +
      ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 2 * (bC ν (0 + i) * (s ^ 2) ^ i) := by
    rw [serW_eq, serS_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have c0 : 0 ≤ bC ν (0 + i) * (s ^ 2) ^ i := mul_nonneg (bC_pos ν _).le (pow_nonneg t0 i)
    have := mul_le_mul_of_nonneg_right (two_mul_le_add_sq s i) c0
    linarith only [this]
  refine le_of_mul_le_mul_left ?_ (show 0 < 2 * s by linarith only [h])
  linarith only [h2, key]

/-! ## A step -/

/-- `x` is finite and within `u·(a·S + 9/2·W)` of the terms `j` to `j + n`. -/
def Est (ν : ℕ) (t a : ℝ) (j n : ℕ) (y : Binary64) : Prop :=
  Fin64 y ∧ |val y - serS ν t j n| ≤ (a * serS ν t j n + 9 / 2 * serW ν t j n) / 2 ^ 53

theorem Est.mono {ν j n : ℕ} {t a b : ℝ} {y : Binary64} (t0 : 0 ≤ t) (h : Est ν t a j n y) (hab : a ≤ b) :
    Est ν t b j n y := by
  refine ⟨h.1, h.2.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
  have := mul_le_mul_of_nonneg_right hab (serS_nonneg ν t0 j n)
  linarith only [this]

/-- The error of an estimate, relative to its terms. -/
theorem Est.rel {ν j n : ℕ} {t a : ℝ} {y : Binary64} (t0 : 0 ≤ t) (h : Est ν t a j n y) (a1 : a ≤ 11)
    (hn : n ≤ 1000) : |val y - serS ν t j n| ≤ 1 / 2 ^ 40 * serS ν t j n := by
  have S0 := serS_nonneg ν t0 j n
  have h1 := mul_le_mul_of_nonneg_right a1 S0
  have h2 := (serW_le ν t0 j n).trans
    (mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ 1000 by exact_mod_cast hn) S0)
  refine h.2.trans ?_
  rw [div_le_iff₀ (by positivity)]
  norm_num
  linarith only [h1, h2, S0]

private theorem big : (2 : ℝ) ^ 202 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

private theorem u2 : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num

/-- `η ≤ 2^-60·c` for `c ≥ 2^-1000`. -/
private theorem η_le_c {c : ℝ} (hc : 1 / 2 ^ 1000 ≤ c) : η ≤ 1 / 2 ^ 60 * c := by
  have h1 : η ≤ 1 / 2 ^ 1060 := by
    unfold η
    rw [show (1 : ℝ) / 2 ^ 1060 = 2 ^ (-1060 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h2 : (1 : ℝ) / 2 ^ 1060 = 1 / 2 ^ 60 * (1 / 2 ^ 1000) := by
    rw [one_div_mul_one_div, ← pow_add]
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hc (by positivity))

/-- One step `h·t + w`, from the error `E` of the exact `h·t + w`, in any mode. -/
theorem step_core (m : Mode) (fm : Bool) {h t w : Binary64} {P c E : ℝ} (fh : Fin64 h) (ft : Fin64 t)
    (fw : Fin64 w) (p0 : 0 ≤ P) (hc : 1 / 2 ^ 1000 ≤ c) (hE : E ≤ (P + c) / 64)
    (e : |val h * val t - P| + |val w - c| ≤ E) (hS : P + c ≤ 2 ^ 200) :
    Fin64 (maF m fm h t w) ∧
      |val (maF m fm h t w) - (P + c)| ≤ E * (1 + 5 / 2 ^ 52) + (17 / 4 * P + 9 / 4 * c) / 2 ^ 53 := by
  have c0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hη := η_le_c hc
  have hη0 : 0 ≤ η := by unfold η; positivity
  have hb := big
  rw [show (2 : ℝ) ^ 202 = 4 * 2 ^ 200 by norm_num] at hb
  have E0 : 0 ≤ E := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans e
  have a1 := abs_le.1 (le_trans (le_add_of_nonneg_right (abs_nonneg (val w - c))) e)
  have a2 := abs_le.1 (le_trans (le_add_of_nonneg_left (abs_nonneg (val h * val t - P))) e)
  have q0 : |val h * val t + val w - (P + c)| ≤ E := by
    refine le_trans ?_ e
    rw [show val h * val t + val w - (P + c) = (val h * val t - P) + (val w - c) by ring]
    exact abs_add_le _ _
  have q0' := abs_le.1 q0
  cases fm with
  | true =>
    unfold maF
    rw [ite_eq_left rfl]
    have b2 : |val h * val t + val w| ≤ P + c + E := by
      rw [abs_le]; constructor <;> linarith only [q0'.1, q0'.2, p0, c0]
    obtain ⟨ff, v⟩ := fmaM_val m fh ft fw (b2.trans (by linarith only [hE, hS, hb, p0, c0]))
    refine ⟨ff, ?_⟩
    rw [v]
    have r := roundAtM_err m (val h * val t + val w)
    rw [u2] at r
    have := abs_sub_le (Model.roundAt fmt (val h * val t + val w) m) (val h * val t + val w) (P + c)
    linarith only [this, r, q0, b2, hη, p0, c0, E0]
  | false =>
    unfold maF
    rw [ite_eq_right (by decide)]
    have q1 : |val h * val t| ≤ P + E := by
      rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, p0]
    obtain ⟨fp, r1⟩ := mulM_err m fh ft (q1.trans (by linarith only [hE, hS, hb, p0, c0]))
    rw [u2] at r1
    change Fin64 (mul64M m h t) at fp
    change |val (mul64M m h t) - val h * val t| ≤ _ at r1
    have r1' := abs_le.1 r1
    have q2 : |val (mul64M m h t) + val w - (P + c)| ≤ E + (P + E) / 2 ^ 52 + 2 * η := by
      rw [abs_le]
      constructor <;> linarith only [r1'.1, r1'.2, q1, q0'.1, q0'.2]
    have q3 : |val (mul64M m h t) + val w| ≤ P + c + E + (P + E) / 2 ^ 52 + 2 * η := by
      have := abs_le.1 q2
      rw [abs_le]; constructor <;> linarith only [this.1, this.2, p0, c0, E0, hη0]
    obtain ⟨ff, r⟩ := addM_err m fp fw (q3.trans (by linarith only [hE, hS, hb, hη, p0, c0]))
    refine ⟨ff, ?_⟩
    rw [u2] at r
    change |val (add64M m (mul64M m h t) w) - (val (mul64M m h t) + val w)| ≤ _ at r
    have := abs_sub_le (val (add64M m (mul64M m h t) w)) (val (mul64M m h t) + val w) (P + c)
    linarith only [this, r, q2, q3, hη, hη0, p0, c0, E0]

/-- A step of Horner's scheme on the terms above. -/
theorem step_est (m : Mode) (fm : Bool) {ν j n : ℕ} {t h w : Binary64} {a : ℝ} (ft : Fin64 t)
    (t0 : 0 ≤ val t) (hF : serF ν (val t) ≤ 2 ^ 200) (hn : n ≤ 1000) (a0 : 7 / 2 ≤ a) (a1 : a ≤ 11)
    (fw : Fin64 w) (hc : 1 / 2 ^ 1000 ≤ bC ν j) (ew : |val w - bC ν j| ≤ 1 / 2 ^ 53 * bC ν j)
    (hh : Est ν (val t) a (j + 1) n h) : Est ν (val t) a j (n + 1) (maF m fm h t w) := by
  have S0 := serS_nonneg ν t0 (j + 1) n
  have W0 := serW_nonneg ν t0 (j + 1) n
  have c0 := (bC_pos ν j).le
  have hb := serS_le ν t0 j (n + 1)
  rw [serS] at hb
  have rel := hh.rel t0 a1 hn
  have p0 := mul_nonneg S0 t0
  have Wn := (serW_le ν t0 (j + 1) n).trans
    (mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ 1000 by exact_mod_cast hn) S0)
  have aS := mul_le_mul_of_nonneg_right a1 S0
  have e2 := mul_le_mul_of_nonneg_right hh.2 t0
  set S := serS ν (val t) (j + 1) n with hS
  set W := serW ν (val t) (j + 1) n with hW
  set c := bC ν j
  have e1 : |val h * val t - S * val t| ≤ (a * S + 9 / 2 * W) / 2 ^ 53 * val t := by
    rw [← sub_mul, abs_mul, abs_of_nonneg t0]; exact e2
  have hSW : (a * S + 9 / 2 * W) * val t ≤ 5000 * (S * val t) := by
    have := mul_le_mul_of_nonneg_right (show a * S + 9 / 2 * W ≤ 5000 * S by linarith only [aS, Wn, S0]) t0
    linarith only [this]
  have key := step_core m fm hh.1 ft fw p0 hc
    (E := (a * S + 9 / 2 * W) * val t / 2 ^ 53 + c / 2 ^ 53)
    (by linarith only [hSW, p0, c0]) (by rw [div_mul_eq_mul_div] at e1; linarith only [e1, ew]) (hb.trans hF)
  refine ⟨key.1, ?_⟩
  rw [serS, serW, ← hS, ← hW]
  refine key.2.trans ?_
  have ac := mul_le_mul_of_nonneg_right a0 c0
  linarith only [hSW, ac, p0, c0]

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

/-- A coefficient is the estimate of its term. -/
theorem leaf_est {ν j w : ℕ} {ws : List ℕ} {t a : ℝ} (a0 : 1 ≤ a) (h : wordsOK ν j (w :: ws) = true) :
    Est ν t a j 0 (f64w w) := by
  obtain ⟨⟨f, e, -⟩, -⟩ := wordsOK_head h
  refine ⟨f, e.trans ?_⟩
  rw [serS, serW]
  have := mul_le_mul_of_nonneg_right a0 (bC_pos ν j).le
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [this]) (by positivity)

/-- **Horner's scheme** on `n + 1` checked coefficients, in any mode. -/
theorem horn_est (m : Mode) (fm : Bool) {ν : ℕ} {t : Binary64} {a : ℝ} (ft : Fin64 t) (t0 : 0 ≤ val t)
    (hF : serF ν (val t) ≤ 2 ^ 200) (a0 : 7 / 2 ≤ a) (a1 : a ≤ 11) :
    ∀ (ws : List ℕ) (w j : ℕ), wordsOK ν j (w :: ws) = true → ws.length ≤ 1000 →
      Est ν (val t) a j ws.length (hornF m fm t w ws)
  | [], _, _, h, _ => leaf_est (le_trans (by norm_num) a0) h
  | v :: ws, w, j, h, hn => by
    obtain ⟨⟨f, e, hc⟩, h'⟩ := wordsOK_head h
    rw [List.length_cons] at hn
    have ih := horn_est m fm ft t0 hF a0 a1 ws v (j + 1) h' (by omega)
    exact step_est m fm ft t0 hF (by omega) a0 a1 f hc e ih

end Mathri.Special.BesselI
