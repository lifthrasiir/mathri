/-
The tiny inputs of the CellPoly `sinpif`: for `0 < |x| < 2^-29` the program returns
`rnd(x·π₆₄)` (binary64 product in the mode). That lies within `2^-49·|sin(πx)|` of `sin(πx)`
(`sin(πx) ≈ πx` within `(π|x|)³/6`, `π₆₄` within `2^-52` of `π`, one rounding), and the axiom
does not list these inputs (`pcNoTiny`), so it places `sin(πx)` and the product in one cell.
-/
module

public import Mathri.Pi.F32.CR.CellPoly.Round
public import Mathri.Pi.F32.CR.CellPoly.Common
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `π` in binary64. -/
theorem pc_pi64 : Fin64 (f64w wPCPi) ∧
    val (f64w wPCPi) = (884279719003555 / 281474976710656 : ℚ) :=
  of_decodes (by decide +kernel)

private theorem pi64_err :
    |((884279719003555 / 281474976710656 : ℚ) : ℝ) - Real.pi| ≤ 1 / 2 ^ 52 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [abs_le]; push_cast; constructor <;> norm_num <;> linarith

/-- `sin` near zero: within `t³/6` of `t`, and at least `t - t³/6` in magnitude. -/
private theorem sin_small (X : ℝ) :
    |Real.sin (Real.pi * X) - Real.pi * X| ≤ (Real.pi * |X|) ^ 3 / 6 ∧
      Real.pi * |X| - (Real.pi * |X|) ^ 3 / 6 ≤ |Real.sin (Real.pi * X)| := by
  have key : ∀ T : ℝ, 0 ≤ T → |Real.sin T - T| ≤ T ^ 3 / 6 ∧ T - T ^ 3 / 6 ≤ |Real.sin T| := by
    intro T hT
    rcases hT.lt_or_eq with hT | hT
    · have a1 := Real.sin_gt_sub_cube hT
      have a2 := Real.sin_le hT.le
      have hp : 0 ≤ T ^ 3 := by positivity
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      exact le_trans (by linarith) (le_abs_self _)
    · subst hT; simp
  have e : |Real.sin (Real.pi * X) - Real.pi * X| =
      abs (Real.sin (Real.pi * |X|) - Real.pi * |X|) ∧
      |Real.sin (Real.pi * X)| = |Real.sin (Real.pi * |X|)| := by
    rcases abs_choice X with h | h <;> rw [h]
    · exact ⟨rfl, rfl⟩
    · rw [mul_neg, Real.sin_neg, abs_neg,
        show -Real.sin (Real.pi * X) - -(Real.pi * X) = -(Real.sin (Real.pi * X) - Real.pi * X) by
          ring, abs_neg]
      exact ⟨rfl, rfl⟩
  rw [e.1, e.2]
  exact key _ (by have := Real.pi_pos; positivity)

/-- Within `e < |s|` of `s`: the same sign, and the magnitude within `e` of `|s|`. -/
private theorem near_sign {y s e : ℝ} (h : |y - s| ≤ e) (he : e < |s|) :
    (y < 0 ↔ s < 0) ∧ |s| - e ≤ |y| ∧ |y| ≤ |s| + e := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases lt_or_gt_of_ne (show s ≠ 0 by rintro rfl; rw [abs_zero] at he; linarith [abs_nonneg (y - 0)]) with hs | hs
  · rw [abs_of_neg hs] at he ⊢
    have hy : y < 0 := by linarith
    rw [abs_of_neg hy]
    exact ⟨⟨fun _ => hs, fun _ => hy⟩, by linarith, by linarith⟩
  · rw [abs_of_pos hs] at he ⊢
    have hy : 0 < y := by linarith
    rw [abs_of_pos hy]
    exact ⟨⟨fun h => absurd h (not_lt.2 hy.le), fun h => absurd h (not_lt.2 hs.le)⟩, by linarith,
      by linarith⟩

set_option maxHeartbeats 1000000 in
/-- **The tiny inputs of `sinpif`** round like `sin(πx)` in every mode. -/
theorem pcSin_tiny {near : List (ℕ × ℕ)}
    (hax : Mathri.TMD.PifCell (fun v => Real.sin (Real.pi * v)) 0 (2 ^ 22) 2 near)
    (hnt : pcNoTiny near = true) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (ha0 : 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (ha1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff) :
    F32.IsRound m (Real.sin (Real.pi * F32.val x)) (rndM m (mul64M m (extM m x) (f64w wPCPi))) := by
  have hX0 : F32.val x ≠ 0 := fun e => by rw [(pc_zero_word hx).1 e] at ha0; exact absurd ha0 (by omega)
  have hA0 : 0 < |F32.val x| := abs_pos.2 hX0
  have hA1 : |F32.val x| < 2 ^ (-29 : ℤ) := by
    rw [← wordAbs_29]; exact pc_lt_word hx (by norm_num) (by omega)
  have hAm := pc_min hx hX0
  obtain ⟨hef, hev⟩ := extM_spec m hx
  obtain ⟨hpf, hpv⟩ := pc_pi64
  have hpe := pi64_err
  have hb : |val (extM m x) * val (f64w wPCPi)| ≤ 2 ^ (1023 : ℤ) := by
    rw [hev, hpv, abs_mul]
    have : |((884279719003555 / 281474976710656 : ℚ) : ℝ)| ≤ 4 := by norm_num [abs_le]
    have h29 : (2 : ℝ) ^ (-29 : ℤ) ≤ 1 := by norm_num
    calc |F32.val x| * |((884279719003555 / 281474976710656 : ℚ) : ℝ)| ≤ 1 * 4 :=
          mul_le_mul (by linarith) this (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by
          rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num
  obtain ⟨hyf, hye⟩ := mulM_err m hef hpf hb
  simp only [mul64M]
  generalize ExecFloat.Binary.mul (extM m x) (f64w wPCPi) m = y at hyf hye ⊢
  rw [hev, hpv] at hye
  generalize hA : |F32.val x| = A at hA0 hA1 hAm
  generalize hpq : ((884279719003555 / 281474976710656 : ℚ) : ℝ) = pq at hye hpe
  obtain ⟨s1, s2⟩ := sin_small (F32.val x)
  rw [hA] at s1 s2
  generalize hs : Real.sin (Real.pi * F32.val x) = s at s1 s2
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hA1' : A < 1 / 2 ^ 29 := by
    rw [show (1 : ℝ) / 2 ^ 29 = 2 ^ (-29 : ℤ) by norm_num]; exact hA1
  have hAm' : 1 / 2 ^ 149 ≤ A := by
    rw [show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by norm_num]; exact hAm
  clear hA1 hAm
  have hA2 : A * A ≤ 1 / 2 ^ 58 := by
    have := mul_le_mul hA1'.le hA1'.le hA0.le (by norm_num)
    linarith only [this]
  have hT3 : (Real.pi * A) ^ 3 / 6 ≤ A * (11 / 2 ^ 58) := by
    have h1 : (Real.pi * A) ^ 3 = Real.pi ^ 3 * (A * A) * A := by ring
    have h2 : Real.pi ^ 3 ≤ 4 ^ 3 :=
      pow_le_pow_left₀ Real.pi_pos.le (by linarith only [hpi2]) 3
    rw [h1]
    have : Real.pi ^ 3 * (A * A) ≤ 4 ^ 3 * (1 / 2 ^ 58) :=
      mul_le_mul h2 hA2 (by positivity) (by norm_num)
    have := mul_le_mul_of_nonneg_right this hA0.le
    linarith only [this, hA0]
  have hη : 2 * η ≤ A * (1 / 2 ^ 60) := by
    have : (2 : ℝ) * η ≤ 1 / 2 ^ 1074 := by norm_num
    generalize 2 * η = H at this ⊢
    linarith only [this, hAm']
  have hXA : |F32.val x * pq| ≤ A * 4 := by
    rw [abs_mul, hA]
    have : |pq| ≤ 4 := by rw [← hpq]; norm_num [abs_le]
    exact mul_le_mul_of_nonneg_left this hA0.le
  have hXe : |F32.val x * pq - Real.pi * F32.val x| ≤ A * (1 / 2 ^ 52) := by
    rw [show F32.val x * pq - Real.pi * F32.val x = F32.val x * (pq - Real.pi) by ring, abs_mul, hA]
    exact mul_le_mul_of_nonneg_left hpe hA0.le
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have herr : |val y - s| ≤ A * (6 / 2 ^ 52) := by
    have t1 := abs_sub_le (val y) (F32.val x * pq) s
    have t2 := abs_sub_le (F32.val x * pq) (Real.pi * F32.val x) s
    have t3 : 2 * u * |F32.val x * pq| ≤ 1 / 2 ^ 52 * (A * 4) := by
      rw [hu]; exact mul_le_mul_of_nonneg_left hXA (by norm_num)
    generalize 2 * u = U at hye t3
    generalize 2 * η = H at hye hη
    have s1' : |Real.pi * F32.val x - s| ≤ (Real.pi * A) ^ 3 / 6 := by rw [abs_sub_comm]; exact s1
    linarith only [t1, t2, t3, hye, hη, hXe, s1', hT3, hA0]
  have hpA : 3.14 * A ≤ Real.pi * A := mul_le_mul_of_nonneg_right hpi1.le hA0.le
  have hsA : A * 3 ≤ |s| := by linarith only [s2, hT3, hpA, hA0]
  have hlt : A * (6 / 2 ^ 52) < |s| := by linarith only [hsA, hA0]
  obtain ⟨hsg, hy1, hy2⟩ := near_sign herr hlt
  -- the axiom's cell
  have hq : ∀ k : ℤ, ((2 : ℕ) : ℝ) * |F32.val x| ≠ k := by
    intro k hk
    rw [hA] at hk
    have h1 : (0 : ℝ) < k := by push_cast at hk; linarith
    have h2 : (k : ℝ) < 1 := by
      push_cast at hk
      have : A < 1 / 2 := by linarith only [hA1']
      linarith only [hk, this]
    have : (0 : ℤ) < k := by exact_mod_cast h1
    have : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  have hax' := pc_axiom hax hx (hA ▸ hA0) (hA ▸ hA0.le)
    (by rw [hA]; linarith only [hA1']) hq
  have hFa : |Real.sin (Real.pi * |F32.val x|)| = |s| := by
    rw [← hs]
    rcases abs_choice (F32.val x) with e | e <;> rw [e]
    rw [mul_neg, Real.sin_neg, abs_neg]
  generalize hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) = o at hax'
  cases o with
  | some n =>
    have := all_mem hnt (mem_of_lookup hl)
    simp only [decide_eq_true_eq] at this
    omega
  | none =>
    obtain ⟨n, hn1, hn2⟩ := hax'
    unfold Mathri.TMD.pifCellB at hn1 hn2
    rw [hFa] at hn1 hn2
    have hB : A * (6 / 2 ^ 52) ≤ 1 / 2 ^ 49 * |s| := by linarith only [hsA, hA0]
    have hy0 : val y ≠ 0 := by
      intro e; rw [e, abs_zero] at hy1; linarith only [hy1, hlt]
    have hs1 : |s| ≤ 1 := by rw [← hs]; exact Real.abs_sin_le_one _
    have hM : (2 : ℝ) ≤ F32.maxR := by
      rw [F32.maxR, F32.posMax_eq, show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; norm_num
    have hB1 : A * (6 / 2 ^ 52) ≤ 1 := by linarith only [hB, hs1]
    exact F32.isRound_of_cell_signed m n hyf hy0 hsg (by linarith only [hy2, hs1, hB1, hM])
      (by linarith only [hy1, hn1, hB]) (by linarith only [hy2, hn2, hB])
      (by linarith only [hn1, abs_nonneg s]) (by linarith only [hn2, abs_nonneg s])

end Mathri.Pi
