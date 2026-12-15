/-
The tiny inputs of the CellPoly `tanpif`: for `0 < |x| < 2^-29` the program returns
`rnd(x·π₆₄)` (binary64 product in the mode). That lies within `7·2^-52·|x|` of `tan(πx)`
(`tan(πx) ≈ πx` within `(π|x|)³`, `π₆₄` within `2^-52` of `π`, one rounding), inside the margin
`2^-47·|tan(πx)|` of the axiom; at the listed tiny inputs the product lies in the cell by
`ptTinyOK`.
-/
module

public import Mathri.Pi.F32.CR.CellPoly.TanRound
public import Mathri.Pi.F32.CR.CellPoly.Tiny
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem pi64_err :
    |((884279719003555 / 281474976710656 : ℚ) : ℝ) - Real.pi| ≤ 1 / 2 ^ 52 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [abs_le]; push_cast; constructor <;> norm_num <;> linarith

/-- `tan` near zero, for `0 ≤ T ≤ 2^-26`: `T ≤ tan T ≤ T + T³`. -/
private theorem tan_small_pos {T : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ 1 / 2 ^ 26) :
    T ≤ Real.tan T ∧ Real.tan T ≤ T + T ^ 3 := by
  rcases h0.lt_or_eq with hp | he
  swap
  · subst he; simp
  have hpi := Real.pi_gt_three
  have hT1 : |T| ≤ 1 := by rw [abs_of_pos hp]; linarith only [h1]
  refine ⟨(Real.lt_tan hp (by linarith only [h1, hpi])).le, ?_⟩
  have hcb := Real.cos_bound hT1
  have hsb := Real.sin_bound hT1
  rw [abs_of_pos hp] at hcb hsb
  obtain ⟨c1, -⟩ := abs_le.1 hcb
  obtain ⟨-, s2⟩ := abs_le.1 hsb
  have hcos : 0 < Real.cos T := Real.cos_pos_of_le_one hT1
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos]
  have hT2 : T ^ 2 ≤ 1 / 2 ^ 52 := by
    have := mul_le_mul h1 h1 hp.le (by norm_num)
    nlinarith only [this]
  have p3 : 0 ≤ T ^ 3 := by positivity
  have e4 : T ^ 4 = T ^ 2 * T ^ 2 := by ring
  have e5 : T ^ 5 = T ^ 3 * T ^ 2 := by ring
  have e7 : T ^ 7 = T ^ 3 * T ^ 2 * T ^ 2 := by ring
  have q5 : T ^ 5 ≤ T ^ 3 * (1 / 2 ^ 52) := by rw [e5]; exact mul_le_mul_of_nonneg_left hT2 p3
  have q5' : 0 ≤ T ^ 5 := by positivity
  have q7 : 0 ≤ T ^ 7 := by positivity
  have q7' : T ^ 7 ≤ T ^ 3 * (1 / 2 ^ 52) := by
    rw [e7]
    have a : T ^ 2 * T ^ 2 ≤ 1 := by nlinarith only [hT2, sq_nonneg T]
    have := mul_le_mul_of_nonneg_left a p3
    nlinarith only [this, hT2, p3, sq_nonneg T, mul_nonneg p3 (sq_nonneg T)]
  have hc0 : 1 - T ^ 2 / 2 - T ^ 4 * (5 / 96) ≤ Real.cos T := by linarith only [c1]
  have hTT : 0 ≤ T + T ^ 3 := by positivity
  have m := mul_le_mul_of_nonneg_left hc0 hTT
  have ex : (T + T ^ 3) * (1 - T ^ 2 / 2 - T ^ 4 * (5 / 96)) =
      T + T ^ 3 / 2 - T ^ 5 * (1 / 2 + 5 / 96) - T ^ 7 * (5 / 96) := by ring
  rw [ex] at m
  linarith only [m, s2, q5, q7', p3, q5']

/-- `tan(πX)` near zero: within `(π|X|)³` of `πX`, and at least `π|X|` in magnitude. -/
private theorem tan_small {X : ℝ} (h : Real.pi * |X| ≤ 1 / 2 ^ 26) :
    |Real.tan (Real.pi * X) - Real.pi * X| ≤ (Real.pi * |X|) ^ 3 ∧
      Real.pi * |X| ≤ |Real.tan (Real.pi * X)| := by
  have hA : 0 ≤ Real.pi * |X| := by have := Real.pi_pos; positivity
  obtain ⟨t1, t2⟩ := tan_small_pos hA h
  have key : abs (Real.tan (Real.pi * |X|) - Real.pi * |X|) ≤ (Real.pi * |X|) ^ 3 ∧
      Real.pi * |X| ≤ |Real.tan (Real.pi * |X|)| :=
    ⟨abs_le.2 ⟨by linarith only [t1, t2, pow_nonneg hA 3], by linarith only [t2]⟩,
      le_trans t1 (le_abs_self _)⟩
  rcases abs_choice X with e | e
  · rw [e] at key ⊢; exact key
  · rw [e, mul_neg, Real.tan_neg, abs_neg,
      show -Real.tan (Real.pi * X) - -(Real.pi * X) = -(Real.tan (Real.pi * X) - Real.pi * X) by
        ring, abs_neg] at key
    rw [e, mul_neg]; exact key

/-- Within `e < |s|` of `s`: the same sign, and the magnitude within `e` of `|s|`. -/
private theorem near_sign {y s e : ℝ} (h : |y - s| ≤ e) (he : e < |s|) :
    (y < 0 ↔ s < 0) ∧ |s| - e ≤ |y| ∧ |y| ≤ |s| + e := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hs0 : s ≠ 0 := by rintro rfl; rw [abs_zero] at he; linarith [abs_nonneg (y - 0)]
  rcases lt_or_gt_of_ne hs0 with hs | hs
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
/-- **The tiny inputs of `tanpif`** round like `tan(πx)` in every mode. -/
theorem ptTan_tiny {near : List (ℕ × ℕ)}
    (hax : Mathri.TMD.PifCellT (fun v => Real.tan (Real.pi * v)) 0 (2 ^ 21) 4 near)
    (hnt : ptTinyOK near = true) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (ha0 : 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (ha1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff) :
    F32.IsRound m (Real.tan (Real.pi * F32.val x))
      (rndM m (mul64M m (extM m x) (f64w wPCPi))) := by
  have hX0 : F32.val x ≠ 0 := fun e => by
    rw [(pc_zero_word hx).1 e] at ha0; exact absurd ha0 (by omega)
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
  have hFa : |Real.tan (Real.pi * |F32.val x|)| = |Real.tan (Real.pi * F32.val x)| :=
    pt_tan_abs _
  generalize hA : |F32.val x| = A at hA0 hA1 hAm hFa
  generalize hpq : ((884279719003555 / 281474976710656 : ℚ) : ℝ) = pq at hye hpe
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hA1' : A < 1 / 2 ^ 29 := by
    rw [show (1 : ℝ) / 2 ^ 29 = 2 ^ (-29 : ℤ) by norm_num]; exact hA1
  have hAm' : 1 / 2 ^ 149 ≤ A := by
    rw [show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by norm_num]; exact hAm
  clear hA1 hAm
  have hpA4 : Real.pi * A ≤ 4 * A :=
    mul_le_mul_of_nonneg_right (by linarith only [hpi2]) hA0.le
  obtain ⟨s1, s2⟩ := tan_small (X := F32.val x) (by rw [hA]; linarith only [hpA4, hA1'])
  rw [hA] at s1 s2
  generalize hs : Real.tan (Real.pi * F32.val x) = s at s1 s2 hFa
  have hA2 : A * A ≤ 1 / 2 ^ 58 := by
    have := mul_le_mul hA1'.le hA1'.le hA0.le (by norm_num)
    linarith only [this]
  have hT3 : (Real.pi * A) ^ 3 ≤ A * (1 / 2 ^ 52) := by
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
  have hXA : |F32.val x * pq| = A * pq := by
    rw [abs_mul, hA, abs_of_pos (by rw [← hpq]; norm_num)]
  have hpq4 : pq ≤ 4 := by rw [← hpq]; norm_num
  have hpq3 : 3 ≤ pq := by rw [← hpq]; norm_num
  have hXe : |F32.val x * pq - Real.pi * F32.val x| ≤ A * (1 / 2 ^ 52) := by
    rw [show F32.val x * pq - Real.pi * F32.val x = F32.val x * (pq - Real.pi) by ring, abs_mul, hA]
    exact mul_le_mul_of_nonneg_left hpe hA0.le
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  rw [hu, hXA] at hye
  have hApq : A * pq ≤ A * 4 := mul_le_mul_of_nonneg_left hpq4 hA0.le
  have hApq3 : A * 3 ≤ A * pq := mul_le_mul_of_nonneg_left hpq3 hA0.le
  have herr : |val y - s| ≤ A * (7 / 2 ^ 52) := by
    have t1 := abs_sub_le (val y) (F32.val x * pq) s
    have t2 := abs_sub_le (F32.val x * pq) (Real.pi * F32.val x) s
    have s1' : |Real.pi * F32.val x - s| ≤ (Real.pi * A) ^ 3 := by rw [abs_sub_comm]; exact s1
    generalize 2 * η = H at hye hη
    linarith only [t1, t2, hye, hη, hXe, s1', hT3, hApq, hA0]
  have hpA : 3.14 * A ≤ Real.pi * A := mul_le_mul_of_nonneg_right hpi1.le hA0.le
  have hsA : A * 3 ≤ |s| := by linarith only [s2, hpA, hA0]
  have hlt : A * (7 / 2 ^ 52) < |s| := by linarith only [hsA, hA0]
  obtain ⟨hsg, hy1, hy2⟩ := near_sign herr hlt
  have hq : ∀ k : ℤ, ((4 : ℕ) : ℝ) * |F32.val x| ≠ k := by
    intro k hk
    rw [hA] at hk
    have h1 : (0 : ℝ) < k := by push_cast at hk; linarith
    have h2 : (k : ℝ) < 1 := by push_cast at hk; linarith only [hk, hA1']
    have : (0 : ℤ) < k := by exact_mod_cast h1
    have : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  have hax' := pt_axiom hax hx (hA ▸ hA0) (by rw [hA]; linarith only [hA1']) hq
  rw [hA, hFa] at hax'
  have hy0 : val y ≠ 0 := by
    intro e; rw [e, abs_zero] at hy1; linarith only [hy1, hlt]
  have hs4 : |s| ≤ A * 4 + A * (1 / 2 ^ 52) := by
    have := abs_sub_abs_le_abs_sub s (Real.pi * F32.val x)
    rw [abs_mul, abs_of_pos Real.pi_pos, hA] at this
    have s1' : |s - Real.pi * F32.val x| ≤ (Real.pi * A) ^ 3 := s1
    linarith only [this, s1', hT3, hpA4]
  have hM : (1 : ℝ) ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq, show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; norm_num
  have hmax : |val y| ≤ F32.maxR := by linarith only [hy2, hs4, hA1', hM, hA0]
  generalize hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) = o at hax'
  cases o with
  | none =>
    obtain ⟨n, hn1, hn2⟩ := hax'
    unfold Mathri.TMD.pifCellBT at hn1 hn2
    rw [hFa] at hn1 hn2
    have hB : A * (7 / 2 ^ 52) ≤ 1 / 2 ^ 47 * |s| := by linarith only [hsA, hA0]
    exact F32.isRound_of_cell_signed m n hyf hy0 hsg hmax
      (by linarith only [hy1, hn1, hB]) (by linarith only [hy2, hn2, hB])
      (by linarith only [hn1, abs_nonneg s]) (by linarith only [hn2, abs_nonneg s])
  | some n =>
    obtain ⟨hn1, hn2⟩ := hax'
    have hxa := F32.val_abs hx
    rw [← F32.toNatBits_abs32] at hl
    have hyA : |(|val y|) - F32.val (ExecFloat.Binary.abs x) * (ptPiQ : ℝ)| ≤
        (1 / 2 ^ 52 + 1 / 2 ^ 60) * (F32.val (ExecFloat.Binary.abs x) * (ptPiQ : ℝ)) := by
      rw [hxa, hA, show ((ptPiQ : ℚ) : ℝ) = pq by rw [← hpq]; rfl]
      have t := abs_abs_sub_abs_le_abs_sub (val y) (F32.val x * pq)
      rw [hXA] at t
      have hη' : A * (1 / 2 ^ 60) ≤ 1 / 2 ^ 60 * (A * pq) := by linarith only [hApq3, hA0]
      generalize 2 * η = H at hye hη
      linarith only [t, hye, hη, hη']
    obtain ⟨b1, b2⟩ := ptTinyOK_spec hnt (mem_of_lookup hl)
      (by rw [F32.toNatBits_abs32]; omega) hyA
    exact F32.isRound_of_cell_signed m n hyf hy0 hsg hmax b1 b2 hn1 hn2

end Mathri.Pi
