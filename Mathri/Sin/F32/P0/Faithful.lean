/-
The two branches of the faithful (`p = 0`) path: from a reduced argument `hi + lo` close to `ρ`,
`hi + ts` is within one ulp of `sin ρ` and `H + tc` within one ulp of `cos ρ`. Both prove that the
sum before its final rounding is within half an ulp (`faithful`), with the half ulp read off the
binade: `2^-25·|v|` everywhere, `2^-25` once `|v| ≥ 1/2`.
-/
import Mathri.Sin.F32.P0.Kernel
import Mathri.Real.CosTaylor

namespace Mathri.Sin

open Mathri.F32 Mathri.Kernel Mathri.Real FloatLib.Floats

/-! ## Trigonometric facts -/

theorem abs_cos_sub_one_le (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
  rw [abs_le]
  constructor
  · linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  · linarith [Real.cos_le_one x, sq_nonneg x]

theorem abs_sin_le_abs' (x : ℝ) : |Real.sin x| ≤ |x| := by
  simpa using Real.abs_sin_sub_sin_le x 0

theorem sin_add_err (h l : ℝ) :
    |Real.sin (h + l) - Real.sin h - l * Real.cos h| ≤ |Real.sin h| * (l ^ 2 / 2) + |l| ^ 3 / 6 := by
  have e : Real.sin (h + l) - Real.sin h - l * Real.cos h =
      Real.sin h * (Real.cos l - 1) + Real.cos h * (Real.sin l - l) := by
    rw [Real.sin_add]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_cos_sub_one_le l) (abs_nonneg _)
  · rw [abs_mul]
    calc |Real.cos h| * |Real.sin l - l| ≤ 1 * (|l| ^ 3 / 6) :=
          mul_le_mul (Real.abs_cos_le_one h) (abs_sin_sub_self_le l) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _

theorem cos_add_err (h l : ℝ) :
    |Real.cos (h + l) - Real.cos h + l * Real.sin h| ≤ l ^ 2 / 2 + |Real.sin h| * (|l| ^ 3 / 6) := by
  have e : Real.cos (h + l) - Real.cos h + l * Real.sin h =
      Real.cos h * (Real.cos l - 1) - Real.sin h * (Real.sin l - l) := by
    rw [Real.cos_add]; ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    calc |Real.cos h| * |Real.cos l - 1| ≤ 1 * (l ^ 2 / 2) :=
          mul_le_mul (Real.abs_cos_le_one h) (abs_cos_sub_one_le l) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sin_sub_self_le l) (abs_nonneg _)

/-- Half an ulp is at least `2^-25·|v|`. -/
theorem half_ulp_rel (v : ℝ) : 2 ^ (-25 : ℤ) * |v| ≤ ulp v / 2 := by
  have := ulp_ge v
  rw [show (2 : ℝ) ^ (-25 : ℤ) * |v| = 2 ^ (-24 : ℤ) * |v| / 2 by
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 2 ^ (-24 : ℤ) / 2 by norm_num]; ring]
  generalize (2 : ℝ) ^ (-24 : ℤ) * |v| = a at this ⊢
  linarith

/-- Half an ulp is at least `2^-25` once `|v| ≥ 1/2`. -/
theorem half_ulp_abs {v : ℝ} (h : 1 / 2 ≤ |v|) : 2 ^ (-25 : ℤ) ≤ ulp v / 2 := by
  have := ulp_ge_pow (v := v) (E := -1) (by norm_num; linarith)
  rw [show (2 : ℝ) ^ (-25 : ℤ) = 2 ^ ((-1 : ℤ) - 23) / 2 by norm_num]
  generalize (2 : ℝ) ^ ((-1 : ℤ) - 23) = a at this ⊢
  linarith

/-! ## The sine branch -/

/-- The error of `hi + ts` against `sin ρ` before its last rounding, per unit of `|hi|`, at
`S = hi²`. -/
noncomputable def sTot (c : ℝ) (cs : List ℝ) (N : ℕ) (S lam er tay lm Bh mu : ℝ) : ℝ :=
  sLoErr c cs S lam er + |oddResid c cs N S| + tay + lam * lm / 2 + lam * lm ^ 2 / 6 +
    lm * S * Bh * (5 / 96) + mu

set_option maxHeartbeats 1000000 in
theorem sinBranch {MH c : Binary32} {cs : List Binary32} (hMH : Fin32 MH) (hMHv : val MH = -1 / 2)
    (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d) (hc1 : |val c| ≤ 1) (hcs1 : ∀ d ∈ cs, |val d| ≤ 1)
    (hlen : cs.length ≤ 18) {hi lo : Binary32} (hhi : Fin32 hi) (hlo : Fin32 lo)
    {h0 lam lm mu Bh h1 tay ρ : ℝ} {N : ℕ}
    (hh0 : 0 < h0) (hη0 : η ≤ h0) (hh0' : h0 ≤ |val hi|) (hBh : |val hi| ≤ Bh) (hBh1 : Bh ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hlo1 : |val lo| ≤ lam * |val hi|) (hlo2 : |val lo| ≤ lm)
    (hρ : |val hi + val lo - ρ| ≤ mu * |val hi|)
    (htay : Bh ^ (2 * N + 2) / ((2 * N + 3).factorial : ℝ) ≤ tay)
    (hrel : ∀ S ∈ Set.Icc (0 : ℝ) (h1 ^ 2),
      sTot (val c) (cs.map val) N S lam (η / h0) tay lm Bh mu ≤ 2 ^ (-25 : ℤ) * (sinL S - lam - mu))
    (habs : ∀ h ∈ Set.Icc h1 Bh,
      h * sTot (val c) (cs.map val) N (h ^ 2) lam (η / h0) tay lm Bh mu ≤ 2 ^ (-25 : ℤ))
    (habs2 : ∀ h ∈ Set.Icc h1 Bh, 1 / 2 ≤ h * sinL (h ^ 2) - lm - mu * h) :
    Fin32 (hi + sinLoF MH c cs hi lo) ∧
      |val (hi + sinLoF MH c cs hi lo) - Real.sin ρ| ≤ ulp (Real.sin ρ) := by
  obtain ⟨htsf, hts⟩ := sinLo_spec hMH hMHv hc hcs hc1 hcs1 hlen hhi hlo hh0 hη0 hh0'
    (hBh.trans hBh1) hlam0 hlam1 hlo1
  generalize sinLoF MH c cs hi lo = ts at htsf hts ⊢
  have hlo0 : 0 ≤ lm := (abs_nonneg _).trans hlo2
  have hmu0 : 0 ≤ mu * |val hi| := (abs_nonneg _).trans hρ
  -- the approximation errors
  have a1 := oddPoly_approx (val c) (cs.map val) N (B := Bh) (val hi) hBh
  have a2 := sin_add_err (val hi) (val lo)
  have a3 := Real.cos_bound (x := val hi) (hBh.trans hBh1)
  have a4 := Real.abs_sin_sub_sin_le ρ (val hi + val lo)
  generalize hh : |val hi| = h at hh0' hBh hlo1 hρ hts a1 a3 hmu0
  have hhn : 0 ≤ h := by rw [← hh]; positivity
  have hh1 : h ≤ 1 := hBh.trans hBh1
  have hS : val hi ^ 2 = h ^ 2 := by rw [← hh, sq_abs]
  rw [hS] at hts a1
  have hmu : 0 ≤ mu := by
    rcases eq_or_lt_of_le hhn with h0' | h0'
    · rw [← h0'] at hh0'; linarith
    · exact nonneg_of_mul_nonneg_left hmu0 h0'
  -- the pieces, each per unit of `h`
  have b1 : |oddPolyR (val c) (cs.map val) (val hi) - Real.sin (val hi)| ≤
      h * (|oddResid (val c) (cs.map val) N (h ^ 2)| + tay) :=
    a1.trans (mul_le_mul_of_nonneg_left (by linarith) hhn)
  have hsh : |Real.sin (val hi)| ≤ h := by rw [← hh]; exact abs_sin_le_abs' _
  have b2 : |Real.sin (val hi + val lo) - Real.sin (val hi) - val lo * Real.cos (val hi)| ≤
      h * (lam * lm / 2 + lam * lm ^ 2 / 6) := by
    refine a2.trans ?_
    have hl2 : val lo ^ 2 ≤ lam * h * lm := by
      rw [← sq_abs]; rw [sq]
      exact mul_le_mul hlo1 hlo2 (abs_nonneg _) (by positivity)
    have hl3 : |val lo| ^ 3 ≤ lam * h * lm ^ 2 := by
      calc |val lo| ^ 3 = |val lo| * (|val lo| * |val lo|) := by ring
        _ ≤ (lam * h) * (lm * lm) := mul_le_mul hlo1
            (mul_le_mul hlo2 hlo2 (abs_nonneg _) hlo0) (by positivity) (by positivity)
        _ = lam * h * lm ^ 2 := by ring
    have t1 : |Real.sin (val hi)| * (val lo ^ 2 / 2) ≤ h * (lam * h * lm / 2) :=
      mul_le_mul hsh (by linarith) (by positivity) hhn
    have t2 : h * (lam * h * lm / 2) ≤ h * (lam * lm / 2) := by
      apply mul_le_mul_of_nonneg_left _ hhn
      have := mul_le_mul_of_nonneg_left hh1 (by positivity : 0 ≤ lam * lm)
      linarith
    have t3 : |val lo| ^ 3 / 6 ≤ h * (lam * lm ^ 2 / 6) := by
      have : lam * h * lm ^ 2 = h * (lam * lm ^ 2) := by ring
      linarith
    linarith
  have b3 : |val lo * Real.cos (val hi) - val lo * (1 - h ^ 2 / 2)| ≤
      h * (lm * h ^ 2 * Bh * (5 / 96)) := by
    rw [hS] at a3
    rw [← mul_sub, abs_mul]
    have h4 : h ^ 4 ≤ h * h ^ 2 * Bh := by
      have := mul_le_mul_of_nonneg_left hBh (by positivity : 0 ≤ h * h ^ 2)
      calc h ^ 4 = h * h ^ 2 * h := by ring
        _ ≤ _ := this
    calc |val lo| * |Real.cos (val hi) - (1 - h ^ 2 / 2)| ≤ lm * (h ^ 4 * (5 / 96)) :=
          mul_le_mul hlo2 a3 (abs_nonneg _) hlo0
      _ ≤ lm * ((h * h ^ 2 * Bh) * (5 / 96)) := by gcongr
      _ = _ := by ring
  have b4 : |Real.sin ρ - Real.sin (val hi + val lo)| ≤ mu * h := by
    rw [abs_sub_comm] at hρ; exact a4.trans hρ
  have hz : |val hi + val ts - Real.sin ρ| ≤
      h * sTot (val c) (cs.map val) N (h ^ 2) lam (η / h0) tay lm Bh mu := by
    unfold oddPolyR at b1
    rw [hS] at b1
    have e : val hi + val ts - Real.sin ρ =
        (val ts - (h ^ 2 * val hi * hornerR (h ^ 2) (val c) (cs.map val) +
          val lo * (1 - h ^ 2 / 2))) +
        (val hi + h ^ 2 * val hi * hornerR (h ^ 2) (val c) (cs.map val) - Real.sin (val hi)) -
        (Real.sin (val hi + val lo) - Real.sin (val hi) - val lo * Real.cos (val hi)) -
        (val lo * Real.cos (val hi) - val lo * (1 - h ^ 2 / 2)) +
        (Real.sin (val hi + val lo) - Real.sin ρ) := by ring
    rw [e]
    have c1 := abs_add_le (val ts - (h ^ 2 * val hi * hornerR (h ^ 2) (val c) (cs.map val) +
          val lo * (1 - h ^ 2 / 2)))
        (val hi + h ^ 2 * val hi * hornerR (h ^ 2) (val c) (cs.map val) - Real.sin (val hi))
    have c2 := abs_sub ((val ts - (h ^ 2 * val hi * hornerR (h ^ 2) (val c) (cs.map val) +
          val lo * (1 - h ^ 2 / 2))) +
        (val hi + h ^ 2 * val hi * hornerR (h ^ 2) (val c) (cs.map val) - Real.sin (val hi)))
        (Real.sin (val hi + val lo) - Real.sin (val hi) - val lo * Real.cos (val hi))
    have c3 := abs_sub ((val ts - (h ^ 2 * val hi * hornerR (h ^ 2) (val c) (cs.map val) +
          val lo * (1 - h ^ 2 / 2))) +
        (val hi + h ^ 2 * val hi * hornerR (h ^ 2) (val c) (cs.map val) - Real.sin (val hi)) -
        (Real.sin (val hi + val lo) - Real.sin (val hi) - val lo * Real.cos (val hi)))
        (val lo * Real.cos (val hi) - val lo * (1 - h ^ 2 / 2))
    have c4 := abs_add_le ((val ts - (h ^ 2 * val hi * hornerR (h ^ 2) (val c) (cs.map val) +
          val lo * (1 - h ^ 2 / 2))) +
        (val hi + h ^ 2 * val hi * hornerR (h ^ 2) (val c) (cs.map val) - Real.sin (val hi)) -
        (Real.sin (val hi + val lo) - Real.sin (val hi) - val lo * Real.cos (val hi)) -
        (val lo * Real.cos (val hi) - val lo * (1 - h ^ 2 / 2)))
        (Real.sin (val hi + val lo) - Real.sin ρ)
    rw [abs_sub_comm (Real.sin (val hi + val lo))] at c4
    unfold sTot
    have e2 : h * (sLoErr (val c) (cs.map val) (h ^ 2) lam (η / h0) +
        |oddResid (val c) (cs.map val) N (h ^ 2)| + tay + lam * lm / 2 + lam * lm ^ 2 / 6 +
        lm * h ^ 2 * Bh * (5 / 96) + mu) =
        h * sLoErr (val c) (cs.map val) (h ^ 2) lam (η / h0) +
        h * (|oddResid (val c) (cs.map val) N (h ^ 2)| + tay) +
        h * (lam * lm / 2 + lam * lm ^ 2 / 6) + h * (lm * h ^ 2 * Bh * (5 / 96)) + mu * h := by
      ring
    rw [e2]
    linarith
  -- the budget
  have hsl : Real.sin (val hi) - Real.sin ρ = (Real.sin (val hi) - Real.sin (val hi + val lo)) +
      (Real.sin (val hi + val lo) - Real.sin ρ) := by ring
  have hsd : |Real.sin (val hi) - Real.sin (val hi + val lo)| ≤ |val lo| := by
    simpa using Real.abs_sin_sub_sin_le (val hi) (val hi + val lo)
  have hsρ : |Real.sin (val hi) - Real.sin ρ| ≤ |val lo| + mu * h := by
    rw [hsl]; refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm (Real.sin (val hi + val lo))]; linarith
  have hsL := abs_sin_ge' (val hi)
  rw [hh, hS] at hsL
  have hsρ' := abs_sub_abs_le_abs_sub (Real.sin (val hi)) (Real.sin ρ)
  have hbudget : h * sTot (val c) (cs.map val) N (h ^ 2) lam (η / h0) tay lm Bh mu ≤
      ulp (Real.sin ρ) / 2 ∧
      h * sTot (val c) (cs.map val) N (h ^ 2) lam (η / h0) tay lm Bh mu ≤ 1 := by
    have hp25 : (2 : ℝ) ^ (-25 : ℤ) ≤ 1 := by norm_num
    rcases le_or_gt h h1 with hle | hgt
    · have := hrel (h ^ 2) ⟨by positivity, pow_le_pow_left₀ hhn hle 2⟩
      have hm := mul_le_mul_of_nonneg_left this hhn
      have hsin : h * (sinL (h ^ 2) - lam - mu) ≤ |Real.sin ρ| := by
        have : h * (sinL (h ^ 2) - lam - mu) = h * sinL (h ^ 2) - lam * h - mu * h := by ring
        linarith
      have e : h * (2 ^ (-25 : ℤ) * (sinL (h ^ 2) - lam - mu)) =
          2 ^ (-25 : ℤ) * (h * (sinL (h ^ 2) - lam - mu)) := by ring
      rw [e] at hm
      have h3 := mul_le_mul_of_nonneg_left hsin (by norm_num : (0 : ℝ) ≤ 2 ^ (-25 : ℤ))
      have h4 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ρ)
        (by norm_num : (0 : ℝ) ≤ 2 ^ (-25 : ℤ))
      refine ⟨hm.trans (h3.trans (half_ulp_rel _)), ?_⟩
      generalize (2 : ℝ) ^ (-25 : ℤ) = c at hm h3 h4 hp25
      linarith
    · have hh' : h ∈ Set.Icc h1 Bh := ⟨hgt.le, hBh⟩
      have := habs h hh'
      have h2 := habs2 h hh'
      have hsin : 1 / 2 ≤ |Real.sin ρ| := by linarith
      exact ⟨this.trans (half_ulp_abs hsin), this.trans hp25⟩
  have hsr1 := Real.abs_sin_le_one ρ
  have hzb : |val hi + val ts| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val hi + val ts) (Real.sin ρ); linarith
  have hyf : Fin32 (hi + ts) := add_fin hhi htsf (by rw [two_127]; linarith)
  refine ⟨hyf, ?_⟩
  rw [add_val hyf]
  exact faithful (hz.trans hbudget.1)

/-! ## The cosine branch -/

/-- The absolute error of `H + tc` against `cos ρ` before its last rounding, at `h = |hi|`. -/
noncomputable def cTot (c : ℝ) (cs : List ℝ) (N : ℕ) (h L0 cL A0 cA tay : ℝ) : ℝ :=
  cLoErr c cs (h ^ 2) h (L0 + cL * h) + |evenResid c cs N (h ^ 2)| + tay +
    (L0 + cL * h) ^ 2 / 2 + h * ((L0 + cL * h) ^ 3 / 6) + (L0 + cL * h) * (h ^ 3 / 6) + (A0 + cA * h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem cosBranch {MH ONE c : Binary32} {cs : List Binary32} (hMH : Fin32 MH)
    (hMHv : val MH = -1 / 2) (hONE : Fin32 ONE) (hONEv : val ONE = 1)
    (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d) (hc1 : |val c| ≤ 1) (hcs1 : ∀ d ∈ cs, |val d| ≤ 1)
    (hlen : cs.length ≤ 18) {hi lo : Binary32} (hhi : Fin32 hi) (hlo : Fin32 lo)
    {L0 cL A0 cA Bh tay ρ : ℝ} {N : ℕ}
    (hBh : |val hi| ≤ Bh) (hBh1 : Bh ≤ 7 / 8) (hcL0 : 0 ≤ cL)
    (hL1 : L0 + cL * Bh ≤ 1) (hlob : |val lo| ≤ L0 + cL * |val hi|)
    (hρ : |val hi + val lo - ρ| ≤ A0 + cA * |val hi|) (hρ1 : |ρ| ≤ 1)
    (htay : Bh ^ (2 * N + 4) / ((2 * N + 4).factorial : ℝ) ≤ tay)
    (hnum : ∀ h ∈ Set.Icc 0 Bh, cTot (val c) (cs.map val) N h L0 cL A0 cA tay ≤ 2 ^ (-25 : ℤ)) :
    Fin32 (cosLoH MH ONE hi + cosLoT MH ONE c cs hi lo) ∧
      |val (cosLoH MH ONE hi + cosLoT MH ONE c cs hi lo) - Real.cos ρ| ≤ ulp (Real.cos ρ) := by
  have hhn : 0 ≤ |val hi| := abs_nonneg _
  have hl1 : L0 + cL * |val hi| ≤ 1 :=
    le_trans (by have := mul_le_mul_of_nonneg_left hBh hcL0; linarith) hL1
  obtain ⟨hHf, htcf, hk⟩ := cosLo_spec hMH hMHv hONE hONEv hc hcs hc1 hcs1 hlen hhi hlo
    (hBh.trans hBh1) hlob hl1
  generalize cosLoH MH ONE hi = H at hHf hk ⊢
  generalize cosLoT MH ONE c cs hi lo = tc at htcf hk ⊢
  have a1 := evenPoly_approx (val c) (cs.map val) N (B := Bh) (val hi) hBh
  have a2 := cos_add_err (val hi) (val lo)
  have a3 := abs_sin_sub_self_le (val hi)
  have a4 := Real.abs_cos_sub_cos_le ρ (val hi + val lo)
  have hsh : |Real.sin (val hi)| ≤ |val hi| := abs_sin_le_abs' _
  generalize hh : |val hi| = h at hhn hBh hlob hρ hk a3 hsh hl1
  generalize hl : L0 + cL * h = l at hlob hk hl1
  have hl0 : 0 ≤ l := (abs_nonneg _).trans hlob
  have hS : val hi ^ 2 = h ^ 2 := by rw [← hh, sq_abs]
  rw [hS] at hk a1
  unfold evenPolyR at a1
  rw [hS] at a1
  have b2 : |Real.cos (val hi + val lo) - Real.cos (val hi) + val lo * Real.sin (val hi)| ≤
      l ^ 2 / 2 + h * (l ^ 3 / 6) := by
    refine a2.trans (add_le_add ?_ ?_)
    · have := mul_le_mul hlob hlob (abs_nonneg _) hl0
      rw [← sq_abs (val lo), sq, sq]; linarith
    · exact mul_le_mul hsh (by gcongr) (by positivity) hhn
  have b3 : |val lo * Real.sin (val hi) - val hi * val lo| ≤ l * (h ^ 3 / 6) := by
    rw [show val lo * Real.sin (val hi) - val hi * val lo = val lo * (Real.sin (val hi) - val hi) by
      ring, abs_mul]
    exact mul_le_mul hlob a3 (abs_nonneg _) hl0
  have b4 : |Real.cos (val hi + val lo) - Real.cos ρ| ≤ A0 + cA * h := by
    rw [abs_sub_comm]; refine a4.trans ?_; rw [abs_sub_comm]; exact hρ
  have hz : |val H + val tc - Real.cos ρ| ≤ cTot (val c) (cs.map val) N h L0 cL A0 cA tay := by
    have e : val H + val tc - Real.cos ρ =
        (val H + val tc - (1 - h ^ 2 / 2 + (h ^ 2) ^ 2 * hornerR (h ^ 2) (val c) (cs.map val) -
          val hi * val lo)) +
        (1 - h ^ 2 / 2 + (h ^ 2) ^ 2 * hornerR (h ^ 2) (val c) (cs.map val) - Real.cos (val hi)) -
        (Real.cos (val hi + val lo) - Real.cos (val hi) + val lo * Real.sin (val hi)) +
        (val lo * Real.sin (val hi) - val hi * val lo) +
        (Real.cos (val hi + val lo) - Real.cos ρ) := by ring
    rw [e]
    unfold cTot
    rw [hl]
    generalize val H + val tc - (1 - h ^ 2 / 2 + (h ^ 2) ^ 2 * hornerR (h ^ 2) (val c) (cs.map val) -
          val hi * val lo) = X1 at hk ⊢
    generalize 1 - h ^ 2 / 2 + (h ^ 2) ^ 2 * hornerR (h ^ 2) (val c) (cs.map val) -
      Real.cos (val hi) = X2 at a1 ⊢
    generalize Real.cos (val hi + val lo) - Real.cos (val hi) + val lo * Real.sin (val hi) = X3
      at b2 ⊢
    generalize val lo * Real.sin (val hi) - val hi * val lo = X4 at b3 ⊢
    generalize Real.cos (val hi + val lo) - Real.cos ρ = X5 at b4 ⊢
    have := abs_add_le (X1 + X2 - X3 + X4) X5
    have := abs_add_le (X1 + X2 - X3) X4
    have := abs_sub (X1 + X2) X3
    have := abs_add_le X1 X2
    linarith
  have hcos : 1 / 2 ≤ |Real.cos ρ| := by
    have := Real.one_sub_sq_div_two_le_cos (x := ρ)
    have : ρ ^ 2 ≤ 1 := by
      rw [← sq_abs, sq]; simpa using mul_le_mul hρ1 hρ1 (abs_nonneg ρ) zero_le_one
    rw [abs_of_pos (by linarith)]; linarith
  have hb := hnum h ⟨hhn, hBh⟩
  have hzb : |val H + val tc| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val H + val tc) (Real.cos ρ)
    have := Real.abs_cos_le_one ρ
    have hp : (2 : ℝ) ^ (-25 : ℤ) ≤ 1 := by norm_num
    generalize (2 : ℝ) ^ (-25 : ℤ) = c at hb hp
    linarith
  have hyf : Fin32 (H + tc) := add_fin hHf htcf (by rw [two_127]; linarith)
  refine ⟨hyf, ?_⟩
  rw [add_val hyf]
  exact faithful (hz.trans (hb.trans (half_ulp_abs hcos)))

end Mathri.Sin
