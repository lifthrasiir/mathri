/-
The binary64 `lgamma` from the binary64 `tgamma`'s exponents (`log2 |Γ(x)|` in double-double),
times `log 2` (`mulLn2`), then one rounding:

* `lgPos`: Stirling's series `Mathri.Tgamma.tgStir` on `17/2 ≤ x ≤ 184` (`lgPos_spec`);
* `lgNeg`: the reflection `Mathri.Tgamma.tgX` on `-184 < x ≤ -35/2` (`lgNeg_spec`), where
  `|Γ(x)| ≤ 3/10` (`neg_gamma_le`), so that `|log |Γ(x)|| ≥ 1`.
-/
module

public import Mathri.Lgamma.F64.LnK
public import Mathri.Lgamma.Spec
public import Mathri.Tgamma.F64.NegFn
import Mathri.Tgamma.F64.StirErr
import Mathri.Tgamma.F64.NegErr
import Mathri.Tgamma.F64.NegLog
import Mathri.Tgamma.F64.MidSlots
import Mathri.F64.EFT
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words L64Inst)
open Mathri.Tgamma (tgStir tgX tgR tgTt)

set_option exponentiation.threshold 2000

/-- `log Γ(x)` from Stirling's series in base 2, `17/2 ≤ x ≤ 184`. -/
noncomputable def lgPos (nf : Bool) (L : L64Words) (x : Binary64) : Binary64 :=
  let s := tgStir nf L x
  let m := mulLn2 nf s.1 s.2
  m.1 + m.2

/-- `log |Γ(x)|` from the reflection in base 2, `-184 < x ≤ -35/2`. -/
noncomputable def lgNeg (nf : Bool) (L : L64Words) (x : Binary64) : Binary64 :=
  let s := tgX nf L x
  let m := mulLn2 nf s.1 s.2
  m.1 + m.2

private theorem ln2_b : (6931 / 10000 : ℝ) < Real.log 2 ∧ Real.log 2 < 6932 / 10000 := by
  have h1 := Real.log_two_gt_d9; have h2 := Real.log_two_lt_d9
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith only [h1, h2]

/-- A double-double within `E` of `log2 V` times `log 2`, then rounded. -/
private theorem wrap {h l : Binary64} (fh : Fin64 h) (fl : Fin64 l) (nf : Bool) {Λ : ℝ}
    (hh0 : 1 / 2 ^ 400 ≤ |val h|) (hh : |val h| ≤ 2000) (hl : |val l| ≤ 1 / 2 ^ 30)
    (he : |val h + val l - Λ| ≤ 63 / 2 ^ 60) (hΛ : 1 / (6931 / 10000) ≤ |Λ|) :
    Fin64 ((mulLn2 nf h l).1 + (mulLn2 nf h l).2) ∧
      |val ((mulLn2 nf h l).1 + (mulLn2 nf h l).2) - Λ * Real.log 2| ≤ ulp (Λ * Real.log 2) := by
  obtain ⟨fH, fLo, eM, bLo, bH⟩ := mulLn2_spec nf fh fl hh0 hh (hl.trans (by norm_num))
  obtain ⟨l1, l2⟩ := ln2_b
  have hl0 : (0 : ℝ) < Real.log 2 := by linarith only [l1]
  have hE : |(val h + val l - Λ) * Real.log 2| ≤ 63 / 2 ^ 60 * (6932 / 10000) := by
    rw [abs_mul, abs_of_pos hl0]
    exact mul_le_mul he l2.le hl0.le (by norm_num)
  have hF : 1 ≤ |Λ * Real.log 2| := by
    rw [abs_mul, abs_of_pos hl0]
    have := mul_le_mul hΛ l1.le (by norm_num) (abs_nonneg _)
    have e : 1 / (6931 / 10000 : ℝ) * (6931 / 10000) = 1 := by norm_num
    linarith only [this, e]
  refine fin_rn fH fLo ?_ ?_
  · linarith only [bLo, bH, hh, hl, abs_nonneg (val h)]
  · have e : val (mulLn2 nf h l).1 + val (mulLn2 nf h l).2 - Λ * Real.log 2 =
        (val (mulLn2 nf h l).1 + val (mulLn2 nf h l).2 - (val h + val l) * Real.log 2) +
          (val h + val l - Λ) * Real.log 2 := by ring
    rw [e]
    have := abs_add_le (val (mulLn2 nf h l).1 + val (mulLn2 nf h l).2 -
      (val h + val l) * Real.log 2) ((val h + val l - Λ) * Real.log 2)
    linarith only [this, eM, hE, hF, hh, hl, abs_nonneg (val l)]

/-- **Stirling's series**: `lgPos` is faithful on `17/2 ≤ x ≤ 184`. -/
theorem lgPos_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (h1 : 17 / 2 ≤ val x) (h2 : val x ≤ 184) :
    Fin64 (lgPos nf L x) ∧ |val (lgPos nf L x) - lgam (val x)| ≤ ulp (lgam (val x)) := by
  obtain ⟨f1, f2, e, b1, b2, b3⟩ := Mathri.Tgamma.tgStir_spec nf hL fx h1 h2
  have hG : 0 < Real.Gamma (val x) := Real.Gamma_pos_of_pos (by linarith only [h1])
  have hl : lgam (val x) = Real.logb 2 (Real.Gamma (val x)) * Real.log 2 := by
    unfold lgam
    rw [abs_of_pos hG, Real.logb, div_mul_cancel₀ _ (by linarith only [ln2_b.1])]
  rw [hl]
  have hth : |val (tgStir nf L x).1| = val (tgStir nf L x).1 := abs_of_pos (by linarith only [b1])
  refine wrap f1 f2 nf (by rw [hth]; linarith only [b1]) (by rw [hth]; linarith only [b2])
    (b3.trans (by norm_num)) (e.trans (by norm_num)) ?_
  have := abs_le.1 e
  have b3' := abs_le.1 b3
  rw [abs_of_pos (by linarith only [this.2, b1, b3'.1])]
  linarith only [this.2, b1, b3'.1]

/-- `Γ(1 + t)·Γ(1 - t) ≤ π/2` for `0 < |t| ≤ 1/2`. -/
private theorem gg_le_pos {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 2) :
    Real.Gamma (1 + s) * Real.Gamma (1 - s) ≤ Real.pi / 2 := by
  have h2 := Real.Gamma_mul_Gamma_one_sub s
  have h4 : Real.Gamma (1 + s) = s * Real.Gamma s := by
    rw [add_comm]; exact Real.Gamma_add_one h0.ne'
  have hp := Real.pi_pos
  have hsp : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith only [hp, h1])
  have hsl : 2 / Real.pi * (Real.pi * s) ≤ Real.sin (Real.pi * s) :=
    Real.mul_le_sin (by positivity) (by nlinarith only [hp, h1])
  have e : 2 / Real.pi * (Real.pi * s) = 2 * s := by field_simp
  rw [e] at hsl
  rw [h4, mul_assoc, h2, mul_div_assoc', div_le_div_iff₀ hsp (by norm_num)]
  nlinarith only [hsl, hp, h0]

theorem gg_le {t : ℝ} (h0 : t ≠ 0) (h1 : |t| ≤ 1 / 2) :
    Real.Gamma (1 + t) * Real.Gamma (1 - t) ≤ Real.pi / 2 := by
  rcases lt_or_gt_of_ne h0 with h | h
  · have := gg_le_pos (s := -t) (by linarith only [h]) (by rw [abs_of_neg h] at h1; exact h1)
    rw [show 1 + -t = 1 - t by ring, show 1 - -t = 1 + t by ring, mul_comm] at this
    exact this
  · exact gg_le_pos h (by rw [abs_of_pos h] at h1; exact h1)

/-- `Γ(37/2) ≥ 1.4986·10^15`. -/
private theorem gamma_37_2 : (14986 / 10000 * 10 ^ 15 : ℝ) ≤ Real.Gamma (37 / 2) := by
  have h := Mathri.Tgamma.gamma_add_nat (1 / 2) (fun i => by positivity) 18
  rw [Real.Gamma_one_half_eq] at h
  have e : (1 / 2 : ℝ) + ((18 : ℕ) : ℝ) = 37 / 2 := by norm_num
  rw [e] at h
  rw [h]
  have hp : (845501310259627 : ℝ) ≤ ∏ i ∈ Finset.range 18, ((1 : ℝ) / 2 + i) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num
  have hpi := Real.pi_gt_d6
  have hs : (177245 / 100000 : ℝ) ≤ Real.sqrt Real.pi := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; norm_num at hpi ⊢; linarith only [hpi]
  have := mul_le_mul hs hp (by norm_num) (Real.sqrt_nonneg _)
  linarith only [this]

/-- **`|Γ(x)|` on `-184 < x ≤ -35/2`** (`x` on the grid of `2^-48`, not an integer): from
`2^-1124` to `3/10`. -/
theorem neg_gamma_le {x : ℝ} {N : ℤ} (hN : x = N * 2 ^ (-48 : ℤ)) (h1 : 35 / 2 ≤ -x)
    (h2 : -x < 184) {n : ℤ} (hn : |x - n| ≤ 1 / 2) (ht0 : x - n ≠ 0) :
    1 / 2 ^ 1124 ≤ |Real.Gamma x| ∧ |Real.Gamma x| ≤ 3 / 10 := by
  set y := -x with hy
  set t := x - n with htd
  have hy0 : 0 < y := by linarith only [h1]
  have hr := Mathri.Tgamma.gamma_refl (y := y) (t := t) (n := n) (by rw [hy, htd]; ring) ht0
    (lt_of_le_of_lt hn (by norm_num)) hy0
  rw [show -y = x by rw [hy, neg_neg]] at hr
  have hG1 := Mathri.Tgamma.gg_ge_one ht0 hn
  have hG2 := gg_le ht0 hn
  have hY : y * Real.Gamma y = Real.Gamma (y + 1) := (Real.Gamma_add_one hy0.ne').symm
  rw [hY] at hr
  have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn
  have hY1 : Real.Gamma (37 / 2) ≤ Real.Gamma (y + 1) :=
    hmono (by simp only [Set.mem_Ici]; norm_num) (by simp only [Set.mem_Ici]; linarith only [h1])
      (by linarith only [h1])
  have hY2 : Real.Gamma (y + 1) ≤ Real.Gamma ((184 : ℕ) + 1) :=
    hmono (by simp only [Set.mem_Ici]; linarith only [h1]) (by simp only [Set.mem_Ici]; norm_num)
      (by push_cast; linarith only [h2])
  rw [Real.Gamma_nat_eq_factorial] at hY2
  have hf : ((Nat.factorial 184 : ℕ) : ℝ) ≤ 2 ^ 1124 := by
    have : Nat.factorial 184 ≤ 2 ^ 1124 := by decide +kernel
    exact_mod_cast this
  have g37 := gamma_37_2
  have hYp : 0 < Real.Gamma (y + 1) := Real.Gamma_pos_of_pos (by linarith only [hy0])
  -- `|t| ≥ 2^-48`
  have ht48 : 1 / 2 ^ 48 ≤ |t| := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, t = m * 2 ^ (-48 : ℤ) :=
      ⟨N - n * 2 ^ 48, by rw [htd, hN]; push_cast; rw [sub_mul, mul_assoc]; norm_num⟩
    have hm0 : m ≠ 0 := by rintro rfl; apply ht0; rw [hm]; simp
    rw [hm, abs_mul, abs_of_pos (two_zpow_pos _)]
    have : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm0
    have e : (2 : ℝ) ^ (-48 : ℤ) = 1 / 2 ^ 48 := by norm_num
    rw [e]; nlinarith only [this]
  have htp : 0 < |t| := abs_pos.2 ht0
  have habs : |Real.Gamma x| = (Real.Gamma (1 + t) * Real.Gamma (1 - t)) / (|t| * Real.Gamma (y + 1)) := by
    rw [hr, abs_div, abs_mul ((-1 : ℝ) ^ n), abs_mul t, abs_of_pos hYp,
      abs_of_pos (by linarith only [hG1] : (0 : ℝ) < Real.Gamma (1 + t) * Real.Gamma (1 - t)),
      abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [habs]
  have hden : 0 < |t| * Real.Gamma (y + 1) := mul_pos htp hYp
  constructor
  · rw [le_div_iff₀ hden]
    have k1 : |t| * Real.Gamma (y + 1) ≤ 1 / 2 * 2 ^ 1124 :=
      mul_le_mul hn (hY2.trans hf) hYp.le (by norm_num)
    have k2 : 1 / 2 ^ 1124 * (|t| * Real.Gamma (y + 1)) ≤ 1 / 2 ^ 1124 * (1 / 2 * 2 ^ 1124) :=
      mul_le_mul_of_nonneg_left k1 (by norm_num)
    have e : (1 : ℝ) / 2 ^ 1124 * (1 / 2 * 2 ^ 1124) = 1 / 2 := by norm_num
    linarith only [k2, e, hG1]
  · rw [div_le_iff₀ hden]
    have k1 : 1 / 2 ^ 48 * (14986 / 10000 * 10 ^ 15) ≤ |t| * Real.Gamma (y + 1) :=
      mul_le_mul ht48 (g37.trans hY1) (by norm_num) htp.le
    have hpi := Real.pi_lt_d6
    linarith only [k1, hpi, hG2]

/-- **The reflection**: `lgNeg` is faithful on `-184 < x ≤ -35/2`, `x` not an integer. -/
theorem lgNeg_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (h1 : 35 / 2 ≤ -val x) (h2 : -val x < 184) (hni : ∀ j : ℤ, val x ≠ j) :
    Fin64 (lgNeg nf L x) ∧ |val (lgNeg nf L x) - lgam (val x)| ≤ ulp (lgam (val x)) := by
  obtain ⟨n, -, -, -, -, ht0, hn, f1, f2, b2, b1, e⟩ :=
    Mathri.Tgamma.tgX_spec nf hL fx (by linarith only [h1]) h2 hni
  obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val fx) 4 (by
    rw [abs_of_neg (by linarith only [h1])]; norm_num; linarith only [h1])
  obtain ⟨g1, g2⟩ := neg_gamma_le (N := N) (by rw [hN]; norm_num) h1 h2 hn ht0
  have hG0 : 0 < |Real.Gamma (val x)| := lt_of_lt_of_le (by norm_num) g1
  have hl : lgam (val x) = Real.logb 2 (|Real.Gamma (val x)|) * Real.log 2 := by
    unfold lgam
    rw [Real.logb, div_mul_cancel₀ _ (by linarith only [ln2_b.1])]
  rw [hl]
  set Λ := Real.logb 2 (|Real.Gamma (val x)|) with hΛ
  have hΛ1 : Λ ≤ -(3 / 2) := by
    rw [hΛ, Real.logb_le_iff_le_rpow (by norm_num) hG0]
    refine g2.trans ?_
    rw [show (-(3 / 2) : ℝ) = -1 - 1 / 2 by norm_num, Real.rpow_sub (by norm_num), Real.rpow_neg_one,
      ← Real.sqrt_eq_rpow]
    have hs : Real.sqrt 2 ≤ 3 / 2 := by
      nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    rw [le_div_iff₀ hs0]; norm_num; linarith only [hs]
  have hΛ2 : -1124 ≤ Λ := by
    rw [hΛ, Real.le_logb_iff_rpow_le (by norm_num) hG0]
    refine le_trans ?_ g1
    rw [show (-1124 : ℝ) = ((-1124 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have e' := abs_le.1 e
  have b2' := abs_le.1 b2
  have hX0 : val (tgX nf L x).1 < 0 := by linarith only [e'.2, b2'.1, hΛ1]
  have hX : |val (tgX nf L x).1| = -val (tgX nf L x).1 := abs_of_neg hX0
  refine wrap f1 f2 nf (by rw [hX]; linarith only [e'.2, b2'.1, hΛ1])
    (by rw [hX]; linarith only [e'.1, b2'.2, hΛ2]) (b2.trans (by norm_num)) e ?_
  rw [abs_of_neg (by linarith only [hΛ1])]; linarith only [hΛ1]

end Mathri.Lgamma
