/-
The cells of the fast paths (`Mathri.Lgamma.cell4`): Estrin's scheme in binary64 on the upper
coefficients (`tailD_spec`), then four double-double steps without renormalisation and one
Fast2Sum (`cell4_spec`), against the real polynomial `cellEx` (`cellPv`:
`Mathri.Lgamma.F64.CR.FastCellPv`).
The bound is in terms of bounds `H_j` on the magnitudes of the four double-double coefficients
and `Bs` on the binary64 ones: with `S = Σ_j Bs_j·Z^j`, `W = Σ_j (j+1)·Bs_j·Z^j` and
`M = H₀ + Z·(H₁ + Z·(H₂ + Z·(H₃ + Z·S)))`, the error is at most
`2^-50·Z^4·W + 2^-95·M + 2^-270`.
-/
module

public import Mathri.Lgamma.F64.CR.FastTail

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The double-double steps -/

/-- The invariant of a step: `s` is within `e ≤ κM` of `V`, `|V|` at most `M` (and `|lo|` at most
`lam` rounding units). -/
private def Inv (s : Binary64 × Binary64) (V M e κ lam : ℝ) : Prop :=
  Fin64 s.1 ∧ Fin64 s.2 ∧ |val s.1 + val s.2 - V| ≤ e ∧ e ≤ κ * M + 1 / 2 ^ 260 / 2 ∧
    |val s.2| ≤ lam / 2 ^ 53 * M + 1 / 2 ^ 270 ∧ |val s.1| ≤ 11 / 10 * M + 1 / 2 ^ 260

private theorem inv_hi {s : Binary64 × Binary64} {V M e : ℝ} (hM : 0 ≤ M)
    (he : |val s.1 + val s.2 - V| ≤ e) (heM : e ≤ 1 / 2 ^ 40 * M + 1 / 2 ^ 260 / 2)
    (hV : |V| ≤ 21 / 20 * M) (hl : |val s.2| ≤ 1 / 2 ^ 49 * M + 1 / 2 ^ 270) :
    |val s.1| ≤ 11 / 10 * M + 1 / 2 ^ 260 := by
  have h1 := abs_le_of_sub he
  have h2 : |val s.1| ≤ |val s.1 + val s.2| + |val s.2| := by
    have := abs_sub (val s.1 + val s.2) (val s.2)
    rwa [add_sub_cancel_right] at this
  have h3 : (1 : ℝ) / 2 ^ 270 ≤ 1 / 2 ^ 260 / 4 := by norm_num
  linarith only [h1, h2, h3, heM, hV, hl, hM]

/-- The 2Sum of a step: `c + h·z` as `t.1 + t.2`. -/
private theorem cellTp_spec (nf : Bool) {c h z : Binary64} (fc : Fin64 c) (fh : Fin64 h)
    (fz : Fin64 z) {H A Z : ℝ} (hc : |val c| ≤ H) (hh : |val h| ≤ A) (hz : |val z| ≤ Z)
    (hH : H ≤ 2 ^ 60) (hA : A ≤ 2 ^ 63) (hZ : Z ≤ 1 / 2) :
    Fin64 (cellTp nf c h z).1 ∧ Fin64 (cellTp nf c h z).2 ∧
      |val (cellTp nf c h z).1 + val (cellTp nf c h z).2 - (val c + val h * val z)| ≤
        (H + 2 * (A * Z)) / 2 ^ 105 + 1 / 2 ^ 278 ∧
      |val (cellTp nf c h z).2| ≤ (1 + 1 / 2 ^ 20) / 2 ^ 53 * (H + 2 * (A * Z)) + 1 / 2 ^ 278 := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans hc
  have A0 : 0 ≤ A := (abs_nonneg _).trans hh
  have Z0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have AZ0 : 0 ≤ A * Z := mul_nonneg A0 Z0
  have AZ : A * Z ≤ 2 ^ 62 := by
    have h1 := mul_le_mul hA hZ Z0 (by positivity : (0 : ℝ) ≤ 2 ^ 63)
    exact h1.trans (by norm_num)
  have hz64 : |val z| ≤ 2 ^ 64 := hz.trans (hZ.trans (by norm_num))
  have hh64 : |val h| ≤ 2 ^ 64 :=
    hh.trans (hA.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨fp, fe, he⟩ := op_tp nf fh fz hh64 hz64
  have hzb : |val h * val z| ≤ A * Z := by
    rw [abs_mul]; exact mul_le_mul hh hz (abs_nonneg _) A0
  have vp := mul_val fp
  have hp := rerr (val h * val z)
  rw [← vp] at hp
  have pb : |val (h * z)| ≤ (A * Z) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1000 := by
    have := abs_le_of_sub hp
    have h1 := mul_le_mul_of_nonneg_left hzb (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    linarith only [this, h1, hzb]
  have big : (2 : ℝ) ^ 63 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have pb62 : |val (h * z)| ≤ 2 ^ 63 := by
    have n : (2 : ℝ) ^ 62 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1000 ≤ 2 ^ 63 := by norm_num
    have := mul_le_mul_of_nonneg_right AZ (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 53 by positivity)
    linarith only [pb, this, n]
  obtain ⟨g1, g2, v1, hx⟩ := t2s_spec fc fp
    (hc.trans (hH.trans (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) big)))
    (pb62.trans big)
  have cp : |val c + val (h * z)| ≤ H + (A * Z) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1000 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [hc, pb]
  have s2 : |val (t2s c (h * z)).2| ≤ 1 / 2 ^ 53 * (H + (A * Z) * (1 + 1 / 2 ^ 53) +
      1 / 2 ^ 1000) + 1 / 2 ^ 1000 := by
    have h1 := rerr (val c + val (h * z))
    rw [← v1, abs_sub_comm] at h1
    rw [show val (t2s c (h * z)).2 = val c + val (h * z) - val (t2s c (h * z)).1 by
      linear_combination hx]
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left cp (by positivity)) le_rfl)
  set pe := pdTP nf h z (h * z) with hpe
  have ex : |val h * val z - val (h * z)| ≤ 1 / 2 ^ 53 * (A * Z) + 1 / 2 ^ 1000 := by
    rw [abs_sub_comm]
    exact hp.trans (add_le_add (mul_le_mul_of_nonneg_left hzb (by positivity)) le_rfl)
  have peb : |val pe| ≤ 1 / 2 ^ 53 * (A * Z) + 1 / 2 ^ 289 := by
    have := abs_le_of_sub he
    have n : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 290 ≤ 1 / 2 ^ 289 := by norm_num
    linarith only [this, ex, n]
  set s := val (t2s c (h * z)).2 with hs
  have sum : |s + val pe| ≤ (1 + 1 / 2 ^ 40) / 2 ^ 53 * (H + 2 * (A * Z)) + 1 / 2 ^ 288 := by
    refine (abs_add_le _ _).trans ?_
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 1000) + 1 / 2 ^ 1000 + 1 / 2 ^ 289 ≤
        1 / 2 ^ 288 := by norm_num
    have a1 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 53 ≤ (1 + 1 / 2 ^ 40) / 2 ^ 53 from by norm_num) H0
    have a2 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 53 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 53 ≤ (1 + 1 / 2 ^ 40) / 2 ^ 53 * 2 by
        norm_num) AZ0
    linarith only [s2, peb, n, a1, a2]
  have sum1 : |s + val pe| ≤ 2 ^ 64 := by
    have h1 := mul_le_mul_of_nonneg_left (show H + 2 * (A * Z) ≤ 2 ^ 64 by
      have n : (2 : ℝ) ^ 60 + 2 * 2 ^ 62 ≤ 2 ^ 64 := by norm_num
      linarith only [hH, AZ, n]) (show (0 : ℝ) ≤ (1 + 1 / 2 ^ 40) / 2 ^ 53 by positivity)
    have n : (1 + 1 / 2 ^ 40) / 2 ^ 53 * 2 ^ 64 + 1 / 2 ^ 288 ≤ (2 : ℝ) ^ 64 := by norm_num
    linarith only [sum, h1, n]
  obtain ⟨fs, vs, es⟩ := op_add g2 fe (sum1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [← hs] at es
  have t2e : (cellTp nf c h z).2 = (t2s c (h * z)).2 + pe := rfl
  have t1e : (cellTp nf c h z).1 = (t2s c (h * z)).1 := rfl
  rw [t1e, t2e]
  refine ⟨g1, fs, ?_, ?_⟩
  · have e : val (t2s c (h * z)).1 + val ((t2s c (h * z)).2 + pe) - (val c + val h * val z) =
        (val ((t2s c (h * z)).2 + pe) - (s + val pe)) +
          (val pe - (val h * val z - val (h * z))) := by
      rw [hs]; linear_combination hx
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 := es.trans (add_le_add (mul_le_mul_of_nonneg_left sum
      (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)) le_rfl)
    have B0 : 0 ≤ H + 2 * (A * Z) := by linarith only [H0, AZ0]
    have a := mul_le_mul_of_nonneg_right (show 1 / 2 ^ 53 * ((1 + 1 / 2 ^ 40) / 2 ^ 53) ≤
      (3 : ℝ) / 2 ^ 107 by norm_num) B0
    have a' := mul_le_mul_of_nonneg_right (show (3 : ℝ) / 2 ^ 107 ≤ 1 / 2 ^ 105 by norm_num) B0
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 288) + 1 / 2 ^ 1000 + 1 / 2 ^ 290 ≤ 1 / 2 ^ 278 := by
      norm_num
    linarith only [h1, he, a, a', n]
  · have h1 := abs_le_of_sub es
    have B0 : 0 ≤ H + 2 * (A * Z) := by linarith only [H0, AZ0]
    have h2 := mul_le_mul_of_nonneg_left sum (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have a := mul_le_mul_of_nonneg_right (show ((1 : ℝ) + 1 / 2 ^ 40) / 2 ^ 53 *
      (1 + 1 / 2 ^ 53) ≤ (1 + 1 / 2 ^ 20) / 2 ^ 53 by norm_num) B0
    have n : (1 : ℝ) / 2 ^ 288 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 278 := by norm_num
    linarith only [h1, h2, a, n, sum]

/-- **The low part** of a step: `cl` added to the error of the 2Sum. -/
private theorem cell_lo {t cl : Binary64} (ft : Fin64 t) (fl : Fin64 cl) {H P : ℝ}
    (ht : |val t| ≤ (1 + 1 / 2 ^ 20) / 2 ^ 53 * (H + 22 / 10 * P) + 1 / 2 ^ 277)
    (hl : |val cl| ≤ H / 2 ^ 52) (H0 : 0 ≤ H) (P0 : 0 ≤ P) (hH : H ≤ 2 ^ 60)
    (hP : P ≤ 2 ^ 61) :
    Fin64 (t + cl) ∧ |val (t + cl) - (val t + val cl)| ≤
        (4 * H + 3 * P) / 2 ^ 105 + 1 / 2 ^ 278 ∧
      |val (t + cl)| ≤ (3 + 1 / 2 ^ 10) / 2 ^ 53 * H + (23 / 10) / 2 ^ 53 * P + 1 / 2 ^ 275 := by
  have s : |val t + val cl| ≤ (3 + 1 / 2 ^ 15) / 2 ^ 53 * H +
      (22 / 10 + 1 / 2 ^ 15) / 2 ^ 53 * P + 1 / 2 ^ 277 := by
    refine (abs_add_le _ _).trans ?_
    have a1 := mul_le_mul_of_nonneg_right (show ((1 : ℝ) + 1 / 2 ^ 20) / 2 ^ 53 + 1 / 2 ^ 52 ≤
      (3 + 1 / 2 ^ 15) / 2 ^ 53 by norm_num) H0
    have a2 := mul_le_mul_of_nonneg_right (show ((1 : ℝ) + 1 / 2 ^ 20) / 2 ^ 53 * (22 / 10) ≤
      (22 / 10 + 1 / 2 ^ 15) / 2 ^ 53 by norm_num) P0
    linarith only [ht, hl, a1, a2]
  have s1 : |val t + val cl| ≤ 2 ^ 64 := by
    have a1 := mul_le_mul_of_nonneg_left hH
      (show (0 : ℝ) ≤ (3 + 1 / 2 ^ 15) / 2 ^ 53 by positivity)
    have a2 := mul_le_mul_of_nonneg_left hP
      (show (0 : ℝ) ≤ (22 / 10 + 1 / 2 ^ 15) / 2 ^ 53 by positivity)
    have n : (3 + 1 / 2 ^ 15) / 2 ^ 53 * 2 ^ 60 + (22 / 10 + 1 / 2 ^ 15) / 2 ^ 53 * 2 ^ 61 +
        1 / 2 ^ 277 ≤ (2 : ℝ) ^ 64 := by norm_num
    linarith only [s, a1, a2, n]
  obtain ⟨f, -, e⟩ := op_add ft fl (s1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have e' := e.trans (add_le_add (mul_le_mul_of_nonneg_left s
    (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)) le_rfl)
  refine ⟨f, e'.trans ?_, ?_⟩
  · have a1 := mul_le_mul_of_nonneg_right (show 1 / 2 ^ 53 * ((3 + 1 / 2 ^ 15) / 2 ^ 53) ≤
      (4 : ℝ) / 2 ^ 106 * 1 by norm_num) H0
    have a2 := mul_le_mul_of_nonneg_right (show 1 / 2 ^ 53 * ((22 / 10 + 1 / 2 ^ 15) / 2 ^ 53) ≤
      (3 : ℝ) / 2 ^ 106 by norm_num) P0
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 277) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 278 := by norm_num
    linarith only [a1, a2, n, H0, P0]
  · have h1 := abs_le_of_sub e'
    have a1 := mul_le_mul_of_nonneg_right (show ((3 : ℝ) + 1 / 2 ^ 15) / 2 ^ 53 * (1 + 1 / 2 ^ 53) ≤
      (3 + 1 / 2 ^ 10) / 2 ^ 53 by norm_num) H0
    have a2 := mul_le_mul_of_nonneg_right (show ((22 : ℝ) / 10 + 1 / 2 ^ 15) / 2 ^ 53 *
      (1 + 1 / 2 ^ 53) ≤ (23 / 10) / 2 ^ 53 by norm_num) P0
    have n : (1 : ℝ) / 2 ^ 277 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 275 := by norm_num
    linarith only [h1, s, a1, a2, n]

/-- The words of the double-double coefficient `j` of a cell: finite, `|hi| ≤ H`,
`|lo| ≤ H·2^-52`. -/
def CoefLe (ws : List Nat) (j : Nat) (H : ℝ) : Prop :=
  Fin64 (fw (ws.getD (2 * j) 0)) ∧ |val (fw (ws.getD (2 * j) 0))| ≤ H ∧
    Fin64 (fw (ws.getD (2 * j + 1) 0)) ∧ |val (fw (ws.getD (2 * j + 1) 0))| ≤ H / 2 ^ 52

/-- The common part of the two kinds of steps: the 2Sum of `ch + h·z`, its bounds restated for
`|h| ≤ 11/10·M + 2^-260`. -/
private theorem cell_tp (nf : Bool) {h z : Binary64} {ch : Nat} (fh : Fin64 h) (fz : Fin64 z)
    {H M Z : ℝ} (fc : Fin64 (fw ch)) (hc : |val (fw ch)| ≤ H)
    (hh : |val h| ≤ 11 / 10 * M + 1 / 2 ^ 260) (hz : |val z| ≤ Z) (hZ : Z ≤ 1 / 2)
    (hH : H ≤ 2 ^ 60) (_hM : 0 ≤ M) (hM1 : M ≤ 2 ^ 61) :
    Fin64 (cellTp nf (fw ch) h z).1 ∧ Fin64 (cellTp nf (fw ch) h z).2 ∧
      |val (cellTp nf (fw ch) h z).1 + val (cellTp nf (fw ch) h z).2 -
        (val (fw ch) + val h * val z)| ≤
        (H + 22 / 10 * (Z * M)) / 2 ^ 105 + 1 / 2 ^ 277 ∧
      |val (cellTp nf (fw ch) h z).2| ≤
        (1 + 1 / 2 ^ 20) / 2 ^ 53 * (H + 22 / 10 * (Z * M)) + 1 / 2 ^ 277 := by
  have Z0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have hA : 11 / 10 * M + 1 / 2 ^ 260 ≤ 2 ^ 63 := by
    have n : (11 : ℝ) / 10 * 2 ^ 61 + 1 / 2 ^ 260 ≤ 2 ^ 63 := by norm_num
    linarith only [hM1, n]
  obtain ⟨g1, g2, err, lo⟩ := cellTp_spec nf fc fh fz hc hh hz hH hA hZ
  have t : 2 * ((11 / 10 * M + 1 / 2 ^ 260) * Z) ≤ 22 / 10 * (Z * M) + 1 / 2 ^ 260 := by
    have h1 := mul_le_mul_of_nonneg_left hZ (show (0 : ℝ) ≤ 2 * (1 / 2 ^ 260) by positivity)
    linarith only [h1]
  refine ⟨g1, g2, err.trans ?_, lo.trans ?_⟩
  · have n : (1 : ℝ) / 2 ^ 260 / 2 ^ 105 + 1 / 2 ^ 278 ≤ 1 / 2 ^ 277 := by norm_num
    linarith only [t, n]
  · have h1 := mul_le_mul_of_nonneg_left t
      (show (0 : ℝ) ≤ (1 + 1 / 2 ^ 20) / 2 ^ 53 by positivity)
    have n : (1 + 1 / 2 ^ 20) / 2 ^ 53 * (1 / 2 ^ 260) + 1 / 2 ^ 278 ≤ (1 : ℝ) / 2 ^ 277 := by
      norm_num
    linarith only [h1, n]

/-- The end of a step: the new invariant from the errors. -/
private theorem cell_close {r : Binary64 × Binary64} {V' M' e e' κ lam : ℝ}
    (f1 : Fin64 r.1) (f2 : Fin64 r.2) (err : |val r.1 + val r.2 - V'| ≤ e')
    (hM : 0 ≤ M') (hV : |V'| ≤ 101 / 100 * M') (he : e' ≤ e)
    (heM : e ≤ (κ + 1 / 2 ^ 98) * M' + 1 / 2 ^ 260 / 2)
    (κ1 : κ ≤ 1 / 2 ^ 40 - 1 / 2 ^ 96) (lam1 : lam ≤ 16)
    (lo : |val r.2| ≤ lam / 2 ^ 53 * M' + 1 / 2 ^ 270) :
    Inv r V' M' e (κ + 1 / 2 ^ 98) lam := by
  have a : κ + 1 / 2 ^ 98 ≤ 1 / 2 ^ 40 := by
    have : (1 : ℝ) / 2 ^ 40 - 1 / 2 ^ 96 + 1 / 2 ^ 98 ≤ 1 / 2 ^ 40 := by norm_num
    linarith only [this, κ1]
  have h40 : e ≤ 1 / 2 ^ 40 * M' + 1 / 2 ^ 260 / 2 :=
    heM.trans (add_le_add (mul_le_mul_of_nonneg_right a hM) le_rfl)
  refine ⟨f1, f2, err.trans he, heM, lo, ?_⟩
  refine inv_hi hM (err.trans he) h40 (hV.trans (by linarith only [hM])) (lo.trans ?_)
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hM) le_rfl
  exact (div_le_div_of_nonneg_right lam1 (by positivity)).trans (by norm_num)

/-- The bounds of the new polynomial and error. -/
private theorem cell_num {chv clv zv V M e H Z κ : ℝ} (hch : |chv| ≤ H) (hcl : |clv| ≤ H / 2 ^ 52)
    (hz : |zv| ≤ Z) (hZ : Z ≤ 1 / 2) (hV : |V| ≤ 101 / 100 * M) (hM : 0 ≤ M)
    (he : e ≤ κ * M + 1 / 2 ^ 260 / 2) (κ0 : 0 ≤ κ) :
    |chv + clv + V * zv| ≤ 101 / 100 * (H + Z * M) ∧
      Z * e + 1 / 2 ^ 98 * (H + Z * M) + 1 / 2 ^ 275 ≤
        (κ + 1 / 2 ^ 98) * (H + Z * M) + 1 / 2 ^ 260 / 2 := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans hch
  have Z0 : 0 ≤ Z := (abs_nonneg _).trans hz
  constructor
  · have h1 := abs_add_le (chv + clv) (V * zv)
    have h2 := abs_add_le chv clv
    have h3 : |V * zv| ≤ 101 / 100 * M * Z := by
      rw [abs_mul]; exact mul_le_mul hV hz (abs_nonneg _) (by linarith only [hM])
    have h4 : H / 2 ^ 52 ≤ H / 100 := div_le_div_of_nonneg_left H0 (by norm_num) (by norm_num)
    linear_combination h1 + h2 + h3 + hch + hcl + h4
  · have h1 := mul_le_mul_of_nonneg_left he Z0
    have h2 : (1 : ℝ) / 2 ^ 275 + 1 / 2 ^ 260 / 2 / 2 ≤ 1 / 2 ^ 260 / 2 := by norm_num
    have h3 := mul_le_mul_of_nonneg_right hZ (show (0 : ℝ) ≤ 1 / 2 ^ 260 / 2 by positivity)
    have h4 := mul_nonneg κ0 H0
    linear_combination h1 + h2 + h3 + h4

/-- **The first step**: `c + h·z` for a binary64 `h`. -/
private theorem cell_step0 (nf : Bool) {h z : Binary64} {ch cl : Nat} {V M e H Z κ : ℝ}
    (fh : Fin64 h) (hV : |V| ≤ 101 / 100 * M) (err : |val h - V| ≤ e)
    (hh : |val h| ≤ 11 / 10 * M + 1 / 2 ^ 260) (fz : Fin64 z) (hz : |val z| ≤ Z) (hZ : Z ≤ 1 / 2)
    (fc : Fin64 (fw ch)) (hhH : |val (fw ch)| ≤ H) (fl : Fin64 (fw cl))
    (hlH : |val (fw cl)| ≤ H / 2 ^ 52) (hH : H ≤ 2 ^ 60) (hM : 0 ≤ M) (hM1 : M ≤ 2 ^ 61)
    (he : e ≤ κ * M + 1 / 2 ^ 260 / 2) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1 / 2 ^ 40 - 1 / 2 ^ 96) :
    Inv (cellS0 nf (fw ch, fw cl) h z) (val (fw ch) + val (fw cl) + V * val z) (H + Z * M)
      (Z * e + 1 / 2 ^ 98 * (H + Z * M) + 1 / 2 ^ 275) (κ + 1 / 2 ^ 98) 4 := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans hhH
  have Z0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have P0 : 0 ≤ Z * M := mul_nonneg Z0 hM
  have P1 : Z * M ≤ 2 ^ 61 := by
    have h1 := mul_le_mul hZ hM1 hM (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact h1.trans (by norm_num)
  obtain ⟨g1, g2, terr, tlo⟩ := cell_tp nf fh fz fc hhH hh hz hZ hH hM hM1
  obtain ⟨fx, xerr, xb⟩ := cell_lo g2 fl tlo hlH H0 P0 hH P1
  obtain ⟨hV', he'⟩ := cell_num hhH hlH hz hZ hV hM he κ0
  have M' : 0 ≤ H + Z * M := add_nonneg H0 P0
  refine cell_close (r := cellS0 nf (fw ch, fw cl) h z) g1 fx
    (e' := Z * e + 1 / 2 ^ 98 * (H + Z * M) + 1 / 2 ^ 275) ?_ M' hV' le_rfl he' κ1 (by norm_num)
    ?_
  · change |val (cellTp nf (fw ch) h z).1 + val ((cellTp nf (fw ch) h z).2 + fw cl) - _| ≤ _
    set t := cellTp nf (fw ch) h z
    have e1 : val t.1 + val (t.2 + fw cl) - (val (fw ch) + val (fw cl) + V * val z) =
        (val t.1 + val t.2 - (val (fw ch) + val h * val z)) +
          (val (t.2 + fw cl) - (val t.2 + val (fw cl))) + (val h - V) * val z := by ring
    have h1 : |(val h - V) * val z| ≤ Z * e := by
      rw [abs_mul, mul_comm Z]
      exact mul_le_mul err hz (abs_nonneg _) ((abs_nonneg _).trans err)
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have a1 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 105 + 4 / 2 ^ 105 ≤ 1 / 2 ^ 98 by norm_num) H0
    have a2 := mul_le_mul_of_nonneg_right
      (show (22 : ℝ) / 10 / 2 ^ 105 + 3 / 2 ^ 105 ≤ 1 / 2 ^ 98 by norm_num) P0
    have n : (1 : ℝ) / 2 ^ 277 + 1 / 2 ^ 278 ≤ 1 / 2 ^ 275 := by norm_num
    linarith only [terr, xerr, h1, a1, a2, n]
  · refine xb.trans ?_
    have a1 := mul_le_mul_of_nonneg_right
      (show (3 + 1 / 2 ^ 10) / 2 ^ 53 ≤ (4 : ℝ) / 2 ^ 53 by norm_num) H0
    have a2 := mul_le_mul_of_nonneg_right
      (show (23 : ℝ) / 10 / 2 ^ 53 ≤ 4 / 2 ^ 53 by norm_num) P0
    have n : (1 : ℝ) / 2 ^ 275 ≤ 1 / 2 ^ 270 := by norm_num
    linarith only [a1, a2, n]

/-- **One step**: `c + s·z` for a double-double coefficient `c`. -/
private theorem cell_step (nf : Bool) {s : Binary64 × Binary64} {z : Binary64} {ch cl : Nat}
    {V M e H Z κ lam : ℝ} (hs : Inv s V M e κ lam) (fz : Fin64 z) (hz : |val z| ≤ Z)
    (hZ : Z ≤ 1 / 2) (fc : Fin64 (fw ch)) (hhH : |val (fw ch)| ≤ H) (fl : Fin64 (fw cl))
    (hlH : |val (fw cl)| ≤ H / 2 ^ 52) (hH : H ≤ 2 ^ 60) (hM : 0 ≤ M) (hM1 : M ≤ 2 ^ 61)
    (hV : |V| ≤ 101 / 100 * M) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1 / 2 ^ 40 - 1 / 2 ^ 96)
    (lam0 : 1 ≤ lam) (lam1 : lam ≤ 13) :
    Inv (cellS nf (fw ch, fw cl) s z) (val (fw ch) + val (fw cl) + V * val z) (H + Z * M)
      (Z * e + 1 / 2 ^ 98 * (H + Z * M) + 1 / 2 ^ 275) (κ + 1 / 2 ^ 98) (lam + 3) := by
  obtain ⟨f1, f2, err, he, lo, hi⟩ := hs
  have H0 : 0 ≤ H := (abs_nonneg _).trans hhH
  have Z0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have P0 : 0 ≤ Z * M := mul_nonneg Z0 hM
  have P1 : Z * M ≤ 2 ^ 61 := by
    have h1 := mul_le_mul hZ hM1 hM (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact h1.trans (by norm_num)
  obtain ⟨g1, g2, terr, tlo⟩ := cell_tp nf f1 fz fc hhH hi hz hZ hH hM hM1
  obtain ⟨fx, xerr, xb⟩ := cell_lo g2 fl tlo hlH H0 P0 hH P1
  obtain ⟨hV', he'⟩ := cell_num hhH hlH hz hZ hV hM he κ0
  have M' : 0 ≤ H + Z * M := add_nonneg H0 P0
  set t := cellTp nf (fw ch) s.1 z with ht
  set x := t.2 + fw cl with hxd
  -- `l·z`
  have lz : |val s.2 * val z| ≤ lam / 2 ^ 53 * (Z * M) + 1 / 2 ^ 271 := by
    rw [abs_mul]
    refine (mul_le_mul lo hz (abs_nonneg _) (by positivity)).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hZ (show (0 : ℝ) ≤ 1 / 2 ^ 270 by positivity)
    have h2 : (1 : ℝ) / 2 ^ 270 * (1 / 2) ≤ 1 / 2 ^ 271 := by norm_num
    linear_combination h1 + h2
  have big : ∀ y : ℝ, y ≤ 2 ^ 64 → y ≤ 2 ^ 900 := fun y h =>
    h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have lz1 : |val s.2 * val z| ≤ 2 ^ 64 := by
    have h1 := mul_le_mul_of_nonneg_left P1 (show (0 : ℝ) ≤ lam / 2 ^ 53 from
      div_nonneg (zero_le_one.trans lam0) (by positivity))
    have h2 := mul_le_mul_of_nonneg_right
      (show lam / 2 ^ 53 ≤ 13 / 2 ^ 53 from div_le_div_of_nonneg_right lam1 (by positivity))
      (show (0 : ℝ) ≤ 2 ^ 61 by positivity)
    have n : (13 : ℝ) / 2 ^ 53 * 2 ^ 61 + 1 / 2 ^ 271 ≤ 2 ^ 64 := by norm_num
    linarith only [lz, h1, h2, n]
  have x1 : |val x| ≤ 2 ^ 64 := by
    have h1 := mul_le_mul_of_nonneg_left hH
      (show (0 : ℝ) ≤ (3 + 1 / 2 ^ 10) / 2 ^ 53 by positivity)
    have h2 := mul_le_mul_of_nonneg_left P1 (show (0 : ℝ) ≤ 23 / 10 / 2 ^ 53 by positivity)
    have n : (3 + 1 / 2 ^ 10) / 2 ^ 53 * 2 ^ 60 + 23 / 10 / 2 ^ 53 * 2 ^ 61 + 1 / 2 ^ 275 ≤
        (2 : ℝ) ^ 64 := by norm_num
    linarith only [xb, h1, h2, n]
  obtain ⟨fm, em⟩ := op_ma nf f2 fz fx (big _ lz1) (big _ x1)
  -- the sizes
  have sz : |val s.2 * val z| + |val x| ≤
      (lam + 24 / 10) / 2 ^ 53 * (Z * M) + (3 + 1 / 2 ^ 10) / 2 ^ 53 * H + 3 / 2 ^ 272 := by
    have a := mul_le_mul_of_nonneg_right
      (show (23 : ℝ) / 10 / 2 ^ 53 ≤ 24 / 10 / 2 ^ 53 by norm_num) P0
    have n : (1 : ℝ) / 2 ^ 271 + 1 / 2 ^ 275 ≤ 3 / 2 ^ 272 := by norm_num
    linear_combination lz + xb + a + n
  have sz' : |val s.2 * val z| + |val x| ≤ 16 / 2 ^ 53 * (H + Z * M) + 1 / 2 ^ 270 := by
    have a1 := mul_le_mul_of_nonneg_right
      (show (lam + 24 / 10) / 2 ^ 53 ≤ 16 / 2 ^ 53 from
        div_le_div_of_nonneg_right (by linarith only [lam1]) (by positivity)) P0
    have a2 := mul_le_mul_of_nonneg_right
      (show (3 + 1 / 2 ^ 10) / 2 ^ 53 ≤ (16 : ℝ) / 2 ^ 53 by norm_num) H0
    have n : (3 : ℝ) / 2 ^ 272 ≤ 1 / 2 ^ 270 := by norm_num
    linarith only [sz, a1, a2, n]
  have em' : |val (pdMA nf s.2 z x) - (val s.2 * val z + val x)| ≤
      48 / 2 ^ 106 * (H + Z * M) + 1 / 2 ^ 300 := by
    refine em.trans ?_
    have h1 := mul_le_mul_of_nonneg_left sz' (show (0 : ℝ) ≤ 3 / 2 ^ 53 by positivity)
    have n : (3 : ℝ) / 2 ^ 53 * (1 / 2 ^ 270) + 1 / 2 ^ 998 ≤ 1 / 2 ^ 300 := by norm_num
    linear_combination h1 + n
  refine cell_close (r := cellS nf (fw ch, fw cl) s z) g1 fm
    (e' := Z * e + 1 / 2 ^ 98 * (H + Z * M) + 1 / 2 ^ 275) ?_ M' hV' le_rfl he' κ1
    (by linarith only [lam1]) ?_
  · change |val t.1 + val (pdMA nf s.2 z x) - _| ≤ _
    have e1 : val t.1 + val (pdMA nf s.2 z x) - (val (fw ch) + val (fw cl) + V * val z) =
        (val t.1 + val t.2 - (val (fw ch) + val s.1 * val z)) +
          (val x - (val t.2 + val (fw cl))) +
          (val (pdMA nf s.2 z x) - (val s.2 * val z + val x)) +
          (val s.1 + val s.2 - V) * val z := by ring
    have h1 : |(val s.1 + val s.2 - V) * val z| ≤ Z * e := by
      rw [abs_mul, mul_comm Z]
      exact mul_le_mul err hz (abs_nonneg _) ((abs_nonneg _).trans err)
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    have a1 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 105 + 4 / 2 ^ 105 + 48 / 2 ^ 106 ≤ 1 / 2 ^ 98 by norm_num) H0
    have a2 := mul_le_mul_of_nonneg_right
      (show (22 : ℝ) / 10 / 2 ^ 105 + 3 / 2 ^ 105 + 48 / 2 ^ 106 ≤ 1 / 2 ^ 98 by norm_num) P0
    have n : (1 : ℝ) / 2 ^ 277 + 1 / 2 ^ 278 + 1 / 2 ^ 300 ≤ 1 / 2 ^ 275 := by norm_num
    linarith only [terr, xerr, em', h1, a1, a2, n]
  · change |val (pdMA nf s.2 z x)| ≤ _
    have h1 := abs_le_of_sub em'
    have h2 := abs_add_le (val s.2 * val z) (val x)
    have a1 := mul_le_mul_of_nonneg_right
      (show (lam + 24 / 10) / 2 ^ 53 + 48 / 2 ^ 106 ≤ (lam + 3) / 2 ^ 53 by
        have n : (48 : ℝ) / 2 ^ 106 ≤ 6 / 10 / 2 ^ 53 := by norm_num
        linear_combination n) P0
    have a2 := mul_le_mul_of_nonneg_right
      (show (3 + 1 / 2 ^ 10) / 2 ^ 53 + 48 / 2 ^ 106 ≤ (lam + 3) / 2 ^ 53 by
        have n : (1 : ℝ) / 2 ^ 10 / 2 ^ 53 + 48 / 2 ^ 106 ≤ 1 / 2 ^ 53 := by norm_num
        linear_combination n + lam0 * (1 / 2 ^ 53)) H0
    have n : (3 : ℝ) / 2 ^ 272 + 1 / 2 ^ 300 ≤ 1 / 2 ^ 270 := by norm_num
    linear_combination h1 + h2 + sz + a1 + a2 + n

/-- **A cell at `z`.** -/
theorem cell4_spec (nf : Bool) {ws : List Nat} {z : Binary64} (fz : Fin64 z) {Z : ℝ}
    (hz : |val z| ≤ Z) (hZ : Z ≤ 1 / 2) {H0 H1 H2 H3 : ℝ} {Bs : List ℝ}
    (h0 : CoefLe ws 0 H0) (h1 : CoefLe ws 1 H1) (h2 : CoefLe ws 2 H2) (h3 : CoefLe ws 3 H3)
    (hB : WordsLe (ws.drop 8) Bs) (b0 : H0 ≤ 2 ^ 60) (b1 : H1 ≤ 2 ^ 60) (b2 : H2 ≤ 2 ^ 60)
    (b3 : H3 ≤ 2 ^ 60) (bB : Bs.sum ≤ 2 ^ 60) (hlen : ws.length ≤ 1000) :
    let M := H0 + Z * (H1 + Z * (H2 + Z * (H3 + Z * hornSum Z Bs)))
    Fin64 (cell4 nf ws z).1 ∧ Fin64 (cell4 nf ws z).2 ∧
      |val (cell4 nf ws z).1 + val (cell4 nf ws z).2 - cellEx ws (val z)| ≤
        1 / 2 ^ 50 * (Z ^ 4 * hornW Z Bs) + 1 / 2 ^ 95 * M + 1 / 2 ^ 270 ∧
      |val (cell4 nf ws z).2| ≤ 1 / 2 ^ 49 * M + 1 / 2 ^ 270 := by
  intro M
  have Z0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have Z1 : Z ≤ 1 := hZ.trans (by norm_num)
  have H00 : 0 ≤ H0 := (abs_nonneg _).trans h0.2.1
  have H10 : 0 ≤ H1 := (abs_nonneg _).trans h1.2.1
  have H20 : 0 ≤ H2 := (abs_nonneg _).trans h2.2.1
  have H30 : 0 ≤ H3 := (abs_nonneg _).trans h3.2.1
  have hbs := words_nonneg hB
  have S0 := hornSum_nonneg Z0 hbs
  have Sle := hornSum_le_sum Z0 Z1 hbs
  have S60 : hornSum Z Bs ≤ 2 ^ 60 := Sle.trans bB
  obtain ⟨SW, WS⟩ := hornW_bounds Z0 Z1 hbs
  have hlenB : Bs.length ≤ 1000 := by
    rw [← hB.length_eq]; simp only [List.length_drop]; omega
  have W0 : 0 ≤ hornW Z Bs := S0.trans SW
  have zt : ∀ x : ℝ, 0 ≤ x → Z * x ≤ x / 2 := by
    intro x hx
    have := mul_le_mul_of_nonneg_right hZ hx
    linarith only [this]
  -- the binary64 part
  obtain ⟨fp, ep⟩ := tailD_spec nf fz hz hZ hB bB (by simp only [List.length_drop]; omega)
  set p := tailD nf z ((ws.drop 8).map fw)
  set P := rv (val z) ((ws.drop 8).map fun w => val (fw w))
  have hP : |P| ≤ hornSum Z Bs := rv_le hz hB
  set E := 1 / 2 ^ 51 * hornW Z Bs + 1 / 2 ^ 800 with hE
  have E0 : 0 ≤ E := (abs_nonneg _).trans ep
  have WS' : hornW Z Bs ≤ 1000 * hornSum Z Bs := by
    refine WS.trans (mul_le_mul_of_nonneg_right ?_ S0)
    exact_mod_cast hlenB
  have hEs : E ≤ 1000 / 2 ^ 51 * hornSum Z Bs + 1 / 2 ^ 800 := by
    have c := mul_le_mul_of_nonneg_left WS' (show (0 : ℝ) ≤ 1 / 2 ^ 51 by norm_num)
    rw [hE]; linear_combination c
  set S := hornSum Z Bs with hSdef
  have S61 : S ≤ 2 ^ 61 := S60.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have E4 : E ≤ (1 / 2 ^ 41) * S + 1 / 2 ^ 260 / 2 := by
    have c := mul_le_mul_of_nonneg_right
      (show (1000 : ℝ) / 2 ^ 51 ≤ 1 / 2 ^ 41 by norm_num) S0
    have n : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2 ^ 260 / 2 := by norm_num
    linarith only [hEs, c, n]
  have hph : |val p| ≤ 11 / 10 * S + 1 / 2 ^ 260 := by
    have h := abs_le_of_sub ep
    have c := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 41 ≤ 1 / 10 by norm_num) S0
    have n : (1 : ℝ) / 2 ^ 260 / 2 ≤ 1 / 2 ^ 260 := by norm_num
    linarith only [h, E4, c, n, hP]
  have hPS : |P| ≤ 101 / 100 * S := hP.trans (by linarith only [S0])
  have mb : ∀ H M : ℝ, H ≤ 2 ^ 60 → M ≤ 2 ^ 61 → 0 ≤ M → H + Z * M ≤ 2 ^ 61 := by
    intro H M hH hM M0
    have h1 := zt M M0
    have h2 : (2 : ℝ) ^ 60 + 2 ^ 61 / 2 ≤ 2 ^ 61 := by norm_num
    linarith only [h1, h2, hH, hM]
  set M3 := H3 + Z * S with hM3
  set M2 := H2 + Z * M3 with hM2
  set M1 := H1 + Z * M2 with hM1
  have M30 : 0 ≤ M3 := add_nonneg H30 (mul_nonneg Z0 S0)
  have M20 : 0 ≤ M2 := add_nonneg H20 (mul_nonneg Z0 M30)
  have M10 : 0 ≤ M1 := add_nonneg H10 (mul_nonneg Z0 M20)
  have M31 : M3 ≤ 2 ^ 61 := mb _ _ b3 S61 S0
  have M21 : M2 ≤ 2 ^ 61 := mb _ _ b2 M31 M30
  have M11 : M1 ≤ 2 ^ 61 := mb _ _ b1 M21 M20
  have MM1 : M = H0 + Z * M1 := rfl
  have inv3 := cell_step0 nf (ch := ws.getD 6 0) (cl := ws.getD 7 0) (H := H3) (κ := 1 / 2 ^ 41)
    fp hPS ep hph fz hz hZ h3.1 h3.2.1 h3.2.2.1 h3.2.2.2 b3 S0 S61 E4 (by positivity)
    (by norm_num)
  set V3 := val (fw (ws.getD 6 0)) + val (fw (ws.getD 7 0)) + P * val z with hV3
  have hV3b : |V3| ≤ 101 / 100 * M3 :=
    (cell_num h3.2.1 h3.2.2.2 hz hZ hPS S0 E4 (by positivity)).1
  have inv2 := cell_step nf (ch := ws.getD 4 0) (cl := ws.getD 5 0) (H := H2) inv3 fz hz hZ
    h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 b2 M30 M31 hV3b (by positivity) (by norm_num) (by norm_num)
    (by norm_num)
  set V2 := val (fw (ws.getD 4 0)) + val (fw (ws.getD 5 0)) + V3 * val z with hV2d
  have hV2 : |V2| ≤ 101 / 100 * M2 :=
    (cell_num h2.2.1 h2.2.2.2 hz hZ hV3b M30 inv3.2.2.2.1 (by positivity)).1
  have inv1 := cell_step nf (ch := ws.getD 2 0) (cl := ws.getD 3 0) (H := H1) inv2 fz hz hZ
    h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 b1 M20 M21 hV2 (by positivity) (by norm_num) (by norm_num)
    (by norm_num)
  set V1 := val (fw (ws.getD 2 0)) + val (fw (ws.getD 3 0)) + V2 * val z with hV1d
  have hV1 : |V1| ≤ 101 / 100 * M1 :=
    (cell_num h1.2.1 h1.2.2.2 hz hZ hV2 M20 inv2.2.2.2.1 (by positivity)).1
  have inv0 := cell_step nf (ch := ws.getD 0 0) (cl := ws.getD 1 0) (H := H0) inv1 fz hz hZ
    h0.1 h0.2.1 h0.2.2.1 h0.2.2.2 b0 M10 M11 hV1 (by positivity) (by norm_num) (by norm_num)
    (by norm_num)
  set V0 := val (fw (ws.getD 0 0)) + val (fw (ws.getD 1 0)) + V1 * val z with hV0d
  have hV0 : |V0| ≤ 101 / 100 * (H0 + Z * M1) :=
    (cell_num h0.2.1 h0.2.2.2 hz hZ hV1 M10 inv1.2.2.2.1 (by positivity)).1
  obtain ⟨f1, f2, err, he, lo, hi⟩ := inv0
  rw [← MM1] at err he lo hi hV0
  have ec : cell4 nf ws z = f2s
      (cellS nf (fw (ws.getD 0 0), fw (ws.getD 1 0))
        (cellS nf (fw (ws.getD 2 0), fw (ws.getD 3 0))
          (cellS nf (fw (ws.getD 4 0), fw (ws.getD 5 0))
            (cellS0 nf (fw (ws.getD 6 0), fw (ws.getD 7 0)) p z) z) z) z).1
      (cellS nf (fw (ws.getD 0 0), fw (ws.getD 1 0))
        (cellS nf (fw (ws.getD 2 0), fw (ws.getD 3 0))
          (cellS nf (fw (ws.getD 4 0), fw (ws.getD 5 0))
            (cellS0 nf (fw (ws.getD 6 0), fw (ws.getD 7 0)) p z) z) z) z).2 := rfl
  set r := cellS nf (fw (ws.getD 0 0), fw (ws.getD 1 0))
    (cellS nf (fw (ws.getD 2 0), fw (ws.getD 3 0))
      (cellS nf (fw (ws.getD 4 0), fw (ws.getD 5 0))
        (cellS0 nf (fw (ws.getD 6 0), fw (ws.getD 7 0)) p z) z) z) z
  have M00 : 0 ≤ M := by rw [MM1]; exact add_nonneg H00 (mul_nonneg Z0 M10)
  have M61 : M ≤ 2 ^ 61 := mb _ _ b0 M11 M10
  have big : ∀ y : ℝ, y ≤ 2 ^ 64 → y ≤ 2 ^ 900 := fun y h =>
    h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have x1 : |val r.1| ≤ 2 ^ 64 := by
    have n : (11 : ℝ) / 10 * 2 ^ 61 + 1 / 2 ^ 260 ≤ 2 ^ 64 := by norm_num
    linarith only [hi, M61, n]
  have y1 : |val r.2| ≤ 2 ^ 64 := by
    have a := mul_le_mul_of_nonneg_left M61
      (show (0 : ℝ) ≤ (4 + 3 + 3 + 3) / 2 ^ 53 by positivity)
    have n : (4 + 3 + 3 + 3) / 2 ^ 53 * 2 ^ 61 + 1 / 2 ^ 270 ≤ (2 : ℝ) ^ 64 := by norm_num
    linarith only [lo, a, n]
  obtain ⟨g1, g2, -, gerr, glo⟩ := f2s_err f1 f2 (big _ x1) (big _ y1)
  rw [ec]
  have xy : |val r.1 + val r.2| ≤ 102 / 100 * M + 1 / 2 ^ 259 := by
    have h := abs_le_of_sub err
    have κ : (1 : ℝ) / 2 ^ 41 + 1 / 2 ^ 98 + 1 / 2 ^ 98 + 1 / 2 ^ 98 + 1 / 2 ^ 98 ≤
        1 / 100 := by norm_num
    have a := mul_le_mul_of_nonneg_right κ M00
    have n : (1 : ℝ) / 2 ^ 260 / 2 ≤ 1 / 2 ^ 259 := by norm_num
    linarith only [h, he, hV0, a, n]
  have ly : |val r.2| ≤ 13 / 2 ^ 53 * M + 1 / 2 ^ 270 := by
    have e : (4 : ℝ) + 3 + 3 + 3 = 13 := by norm_num
    rwa [e] at lo
  refine ⟨g1, g2, ?_, ?_⟩
  swap
  · refine glo.trans ?_
    have a := mul_le_mul_of_nonneg_left xy (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have b := mul_le_mul_of_nonneg_left ly (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)
    have c := mul_le_mul_of_nonneg_right
      (show 1 / 2 ^ 52 * (102 / 100) + 1 / 2 ^ 51 * (13 / 2 ^ 53) ≤ (1 : ℝ) / 2 ^ 49 by
        norm_num) M00
    have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 259) + 1 / 2 ^ 51 * (1 / 2 ^ 270) + 1 / 2 ^ 990 ≤
        1 / 2 ^ 270 := by norm_num
    linarith only [a, b, c, n]
  have fe : |val (f2s r.1 r.2).1 + val (f2s r.1 r.2).2 - (val r.1 + val r.2)| ≤
      1 / 2 ^ 101 * M + 1 / 2 ^ 300 := by
    refine gerr.trans ?_
    have a := mul_le_mul_of_nonneg_left ly (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have b := mul_le_mul_of_nonneg_left xy (show (0 : ℝ) ≤ 1 / 2 ^ 104 by positivity)
    have c := mul_le_mul_of_nonneg_right
      (show 1 / 2 ^ 52 * (13 / 2 ^ 53) + 1 / 2 ^ 104 * (102 / 100) ≤ (1 : ℝ) / 2 ^ 101 by
        norm_num) M00
    have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 270) + 1 / 2 ^ 104 * (1 / 2 ^ 259) + 1 / 2 ^ 990 ≤
        1 / 2 ^ 300 := by norm_num
    linarith only [a, b, c, n]
  have ev : V0 = cellEx ws (val z) := by
    unfold cellEx; rw [hV0d, hV1d, hV2d, hV3]; ring
  rw [← ev]
  refine (abs_sub_le _ (val r.1 + val r.2) V0).trans ((add_le_add fe err).trans ?_)
  set e3 := Z * E + 1 / 2 ^ 98 * M3 + 1 / 2 ^ 275 with he3
  set e2 := Z * e3 + 1 / 2 ^ 98 * M2 + 1 / 2 ^ 275 with he2
  set e1 := Z * e2 + 1 / 2 ^ 98 * M1 + 1 / 2 ^ 275 with he1
  have ZM3 : Z * M3 ≤ M2 := by rw [hM2]; linarith only [H20]
  have ZM2 : Z * M2 ≤ M1 := by rw [hM1]; linarith only [H10]
  have ZM1 : Z * M1 ≤ M := by rw [MM1]; linarith only [H00]
  have Z2 : Z * (Z * M2) ≤ M := (mul_le_mul_of_nonneg_left ZM2 Z0).trans ZM1
  have Z3 : Z * (Z * (Z * M3)) ≤ M :=
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ZM3 Z0).trans ZM2) Z0).trans ZM1
  have e0 : Z * e1 + 1 / 2 ^ 98 * M + 1 / 2 ^ 275 =
      Z ^ 4 * E + 1 / 2 ^ 98 * (M + Z * M1 + Z * (Z * M2) + Z * (Z * (Z * M3))) +
        (1 / 2 ^ 275 + Z * (1 / 2 ^ 275) + Z * (Z * (1 / 2 ^ 275)) +
          Z * (Z * (Z * (1 / 2 ^ 275)))) := by
    rw [he1, he2, he3]; ring
  rw [e0]
  have t1 := mul_le_of_le_one_left (show (0 : ℝ) ≤ 1 / 2 ^ 275 by positivity) Z1
  have t2 := (mul_le_mul_of_nonneg_left t1 Z0).trans t1
  have t3 := (mul_le_mul_of_nonneg_left t2 Z0).trans t1
  have main : Z ^ 4 * E ≤ 1 / 2 ^ 50 * (Z ^ 4 * hornW Z Bs) + 1 / 2 ^ 800 := by
    have a := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 51 ≤ 1 / 2 ^ 50 by norm_num)
      (mul_nonneg (pow_nonneg Z0 4) W0)
    have b : Z ^ 4 * (1 / 2 ^ 800) ≤ 1 / 2 ^ 800 :=
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ Z0 Z1)
    rw [hE]; linear_combination a + b
  have tt : (1 : ℝ) / 2 ^ 800 + 4 * (1 / 2 ^ 275) + 1 / 2 ^ 300 ≤ 1 / 2 ^ 270 := by norm_num
  have cm : (1 : ℝ) / 2 ^ 101 + 4 * (1 / 2 ^ 98) ≤ 1 / 2 ^ 95 := by norm_num
  have m := mul_le_mul_of_nonneg_right cm M00
  have a1 := mul_le_mul_of_nonneg_left ZM1 (show (0 : ℝ) ≤ 1 / 2 ^ 98 by positivity)
  have a2 := mul_le_mul_of_nonneg_left Z2 (show (0 : ℝ) ≤ 1 / 2 ^ 98 by positivity)
  have a3 := mul_le_mul_of_nonneg_left Z3 (show (0 : ℝ) ≤ 1 / 2 ^ 98 by positivity)
  linarith only [main, t1, t2, t3, a1, a2, a3, tt, m]

end Mathri.Lgamma
