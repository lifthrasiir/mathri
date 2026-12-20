/-
The binary64 `tgamma`'s middle path for `n = round(x) ≤ 0`, `x` not an integer:
`Γ(1 + t) = Γ(x)·t·x·(x + 1)·…·(x + (-n - 1))`; the chain from `(t, 0)`, the double-double
quotient of the normalised cell by it, then `RN(q1 + q2)`, within one ulp (`tgMid_neg`).
-/
module

public import Mathri.Tgamma.F64.MidSlots
public import Mathri.Tgamma.F64.MidNorm
public import Mathri.Tgamma.F64.Div

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The slots' product for `n ≤ 0`. -/
theorem prod_neg {x r : Binary64} (fx : Fin64 x) (fr : Fin64 r) {n : ℤ} (hr : val r = n)
    (hn : |val x - n| ≤ 1 / 2) (hn0 : n ≤ 0) (hx : |val x| < 17 / 2) :
    (((List.range 8).map fun k => tgFac false x r k).map val).prod =
      ∏ k ∈ Finset.range (-n).toNat, (val x + k) := by
  have hn8 : -8 ≤ n := by
    have h1 := (abs_le.1 hn).2
    have h2 := (abs_lt.1 hx).1
    have : (-9 : ℝ) < n := by linarith only [h1, h2]
    have : -9 < n := by exact_mod_cast this
    omega
  rw [List.map_map, list_prod_range]
  rw [← prod_mask (fun k => val x + k) (show (-n).toNat ≤ 8 by omega)]
  refine Finset.prod_congr rfl fun k hk => ?_
  obtain ⟨-, v, -⟩ := tgFac_neg fx fr hr hn hx (Finset.mem_range.1 hk)
  simp only [Function.comp, v]
  congr 1
  apply propext; omega

/-- `Γ(1 + t) = Γ(x)·(t·∏_{k < -n} (x + k))`. -/
theorem gamma_neg {X : ℝ} {n : ℤ} (hpole : ∀ j : ℤ, j ≤ 0 → X ≠ j) (hn0 : n ≤ 0) :
    Real.Gamma (1 + (X - n)) = Real.Gamma X * ((X - n) * ∏ k ∈ Finset.range (-n).toNat, (X + k)) := by
  have hy : ∀ i : ℕ, X + i ≠ 0 := fun i h => hpole (-i) (by omega) (by push_cast; linarith only [h])
  have g := gamma_add_nat X hy ((-n).toNat + 1)
  have hm : (((-n).toNat + 1 : ℕ) : ℝ) = 1 - n := by
    have : (((-n).toNat + 1 : ℕ) : ℤ) = 1 - n := by omega
    exact_mod_cast this
  rw [hm, show X + (1 - n) = 1 + (X - n) by ring, Finset.prod_range_succ] at g
  rw [g]
  have : ((-n).toNat : ℝ) = -n := by
    have : (((-n).toNat : ℕ) : ℤ) = -n := by omega
    exact_mod_cast this
  rw [this]; ring

/-- `|t| ≥ 2^-56` off the integers. -/
theorem t_lower {x : Binary64} (fx : Fin64 x) (hx0 : 1 / 2 ^ 56 ≤ |val x|) {n : ℤ}
    (hn : |val x - n| ≤ 1 / 2) (hne : val x ≠ n) : 1 / 2 ^ 56 ≤ |val x - n| := by
  by_cases h0 : n = 0
  · rw [h0, Int.cast_zero, sub_zero]; exact hx0
  have hx1 : (2 : ℝ) ^ (-1 : ℤ) ≤ |val x| := by
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    have := abs_sub_abs_le_abs_sub (n : ℝ) (val x)
    rw [abs_sub_comm] at this
    norm_num; linarith only [this, h1, hn]
  obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val fx) (-1) hx1
  have e : val x - n = ((N - n * 2 ^ 53 : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by
    rw [hN]; push_cast
    have : (9007199254740992 : ℝ) * 2 ^ (-53 : ℤ) = 1 := by norm_num
    linear_combination (-(n : ℝ)) * this
  have hM : N - n * 2 ^ 53 ≠ 0 := by
    intro h; apply hne; rw [← sub_eq_zero, e, h]; simp
  rw [e, abs_mul, abs_of_pos (two_zpow_pos _)]
  have h1 : (1 : ℝ) ≤ |((N - n * 2 ^ 53 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hM
  have h2 : (1 : ℝ) / 2 ^ 56 ≤ 2 ^ (-53 : ℤ) := by norm_num
  have h3 := mul_le_mul_of_nonneg_right h1 (two_zpow_pos (-53 : ℤ)).le
  rw [one_mul] at h3
  exact h2.trans h3

/-- `|∏_{k < -n} (x + k)|` from `1/2` to `9^8`. -/
theorem prod_neg_bounds {X : ℝ} {n : ℤ} (hn : |X - n| ≤ 1 / 2) (hn0 : n ≤ 0) (hn8 : -8 ≤ n) :
    1 / 2 ≤ |∏ k ∈ Finset.range (-n).toNat, (X + k)| ∧
      |∏ k ∈ Finset.range (-n).toNat, (X + k)| ≤ 9 ^ 8 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hn
  rw [Finset.abs_prod]
  constructor
  · rcases Nat.eq_zero_or_pos (-n).toNat with hm | hm
    · rw [hm]; norm_num
    obtain ⟨m, hm'⟩ : ∃ m, (-n).toNat = m + 1 := ⟨(-n).toNat - 1, by omega⟩
    rw [hm', Finset.prod_range_succ]
    have hlast : 1 / 2 ≤ |X + m| := by
      have : (m : ℝ) = -n - 1 := by
        have : (m : ℤ) = -n - 1 := by omega
        exact_mod_cast this
      rw [this, abs_of_neg (by linarith only [h2])]; linarith only [h2]
    have hrest : 1 ≤ ∏ k ∈ Finset.range m, |X + k| := by
      have := Finset.prod_le_prod₀ (s := Finset.range m) (f := fun _ : ℕ => (1 : ℝ))
        (g := fun k : ℕ => |X + k|) (fun _ _ => by norm_num) (fun k hk => by
          have hk' := Finset.mem_range.1 hk
          have : (k : ℝ) + 2 ≤ -n := by
            have : (k : ℤ) + 2 ≤ -n := by omega
            exact_mod_cast this
          show (1 : ℝ) ≤ |X + k|
          rw [abs_of_neg (by linarith only [this, h2])]; linarith only [this, h2])
      simpa using this
    have := mul_le_mul hrest hlast (by norm_num) (by linarith only [hrest])
    linarith only [this]
  · have h1' : ∏ k ∈ Finset.range (-n).toNat, |X + k| ≤
        (Finset.range (-n).toNat).prod (fun _ => (9 : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      have : (k : ℝ) + 1 ≤ -n := by
        have : (k : ℤ) + 1 ≤ -n := by omega
        exact_mod_cast this
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hn8' : (-8 : ℝ) ≤ n := by exact_mod_cast hn8
      rw [abs_le]; constructor <;> linarith only [this, hk0, h1, h2, hn8']
    rw [Finset.prod_const, Finset.card_range] at h1'
    exact h1'.trans (pow_le_pow_right₀ (by norm_num) (by omega))

/-- A quotient of approximations: `N'/D'` within `2^-55` of `G/D`. -/
theorem ratio_err {N' D' G D Q : ℝ} (hD : D ≠ 0) (hN : |N' - G| ≤ 1 / 2 ^ 57 * |G|)
    (hD' : |D' - D| ≤ 1 / 2 ^ 80 * |D|) (hQ : |Q - N' / D'| ≤ 1 / 2 ^ 84 * |N' / D'|) :
    |Q - G / D| ≤ 1 / 2 ^ 55 * |G / D| := by
  have hD0 : 0 < |D| := abs_pos.2 hD
  have hD1 : (1 - 1 / 2 ^ 80) * |D| ≤ |D'| := by
    have := abs_sub_abs_le_abs_sub D D'
    rw [abs_sub_comm] at this; linarith only [this, hD']
  have hD'0 : 0 < |D'| := lt_of_lt_of_le (by positivity) hD1
  have hD'ne : D' ≠ 0 := abs_pos.1 hD'0
  have e : N' / D' - G / D = ((N' - G) * D - G * (D' - D)) / (D' * D) := by field_simp; ring
  have h1 : |N' / D' - G / D| ≤ (1 / 2 ^ 56) * |G / D| := by
    rw [e, abs_div, abs_mul, div_le_iff₀ (by positivity), abs_div]
    have a1 := abs_sub ((N' - G) * D) (G * (D' - D))
    rw [abs_mul, abs_mul] at a1
    have a2 : |N' - G| * |D| ≤ 1 / 2 ^ 57 * |G| * |D| := mul_le_mul_of_nonneg_right hN hD0.le
    have a3 : |G| * |D' - D| ≤ |G| * (1 / 2 ^ 80 * |D|) := mul_le_mul_of_nonneg_left hD' (abs_nonneg _)
    have a4 : 1 / 2 ^ 56 * (|G| / |D|) * (|D'| * |D|) = 1 / 2 ^ 56 * |G| * |D'| := by
      field_simp
    rw [a4]
    have a5 : 1 / 2 ^ 56 * |G| * ((1 - 1 / 2 ^ 80) * |D|) ≤ 1 / 2 ^ 56 * |G| * |D'| :=
      mul_le_mul_of_nonneg_left hD1 (by positivity)
    nlinarith [a1, a2, a3, a5, abs_nonneg G, hD0]
  have h2 : |N' / D'| ≤ 2 * |G / D| := by
    have := abs_le_of_sub h1; linarith only [this, abs_nonneg (G / D)]
  have e2 : Q - G / D = (Q - N' / D') + (N' / D' - G / D) := by ring
  rw [e2]
  have := abs_add_le (Q - N' / D') (N' / D' - G / D)
  linarith only [this, hQ, h1, h2, abs_nonneg (G / D)]

/-- **The middle path for `n ≤ 0`**, off the integers. -/
theorem tgMid_neg (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx0 : 1 / 2 ^ 56 ≤ |val x|)
    (hx : |val x| < 17 / 2) (hpole : ∀ j : ℤ, j ≤ 0 → val x ≠ j) {n : ℤ}
    (hn : |val x - n| ≤ 1 / 2) (fr : Fin64 (tgR x)) (vr : val (tgR x) = n) (hn0 : n ≤ 0)
    (ft : Fin64 (tgTt x)) (vt : val (tgTt x) = val x - n)
    (fg1 : Fin64 (tgG x).1) (fg2 : Fin64 (tgG x).2)
    (hg : |val (tgG x).1 + val (tgG x).2 - Real.Gamma (1 + (val x - n))| ≤
      1 / 2 ^ 57 * Real.Gamma (1 + (val x - n)))
    (hg2 : |val (tgG x).2| ≤ 1 / 2 ^ 6) (hG : 1 / 2 ≤ Real.Gamma (1 + (val x - n)))
    (hg1 : |val (tgG x).1| ≤ 5) :
    Fin64 (tgMid nf x) ∧ |val (tgMid nf x) - Real.Gamma (val x)| ≤ ulp (Real.Gamma (val x)) := by
  obtain ⟨-, -, -, ⟨fh, vh⟩⟩ := tg_consts
  have hneg : decide (f64w wHalf64 < tgR x) = false := by
    rw [decide_eq_false_iff_not]; intro h
    have := (lt_iff fh fr).1 h
    rw [vh, vr] at this; have : (0 : ℝ) ≥ n := by exact_mod_cast hn0
    push_cast at *; linarith
  have hn8 : -8 ≤ n := by
    have h1 := (abs_le.1 hn).2
    have h2 := (abs_lt.1 hx).1
    have : (-9 : ℝ) < n := by linarith only [h1, h2]
    have : -9 < n := by exact_mod_cast this
    omega
  obtain ⟨hDg, hgh1, hgh2, hG6⟩ := tg_norm fg1 fg2 hg hg2 hG hg1
  set G := Real.Gamma (1 + (val x - n)) with hGd
  have hG0 : 0 ≤ G := by linarith only [hG]
  -- the start `(t, 0)`
  have z0 : Fin64 (f64w 0) ∧ val (f64w 0) = ((0 : ℚ) : ℝ) := of_decodes (by decide +kernel)
  push_cast at z0
  have hne : val x ≠ n := hpole n hn0
  have htl := t_lower fx hx0 hn hne
  have htu := (abs_le.1 hn)
  have hD0 : DDR (tgTt x) (f64w 0) (val x - n) 0 0 :=
    ⟨ft, z0.1, by rw [vt, z0.2]; simp, by rw [z0.2]; simp⟩
  have hfs : ∀ f ∈ (List.range 8).map fun k => tgFac false x (tgR x) k,
      Fin64 f ∧ 1 / 2 ≤ |val f| ∧ |val f| ≤ 9 := by
    intro f hf
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hf
    obtain ⟨a, -, b, c⟩ := tgFac_neg fx fr vr hn hx (List.mem_range.1 hk)
    exact ⟨a, b, c⟩
  have htb : |val x - n| ≤ 1 / 2 := hn
  have hch := ddChain_spec nf _ hD0 hfs le_rfl le_rfl
    (by simp only [List.length_map, List.length_range]; norm_num)
    (by simp only [List.length_map, List.length_range]; norm_num)
    (by simp only [List.length_map, List.length_range]; linarith only [htl])
    (by simp only [List.length_map, List.length_range]; linarith only [htb])
  simp only [List.length_map, List.length_range] at hch
  rw [prod_neg fx fr vr hn hn0 hx] at hch
  set P := ∏ k ∈ Finset.range (-n).toNat, (val x + k) with hP
  obtain ⟨hP1, hP2⟩ := prod_neg_bounds hn hn0 hn8
  set D := (val x - n) * P with hDd
  have hDa : |D| = |val x - n| * |P| := abs_mul _ _
  have hDl : 1 / 2 ^ 57 ≤ |D| := by
    rw [hDa]; have := mul_le_mul htl hP1 (by norm_num) (abs_nonneg _); linarith only [this]
  have hDu : |D| ≤ 2 ^ 26 := by
    rw [hDa]; have := mul_le_mul htb hP2 (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨hh1, hh2⟩ := ddr_h hch (by norm_num) (by norm_num)
  set p := ddChain nf (tgTt x, f64w 0) ((List.range 8).map fun k => tgFac false x (tgR x) k)
  obtain ⟨fp1, fp2, hpe, hpl⟩ := hch
  obtain ⟨fgh, fgl, hge, hgl⟩ := hDg
  have hgq0 : 1 / 2 ^ 59 ≤ |val ((tgG x).1 + (tgG x).2) / val p.1| := by
    rw [abs_div, le_div_iff₀ (by linarith only [hh1, hDl])]
    linarith only [hgh1, hh2, hDu]
  have hgq : |val ((tgG x).1 + (tgG x).2) / val p.1| ≤ 2 ^ 62 := by
    rw [abs_div, div_le_iff₀ (by linarith only [hh1, hDl])]
    linarith only [hgh2, hh1, hDl]
  obtain ⟨fq1, fq2, hq⟩ := tg_div nf fgh fgl fp1 fp2 (by linarith only [hgh1])
    (by linarith only [hgh2]) (by linarith only [hh1, hDl]) (by linarith only [hh2, hDu]) hgq0 hgq
    (by have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 45 by norm_num)
          (abs_nonneg (val ((tgG x).1 + (tgG x).2)))
        linarith only [hgl, this])
    (by have := mul_le_mul_of_nonneg_right (show (0 : ℝ) + 8 / 2 ^ 51 ≤ 1 / 2 ^ 45 by norm_num)
          (abs_nonneg (val p.1))
        linarith only [hpl, this])
  have hDne : D ≠ 0 := fun h => by rw [h, abs_zero] at hDl; linarith only [hDl]
  have hgam : Real.Gamma (val x) = G / D := by
    rw [hGd, gamma_neg hpole hn0, ← hP, ← hDd]; field_simp
  have hr := ratio_err hDne hge
    (by rw [zero_add] at hpe; have := mul_le_mul_of_nonneg_right
          (show (8 : ℝ) / 2 ^ 93 ≤ 1 / 2 ^ 80 by norm_num) (abs_nonneg D)
        linarith only [hpe, this]) hq
  rw [← hgam] at hr
  have hGx : |Real.Gamma (val x)| ≤ 2 ^ 100 := by
    rw [hgam, abs_div, abs_of_nonneg hG0, div_le_iff₀ (by linarith only [hDl])]
    linarith only [hG6, hDl]
  unfold tgMid
  simp only [hneg, Bool.false_eq_true, ite_false]
  exact tg_last fq1 fq2 (hr.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) hGx

end Mathri.Tgamma
