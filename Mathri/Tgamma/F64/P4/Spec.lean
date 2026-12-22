/-
`mathri_tgamma_p4`: the binary64 `tgamma` whose middle path (`2^-56 ≤ |x| < 8.5`) is the cell of
`tgamma_p0` rounded to a double (`tgMidD`), with the chain of factors and the quotient in plain
doubles. Each rounding costs `2^-53`: the cell `4`, the up to eight factors `8`, the quotient `1`
(`tgMidD_spec`), so within `2^4` ulp. The other paths are those of `tgamma_p0`.
-/
module

public import Mathri.Tgamma.F64.P4.Fn
public import Mathri.Tgamma.F64.P0.Spec
import Mathri.Tgamma.F64.MidPos
import Mathri.Tgamma.F64.MidNeg
import Mathri.Tgamma.F64.MidRed
import Mathri.Tgamma.F64.MidSlots

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (L64Words L64Inst)
open Mathri.Exp2 (E64Words E64Inst)

set_option exponentiation.threshold 2000

/-- **A product in doubles**: `h·f` within `ε + 2^-53 + 2^-92` of `V·f`, relative. -/
theorem tg_mulStep {h f : Binary64} {V ε : ℝ} (fh : Fin64 h) (ff : Fin64 f)
    (hh : |val h - V| ≤ ε * |V|) (hε : ε ≤ 1 / 2 ^ 40)
    (hV0 : 1 / 2 ^ 66 ≤ |V * val f|) (hV : |V * val f| ≤ 2 ^ 40) :
    Fin64 (h * f) ∧ |val (h * f) - V * val f| ≤ (ε + 1 / 2 ^ 53 + 1 / 2 ^ 92) * |V * val f| := by
  have hz : |val h * val f - V * val f| ≤ ε * |V * val f| := by
    have e : val h * val f - V * val f = (val h - V) * val f := by ring
    rw [e, abs_mul]
    calc |val h - V| * |val f| ≤ ε * |V| * |val f| :=
          mul_le_mul_of_nonneg_right hh (abs_nonneg _)
      _ = ε * |V * val f| := by rw [abs_mul]; ring
  have hεV : ε * |V * val f| ≤ 1 := by
    have := mul_le_mul hε hV (abs_nonneg _) (by norm_num)
    linarith only [this]
  have hzb : |val h * val f| ≤ 2 ^ (1023 : ℤ) := by
    have h1 := abs_sub_abs_le_abs_sub (val h * val f) (V * val f)
    have : (2 : ℝ) ^ 40 + 1 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [h1, hz, hεV, hV, this]
  have fm := mul_fin fh ff hzb
  refine ⟨fm, ?_⟩
  have hr := rerr (val h * val f)
  rw [← mul_val fm] at hr
  have hza : |val h * val f| ≤ |V * val f| + ε * |V * val f| := by
    have h1 := abs_sub_abs_le_abs_sub (val h * val f) (V * val f)
    linarith only [h1, hz]
  have h2 : 1 / 2 ^ 53 * (ε * |V * val f|) ≤ 1 / 2 ^ 93 * |V * val f| := by
    have := mul_le_mul_of_nonneg_right hε (abs_nonneg (V * val f))
    have h3 := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h4 : 1 / 2 ^ 53 * (1 / 2 ^ 40 * |V * val f|) = 1 / 2 ^ 93 * |V * val f| := by ring
    linarith only [h3, h4]
  have h5 : 1 / 2 ^ 1000 ≤ 1 / 2 ^ 93 * |V * val f| := by
    have := mul_le_mul_of_nonneg_left hV0 (show (0 : ℝ) ≤ 1 / 2 ^ 93 by norm_num)
    have h6 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 93 * (1 / 2 ^ 66) := by norm_num
    linarith only [this, h6]
  have h7 : 1 / 2 ^ 53 * |val h * val f| ≤ 1 / 2 ^ 53 * |V * val f| + 1 / 2 ^ 93 * |V * val f| := by
    have := mul_le_mul_of_nonneg_left hza (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [this, h2]
  have h8 : 1 / 2 ^ 92 * |V * val f| = 1 / 2 ^ 93 * |V * val f| + 1 / 2 ^ 93 * |V * val f| := by ring
  have h9 := abs_sub_le (val (h * f)) (val h * val f) (V * val f)
  rw [show (ε + 1 / 2 ^ 53 + 1 / 2 ^ 92) * |V * val f| =
    ε * |V * val f| + 1 / 2 ^ 53 * |V * val f| + 1 / 2 ^ 92 * |V * val f| by ring]
  linarith only [h9, hr, hz, h7, h5, h8]

/-- Each of `n` more steps adds `2^-53 + 2^-92` to the relative error. -/
theorem dChain_spec : ∀ (fs : List Binary64) {h : Binary64} {V ε : ℝ}, Fin64 h →
    |val h - V| ≤ ε * |V| → 0 ≤ ε → (∀ f ∈ fs, Fin64 f ∧ 1 / 2 ≤ |val f| ∧ |val f| ≤ 9) →
    ε + fs.length * (1 / 2 ^ 53 + 1 / 2 ^ 92) ≤ 1 / 2 ^ 40 →
    1 / 2 ^ 66 ≤ |V| * (1 / 2) ^ fs.length → |V| * 9 ^ fs.length ≤ 2 ^ 40 →
    Fin64 (dChain h fs) ∧ |val (dChain h fs) - V * (fs.map val).prod| ≤
      (ε + fs.length * (1 / 2 ^ 53 + 1 / 2 ^ 92)) * |V * (fs.map val).prod|
  | [], h, V, ε, fh, hh, _, _, _, _, _ => by simpa [dChain] using ⟨fh, hh⟩
  | f :: fs, h, V, ε, fh, hh, hε0, hf, hε, hV0, hV => by
    obtain ⟨ff, hf0, hf9⟩ := hf f (by simp)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hε hV0 hV
    have hpow : (0 : ℝ) < (1 / 2) ^ fs.length := by positivity
    have hpow9 : (1 : ℝ) ≤ 9 ^ fs.length := one_le_pow₀ (by norm_num)
    have hfl : (0 : ℝ) ≤ fs.length := Nat.cast_nonneg _
    have hVa := abs_nonneg V
    have hc : (0 : ℝ) < 1 / 2 ^ 53 + 1 / 2 ^ 92 := by positivity
    have hVf0 : 1 / 2 ^ 66 ≤ |V * val f| * (1 / 2) ^ fs.length := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left hf0 (mul_nonneg hVa hpow.le)
      have e : |V| * (1 / 2) ^ (fs.length + 1) = |V| * (1 / 2) ^ fs.length * (1 / 2) := by
        rw [pow_succ]; ring
      linarith only [hV0, e, this]
    have hVf1 : |V * val f| * 9 ^ fs.length ≤ 2 ^ 40 := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left hf9 (mul_nonneg hVa (by positivity : (0 : ℝ) ≤ 9 ^ fs.length))
      have e : |V| * 9 ^ (fs.length + 1) = |V| * 9 ^ fs.length * 9 := by rw [pow_succ]; ring
      linarith only [hV, e, this]
    have hVf00 : 1 / 2 ^ 66 ≤ |V * val f| := by
      have : |V * val f| * (1 / 2) ^ fs.length ≤ |V * val f| := by
        have : (1 / 2 : ℝ) ^ fs.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact mul_le_of_le_one_right (abs_nonneg _) this
      linarith only [hVf0, this]
    have hVf11 : |V * val f| ≤ 2 ^ 40 := by
      have : |V * val f| ≤ |V * val f| * 9 ^ fs.length := le_mul_of_one_le_right (abs_nonneg _) hpow9
      linarith only [hVf1, this]
    obtain ⟨fm, hm⟩ := tg_mulStep fh ff hh (by nlinarith only [hε, hfl, hc]) hVf00 hVf11
    have ih := dChain_spec fs fm hm (by positivity) (fun g hg => hf g (by simp [hg]))
      (by nlinarith only [hε, hfl, hc]) hVf0 hVf1
    simp only [dChain, List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have e1 : V * (val f * (fs.map val).prod) = V * val f * (fs.map val).prod := by ring
    have e2 : ε + 1 / 2 ^ 53 + 1 / 2 ^ 92 + fs.length * (1 / 2 ^ 53 + 1 / 2 ^ 92) =
        ε + (fs.length + 1) * (1 / 2 ^ 53 + 1 / 2 ^ 92) := by ring
    rw [e1, ← e2]
    exact ih

/-- **The normalised cell** in a double: `RN(g₁ + g₂)` within `2^-51·G` of `G`. -/
theorem tg_cell_hi {s l : Binary64} {G : ℝ} (fs : Fin64 s) (fl : Fin64 l)
    (hsl : |val s + val l - G| ≤ 1 / 2 ^ 57 * G) (hl : |val l| ≤ 1 / 2 ^ 6) (hG : 1 / 2 ≤ G)
    (hs : |val s| ≤ 5) :
    Fin64 (s + l) ∧ |val (s + l) - G| ≤ 1 / 2 ^ 51 * |G| ∧ 3 / 8 ≤ |val (s + l)| ∧
      |val (s + l)| ≤ 6 ∧ G ≤ 6 := by
  obtain ⟨⟨fh, fe, he, hle⟩, h1, h2, h3⟩ := tg_norm fs fl hsl hl hG hs
  have hG0 : 0 ≤ G := by linarith only [hG]
  rw [abs_of_nonneg hG0] at he ⊢
  refine ⟨fh, ?_, h1, h2, h3⟩
  have e := abs_sub_le (val (s + l)) (val (s + l) + val ((s - (s + l)) + l)) G
  have e2 : |val (s + l) - (val (s + l) + val ((s - (s + l)) + l))| = |val ((s - (s + l)) + l)| := by
    rw [← abs_neg]; congr 1; ring
  have h4 := abs_sub_abs_le_abs_sub (val (s + l)) G
  have h5 : |val (s + l) + val ((s - (s + l)) + l) - G| ≤ 1 / 2 ^ 57 * G := he
  rw [abs_of_nonneg hG0] at h4
  linarith only [e, e2, hle, h4, h5, hG]

/-- A quotient of approximations, in doubles. -/
theorem ratio_err2 {N' D' G D Q : ℝ} (hD : D ≠ 0) (hN : |N' - G| ≤ 1 / 2 ^ 51 * |G|)
    (hD' : |D' - D| ≤ 17 / 2 / 2 ^ 53 * |D|) (hQ : |Q - N' / D'| ≤ 1 / 2 ^ 53 * |N' / D'| + 1 / 2 ^ 1000)
    (hT : 1 / 2 ^ 100 ≤ |G / D|) : |Q - G / D| ≤ 16 / 2 ^ 53 * |G / D| := by
  have hD0 : 0 < |D| := abs_pos.2 hD
  have hD1 : (1 - 17 / 2 / 2 ^ 53) * |D| ≤ |D'| := by
    have := abs_sub_abs_le_abs_sub D D'
    rw [abs_sub_comm] at this; linarith only [this, hD']
  have hD'0 : 0 < |D'| := lt_of_lt_of_le (by positivity) hD1
  have hD'ne : D' ≠ 0 := abs_pos.1 hD'0
  have e : N' / D' - G / D = ((N' - G) * D - G * (D' - D)) / (D' * D) := by field_simp; ring
  have h1 : |N' / D' - G / D| ≤ 13 / 2 ^ 53 * |G / D| := by
    rw [e, abs_div, abs_mul, div_le_iff₀ (by positivity), abs_div]
    have a1 := abs_sub ((N' - G) * D) (G * (D' - D))
    rw [abs_mul, abs_mul] at a1
    have a2 : |N' - G| * |D| ≤ 1 / 2 ^ 51 * |G| * |D| := mul_le_mul_of_nonneg_right hN hD0.le
    have a3 : |G| * |D' - D| ≤ |G| * (17 / 2 / 2 ^ 53 * |D|) := mul_le_mul_of_nonneg_left hD' (abs_nonneg _)
    have a4 : 13 / 2 ^ 53 * (|G| / |D|) * (|D'| * |D|) = 13 / 2 ^ 53 * |G| * |D'| := by
      field_simp
    rw [a4]
    have a5 : 13 / 2 ^ 53 * |G| * ((1 - 17 / 2 / 2 ^ 53) * |D|) ≤ 13 / 2 ^ 53 * |G| * |D'| :=
      mul_le_mul_of_nonneg_left hD1 (by positivity)
    have a6 : 13 / 2 ^ 53 * |G| * ((1 - 17 / 2 / 2 ^ 53) * |D|) =
        13 / 2 ^ 53 * (1 - 17 / 2 / 2 ^ 53) * (|G| * |D|) := by ring
    have a7 : 1 / 2 ^ 51 * |G| * |D| + |G| * (17 / 2 / 2 ^ 53 * |D|) =
        (4 / 2 ^ 53 + 17 / 2 / 2 ^ 53) * (|G| * |D|) := by ring
    have a8 : (4 / 2 ^ 53 + 17 / 2 / 2 ^ 53 : ℝ) ≤ 13 / 2 ^ 53 * (1 - 17 / 2 / 2 ^ 53) := by norm_num
    have a9 := mul_le_mul_of_nonneg_right a8 (mul_nonneg (abs_nonneg G) hD0.le)
    linarith only [a1, a2, a3, a5, a6, a7, a9]
  have h2 : |N' / D'| ≤ 2 * |G / D| := by
    have := abs_le_of_sub h1
    have : (13 : ℝ) / 2 ^ 53 ≤ 1 := by norm_num
    nlinarith only [‹|N' / D'| ≤ |G / D| + 13 / 2 ^ 53 * |G / D|›, this, abs_nonneg (G / D)]
  have e2 : Q - G / D = (Q - N' / D') + (N' / D' - G / D) := by ring
  rw [e2]
  have := abs_add_le (Q - N' / D') (N' / D' - G / D)
  have h3 : 1 / 2 ^ 53 * |N' / D'| ≤ 2 / 2 ^ 53 * |G / D| := by
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [this]
  have h4 : 1 / 2 ^ 1000 ≤ 1 / 2 ^ 53 * |G / D| := by
    have := mul_le_mul_of_nonneg_left hT (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h6 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 * (1 / 2 ^ 100) := by norm_num
    linarith only [this, h6]
  linarith only [this, hQ, h1, h3, h4]

/-- The ulp bound: a relative error of `16·2^-53` is within `2^4` ulp. -/
theorem rel16_ulp {y V : ℝ} (h : |y - V| ≤ 16 / 2 ^ 53 * |V|) : |y - V| ≤ 2 ^ (4 : ℤ) * ulp V := by
  have := ulp_ge V
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  have h2 := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 16 by norm_num)
  rw [show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num]
  linarith only [h, h2]

/-- **The middle path in doubles for `n ≥ 1`.** -/
theorem tgMidD_pos {x : Binary64} (fx : Fin64 x) (hx : |val x| < 17 / 2) {n : ℤ}
    (hn : |val x - n| ≤ 1 / 2) (fr : Fin64 (tgR x)) (vr : val (tgR x) = n) (hn1 : 1 ≤ n)
    (fg1 : Fin64 (tgG x).1) (fg2 : Fin64 (tgG x).2)
    (hg : |val (tgG x).1 + val (tgG x).2 - Real.Gamma (1 + (val x - n))| ≤
      1 / 2 ^ 57 * Real.Gamma (1 + (val x - n)))
    (hg2 : |val (tgG x).2| ≤ 1 / 2 ^ 6) (hG : 1 / 2 ≤ Real.Gamma (1 + (val x - n)))
    (hg1 : |val (tgG x).1| ≤ 5) :
    Fin64 (tgMidD x) ∧ |val (tgMidD x) - Real.Gamma (val x)| ≤ 2 ^ (4 : ℤ) * ulp (Real.Gamma (val x)) := by
  obtain ⟨-, -, -, ⟨fh, vh⟩⟩ := tg_consts
  have hpos : decide (f64w wHalf64 < tgR x) = true := by
    rw [decide_eq_true_iff]; refine (lt_iff fh fr).2 ?_
    rw [vh, vr]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    push_cast; linarith only [this]
  obtain ⟨fgh, hge, -, -, hG6⟩ := tg_cell_hi fg1 fg2 hg hg2 hG hg1
  set G := Real.Gamma (1 + (val x - n))
  have hfs : ∀ f ∈ (List.range 8).map fun k => tgFac true x (tgR x) k,
      Fin64 f ∧ 1 / 2 ≤ |val f| ∧ |val f| ≤ 9 := by
    intro f hf
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hf
    obtain ⟨a, -, b, c⟩ := tgFac_pos fx fr vr hn hx (List.mem_range.1 hk)
    exact ⟨a, b, c⟩
  have hG0 : 0 ≤ G := by linarith only [hG]
  have hch := dChain_spec _ fgh hge (by norm_num) hfs
    (by simp only [List.length_map, List.length_range]; norm_num)
    (by simp only [List.length_map, List.length_range]; rw [abs_of_nonneg hG0]; linarith only [hG])
    (by simp only [List.length_map, List.length_range]; rw [abs_of_nonneg hG0]; linarith only [hG6])
  simp only [List.length_map, List.length_range] at hch
  rw [prod_pos fx fr vr hn hn1 hx, ← gamma_pos hn hn1] at hch
  obtain ⟨fp, he⟩ := hch
  unfold tgMidD
  simp only [hpos, ite_true]
  exact ⟨fp, rel16_ulp (he.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))⟩

/-- **The middle path in doubles for `n ≤ 0`**, off the integers. -/
theorem tgMidD_neg {x : Binary64} (fx : Fin64 x) (hx0 : 1 / 2 ^ 56 ≤ |val x|)
    (hx : |val x| < 17 / 2) (hpole : ∀ j : ℤ, j ≤ 0 → val x ≠ j) {n : ℤ}
    (hn : |val x - n| ≤ 1 / 2) (fr : Fin64 (tgR x)) (vr : val (tgR x) = n) (hn0 : n ≤ 0)
    (ft : Fin64 (tgTt x)) (vt : val (tgTt x) = val x - n)
    (fg1 : Fin64 (tgG x).1) (fg2 : Fin64 (tgG x).2)
    (hg : |val (tgG x).1 + val (tgG x).2 - Real.Gamma (1 + (val x - n))| ≤
      1 / 2 ^ 57 * Real.Gamma (1 + (val x - n)))
    (hg2 : |val (tgG x).2| ≤ 1 / 2 ^ 6) (hG : 1 / 2 ≤ Real.Gamma (1 + (val x - n)))
    (hg1 : |val (tgG x).1| ≤ 5) :
    Fin64 (tgMidD x) ∧ |val (tgMidD x) - Real.Gamma (val x)| ≤ 2 ^ (4 : ℤ) * ulp (Real.Gamma (val x)) := by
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
  obtain ⟨fgh, hge, hgh1, hgh2, hG6⟩ := tg_cell_hi fg1 fg2 hg hg2 hG hg1
  set G := Real.Gamma (1 + (val x - n)) with hGd
  have hG0 : 0 ≤ G := by linarith only [hG]
  have hne : val x ≠ n := hpole n hn0
  have htl := t_lower fx hx0 hn hne
  have hfs : ∀ f ∈ (List.range 8).map fun k => tgFac false x (tgR x) k,
      Fin64 f ∧ 1 / 2 ≤ |val f| ∧ |val f| ≤ 9 := by
    intro f hf
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hf
    obtain ⟨a, -, b, c⟩ := tgFac_neg fx fr vr hn hx (List.mem_range.1 hk)
    exact ⟨a, b, c⟩
  have hch := dChain_spec _ ft (V := val x - n) (ε := 0) (by rw [vt]; simp) le_rfl hfs
    (by simp only [List.length_map, List.length_range]; norm_num)
    (by simp only [List.length_map, List.length_range]; norm_num; linarith only [htl])
    (by simp only [List.length_map, List.length_range]; norm_num; linarith only [hn, (abs_le.1 hn).2, (abs_le.1 hn).1])
  simp only [List.length_map, List.length_range] at hch
  rw [prod_neg fx fr vr hn hn0 hx] at hch
  set P := ∏ k ∈ Finset.range (-n).toNat, (val x + k) with hP
  obtain ⟨hP1, hP2⟩ := prod_neg_bounds hn hn0 hn8
  set D := (val x - n) * P with hDd
  have hDa : |D| = |val x - n| * |P| := abs_mul _ _
  have hDl : 1 / 2 ^ 57 ≤ |D| := by
    rw [hDa]; have := mul_le_mul htl hP1 (by norm_num) (abs_nonneg _); linarith only [this]
  have hDu : |D| ≤ 2 ^ 26 := by
    rw [hDa]; have := mul_le_mul hn hP2 (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fp, hpe⟩ := hch
  set p := dChain (tgTt x) ((List.range 8).map fun k => tgFac false x (tgR x) k)
  have hpe' : |val p - D| ≤ 17 / 2 / 2 ^ 53 * |D| := by
    rw [zero_add] at hpe
    exact hpe.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  have hp58 : 1 / 2 ^ 58 ≤ |val p| := by
    have h1 := abs_sub_abs_le_abs_sub D (val p)
    rw [abs_sub_comm] at h1
    linarith only [h1, hpe', hDl]
  have hpne : val p ≠ 0 := fun h => by rw [h, abs_zero] at hp58; linarith only [hp58, (by positivity : (0 : ℝ) < 1 / 2 ^ 58)]
  have hpp : 0 < |val p| := lt_of_lt_of_le (by positivity) hp58
  have hq : |val ((tgG x).1 + (tgG x).2) / val p| ≤ 2 ^ 61 := by
    rw [abs_div, div_le_iff₀ hpp]
    have := mul_le_mul_of_nonneg_left hp58 (show (0 : ℝ) ≤ 2 ^ 61 by norm_num)
    have h5 : (2 : ℝ) ^ 61 * (1 / 2 ^ 58) = 8 := by norm_num
    linarith only [hgh2, this, h5]
  have fq : Fin64 (((tgG x).1 + (tgG x).2) / p) :=
    div_fin fgh fp hpne (hq.trans (by norm_num))
  have hQ := rerr (val ((tgG x).1 + (tgG x).2) / val p)
  rw [← div_val fp fq] at hQ
  have hDne : D ≠ 0 := fun h => by rw [h, abs_zero] at hDl; linarith only [hDl, (by positivity : (0 : ℝ) < 1 / 2 ^ 57)]
  have hgam : Real.Gamma (val x) = G / D := by
    rw [hGd, gamma_neg hpole hn0, ← hP, ← hDd]; field_simp
  have hT : 1 / 2 ^ 100 ≤ |G / D| := by
    rw [abs_div, abs_of_nonneg hG0, le_div_iff₀ (by linarith only [hDl])]
    have := mul_le_mul_of_nonneg_left hDu (show (0 : ℝ) ≤ 1 / 2 ^ 100 by norm_num)
    have h6 : (1 : ℝ) / 2 ^ 100 * 2 ^ 26 ≤ 1 / 2 := by norm_num
    linarith only [this, h6, hG]
  have hr := ratio_err2 hDne hge hpe' hQ hT
  rw [← hgam] at hr
  unfold tgMidD
  simp only [hneg, Bool.false_eq_true, ite_false]
  exact ⟨fq, rel16_ulp (hr.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))⟩

/-- **The middle path in doubles**: within `2^4` ulp. -/
theorem tgMidD_spec {x : Binary64} (fx : Fin64 x) (hx0 : 1 / 2 ^ 56 ≤ |val x|)
    (hx : |val x| < 17 / 2) (hpole : ∀ j : ℤ, j ≤ 0 → val x ≠ j) :
    Fin64 (tgMidD x) ∧ |val (tgMidD x) - Real.Gamma (val x)| ≤ 2 ^ (4 : ℤ) * ulp (Real.Gamma (val x)) := by
  obtain ⟨n, hn, fr, vr, ft, vt, g1, g2, g3, g4, g5, g6⟩ := tgRed_spec fx hx0 (hx.le.trans (by norm_num))
  rcases le_or_gt n 0 with h | h
  · exact tgMidD_neg fx hx0 hx hpole hn fr vr h ft vt g1 g2 g3 g4 g5 g6
  · exact tgMidD_pos fx hx hn fr vr h g1 g2 g3 g4 g5 g6

/-- **`tgamma_p4`**: within `2^4` ulp of `Γ(x)`, and the ends of ISO C Annex F. -/
theorem tgWD_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) :
    TgammaSpec64 (tgWm tgMidD nf L E) 4 :=
  tgWm_spec tgMidD 4 (by norm_num) (fun _ fx h0 h8 hni => tgMidD_spec fx h0 h8 hni) nf hL hE

end Mathri.Tgamma
