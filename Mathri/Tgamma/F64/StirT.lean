/-
The corrections of Stirling's series in binary64 (`Mathri.Tgamma.stT`): `q = RN(4/y)`, `s = RN(q²)`,
`T = RN(q·P(s))` within `2^-56` of `stQ(4/y)/log 2` for `17/2 ≤ y ≤ 2^10` (`stT_spec`), by Horner's
scheme (`Mathri.Exp10m1.hornerM_err`), a Lipschitz bound of the polynomial (`hornerR_lip`) and the
coefficients' distance to `A_i/log 2` (`Mathri.Real.ln2_mem`).
-/
module

public import Mathri.Tgamma.F64.StirFn
public import Mathri.Tgamma.F64.StirReal
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp10m1 (hornerM hornerR hornerB hornerE hornerM_err hornerR_le hornerB_nonneg)

set_option exponentiation.threshold 2000

/-- The coefficients' values (`stWs`). -/
def stCs : List ℚ := [8663094464742397 / 288230376151711744,
  -1155079261965653 / 18446744073709551616, 2640181170207207 / 2361183241434822606848,
  -7920543510621621 / 151115727451828646838272, 2800192150219765 / 604462909807314587353088,
  -6378899260885245 / 9671406556917033397649408, 5331135055226091 / 38685626227668133590597632,
  -6144002486073187 / 154742504910672534362390528, 4668828503671615 / 309485009821345068724781056,
  -1130884859138109 / 154742504910672534362390528, 5442669249034223 / 1237940039285380274899124224]

private theorem stWs_dec : List.Forall₂ (fun w c => decodes w c = true) stWs stCs := by
  unfold stWs stCs
  repeat' constructor
  all_goals decide +kernel

/-- A Lipschitz constant of `hornerR` on `[-R, R]`. -/
def hornerD (R : ℚ) : List ℚ → ℚ
  | [] => 0
  | [_] => 0
  | _ :: d :: cs => hornerB R (d :: cs) + R * hornerD R (d :: cs)

theorem hornerR_lip {R : ℚ} (hR : 0 ≤ R) {a b : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    ∀ cs : List ℚ, |hornerR a cs - hornerR b cs| ≤ |a - b| * hornerD R cs
  | [] => by simp [hornerR, hornerD]
  | [c] => by simp [hornerR, hornerD]
  | c :: d :: cs => by
    have ih := hornerR_lip hR ha hb (d :: cs)
    have hB := hornerR_le hR ha (d :: cs)
    simp only [hornerR, hornerD]
    push_cast
    have e : (c : ℝ) + a * hornerR a (d :: cs) - (c + b * hornerR b (d :: cs)) =
        (a - b) * hornerR a (d :: cs) + b * (hornerR a (d :: cs) - hornerR b (d :: cs)) := by ring
    rw [e]
    have h1 : |(a - b) * hornerR a (d :: cs)| ≤ |a - b| * hornerB R (d :: cs) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)
    have h2 : |b * (hornerR a (d :: cs) - hornerR b (d :: cs))| ≤ R * (|a - b| * hornerD R (d :: cs)) := by
      rw [abs_mul]; exact mul_le_mul hb ih (abs_nonneg _) (by exact_mod_cast hR)
    have := abs_add_le ((a - b) * hornerR a (d :: cs)) (b * (hornerR a (d :: cs) - hornerR b (d :: cs)))
    nlinarith only [this, h1, h2]

/-- The coefficients times `log 2`'s lower bound, less `A_i`. -/
def stDs : List ℚ := List.zipWith (· - ·) (stCs.map (· * Mathri.Real.ln2Lo)) stA

private theorem stDs_eq (S : ℝ) :
    hornerR S stCs * (Mathri.Real.ln2Lo : ℝ) - hornerR S stA = hornerR S stDs := by
  simp only [stDs, stCs, stA, List.map_cons, List.map_nil, List.zipWith_cons_cons,
    List.zipWith_nil_left, hornerR, Mathri.Real.ln2Lo]
  push_cast
  ring

private theorem stDs_le : hornerB (1 / 4) stDs ≤ 1 / 2 ^ 59 := by
  unfold stDs stCs stA Mathri.Real.ln2Lo
  decide +kernel

private theorem stCs_B : hornerB (1 / 4) stCs ≤ 31 / 1000 ∧ hornerD (1 / 4) stCs ≤ 1 / 10000 ∧
    hornerE (1 / 4) stCs ≤ 1 / 2 ^ 56 ∧ 0 ≤ hornerD (1 / 4) stCs := by
  unfold stCs
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `stQ q = q·hornerR (q²) stA`. -/
theorem stQ_eq (q : ℝ) : stQ q = q * hornerR (q ^ 2) stA := by
  simp only [stQ, stA, Finset.sum_range_succ, Finset.sum_range_zero, hornerR, List.getD_cons_succ,
    List.getD_cons_zero]
  push_cast
  ring

/-- The polynomial on words is within `2^-58` of `Σ A_i S^i / log 2` for `0 ≤ S ≤ 1/4`. -/
private theorem coef_err {S : ℝ} (hS : |S| ≤ 1 / 4) :
    |hornerR S stCs - hornerR S stA / Real.log 2| ≤ 1 / 2 ^ 58 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  have hl0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : (Mathri.Real.ln2Lo : ℝ) = 235865763225513294137944142764154484399 / 2 ^ 128 := by
    unfold Mathri.Real.ln2Lo; push_cast; ring
  have hhi : (Mathri.Real.ln2Hi : ℝ) = 235865763225513294137944142764154484401 / 2 ^ 128 := by
    unfold Mathri.Real.ln2Hi; push_cast; ring
  rw [hlo] at l1; rw [hhi] at l2
  have hS' : |S| ≤ ((1 / 4 : ℚ) : ℝ) := by push_cast; exact hS
  have hB := hornerR_le (R := 1 / 4) (by norm_num) hS' stCs
  have hD := hornerR_le (R := 1 / 4) (by norm_num) hS' stDs
  obtain ⟨b1, -, -, -⟩ := stCs_B
  have hd := stDs_le
  have b1' : ((hornerB (1 / 4) stCs : ℚ) : ℝ) ≤ 31 / 1000 := by
    have := (Rat.cast_le (K := ℝ)).2 b1; push_cast at this; exact this
  have hd' : ((hornerB (1 / 4) stDs : ℚ) : ℝ) ≤ 1 / 2 ^ 59 := by
    have := (Rat.cast_le (K := ℝ)).2 hd; push_cast at this; exact this
  have e := stDs_eq S
  rw [hlo] at e
  have key : |hornerR S stCs * Real.log 2 - hornerR S stA| ≤ 1 / 2 ^ 59 + 31 / 1000 / 2 ^ 127 := by
    have e2 : hornerR S stCs * Real.log 2 - hornerR S stA = hornerR S stDs +
        hornerR S stCs * (Real.log 2 - 235865763225513294137944142764154484399 / 2 ^ 128) := by
      linear_combination e
    rw [e2]
    have h1 : |hornerR S stCs * (Real.log 2 - 235865763225513294137944142764154484399 / 2 ^ 128)| ≤
        31 / 1000 / 2 ^ 127 := by
      rw [abs_mul]
      have : |Real.log 2 - 235865763225513294137944142764154484399 / 2 ^ 128| ≤ 1 / 2 ^ 127 := by
        rw [abs_le]; constructor <;> linarith only [l1, l2]
      have := mul_le_mul (hB.trans b1') this (abs_nonneg _) (by norm_num)
      linarith only [this]
    have := abs_add_le (hornerR S stDs)
      (hornerR S stCs * (Real.log 2 - 235865763225513294137944142764154484399 / 2 ^ 128))
    linarith only [this, h1, hD, hd']
  have e3 : hornerR S stCs - hornerR S stA / Real.log 2 =
      (hornerR S stCs * Real.log 2 - hornerR S stA) / Real.log 2 := by field_simp
  rw [e3, abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
  have : 6931 / 10000 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith only [this]
  nlinarith only [key, this]

/-- `hornerR S stA` is about `1/48`. -/
private theorem stA_mem {S : ℝ} (hS : |S| ≤ 1 / 4) :
    1 / 48 - 1 / 80000 ≤ hornerR S stA ∧ hornerR S stA ≤ 1 / 48 + 1 / 80000 := by
  have hS' : |S| ≤ ((1 / 4 : ℚ) : ℝ) := by push_cast; exact hS
  have hB := hornerR_le (R := 1 / 4) (by norm_num) hS' stA.tail
  have hb : hornerB (1 / 4) stA.tail ≤ 1 / 20000 := by unfold stA; decide +kernel
  have hb' : ((hornerB (1 / 4) stA.tail : ℚ) : ℝ) ≤ 1 / 20000 := by
    have := (Rat.cast_le (K := ℝ)).2 hb; push_cast at this; exact this
  have e : hornerR S stA = 1 / 48 + S * hornerR S stA.tail := by
    simp only [stA, List.tail_cons, hornerR]; push_cast; ring
  have h := abs_le.1 (show |S * hornerR S stA.tail| ≤ 1 / 4 * (1 / 20000) by
    rw [abs_mul]; exact mul_le_mul hS (hB.trans hb') (abs_nonneg _) (by norm_num))
  rw [e]; constructor <;> linarith only [h.1, h.2]

/-- The last two steps in reals: `q·H` rounded. -/
private theorem last_real {Q q H P T l : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 2) (hl : 6931 / 10000 < l)
    (hq : |q - Q| ≤ 1 / 2 ^ 53 * Q + 1 / 2 ^ 200) (hH : |H - P / l| ≤ 11 / 8 / 2 ^ 56)
    (hP1 : 1 / 48 - 1 / 80000 ≤ P) (hP2 : P ≤ 1 / 48 + 1 / 80000)
    (hT : |T - q * H| ≤ 1 / 2 ^ 53 * |q * H| + 1 / 2 ^ 200) :
    |T - Q * P / l| ≤ 1 / 2 ^ 56 ∧ |q * H| ≤ 1 / 60 := by
  have hl0 : 0 < l := by linarith only [hl]
  have hPl : 0 ≤ P / l ∧ P / l ≤ 1 / 33 := by
    constructor
    · exact div_nonneg (by linarith only [hP1]) hl0.le
    · rw [div_le_iff₀ hl0]; linarith only [hP2, hl]
  have hH' := abs_le.1 hH
  have hHb : |H| ≤ 1 / 32 := by rw [abs_le]; constructor <;> linarith only [hH'.1, hH'.2, hPl.1, hPl.2]
  have hq' := abs_le.1 hq
  have hqb : |q| ≤ 1 / 2 + 1 / 2 ^ 50 := by
    rw [abs_le]; constructor <;> nlinarith only [hq'.1, hq'.2, hQ0, hQ]
  have hqH : |q * H| ≤ 1 / 60 := by
    rw [abs_mul]
    have := mul_le_mul hqb hHb (abs_nonneg _) (by norm_num)
    linarith only [this]
  refine ⟨?_, hqH⟩
  have e : T - Q * P / l = (T - q * H) + (q - Q) * H + Q * (H - P / l) := by ring
  rw [e]
  have h1 : |(q - Q) * H| ≤ (1 / 2 ^ 53 * (1 / 2) + 1 / 2 ^ 200) * (1 / 32) := by
    rw [abs_mul]
    refine mul_le_mul (hq.trans ?_) hHb (abs_nonneg _) (by positivity)
    nlinarith only [hQ]
  have h2 : |Q * (H - P / l)| ≤ 1 / 2 * (11 / 8 / 2 ^ 56) := by
    rw [abs_mul, abs_of_nonneg hQ0]; exact mul_le_mul hQ hH (abs_nonneg _) (by norm_num)
  have h3 := abs_add_le ((T - q * H) + (q - Q) * H) (Q * (H - P / l))
  have h4 := abs_add_le (T - q * H) ((q - Q) * H)
  have h5 : 1 / 2 ^ 53 * |q * H| ≤ 1 / 2 ^ 53 * (1 / 60) :=
    mul_le_mul_of_nonneg_left hqH (by norm_num)
  linarith only [h1, h2, h3, h4, h5, hT]

/-- **The corrections**: within `2^-56` of `stQ(4/y)/log 2`, and `0 ≤ T ≤ 1/64`. -/
theorem stT_spec {y : Binary64} (fy : Fin64 y) (h1 : 17 / 2 ≤ val y) (h2 : val y ≤ 2 ^ 10) :
    Fin64 (stT y) ∧ |val (stT y) - stQ (4 / val y) / Real.log 2| ≤ 1 / 2 ^ 56 ∧
      0 ≤ val (stT y) ∧ val (stT y) ≤ 1 / 64 := by
  have hη := η_le
  have hy0 : 0 < val y := by linarith only [h1]
  set Q := 4 / val y with hQd
  have hQ0 : 0 < Q := by positivity
  have hQ1 : Q ≤ 8 / 17 := by
    rw [hQd, div_le_iff₀ hy0]; linarith only [h1]
  obtain ⟨f4, v4⟩ := of_decodes (w := wFour) (q := 4) (by decide +kernel)
  push_cast at v4
  unfold stT
  dsimp only
  obtain ⟨fq, eq, -⟩ := rn_div (A := 4) f4 fy (by rw [v4]; norm_num) (by linarith only [h1])
    (by norm_num)
  rw [v4, ← hQd, abs_of_pos hQ0, u_val] at eq
  replace eq : |val (f64w wFour / y) - Q| ≤ 1 / 2 ^ 53 * Q + 1 / 2 ^ 200 :=
    eq.trans (by linarith only [hη])
  set q := f64w wFour / y with hqd
  have hQlo : 1 / 256 ≤ Q := by
    rw [hQd, le_div_iff₀ hy0]; linarith only [h2]
  have eq' := abs_le.1 eq
  have hq0 : 0 ≤ val q := by nlinarith only [eq'.1, hQlo]
  have hq1 : val q ≤ 1 / 2 := by nlinarith only [eq'.2, hQ1]
  obtain ⟨fs, es, -⟩ := rn_mul (A := 1 / 2) (B := 1 / 2) fq fq (by rw [abs_of_nonneg hq0]; exact hq1)
    (by rw [abs_of_nonneg hq0]; exact hq1) (by norm_num)
  rw [u_val] at es
  set s := q * q with hsd
  have hqq : val q * val q ≤ 1 / 4 := by nlinarith only [hq0, hq1]
  have es' := abs_le.1 es
  have hsb : |val s| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hq0] at es'
    have : val q * val q ≤ 2215 / 10000 := by nlinarith only [hq0, eq'.2, hQ1]
    rw [abs_le]; constructor <;> nlinarith only [es'.1, es'.2, hq0, this, hη]
  have hsQ : |val s - Q ^ 2| ≤ 1 / 2 ^ 49 := by
    have e : val s - Q ^ 2 = (val s - val q * val q) + (val q - Q) * (val q + Q) := by ring
    rw [e]
    have h3 : |(val q - Q) * (val q + Q)| ≤ (1 / 2 ^ 53 * Q + 1 / 2 ^ 200) * 1 := by
      rw [abs_mul]
      exact mul_le_mul eq (by rw [abs_le]; constructor <;> linarith only [hq0, hq1, hQ0, hQ1])
        (abs_nonneg _) (by positivity)
    have h4 := abs_add_le (val s - val q * val q) ((val q - Q) * (val q + Q))
    have h5 : |val q * val q| ≤ 1 / 4 := by rw [abs_of_nonneg (by positivity)]; exact hqq
    nlinarith only [h3, h4, es, h5, hQ1, hη]
  have hQ2 : |Q ^ 2| ≤ 1 / 4 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith only [hQ0, hQ1]
  -- Horner
  obtain ⟨fH, eH⟩ := hornerM_err .nearest (R := 1 / 4) (by norm_num) (by norm_num) fs
    (by push_cast; exact hsb) stWs_dec (by unfold stCs; decide +kernel) (by simp [stCs])
  set H := hornerM .nearest s stWs with hHd
  obtain ⟨-, hDb, hEb, hD0⟩ := stCs_B
  have hEb' : ((hornerE (1 / 4) stCs : ℚ) : ℝ) ≤ 1 / 2 ^ 56 := by
    have := (Rat.cast_le (K := ℝ)).2 hEb; push_cast at this; exact this
  have hDb' : ((hornerD (1 / 4) stCs : ℚ) : ℝ) ≤ 1 / 10000 := by
    have := (Rat.cast_le (K := ℝ)).2 hDb; push_cast at this; exact this
  have hlip := hornerR_lip (R := 1 / 4) (by norm_num) (by push_cast; exact hsb)
    (by push_cast; exact hQ2) stCs
  have hco := coef_err hQ2
  have hHP : |val H - hornerR (Q ^ 2) stA / Real.log 2| ≤ 11 / 8 / 2 ^ 56 := by
    have h3 : |val s - Q ^ 2| * ((hornerD (1 / 4) stCs : ℚ) : ℝ) ≤ 1 / 2 ^ 49 * (1 / 10000) :=
      mul_le_mul hsQ hDb' (by exact_mod_cast hD0) (by norm_num)
    have e : val H - hornerR (Q ^ 2) stA / Real.log 2 = (val H - hornerR (val s) stCs) +
        (hornerR (val s) stCs - hornerR (Q ^ 2) stCs) +
        (hornerR (Q ^ 2) stCs - hornerR (Q ^ 2) stA / Real.log 2) := by ring
    rw [e]
    have h4 := abs_add_le ((val H - hornerR (val s) stCs) +
        (hornerR (val s) stCs - hornerR (Q ^ 2) stCs))
      (hornerR (Q ^ 2) stCs - hornerR (Q ^ 2) stA / Real.log 2)
    have h5 := abs_add_le (val H - hornerR (val s) stCs) (hornerR (val s) stCs - hornerR (Q ^ 2) stCs)
    linarith only [h3, h4, h5, eH, hEb', hlip, hco]
  obtain ⟨p1, p2⟩ := stA_mem hQ2
  have hl : 6931 / 10000 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith only [this]
  -- the last product
  have hl0 : 0 < Real.log 2 := by linarith only [hl]
  have hPl0 : 0 ≤ hornerR (Q ^ 2) stA / Real.log 2 := div_nonneg (by linarith only [p1]) hl0.le
  have hPl1 : hornerR (Q ^ 2) stA / Real.log 2 ≤ 1 / 33 := by
    rw [div_le_iff₀ hl0]; linarith only [p2, hl]
  obtain ⟨fT, eT, -⟩ := rn_mul (A := 1 / 2 + 1) (B := 1) fq fH
    (by rw [abs_of_nonneg hq0]; linarith only [hq1])
    (by have := abs_le.1 hHP; rw [abs_le]; constructor <;>
          linarith only [this.1, this.2, hPl0, hPl1]) (by norm_num)
  rw [u_val] at eT
  obtain ⟨hT, -⟩ := last_real (T := val (q * H)) hQ0.le (by linarith only [hQ1]) hl eq hHP p1 p2
    (by linarith only [eT, hη])
  rw [stQ_eq]
  refine ⟨fT, hT, ?_, ?_⟩
  · have hT' := abs_le.1 hT
    have : 0 ≤ Q * hornerR (Q ^ 2) stA / Real.log 2 - 1 / 2 ^ 56 := by
      have hlt : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith only [this]
      have : 1 / 40 ≤ hornerR (Q ^ 2) stA / Real.log 2 := by
        rw [le_div_iff₀ hl0]; linarith only [p1, hlt]
      rw [mul_div_assoc]
      nlinarith only [this, hQlo]
    linarith only [hT'.1, this]
  · have hT' := abs_le.1 hT
    have : Q * hornerR (Q ^ 2) stA / Real.log 2 ≤ 1 / 64 - 1 / 2 ^ 56 := by
      rw [mul_div_assoc]
      have hl0 : 0 < Real.log 2 := by linarith only [hl]
      have : hornerR (Q ^ 2) stA / Real.log 2 ≤ 1 / 33 := by
        rw [div_le_iff₀ hl0]; linarith only [p2, hl]
      nlinarith only [this, hQ0, hQ1]
    linarith only [hT'.2, this]

end Mathri.Tgamma
