/-
The value `em ≈ e^z - 1` of the CellPoly kernel of `sinhf`, `coshf` and `tanhf` in any rounding
mode, from the scale `sc = S`, the table's product `tm = M·S` and the polynomial's value `q`:

    te = tm + sc,  tq = te·q,  em = (tm + (sc - 1)) + tq,  e = te + tq

With `T1 = S·(1 + M)` and `q` within `8·2^-52·Q + 2^-59` of a real `Q ∈ [0, 0.0109]`, and
`T1 ≥ 1.0106` (`k ≥ 1`), `em` is within `(15/2)·2^-52·E + 2^-59·(1 + 2^-40)·T1` of
`E = T1·(1 + Q) - 1` (`hcpEm_err`): `T1·Q ≤ 0.52·E`, so the error of `q` counts about half.
`e` is within `3·2^-52·T1·(1 + Q) + 2^-58·T1` of `T1·(1 + Q)` (`hcpE_err`).
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.Fn
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem two_eta : 2 * η = 1 / 2 ^ 1074 := by norm_num

private theorem two_u : 2 * u = 1 / 2 ^ 52 := by norm_num

/-- `|x·y - X·Y| ≤ |x|·|y - Y| + Y·|x - X|` for `Y ≥ 0`. -/
private theorem mul_dev (x y X Y : ℝ) (hY : 0 ≤ Y) :
    |x * y - X * Y| ≤ |x| * |y - Y| + Y * |x - X| := by
  rw [show x * y - X * Y = x * (y - Y) + Y * (x - X) by ring]
  refine (abs_add_le _ _).trans (le_of_eq ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg hY]

/-- The product `tq = te·q` and the sum `te = tm + sc`. -/
private theorem hcpTq_err (m : Mode) {tm sc q : Binary64} (htm : Fin64 tm) (hsc : Fin64 sc)
    (hq : Fin64 q) {S Mj Qt : ℝ} (hS : val sc = S) (hS1 : 1 ≤ S) (hS2 : S ≤ 2 ^ 130)
    (htmv : val tm = Mj * S) (hM0 : 0 ≤ Mj) (hM1 : Mj ≤ 1) (hQ0 : 0 ≤ Qt) (hQ1 : Qt ≤ 11 / 1000)
    (hqQ : |val q - Qt| ≤ 8 / 2 ^ 52 * Qt + 65 / 2 ^ 65) :
    Fin64 (add64M m tm sc) ∧ |val (add64M m tm sc) - S * (1 + Mj)| ≤ 1 / 2 ^ 52 * (S * (1 + Mj)) +
      1 / 2 ^ 1074 ∧
    Fin64 (mul64M m (add64M m tm sc) q) ∧
      |val (mul64M m (add64M m tm sc) q) - S * (1 + Mj) * Qt| ≤
        (10 / 2 ^ 52 + 1 / 2 ^ 90) * (S * (1 + Mj) * Qt) + (65 / 2 ^ 65 + 1 / 2 ^ 100) * (S * (1 + Mj))
          + 1 / 2 ^ 1070 := by
  set T1 := S * (1 + Mj) with hT1d
  have hT1 : 1 ≤ T1 := by rw [hT1d]; nlinarith only [hS1, hM0]
  have hT2 : T1 ≤ 2 ^ 131 := by rw [hT1d]; nlinarith only [hS2, hM1, hS1, hM0]
  have h131 : (2 : ℝ) ^ 131 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 131 = 2 ^ (131 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hsum : val tm + val sc = T1 := by rw [htmv, hS, hT1d]; ring
  have hT0 : (0 : ℝ) ≤ T1 := by linarith only [hT1]
  have hr : |val tm + val sc| ≤ 2 ^ (1023 : ℤ) := by
    rw [hsum, abs_of_nonneg hT0]; exact hT2.trans h131
  obtain ⟨fte, ete⟩ := addM_err m htm hsc hr
  rw [two_eta, two_u, hsum, abs_of_nonneg hT0] at ete
  refine ⟨fte, ete, ?_⟩
  set te := add64M m tm sc
  have hte : |val te| ≤ 2 * T1 := by
    have := abs_le.1 ete; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hT1]
  have hqa : |val q| ≤ 1 := by
    have := abs_le.1 hqQ; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hQ0, hQ1]
  have hp : |val te * val q| ≤ 2 ^ 132 := by
    rw [abs_mul]
    calc |val te| * |val q| ≤ 2 * T1 * 1 := mul_le_mul hte hqa (abs_nonneg _) (by linarith only [hT1])
      _ ≤ 2 ^ 132 := by linarith only [hT2]
  obtain ⟨ftq, etq⟩ := mulM_err m fte hq (hp.trans (by
    rw [show (2 : ℝ) ^ 132 = 2 ^ (132 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  rw [two_eta, two_u] at etq
  refine ⟨ftq, ?_⟩
  -- `|te·q - T1·Q| ≤ |te|·|q - Q| + Q·|te - T1|`
  have hd := mul_dev (val te) (val q) T1 Qt hQ0
  have hte' : |val te| ≤ T1 + (1 / 2 ^ 52 * T1 + 1 / 2 ^ 1074) := by
    have := abs_sub_abs_le_abs_sub (val te) T1
    rw [abs_of_nonneg (by linarith only [hT1] : (0 : ℝ) ≤ T1)] at this
    linarith only [this, ete]
  have h1 : |val te| * |val q - Qt| ≤
      (T1 + (1 / 2 ^ 52 * T1 + 1 / 2 ^ 1074)) * (8 / 2 ^ 52 * Qt + 65 / 2 ^ 65) :=
    mul_le_mul hte' hqQ (abs_nonneg _) (by linarith only [hT1])
  have h2 : Qt * |val te - T1| ≤ Qt * (1 / 2 ^ 52 * T1 + 1 / 2 ^ 1074) :=
    mul_le_mul_of_nonneg_left ete hQ0
  have hTQ : 0 ≤ T1 * Qt := mul_nonneg (by linarith only [hT1]) hQ0
  have hp2 : |val te * val q| ≤ T1 * Qt + |val te * val q - T1 * Qt| := by
    have := abs_sub_abs_le_abs_sub (val te * val q) (T1 * Qt)
    rw [abs_of_nonneg hTQ] at this
    linarith only [this]
  have h3 : |val (mul64M m te q) - T1 * Qt| ≤
      |val (mul64M m te q) - val te * val q| + |val te * val q - T1 * Qt| := by
    have := abs_sub_le (val (mul64M m te q)) (val te * val q) (T1 * Qt); exact this
  have h4 : 1 / 2 ^ 52 * |val te * val q| ≤
      1 / 2 ^ 52 * (T1 * Qt + |val te * val q - T1 * Qt|) :=
    mul_le_mul_of_nonneg_left hp2 (by norm_num)
  -- expand the products of `h1` and `h2`
  have e1 : (T1 + (1 / 2 ^ 52 * T1 + 1 / 2 ^ 1074)) * (8 / 2 ^ 52 * Qt + 65 / 2 ^ 65) =
      (8 / 2 ^ 52 + 8 / 2 ^ 104) * (T1 * Qt) + (65 / 2 ^ 65 + 65 / 2 ^ 117) * T1 +
      (8 / 2 ^ 1126 * Qt + 65 / 2 ^ 1139) := by ring
  have e2 : Qt * (1 / 2 ^ 52 * T1 + 1 / 2 ^ 1074) = 1 / 2 ^ 52 * (T1 * Qt) + Qt / 2 ^ 1074 := by
    ring
  rw [e1] at h1
  rw [e2] at h2
  have hsmall : 8 / 2 ^ 1126 * Qt + 65 / 2 ^ 1139 + Qt / 2 ^ 1074 ≤ 1 / 2 ^ 1072 := by
    linarith only [hQ1, hQ0]
  have hdev : |val te * val q - T1 * Qt| ≤ (9 / 2 ^ 52 + 8 / 2 ^ 104) * (T1 * Qt) +
      (65 / 2 ^ 65 + 65 / 2 ^ 117) * T1 + 1 / 2 ^ 1072 := by
    linarith only [hd, h1, h2, hsmall]
  have h5 : 1 / 2 ^ 52 * |val te * val q - T1 * Qt| ≤ 1 / 2 ^ 52 * ((9 / 2 ^ 52 + 8 / 2 ^ 104) *
      (T1 * Qt) + (65 / 2 ^ 65 + 65 / 2 ^ 117) * T1 + 1 / 2 ^ 1072) :=
    mul_le_mul_of_nonneg_left hdev (by norm_num)
  linarith only [h3, etq, h4, h5, hdev, hTQ, hT0]

/-- **`em` for `k ≥ 1`.** -/
theorem hcpEm_err (m : Mode) {tm sc q : Binary64} (htm : Fin64 tm) (hsc : Fin64 sc)
    (hq : Fin64 q) {S Mj Qt : ℝ} (hS : val sc = S) (hS1 : 1 ≤ S) (hS2 : S ≤ 2 ^ 130)
    (hsc1 : Fin64 (sub64M m sc (f64w wH1)) ∧
      |val (sub64M m sc (f64w wH1)) - (S - 1)| ≤ 1 / 2 ^ 52 * (S - 1))
    (htmv : val tm = Mj * S) (hM0 : 0 ≤ Mj) (hM1 : Mj ≤ 1) (hT1 : 10106 / 10000 ≤ S * (1 + Mj))
    (hQ0 : 0 ≤ Qt) (hQ1 : Qt ≤ 109 / 10000)
    (hqQ : |val q - Qt| ≤ 8 / 2 ^ 52 * Qt + 65 / 2 ^ 65) :
    Fin64 (add64M m (add64M m tm (sub64M m sc (f64w wH1))) (mul64M m (add64M m tm sc) q)) ∧
      |val (add64M m (add64M m tm (sub64M m sc (f64w wH1))) (mul64M m (add64M m tm sc) q)) -
          (S * (1 + Mj) * (1 + Qt) - 1)| ≤
        15 / 2 ^ 53 * (S * (1 + Mj) * (1 + Qt) - 1) + (65 / 2 ^ 65 + 1 / 2 ^ 80) * (S * (1 + Mj)) := by
  obtain ⟨-, -, ftq, etq⟩ := hcpTq_err m htm hsc hq hS hS1 hS2 htmv hM0 hM1 hQ0
    (by linarith only [hQ1]) hqQ
  set T1 := S * (1 + Mj) with hT1d
  set tq := mul64M m (add64M m tm sc) q
  have hT2 : T1 ≤ 2 ^ 131 := by rw [hT1d]; nlinarith only [hS2, hM1, hS1, hM0]
  have h131 : (2 : ℝ) ^ 133 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 133 = 2 ^ (133 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  -- `a = tm + (sc - 1) = T1 - 1`
  obtain ⟨fs1, vs1⟩ := hsc1
  have hS0 : 0 ≤ S - 1 := by linarith only [hS1]
  have hSM : S - 1 ≤ T1 - 1 := by rw [hT1d]; nlinarith only [hM0, hS1]
  have ha0 : 0 ≤ T1 - 1 := by linarith only [hT1]
  have hsub : |val (sub64M m sc (f64w wH1))| ≤ 2 ^ 132 := by
    have := abs_le.1 vs1; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hSM, hT2, hS0]
  have htm2 : |val tm| ≤ 2 ^ 131 := by
    rw [htmv, abs_of_nonneg (mul_nonneg hM0 (by linarith only [hS1]))]
    nlinarith only [hM1, hS2, hM0, hS1]
  have hr : |val tm + val (sub64M m sc (f64w wH1))| ≤ 2 ^ (1023 : ℤ) :=
    (abs_add_le _ _).trans (le_trans (by linarith only [hsub, htm2]) h131)
  obtain ⟨fa, ea0⟩ := addM_err m htm fs1 hr
  rw [two_eta, two_u] at ea0
  have hsum : val tm + (S - 1) = T1 - 1 := by rw [htmv, hT1d]; ring
  have ea : |val (add64M m tm (sub64M m sc (f64w wH1))) - (T1 - 1)| ≤
      (2 / 2 ^ 52 + 1 / 2 ^ 104) * (T1 - 1) + 1 / 2 ^ 1074 := by
    have h1 : |val (add64M m tm (sub64M m sc (f64w wH1))) - (T1 - 1)| ≤
        |val (add64M m tm (sub64M m sc (f64w wH1))) - (val tm + val (sub64M m sc (f64w wH1)))| +
          |val (sub64M m sc (f64w wH1)) - (S - 1)| := by
      rw [← hsum]
      rw [show val (add64M m tm (sub64M m sc (f64w wH1))) - (val tm + (S - 1)) =
        (val (add64M m tm (sub64M m sc (f64w wH1))) - (val tm + val (sub64M m sc (f64w wH1)))) +
          (val (sub64M m sc (f64w wH1)) - (S - 1)) by ring]
      exact abs_add_le _ _
    have h2 : |val tm + val (sub64M m sc (f64w wH1))| ≤ (T1 - 1) +
        |val (sub64M m sc (f64w wH1)) - (S - 1)| := by
      rw [← hsum]
      have := abs_add_le (val tm + (S - 1)) (val (sub64M m sc (f64w wH1)) - (S - 1))
      rw [show val tm + (S - 1) + (val (sub64M m sc (f64w wH1)) - (S - 1)) =
        val tm + val (sub64M m sc (f64w wH1)) by ring, hsum, abs_of_nonneg ha0] at this
      rw [hsum]; exact this
    have h3 : 1 / 2 ^ 52 * |val tm + val (sub64M m sc (f64w wH1))| ≤
        1 / 2 ^ 52 * ((T1 - 1) + 1 / 2 ^ 52 * (S - 1)) :=
      mul_le_mul_of_nonneg_left (h2.trans (by linarith only [vs1])) (by norm_num)
    have h4 : 1 / 2 ^ 52 * (S - 1) ≤ 1 / 2 ^ 52 * (T1 - 1) :=
      mul_le_mul_of_nonneg_left hSM (by norm_num)
    have h5 : 1 / 2 ^ 52 * (1 / 2 ^ 52 * (S - 1)) ≤ 1 / 2 ^ 104 * (T1 - 1) := by
      have := mul_le_mul_of_nonneg_left hSM (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 104)
      linarith only [this]
    linarith only [h1, ea0, h3, h4, h5, vs1]
  set ac := add64M m tm (sub64M m sc (f64w wH1))
  -- `T1·Q ≤ 0.52·E`
  have hTQ0 : 0 ≤ T1 * Qt := mul_nonneg (by linarith only [hT1]) hQ0
  have hTQ1 : T1 * Qt ≤ T1 * (109 / 10000) := mul_le_mul_of_nonneg_left hQ1 (by linarith only [hT1])
  have hE : T1 * (1 + Qt) - 1 = (T1 - 1) + T1 * Qt := by ring
  have hTQ : T1 * Qt ≤ 52 / 100 * (T1 * (1 + Qt) - 1) := by
    rw [hE]; linarith only [hTQ1, hT1]
  -- the last sum
  have hac : |val ac| ≤ 2 ^ 132 := by
    have := abs_le.1 ea; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hT2, ha0]
  have htqa : |val tq| ≤ 2 ^ 132 := by
    have := abs_le.1 etq; rw [abs_le]; constructor <;>
      nlinarith only [this.1, this.2, hT2, hTQ0, hTQ1, hT1]
  have hr2 : |val ac + val tq| ≤ 2 ^ (1023 : ℤ) :=
    (abs_add_le _ _).trans (le_trans (by linarith only [hac, htqa]) h131)
  obtain ⟨fem, eem⟩ := addM_err m fa ftq hr2
  rw [two_eta, two_u] at eem
  refine ⟨fem, ?_⟩
  set E := T1 * (1 + Qt) - 1
  have hD : |val ac + val tq - E| ≤ |val ac - (T1 - 1)| + |val tq - T1 * Qt| := by
    rw [show val ac + val tq - E = (val ac - (T1 - 1)) + (val tq - T1 * Qt) by
      rw [hE]; ring]
    exact abs_add_le _ _
  have hE0 : 0 ≤ E := by rw [hE]; linarith only [ha0, hTQ0]
  have hs : |val ac + val tq| ≤ E + |val ac + val tq - E| := by
    have := abs_sub_abs_le_abs_sub (val ac + val tq) E
    rw [abs_of_nonneg hE0] at this; linarith only [this]
  have h1 : |val (add64M m ac tq) - E| ≤ |val (add64M m ac tq) - (val ac + val tq)| +
      |val ac + val tq - E| := abs_sub_le _ _ _
  have h2 : 1 / 2 ^ 52 * |val ac + val tq| ≤ 1 / 2 ^ 52 * (E + |val ac + val tq - E|) :=
    mul_le_mul_of_nonneg_left hs (by norm_num)
  have hEa : 10106 / 10000 - 1 ≤ E := by rw [hE]; linarith only [hT1, hTQ0]
  have h3 : 1 / 2 ^ 52 * (|val ac - (T1 - 1)| + |val tq - T1 * Qt|) ≤
      1 / 2 ^ 52 * (((2 / 2 ^ 52 + 1 / 2 ^ 104) * (T1 - 1) + 1 / 2 ^ 1074) +
        ((10 / 2 ^ 52 + 1 / 2 ^ 90) * (T1 * Qt) + (65 / 2 ^ 65 + 1 / 2 ^ 100) * T1 +
          1 / 2 ^ 1070)) :=
    mul_le_mul_of_nonneg_left (add_le_add ea etq) (by norm_num)
  have h4 : 1 / 2 ^ 52 * |val ac + val tq - E| ≤
      1 / 2 ^ 52 * (|val ac - (T1 - 1)| + |val tq - T1 * Qt|) :=
    mul_le_mul_of_nonneg_left hD (by norm_num)
  have hT0 : 0 ≤ T1 := by linarith only [hT1]
  linarith only [h1, eem, h2, h3, h4, hD, ea, etq, hTQ, hE, hEa, hT0, hTQ0]

/-- **`e = te + tq`** (`cosh`), for every `k`. -/
theorem hcpE_err (m : Mode) {tm sc q : Binary64} (htm : Fin64 tm) (hsc : Fin64 sc)
    (hq : Fin64 q) {S Mj Qt : ℝ} (hS : val sc = S) (hS1 : 1 ≤ S) (hS2 : S ≤ 2 ^ 130)
    (htmv : val tm = Mj * S) (hM0 : 0 ≤ Mj) (hM1 : Mj ≤ 1)
    (hQ0 : 0 ≤ Qt) (hQ1 : Qt ≤ 11 / 1000)
    (hqQ : |val q - Qt| ≤ 8 / 2 ^ 52 * Qt + 65 / 2 ^ 65) :
    Fin64 (add64M m (add64M m tm sc) (mul64M m (add64M m tm sc) q)) ∧
      |val (add64M m (add64M m tm sc) (mul64M m (add64M m tm sc) q)) -
          S * (1 + Mj) * (1 + Qt)| ≤ 5 / 2 ^ 53 * (S * (1 + Mj) * (1 + Qt)) := by
  obtain ⟨fte, ete, ftq, etq⟩ := hcpTq_err m htm hsc hq hS hS1 hS2 htmv hM0 hM1 hQ0 hQ1 hqQ
  set T1 := S * (1 + Mj) with hT1d
  set te := add64M m tm sc
  set tq := mul64M m te q
  have hT1 : 1 ≤ T1 := by rw [hT1d]; nlinarith only [hS1, hM0]
  have hT2 : T1 ≤ 2 ^ 131 := by rw [hT1d]; nlinarith only [hS2, hM1, hS1, hM0]
  have h131 : (2 : ℝ) ^ 133 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 133 = 2 ^ (133 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hTQ0 : 0 ≤ T1 * Qt := mul_nonneg (by linarith only [hT1]) hQ0
  have hTQ1 : T1 * Qt ≤ T1 * (11 / 1000) := mul_le_mul_of_nonneg_left hQ1 (by linarith only [hT1])
  have htea : |val te| ≤ 2 ^ 132 := by
    have := abs_le.1 ete; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hT2, hT1]
  have htqa : |val tq| ≤ 2 ^ 132 := by
    have := abs_le.1 etq; rw [abs_le]; constructor <;>
      linarith only [this.1, this.2, hT2, hTQ0, hTQ1, hT1]
  have hr2 : |val te + val tq| ≤ 2 ^ (1023 : ℤ) :=
    (abs_add_le _ _).trans (le_trans (by linarith only [htea, htqa]) h131)
  obtain ⟨fe, ee⟩ := addM_err m fte ftq hr2
  rw [two_eta, two_u] at ee
  refine ⟨fe, ?_⟩
  set E := T1 * (1 + Qt)
  have hE : E = T1 + T1 * Qt := by ring
  have hD : |val te + val tq - E| ≤ |val te - T1| + |val tq - T1 * Qt| := by
    rw [show val te + val tq - E = (val te - T1) + (val tq - T1 * Qt) by rw [hE]; ring]
    exact abs_add_le _ _
  have hE0 : 0 ≤ E := by rw [hE]; linarith only [hT1, hTQ0]
  have hs : |val te + val tq| ≤ E + |val te + val tq - E| := by
    have := abs_sub_abs_le_abs_sub (val te + val tq) E
    rw [abs_of_nonneg hE0] at this; linarith only [this]
  have h1 : |val (add64M m te tq) - E| ≤ |val (add64M m te tq) - (val te + val tq)| +
      |val te + val tq - E| := abs_sub_le _ _ _
  have h2 : 1 / 2 ^ 52 * |val te + val tq| ≤ 1 / 2 ^ 52 * (E + |val te + val tq - E|) :=
    mul_le_mul_of_nonneg_left hs (by norm_num)
  have h4 : 1 / 2 ^ 52 * |val te + val tq - E| ≤
      1 / 2 ^ 52 * (|val te - T1| + |val tq - T1 * Qt|) :=
    mul_le_mul_of_nonneg_left hD (by norm_num)
  have h3 : 1 / 2 ^ 52 * (|val te - T1| + |val tq - T1 * Qt|) ≤
      1 / 2 ^ 52 * ((1 / 2 ^ 52 * T1 + 1 / 2 ^ 1074) + ((10 / 2 ^ 52 + 1 / 2 ^ 90) *
        (T1 * Qt) + (65 / 2 ^ 65 + 1 / 2 ^ 100) * T1 + 1 / 2 ^ 1070)) :=
    mul_le_mul_of_nonneg_left (add_le_add ete etq) (by norm_num)
  linarith only [h1, ee, h2, h3, h4, hD, ete, etq, hE, hT1, hTQ0, hTQ1]

end Mathri.Sinh
