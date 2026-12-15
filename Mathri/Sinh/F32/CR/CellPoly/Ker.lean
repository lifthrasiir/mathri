/-
The value `em ≈ e^z - 1` (sinh, tanh) and `e ≈ e^z` (cosh) of the CellPoly kernel of `sinhf`,
`coshf` and `tanhf` in any rounding mode, against the exact ones, for `z = s·a`, `a ≥ 2^-12`
(`hcpEmMain`: within `10·2^-52·(e^z - 1)`; `hcpEMain`: within `4·2^-52·e^z`).

The reduction (`hcpRed_real`) gives `k` and `w` with `e^z = 2^⌊k/64⌋·2^(j/64)·2^w`,
`j = k mod 64`; the polynomial `q` approximates `Q = 2^w - 1` (`hcpQ_err`), the table `1 + M[j]`
approximates `2^(j/64)` (`hcpTab_spec`), and `hcpEm_err`, `hcpE_err` carry the errors through
`te`, `tq` and `em`. At `k = 0` the table and the scale are exact and `em = q`.
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.RedReal
public import Mathri.Sinh.F32.CR.CellPoly.Q
public import Mathri.Sinh.F32.CR.CellPoly.Tab
public import Mathri.Sinh.F32.CR.CellPoly.Em
public import Mathri.Sinh.F32.CR.CellPoly.Finish
import Mathri.F64.Mode
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- A grid point times `2^k`, `k ≥ 0`, is a grid point. -/
private theorem onGrid_mul_pow {v : ℝ} (hv : OnGrid v) (k : ℕ) : OnGrid (v * 2 ^ k) := by
  obtain ⟨m, e, rfl, hm, he⟩ := hv
  refine ⟨m, e + k, ?_, hm, by omega⟩
  rw [zpow_add₀ (by norm_num), zpow_natCast]; ring

private theorem h1023 : (2 : ℝ) ^ 140 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 140 = 2 ^ (140 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- The values the kernel reads at `k = K`: the scale, the table's product, `sc - 1`. -/
private theorem hcpParts (m : Mode) {W : HCPWords} (hT : hcpTabOK W.M = true) {K : ℕ}
    (hK : K < 8320) :
    Fin64 (hcpScale (BitVec.ofNat 64 K)) ∧ val (hcpScale (BitVec.ofNat 64 K)) = 2 ^ (K / 64) ∧
      Fin64 (mul64M m (hcpTab W (BitVec.ofNat 64 K)) (hcpScale (BitVec.ofNat 64 K))) ∧
      val (mul64M m (hcpTab W (BitVec.ofNat 64 K)) (hcpScale (BitVec.ofNat 64 K))) =
        val (hcpTabV W.M (K % 64)) * 2 ^ (K / 64) ∧
      0 ≤ val (hcpTabV W.M (K % 64)) ∧ val (hcpTabV W.M (K % 64)) < 1 ∧
      (K % 64 = 0 → val (hcpTabV W.M (K % 64)) = 0) ∧
      |1 + val (hcpTabV W.M (K % 64)) - (2 : ℝ) ^ (((K % 64 : ℕ) : ℝ) / 64)| ≤
        val (hcpTabV W.M (K % 64)) / 2 ^ 53 ∧
      |1 + val (hcpTabV W.M (K % 64)) - (2 : ℝ) ^ (((K % 64 : ℕ) : ℝ) / 64)| ≤ 1 / 2 ^ 54 ∧
      Fin64 (sub64M m (hcpScale (BitVec.ofNat 64 K)) (f64w wH1)) ∧
      |val (sub64M m (hcpScale (BitVec.ofNat 64 K)) (f64w wH1)) - (2 ^ (K / 64) - 1)| ≤
        1 / 2 ^ 52 * (2 ^ (K / 64) - 1) := by
  obtain ⟨fsc, vsc⟩ := hcpScale_spec hK
  obtain ⟨hlen, htab⟩ := hcpTab_spec hT
  obtain ⟨fM, hM0, hM1, hMz, hMr, hMa⟩ := htab (K % 64) (by omega)
  rw [hcpTab_eq W hlen K (by omega)]
  have hS1 : (1 : ℝ) ≤ 2 ^ (K / 64) := one_le_pow₀ (by norm_num)
  have hS2 : (2 : ℝ) ^ (K / 64) ≤ 2 ^ 130 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp : |val (hcpTabV W.M (K % 64)) * val (hcpScale (BitVec.ofNat 64 K))| ≤ 2 ^ (1023 : ℤ) := by
    rw [vsc, abs_of_nonneg (mul_nonneg hM0 (by positivity))]
    refine le_trans ?_ h1023
    nlinarith only [hM1, hM0, hS2, hS1]
  obtain ⟨ftm, vtm⟩ := mulM_exact m fM fsc hp (by
    rw [vsc]; exact onGrid_mul_pow (onGrid_val fM) _)
  rw [vsc] at vtm
  obtain ⟨f1, v1⟩ := hcpW1
  have hsub : |val (hcpScale (BitVec.ofNat 64 K)) - val (f64w wH1)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vsc, v1, abs_of_nonneg (by linarith only [hS1])]
    exact le_trans (by linarith only [hS2]) h1023
  obtain ⟨fs, vs⟩ := subM_spec m fsc f1 hsub
  refine ⟨fsc, vsc, ftm, vtm, hM0, hM1, hMz, hMr, hMa, fs, ?_⟩
  rw [vs, vsc, v1]
  rcases eq_or_lt_of_le hS1 with h | h
  · rw [← h, sub_self, roundAtM_of_onGrid m onGrid_zero]; simp
  · have := roundAtM_relErr m (z := 2 ^ (K / 64) - 1) (by
      rw [abs_of_nonneg (by linarith only [h])]
      have : (2 : ℝ) ≤ 2 ^ (K / 64) := by
        have : 1 ≤ K / 64 := by
          by_contra hc
          have : K / 64 = 0 := by omega
          rw [this] at h; norm_num at h
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (K / 64) := pow_le_pow_right₀ (by norm_num) this
      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      linarith)
    rw [abs_of_nonneg (by linarith only [h] : (0 : ℝ) ≤ 2 ^ (K / 64) - 1),
      show 2 * u = 1 / 2 ^ 52 by norm_num] at this
    exact this

/-- The kernel's `em` from `k`, `r`. -/
def hcpEmOf (m : Mode) (W : HCPWords) (k : BitVec 64) (r : Binary64) : Binary64 :=
  add64M m (add64M m (mul64M m (hcpTab W k) (hcpScale k))
    (sub64M m (hcpScale k) (f64w wH1)))
    (mul64M m (add64M m (mul64M m (hcpTab W k) (hcpScale k)) (hcpScale k)) (hcpPolyM m W r))

/-- The kernel's `e` (cosh) from `k`, `r`. -/
def hcpEOf (m : Mode) (W : HCPWords) (k : BitVec 64) (r : Binary64) : Binary64 :=
  add64M m (add64M m (mul64M m (hcpTab W k) (hcpScale k)) (hcpScale k))
    (mul64M m (add64M m (mul64M m (hcpTab W k) (hcpScale k)) (hcpScale k)) (hcpPolyM m W r))

private theorem hcp_S2 {K : ℕ} (h : 1 < (2 : ℝ) ^ (K / 64)) : (2 : ℝ) ≤ 2 ^ (K / 64) := by
  have : 1 ≤ K / 64 := by
    by_contra hc
    have h0 : K / 64 = 0 := by omega
    rw [h0, pow_zero] at h; exact lt_irrefl _ h
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (K / 64) := pow_le_pow_right₀ (by norm_num) this

/-- The table's error at the scale: `|S·(1 + M)·G - S·J·G| ≤ 2^-53·(S·(1 + M)·G - 1)`. -/
private theorem hcp_tab_dev (K : ℕ) {M J G : ℝ} (hM0 : 0 ≤ M) (hG : 1 ≤ G)
    (hr : |1 + M - J| ≤ M / 2 ^ 53) (ha : |1 + M - J| ≤ 1 / 2 ^ 54) :
    |2 ^ (K / 64) * (1 + M) * G - 2 ^ (K / 64) * J * G| ≤
      1 / 2 ^ 53 * (2 ^ (K / 64) * (1 + M) * G - 1) := by
  have hS1 : (1 : ℝ) ≤ 2 ^ (K / 64) := one_le_pow₀ (by norm_num)
  set S : ℝ := 2 ^ (K / 64)
  have e : S * (1 + M) * G - S * J * G = S * G * (1 + M - J) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ S * G)]
  rcases eq_or_lt_of_le hS1 with h | h
  · rw [← h]
    have h1 : 1 * G * |1 + M - J| ≤ G * (M / 2 ^ 53) := by
      rw [one_mul]; exact mul_le_mul_of_nonneg_left hr (by linarith only [hG])
    have h2 : G * M ≤ 1 * (1 + M) * G - 1 := by nlinarith only [hG, hM0]
    have : G * (M / 2 ^ 53) = 1 / 2 ^ 53 * (G * M) := by ring
    nlinarith only [h1, h2, this]
  · have hS2 : (2 : ℝ) ≤ S := hcp_S2 h
    have h1 : S * G * |1 + M - J| ≤ S * G * (1 / 2 ^ 54) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    have h3 := mul_nonneg (sub_nonneg.2 hS2) (sub_nonneg.2 hG)
    have h4 : 0 ≤ S * M * G := mul_nonneg (mul_nonneg (by linarith only [hS1]) hM0)
      (by linarith only [hG])
    have h2 : S * G ≤ 2 * (S * (1 + M) * G - 1) := by nlinarith only [h3, h4, hS2, hG]
    nlinarith only [h1, h2]

/-- **`em` against `e^z - 1`**, `z = s·a`. -/
theorem hcpEmMain (m : Mode) {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ}
    (hC : HCoeffs W c1 c2 c3 c4 c5 c6) (hP : HPolyOK c1 c2 c3 c4 c5 c6)
    (hT : hcpTabOK W.M = true) (kind : HKind) {a : Binary32} (ha : F32.Fin32 a)
    (h0 : 1 / 2 ^ 12 ≤ F32.val a) (h1 : F32.val a * ((hcpIHq kind : ℚ) : ℝ) < 130) :
    Fin64 (hcpEmOf m W (hcpRedM m kind (extM m a)).1 (hcpRedM m kind (extM m a)).2) ∧
      |val (hcpEmOf m W (hcpRedM m kind (extM m a)).1 (hcpRedM m kind (extM m a)).2) -
          (Real.exp (hcpS kind * F32.val a) - 1)| ≤
        10 / 2 ^ 52 * (Real.exp (hcpS kind * F32.val a) - 1) := by
  obtain ⟨K, hK, hk, hrf, hw0, hw1, hrw, hr44, hr1, hK0⟩ := hcpRed_real m kind ha h0 h1
  rw [hk]
  set r := (hcpRedM m kind (extM m a)).2
  set w := hcpS kind * F32.val a / Real.log 2 - K / 64
  obtain ⟨fq, hQ0, hQ1, hq, hqK⟩ := hcpQ_err m hC hP hrf hr44 hr1 hw0 hw1 hrw
  obtain ⟨fsc, vsc, ftm, vtm, hM0, hM1, hMz, hMr, hMa, fsub, esub⟩ := hcpParts m hT hK
  have hexp := hcp_exp_split (hcpS kind * F32.val a) K
  set S : ℝ := 2 ^ (K / 64)
  set Mj := val (hcpTabV W.M (K % 64))
  set J : ℝ := (2 : ℝ) ^ (((K % 64 : ℕ) : ℝ) / 64)
  set G : ℝ := (2 : ℝ) ^ w
  set Qt := G - 1
  have hG : G = 1 + Qt := by simp only [Qt]; ring
  set z := hcpS kind * F32.val a
  have hS1 : (1 : ℝ) ≤ S := one_le_pow₀ (by norm_num)
  have hS2 : S ≤ 2 ^ 130 := pow_le_pow_right₀ (by norm_num) (by omega)
  -- `e^z - 1 ≥ z ≥ 2^-12`
  have hz : 1 / 2 ^ 12 ≤ z := by
    have := (hcpS_mem kind).1; simp only [z]; nlinarith only [this, h0]
  have hE0 : 1 / 2 ^ 12 ≤ Real.exp z - 1 := by
    have := Real.add_one_le_exp z; linarith only [this, hz]
  unfold hcpEmOf
  rcases Nat.eq_zero_or_pos K with hK0' | hK1
  · -- `k = 0`: the table and the scale are exact, `em = q`
    have hr12 := hK0 hK0'
    have hq0 := hqK hr12
    subst hK0'
    have hMj : Mj = 0 := hMz rfl
    have hS : S = 1 := by simp only [S]; norm_num
    have hJ : J = 1 := by simp only [J]; norm_num
    rw [hMj, zero_mul] at vtm
    rw [hS] at vsc
    obtain ⟨f1, v1⟩ := hcpW1
    set tm := mul64M m (hcpTab W (BitVec.ofNat 64 0)) (hcpScale (BitVec.ofNat 64 0))
    set sc := hcpScale (BitVec.ofNat 64 0)
    set q := hcpPolyM m W r
    have vsub : val (sub64M m sc (f64w wH1)) = 0 := by
      have := esub; rw [hS, sub_self, mul_zero, sub_zero] at this
      exact abs_nonpos_iff.1 this
    obtain ⟨fa, va⟩ := addM_exact m ftm fsub (by rw [vtm, vsub]; norm_num)
      (by rw [vtm, vsub]; norm_num; exact onGrid_zero)
    rw [vtm, vsub, add_zero] at va
    obtain ⟨fte, vte⟩ := addM_exact m ftm fsc (by rw [vtm, vsc]; norm_num)
      (by rw [vtm, vsc, zero_add]; exact v1 ▸ onGrid_val f1)
    rw [vtm, vsc, zero_add] at vte
    have hqa : |val q| ≤ 1 := by
      have := abs_le.1 hq0; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hQ0, hQ1]
    have h1le : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    obtain ⟨ftq, vtq⟩ := mulM_exact m fte fq (by rw [vte, one_mul]; exact hqa.trans h1le)
      (by rw [vte, one_mul]; exact onGrid_val fq)
    rw [vte, one_mul] at vtq
    obtain ⟨fem, vem⟩ := addM_exact m fa ftq (by rw [va, vtq, zero_add]; exact hqa.trans h1le)
      (by rw [va, vtq, zero_add]; exact onGrid_val fq)
    refine ⟨fem, ?_⟩
    rw [vem, va, vtq, zero_add]
    have hEQ : Real.exp z - 1 = Qt := by rw [hexp, hS, hJ]; simp only [Qt]; ring
    rw [hEQ]
    refine hq0.trans ?_
    have := mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) / 2 ^ 52 ≤ 10 / 2 ^ 52) hQ0
    linarith only [this]
  · -- `k ≥ 1`
    have hT1 : 10106 / 10000 ≤ S * (1 + Mj) := by
      rcases eq_or_lt_of_le hS1 with h | h
      · have hj : 1 ≤ K % 64 := by
          by_contra hc
          have hK64 : K / 64 = 0 := by
            by_contra hc2
            have : (2 : ℝ) ≤ S := by
              calc (2 : ℝ) = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (K / 64) := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith only [this, h]
          omega
        have hJ : 10108 / 10000 ≤ J := by
          have h2 := Mathri.Real.two_rpow_le (show (1 : ℝ) / 64 ≤ ((K % 64 : ℕ) : ℝ) / 64 by
            have : (1 : ℝ) ≤ ((K % 64 : ℕ) : ℝ) := by exact_mod_cast hj
            linarith only [this])
          have h3 := (Mathri.Real.two_rpow_div_mem (j := 1) (N := 64) (lo := 10108 / 10000)
            (hi := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
          have e : ((1 : ℕ) : ℝ) / ((64 : ℕ) : ℝ) = 1 / 64 := by norm_num
          rw [e] at h3
          exact h3.trans h2
        have := (abs_le.1 hMa).1
        rw [← h]; linarith only [this, hJ]
      · have : (2 : ℝ) ≤ S := hcp_S2 h
        nlinarith only [this, hM0]
    obtain ⟨fem, eem⟩ := hcpEm_err m ftm fsc fq vsc hS1 hS2 ⟨fsub, esub⟩ vtm hM0 hM1.le hT1 hQ0
      hQ1 hq
    refine ⟨fem, ?_⟩
    set E' := S * (1 + Mj) * (1 + Qt) - 1
    have hE : Real.exp z - 1 = S * J * (1 + Qt) - 1 := by rw [hexp, hG]
    have hG1 : 1 ≤ G := by simp only [G]; linarith only [hQ0]
    have htab := hcp_tab_dev K hM0 hG1 hMr hMa
    rw [hG] at htab
    have hT1' : S * (1 + Mj) ≤ 96 * E' := by
      have : S * (1 + Mj) * Qt ≥ 0 := mul_nonneg (by linarith only [hT1]) hQ0
      simp only [E']; nlinarith only [hT1, this]
    have hdiff : |E' - (S * J * (1 + Qt) - 1)| ≤ 1 / 2 ^ 53 * E' := by
      have e : E' - (S * J * (1 + Qt) - 1) = S * (1 + Mj) * (1 + Qt) - S * J * (1 + Qt) := by
        simp only [E']; ring
      rw [e]; exact htab
    rw [hE]
    have h2 := abs_sub_le (val (add64M m (add64M m (mul64M m (hcpTab W (BitVec.ofNat 64 K))
      (hcpScale (BitVec.ofNat 64 K))) (sub64M m (hcpScale (BitVec.ofNat 64 K)) (f64w wH1)))
      (mul64M m (add64M m (mul64M m (hcpTab W (BitVec.ofNat 64 K)) (hcpScale (BitVec.ofNat 64 K)))
        (hcpScale (BitVec.ofNat 64 K))) (hcpPolyM m W r)))) E' (S * J * (1 + Qt) - 1)
    have hE'0 : 0 ≤ E' := by
      have : S * (1 + Mj) * Qt ≥ 0 := mul_nonneg (by linarith only [hT1]) hQ0
      simp only [E']; nlinarith only [hT1, this]
    have h3 : (65 / 2 ^ 65 + 1 / 2 ^ 80) * (S * (1 + Mj)) ≤ (65 / 2 ^ 65 + 1 / 2 ^ 80) * (96 * E') :=
      mul_le_mul_of_nonneg_left hT1' (by norm_num)
    have h4 : E' ≤ (S * J * (1 + Qt) - 1) + 1 / 2 ^ 53 * E' := by
      have := (abs_le.1 hdiff).2; linarith only [this]
    have h5 : E' ≤ (1 + 1 / 2 ^ 52) * (S * J * (1 + Qt) - 1) := by
      have : (1 - 1 / 2 ^ 53) * E' ≤ S * J * (1 + Qt) - 1 := by linarith only [h4]
      nlinarith only [this, hE'0]
    have hE0' : 0 ≤ S * J * (1 + Qt) - 1 := by rw [← hE]; linarith only [hE0]
    nlinarith only [h2, eem, hdiff, h3, h5, hE0', hE'0]

/-- **`e` against `e^z`** (cosh), `z = a`. -/
theorem hcpEMain (m : Mode) {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ}
    (hC : HCoeffs W c1 c2 c3 c4 c5 c6) (hP : HPolyOK c1 c2 c3 c4 c5 c6)
    (hT : hcpTabOK W.M = true) (kind : HKind) {a : Binary32} (ha : F32.Fin32 a)
    (h0 : 1 / 2 ^ 12 ≤ F32.val a) (h1 : F32.val a * ((hcpIHq kind : ℚ) : ℝ) < 130) :
    Fin64 (hcpEOf m W (hcpRedM m kind (extM m a)).1 (hcpRedM m kind (extM m a)).2) ∧
      |val (hcpEOf m W (hcpRedM m kind (extM m a)).1 (hcpRedM m kind (extM m a)).2) -
          Real.exp (hcpS kind * F32.val a)| ≤ 4 / 2 ^ 52 * Real.exp (hcpS kind * F32.val a) := by
  obtain ⟨K, hK, hk, hrf, hw0, hw1, hrw, hr44, hr1, -⟩ := hcpRed_real m kind ha h0 h1
  rw [hk]
  set r := (hcpRedM m kind (extM m a)).2
  set w := hcpS kind * F32.val a / Real.log 2 - K / 64
  obtain ⟨fq, hQ0, hQ1, hq, -⟩ := hcpQ_err m hC hP hrf hr44 hr1 hw0 hw1 hrw
  obtain ⟨fsc, vsc, ftm, vtm, hM0, hM1, -, -, hMa, -, -⟩ := hcpParts m hT hK
  have hexp := hcp_exp_split (hcpS kind * F32.val a) K
  set S : ℝ := 2 ^ (K / 64)
  set Mj := val (hcpTabV W.M (K % 64))
  set J : ℝ := (2 : ℝ) ^ (((K % 64 : ℕ) : ℝ) / 64)
  set G : ℝ := (2 : ℝ) ^ w
  set Qt := G - 1
  have hG : G = 1 + Qt := by simp only [Qt]; ring
  have hS1 : (1 : ℝ) ≤ S := one_le_pow₀ (by norm_num)
  have hS2 : S ≤ 2 ^ 130 := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold hcpEOf
  obtain ⟨fe, ee⟩ := hcpE_err m ftm fsc fq vsc hS1 hS2 vtm hM0 hM1.le hQ0 (by linarith only [hQ1]) hq
  refine ⟨fe, ?_⟩
  rw [hexp, hG]
  have hJ1 : 1 ≤ J := by
    have := Mathri.Real.two_rpow_le (show (0 : ℝ) ≤ ((K % 64 : ℕ) : ℝ) / 64 by positivity)
    rwa [Real.rpow_zero] at this
  have hG1 : 0 ≤ 1 + Qt := by linarith only [hQ0]
  have hSG : 0 ≤ S * (1 + Qt) := mul_nonneg (by linarith only [hS1]) hG1
  have hd : |S * (1 + Mj) * (1 + Qt) - S * J * (1 + Qt)| ≤ 1 / 2 ^ 54 * (S * J * (1 + Qt)) := by
    rw [show S * (1 + Mj) * (1 + Qt) - S * J * (1 + Qt) = S * (1 + Qt) * (1 + Mj - J) by ring,
      abs_mul, abs_of_nonneg hSG]
    calc S * (1 + Qt) * |1 + Mj - J| ≤ S * (1 + Qt) * (1 / 2 ^ 54) :=
          mul_le_mul_of_nonneg_left hMa hSG
      _ ≤ 1 / 2 ^ 54 * (S * J * (1 + Qt)) := by nlinarith only [hSG, hJ1]
  have h2 := abs_sub_le (val (add64M m (add64M m (mul64M m (hcpTab W (BitVec.ofNat 64 K))
      (hcpScale (BitVec.ofNat 64 K))) (hcpScale (BitVec.ofNat 64 K)))
      (mul64M m (add64M m (mul64M m (hcpTab W (BitVec.ofNat 64 K)) (hcpScale (BitVec.ofNat 64 K)))
        (hcpScale (BitVec.ofNat 64 K))) (hcpPolyM m W r)))) (S * (1 + Mj) * (1 + Qt))
      (S * J * (1 + Qt))
  have hE0 : 0 ≤ S * J * (1 + Qt) := mul_nonneg (mul_nonneg (by linarith only [hS1])
    (by linarith only [hJ1])) hG1
  have h3 : S * (1 + Mj) * (1 + Qt) ≤ (1 + 1 / 2 ^ 54) * (S * J * (1 + Qt)) := by
    have := (abs_le.1 hd).2; linarith only [this]
  have h4 : 5 / 2 ^ 53 * (S * (1 + Mj) * (1 + Qt)) ≤
      5 / 2 ^ 53 * ((1 + 1 / 2 ^ 54) * (S * J * (1 + Qt))) :=
    mul_le_mul_of_nonneg_left h3 (by norm_num)
  rw [abs_sub_comm] at hd
  rw [abs_sub_comm (S * J * (1 + Qt))] at hd
  linarith only [h2, ee, hd, h4, hE0]

end Mathri.Sinh
