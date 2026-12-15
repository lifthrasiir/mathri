/-
The binary64 result of the CellPoly kernel of `sinhf`, `coshf` and `tanhf` in any rounding mode,
for a positive binary32 `a` from `2^-12` up to the last input of the kernel (`0x42b2d4fc` for
sinh and cosh, below 10 for tanh), with the sign `σ = ±1` of `x`:

    sinh: within 13·2^-52·sinh a of σ·sinh a       (hcpSinhKer)
    cosh: within  6·2^-52·cosh a of cosh a          (hcpCoshKer)
    tanh: within 13·2^-52·tanh a of σ·tanh a       (hcpTanhKer)

`2^-48 = 16·2^-52` is the margin of the axioms (`Mathri.TMD.HypCell`).
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.Ker
public import Mathri.Real.Sinh
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The sign `±1` of `neg`. -/
def hcpSgn (neg : Bool) : ℝ := if neg then -1 else 1

theorem hcpSgn_cases (neg : Bool) : hcpSgn neg = 1 ∨ hcpSgn neg = -1 := by
  cases neg <;> simp [hcpSgn]

private theorem ih_lt {A : ℝ} (hA : A ≤ 11719932 / 131072) (kind : HKind) (hk : kind ≠ .tanh) :
    A * ((hcpIHq kind : ℚ) : ℝ) < 130 := by
  have e : ((hcpIHq .sinh : ℚ) : ℝ) = 387270501 / 2 ^ 28 := by
    unfold hcpIHq hcpIHe; push_cast; norm_num
  cases kind
  · rw [e]; linarith only [hA]
  · exact e ▸ (by linarith only [hA])
  · exact absurd rfl hk

/-- **sinh.** -/
theorem hcpSinhKer (m : Mode) {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ}
    (hC : HCoeffs W c1 c2 c3 c4 c5 c6) (hP : HPolyOK c1 c2 c3 c4 c5 c6)
    (hT : hcpTabOK W.M = true) {a : Binary32} (ha : F32.Fin32 a)
    (h0 : 1 / 2 ^ 12 ≤ F32.val a) (h1 : F32.val a ≤ 11719932 / 131072) (neg : Bool) :
    Fin64 (hcpCoreM m W .sinh neg (hcpRedM m .sinh (extM m a)).1 (hcpRedM m .sinh (extM m a)).2) ∧
      |val (hcpCoreM m W .sinh neg (hcpRedM m .sinh (extM m a)).1 (hcpRedM m .sinh (extM m a)).2) -
          hcpSgn neg * Real.sinh (F32.val a)| ≤ 13 / 2 ^ 52 * Real.sinh (F32.val a) := by
  obtain ⟨fem, eem⟩ := hcpEmMain m hC hP hT .sinh ha h0 (ih_lt h1 .sinh (by decide))
  set A := F32.val a
  have hs : hcpS .sinh = 1 := rfl
  rw [hs, one_mul] at eem
  set em := hcpEmOf m W (hcpRedM m .sinh (extM m a)).1 (hcpRedM m .sinh (extM m a)).2
  have hE0 : 1 / 2 ^ 13 ≤ Real.exp A - 1 := by
    have := Real.add_one_le_exp A; linarith only [this, h0]
  have hE1 : Real.exp A - 1 ≤ 2 ^ 130 := by
    have := Mathri.Real.exp_ovf_lo h1; linarith only [this]
  obtain ⟨fs, es⟩ := hcpSinhS_err m fem hE0 hE1 (by norm_num) (by norm_num) eem
  set s := add64M m em (div64M m em (add64M m em (f64w wH1)))
  have hg : Real.exp A - 1 + (Real.exp A - 1) / (Real.exp A - 1 + 1) = 2 * Real.sinh A := by
    rw [Real.sinh_eq, sub_add_cancel, Real.exp_neg]; field_simp; ring
  rw [hg] at es
  have hsh : 0 < Real.sinh A := Real.sinh_pos_iff.2 (lt_of_lt_of_le (by norm_num) h0)
  have hsh1 : 1 / 2 ^ 12 ≤ Real.sinh A := by
    have := Real.self_le_sinh_iff.2 (lt_of_lt_of_le (by norm_num) h0).le; linarith only [this, h0]
  have hsh2 : Real.sinh A ≤ 2 ^ 129 := by
    have := Mathri.Real.exp_ovf_lo h1
    have h3 := Real.exp_pos (-A)
    rw [Real.sinh_eq]; nlinarith only [this, h3]
  have hsa := abs_le.1 es
  have hs1 : (2 : ℝ) ^ (-100 : ℤ) ≤ |val s| := by
    have : (2 : ℝ) ^ (-100 : ℤ) ≤ 1 / 2 ^ 12 := by
      rw [show (1 : ℝ) / 2 ^ 12 = 2 ^ (-12 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h5 : (21 / 10 / 2 ^ 52 + 10 / 2 ^ 52) * (2 * Real.sinh A) ≤ Real.sinh A := by nlinarith only [hsh]
    exact le_trans this (le_trans (by linarith only [hsa.1, hsh1, h5]) (le_abs_self _))
  have hs2 : |val s| ≤ 2 ^ 140 := by
    have h5 : (10 / 2 ^ 52 + 21 / 10 / 2 ^ 52) * (2 * Real.sinh A) ≤ Real.sinh A := by nlinarith only [hsh]
    rw [abs_le]; constructor <;> linarith only [hsa.1, hsa.2, hsh2, hsh, h5]
  have hcore : hcpCoreM m W .sinh neg (hcpRedM m .sinh (extM m a)).1 (hcpRedM m .sinh (extM m a)).2 =
      mul64M m (if neg then f64w wHNHalf else f64w wHHalf) s := rfl
  rw [hcore]
  obtain ⟨fh, vh⟩ : Fin64 (if neg then f64w wHNHalf else f64w wHHalf) ∧
      val (if neg then f64w wHNHalf else f64w wHHalf) = hcpSgn neg * (1 / 2) := by
    cases neg
    · simp only [Bool.false_eq_true, ite_false, hcpSgn, one_mul]; exact hcpWHalf
    · simp only [ite_true, hcpSgn]; rw [neg_one_mul]; exact hcpWNHalf
  obtain ⟨fy, vy⟩ := hcpHalf_exact m fh fs (by
    rw [vh]; rcases hcpSgn_cases neg with h | h <;> rw [h] <;> norm_num) hs1 hs2
  refine ⟨fy, ?_⟩
  rw [vy, vh, show hcpSgn neg * (1 / 2) * val s - hcpSgn neg * Real.sinh A =
    hcpSgn neg * (1 / 2) * (val s - 2 * Real.sinh A) by ring, abs_mul, abs_mul]
  have hσ : |hcpSgn neg| = 1 := by rcases hcpSgn_cases neg with h | h <;> rw [h] <;> norm_num
  rw [hσ, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have : (10 / 2 ^ 52 + 21 / 10 / 2 ^ 52) * (2 * Real.sinh A) ≤ 2 * (13 / 2 ^ 52 * Real.sinh A) := by
    nlinarith only [hsh]
  linarith only [es, this]

/-- **tanh.** -/
theorem hcpTanhKer (m : Mode) {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ}
    (hC : HCoeffs W c1 c2 c3 c4 c5 c6) (hP : HPolyOK c1 c2 c3 c4 c5 c6)
    (hT : hcpTabOK W.M = true) {a : Binary32} (ha : F32.Fin32 a)
    (h0 : 1 / 2 ^ 12 ≤ F32.val a) (h1 : F32.val a ≤ 10) (neg : Bool) :
    Fin64 (hcpCoreM m W .tanh neg (hcpRedM m .tanh (extM m a)).1 (hcpRedM m .tanh (extM m a)).2) ∧
      |val (hcpCoreM m W .tanh neg (hcpRedM m .tanh (extM m a)).1 (hcpRedM m .tanh (extM m a)).2) -
          hcpSgn neg * Real.tanh (F32.val a)| ≤ 13 / 2 ^ 52 * Real.tanh (F32.val a) := by
  have hih : F32.val a * ((hcpIHq .tanh : ℚ) : ℝ) < 130 := by
    have e : ((hcpIHq .tanh : ℚ) : ℝ) = 387270501 / 2 ^ 27 := by
      unfold hcpIHq hcpIHe; push_cast; norm_num
    rw [e]; linarith only [h1]
  obtain ⟨fem, eem⟩ := hcpEmMain m hC hP hT .tanh ha h0 hih
  set A := F32.val a
  have hs : hcpS .tanh = 2 := rfl
  rw [hs] at eem
  set em := hcpEmOf m W (hcpRedM m .tanh (extM m a)).1 (hcpRedM m .tanh (extM m a)).2
  have hE0 : 1 / 2 ^ 13 ≤ Real.exp (2 * A) - 1 := by
    have := Real.add_one_le_exp (2 * A); linarith only [this, h0]
  have hE1 : Real.exp (2 * A) - 1 ≤ 2 ^ 130 := by
    have := Mathri.Real.exp_ovf_lo (a := 2 * A) (by linarith only [h1]); linarith only [this]
  set n := if neg then -em else em
  have fn : Fin64 n := by
    simp only [n]; split
    · exact neg_fin fem
    · exact fem
  have vn : val n = hcpSgn neg * val em := by
    simp only [n, hcpSgn]; split
    · rw [val_neg fem]; ring
    · ring
  obtain ⟨fy, ey⟩ := hcpTanhY_err m fem fn (hcpSgn_cases neg) vn hE0 hE1 (by norm_num) (by norm_num)
    eem
  have hcore : hcpCoreM m W .tanh neg (hcpRedM m .tanh (extM m a)).1 (hcpRedM m .tanh (extM m a)).2 =
      div64M m n (add64M m em (f64w wH2)) := rfl
  rw [hcore]
  refine ⟨fy, ?_⟩
  have ht : (Real.exp (2 * A) - 1) / (Real.exp (2 * A) - 1 + 2) = Real.tanh A := by
    rw [Real.tanh_eq]
    have h2 : Real.exp (2 * A) = Real.exp A * Real.exp A := by rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (-A) = 1 / Real.exp A := by rw [Real.exp_neg]; ring
    rw [h2, h3]
    have := Real.exp_pos A
    have h4 : Real.exp A * Real.exp A - 1 + 2 = Real.exp A * Real.exp A + 1 := by ring
    rw [h4]
    field_simp
  rw [ht] at ey
  have htp : 0 ≤ Real.tanh A := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (le_trans (by norm_num) h0)) (Real.cosh_pos _).le
  have : (10 / 2 ^ 52 + 21 / 10 / 2 ^ 52) * Real.tanh A ≤ 13 / 2 ^ 52 * Real.tanh A := by
    nlinarith only [htp]
  linarith only [ey, this]

/-- **cosh.** -/
theorem hcpCoshKer (m : Mode) {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ}
    (hC : HCoeffs W c1 c2 c3 c4 c5 c6) (hP : HPolyOK c1 c2 c3 c4 c5 c6)
    (hT : hcpTabOK W.M = true) {a : Binary32} (ha : F32.Fin32 a)
    (h0 : 1 / 2 ^ 12 ≤ F32.val a) (h1 : F32.val a ≤ 11719932 / 131072) (neg : Bool) :
    Fin64 (hcpCoreM m W .cosh neg (hcpRedM m .cosh (extM m a)).1 (hcpRedM m .cosh (extM m a)).2) ∧
      |val (hcpCoreM m W .cosh neg (hcpRedM m .cosh (extM m a)).1 (hcpRedM m .cosh (extM m a)).2) -
          Real.cosh (F32.val a)| ≤ 6 / 2 ^ 52 * Real.cosh (F32.val a) := by
  obtain ⟨fe, ee⟩ := hcpEMain m hC hP hT .cosh ha h0 (ih_lt h1 .cosh (by decide))
  set A := F32.val a
  have hs : hcpS .cosh = 1 := rfl
  rw [hs, one_mul] at ee
  set e := hcpEOf m W (hcpRedM m .cosh (extM m a)).1 (hcpRedM m .cosh (extM m a)).2
  have hE0 : 1 + 1 / 2 ^ 13 ≤ Real.exp A := by
    have := Real.add_one_le_exp A; linarith only [this, h0]
  have hE1 : Real.exp A ≤ 2 ^ 130 := by
    have := Mathri.Real.exp_ovf_lo h1; linarith only [this]
  obtain ⟨fs, es⟩ := hcpCoshS_err m fe hE0 hE1 (by norm_num) (by norm_num) ee
  set s := add64M m e (div64M m (f64w wH1) e)
  have hg : Real.exp A + 1 / Real.exp A = 2 * Real.cosh A := by
    rw [Real.cosh_eq, Real.exp_neg]; ring
  rw [hg] at es
  have hch : 1 ≤ Real.cosh A := Real.one_le_cosh A
  have hch2 : Real.cosh A ≤ 2 ^ 129 := by
    have := Mathri.Real.exp_ovf_lo h1
    have h3 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h0])
    rw [Real.cosh_eq]; nlinarith only [this, h3]
  have hsa := abs_le.1 es
  have h5 : (4 / 2 ^ 52 + 16 / 10 / 2 ^ 52) * (2 * Real.cosh A) ≤ Real.cosh A := by
    nlinarith only [hch]
  have hs1 : (2 : ℝ) ^ (-100 : ℤ) ≤ |val s| := by
    have : (2 : ℝ) ^ (-100 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    exact le_trans this (le_trans (by linarith only [hsa.1, hch, h5]) (le_abs_self _))
  have hs2 : |val s| ≤ 2 ^ 140 := by
    rw [abs_le]; constructor <;> linarith only [hsa.1, hsa.2, hch2, hch, h5]
  have hcore : hcpCoreM m W .cosh neg (hcpRedM m .cosh (extM m a)).1 (hcpRedM m .cosh (extM m a)).2 =
      mul64M m (f64w wHHalf) s := rfl
  rw [hcore]
  obtain ⟨fh, vh⟩ := hcpWHalf
  obtain ⟨fy, vy⟩ := hcpHalf_exact m fh fs (Or.inl vh) hs1 hs2
  refine ⟨fy, ?_⟩
  rw [vy, vh, show 1 / 2 * val s - Real.cosh A = 1 / 2 * (val s - 2 * Real.cosh A) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have : (4 / 2 ^ 52 + 16 / 10 / 2 ^ 52) * (2 * Real.cosh A) ≤ 2 * (6 / 2 ^ 52 * Real.cosh A) := by
    nlinarith only [hch]
  linarith only [es, this]

end Mathri.Sinh
