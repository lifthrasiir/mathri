/-
The cells `c = 1` and `c = 2` of `log Γ`, where `log Γ(c) = 0`: the absolute `2^-150` of
`GCellA.ok` is not enough near the zero, so these two are also checked relatively
(`GCellA.ok1`): on `|z| ≤ r`, `P(z)` is within `2^-140·|log Γ(c + z)|` of `log Γ(c + z)`, and
`|z|/4 ≤ |log Γ(c + z)|` (`GCellA.ok1_spec`).

The check, on rationals: the relative Taylor model `Mathri.Real.lgTM1K` of
`log Γ(c + h) - log Γ(c)`; `P - T` and `P` vanish at `0`, so both are bounded by multiples of `|z|`.
-/
module

public import Mathri.Real.LogGammaTM1K
public import Mathri.Lgamma.F64.CR.AccCell

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real FloatLib.Numerics

namespace GCellA

/-- The same cell with the parameters of the relative check. -/
def rel (g : GCellA) : GCellA := { g with n := 160, K := 170, B := 170, p := 170 }

/-- The relative Taylor model of `log Γ(c + h) - log Γ(c)` on `|h| ≤ r`. -/
def T1 (g : GCellA) : TMod :=
  if h : 0 < g.c then lgTM1K g.B g.c g.r h g.N g.n g.K else ⟨[], 0⟩

/-- The bound on `|P(z) - log Γ(c + z)|/|z|`. -/
def err1 (g : GCellA) : ℚ := g.T1.e + pabs (padd g.P (psmul (-1) g.T1.p)).tail g.r

/-- The lower bound of `|log Γ(c + z)|/|z|`. -/
def low1 (g : GCellA) : ℚ := |g.P.getD 1 0| - g.r * pabs g.P.tail.tail g.r - g.err1

/-- The relative check of a cell at `c = 1` or `c = 2`. -/
def ok1 (g : GCellA) : Bool :=
  (decide (g.c = 1) || decide (g.c = 2)) && decide (0 < g.r) && decide (g.r < g.c) &&
    decide (2 ≤ g.A.length) && decide (g.A.headI = 0) && decide (g.err1 ≤ 1 / 2 ^ 142) &&
    decide (1 / 4 ≤ g.low1)

end GCellA

private theorem pv_eq_mul_tail {p : List ℚ} (h : p.headI = 0) (z : ℝ) :
    pv p z = z * pv p.tail z := by
  cases p with
  | nil => simp
  | cons a t => simp only [List.headI] at h; simp [h]

/-- **A cell of `log Γ` at `1` or `2`**: relative to `log Γ(c + z)`, which is at least `|z|/4`. -/
theorem GCellA.ok1_spec {g : GCellA} (hok : g.ok1 = true) {z : ℝ} (hz : |z| ≤ g.r) :
    |pv g.P z - Real.log (Real.Gamma (g.c + z))| ≤
        1 / 2 ^ 140 * |Real.log (Real.Gamma (g.c + z))| ∧
      |z| / 4 ≤ |Real.log (Real.Gamma (g.c + z))| := by
  simp only [GCellA.ok1, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hc12, hr⟩, hrc⟩, hlen⟩, hA0⟩, herr⟩, hlow⟩ := hok
  have hc : 0 < g.c := hr.trans hrc
  have hT : g.T1 = lgTM1K g.B g.c g.r hc g.N g.n g.K := by simp [GCellA.T1, hc]
  have htm := tm1_lgTM1K g.B hc hr.le hrc g.N g.n g.K z hz
  rw [← hT] at htm
  have hL0 : Real.log (Real.Gamma (g.c : ℝ)) = 0 := by
    rcases hc12 with h | h <;> rw [h]
    · rw [Rat.cast_one, Real.Gamma_one, Real.log_one]
    · rw [Rat.cast_ofNat, Real.Gamma_two, Real.log_one]
  simp only [hL0, sub_zero] at htm
  -- the head of `P` and of the model vanish
  have hP0 : g.P.headI = 0 := by
    unfold GCellA.P
    cases hA : g.A with
    | nil => rfl
    | cons a t =>
      rw [hA] at hA0; simp only [List.headI] at hA0; simp [hA0]
  have hPlen : 2 ≤ g.P.length := by simpa [GCellA.P] using hlen
  have hTp : g.T1.p.headI = 0 := by rw [hT]; rfl
  have hD0 : (padd g.P (psmul (-1) g.T1.p)).headI = 0 := by
    have h2 : g.P ≠ [] := by intro h; rw [h] at hPlen; simp at hPlen
    cases hp : g.P with
    | nil => exact absurd hp h2
    | cons a t =>
      cases hq : g.T1.p with
      | nil => rw [hp] at hP0; simpa [psmul, padd] using hP0
      | cons b u =>
        rw [hp] at hP0; rw [hq] at hTp; simp only [List.headI] at hP0 hTp
        simp [psmul, padd, hP0, hTp]
  have hDz : pv (padd g.P (psmul (-1) g.T1.p)) z = pv g.P z - pv g.T1.p z := by
    rw [pv_padd, pv_psmul]; push_cast; ring
  have hza := abs_nonneg z
  have hDb : |pv g.P z - pv g.T1.p z| ≤
      (pabs (padd g.P (psmul (-1) g.T1.p)).tail g.r : ℝ) * |z| := by
    rw [← hDz, pv_eq_mul_tail hD0, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_pv_le hz _) hza
  have hE : |pv g.P z - Real.log (Real.Gamma (g.c + z))| ≤ (g.err1 : ℝ) * |z| := by
    have e : pv g.P z - Real.log (Real.Gamma (g.c + z)) =
        (pv g.P z - pv g.T1.p z) - (Real.log (Real.Gamma (g.c + z)) - pv g.T1.p z) := by ring
    rw [e]
    have a := abs_sub (pv g.P z - pv g.T1.p z) (Real.log (Real.Gamma (g.c + z)) - pv g.T1.p z)
    unfold GCellA.err1
    push_cast
    linarith only [a, hDb, htm]
  -- the lower bound
  have hPlow : (|(g.P.getD 1 0 : ℝ)| - g.r * pabs g.P.tail.tail g.r) * |z| ≤ |pv g.P z| := by
    obtain ⟨a0, a1, t, hPt⟩ : ∃ a0 a1 t, g.P = a0 :: a1 :: t := by
      match hp : g.P with
      | [] => rw [hp] at hPlen; simp at hPlen
      | [_] => rw [hp] at hPlen; simp at hPlen
      | a0 :: a1 :: t => exact ⟨a0, a1, t, rfl⟩
    have h0 : a0 = 0 := by rw [hPt] at hP0; simpa using hP0
    rw [hPt]
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.tail_cons, pv_cons, h0,
      Rat.cast_zero, zero_add]
    rw [abs_mul, mul_comm |z|]
    refine mul_le_mul_of_nonneg_right ?_ hza
    have hq := abs_pv_le hz t
    have hzq : |z * pv t z| ≤ g.r * pabs t g.r := by
      rw [abs_mul]; exact mul_le_mul hz hq (abs_nonneg _) (hza.trans hz)
    have h3 := abs_sub_abs_le_abs_sub (a1 : ℝ) (-(z * pv t z))
    rw [sub_neg_eq_add, abs_neg] at h3
    linarith only [h3, hzq]
  have hlowR : (1 : ℝ) / 4 ≤ (g.low1 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hlow
    simpa using this
  have herrR : (g.err1 : ℝ) ≤ 1 / 2 ^ 142 := by
    have := (Rat.cast_le (K := ℝ)).2 herr
    simpa using this
  have hL : |z| / 4 ≤ |Real.log (Real.Gamma (g.c + z))| := by
    have h1 := abs_sub_abs_le_abs_sub (pv g.P z) (Real.log (Real.Gamma (g.c + z)))
    have h2 : (g.low1 : ℝ) * |z| ≤ |Real.log (Real.Gamma (g.c + z))| := by
      have e : (g.low1 : ℝ) =
          |(g.P.getD 1 0 : ℝ)| - g.r * pabs g.P.tail.tail g.r - g.err1 := by
        unfold GCellA.low1; push_cast; ring
      rw [e, sub_mul]
      linarith only [h1, hE, hPlow]
    have h3 := mul_le_mul_of_nonneg_right hlowR hza
    linarith only [h2, h3]
  refine ⟨?_, hL⟩
  have h4 := mul_le_mul_of_nonneg_right herrR hza
  have h5 : (1 : ℝ) / 2 ^ 142 * |z| ≤ 1 / 2 ^ 140 * |Real.log (Real.Gamma (g.c + z))| := by
    have e : (1 : ℝ) / 2 ^ 142 * |z| = 1 / 2 ^ 140 * (|z| / 4) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hL (by positivity)
  linarith only [hE, h4, h5]

end Mathri.Lgamma
