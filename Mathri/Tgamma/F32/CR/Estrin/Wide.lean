/-
`Γ` on the cells of `mathri_tgammaf_cr` (`Mathri.Tgamma.F32.CR.Estrin.Spec`), from one Taylor model of
`Γ(3 + t)` on `|t| ≤ 9/16` (`gW`): around the integer `q ∈ {-2, …, 3}` nearest to the cell's center,

    R(q, x)·Den(q, t) = Γ(3 + t),   t = x - q,

`R = Γ(x)·(x - q)` next to a pole (`q ≤ 0`) and `Γ(x)` otherwise, `Den` a product of at most four
factors `t + a` (`denR`).
-/
module

public import Mathri.Tgamma.F32.Poly

@[expose] public section

namespace Mathri.Tgamma

open Mathri.Real

/-- The Taylor model of `log Γ(3 + h) - log 2` on `[-9/16, 9/16]`. -/
def lgW (N n K : ℕ) : TMod := tmUp K (lgTM 3 (9 / 16) (by norm_num) N n K)

/-- The Taylor model of `Γ(3 + h)` on `[-9/16, 9/16]`. -/
def gW (N n K D M : ℕ) : TMod := tmUp K (tmSmul 2 (tmExp (9 / 16) D K M (lgW N n K)))

/-- `G` is a Taylor model of `Γ(3 + h)` on `|h| ≤ 9/16`. -/
def GammaWTM (G : TMod) : Prop := TM (9 / 16) (fun h => Real.Gamma (3 + h)) G

theorem tm_gW (N n K D M : ℕ) (hM : 0 < M) (hU : pabs (lgW N n K).p (9 / 16) + (lgW N n K).e ≤ 1) :
    GammaWTM (gW N n K D M) := by
  have hL := tm_up (tm_lgTM (c := 3) (r := 9 / 16) (by norm_num) (by norm_num) (by norm_num) N n K) K
  have hE := tm_up (tm_smul 2 (tm_exp hL D K M hM hU)) K
  intro h hh
  have := hE h hh
  have hG : Real.Gamma (3 + h) = 2 * Real.exp (Real.log (Real.Gamma (3 + h)) - Real.log (Real.Gamma 3)) := by
    have hp : 0 < 3 + h := by
      have := (abs_le.1 hh).1; push_cast at this; linarith only [this]
    have h3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
    rw [Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos hp), Real.exp_log (by rw [h3]; norm_num), h3]
    ring
  simp only at this ⊢
  push_cast at this
  rw [hG]; exact this

/-- The offsets `a` of the factors `t + a` of `Den`. -/
def denA (q : ℤ) : List ℤ :=
  if q = 3 then [] else if q = 2 then [2] else if q = 1 ∨ q = 0 then [2, 1]
  else if q = -1 then [2, 1, -1] else [2, 1, -1, -2]

/-- `Den`. -/
noncomputable def denR (q : ℤ) (t : ℝ) : ℝ := ((denA q).map fun a : ℤ => t + (a : ℝ)).prod

/-- What a cell's polynomial approximates. -/
noncomputable def cellR (q : ℤ) (x : ℝ) : ℝ :=
  if q ≤ 0 then Real.Gamma x * (x - q) else Real.Gamma x

/-- **The identity.** -/
theorem cellR_mul_den {q : ℤ} (h1 : -2 ≤ q) (h2 : q ≤ 3) {x : ℝ} (ht : |x - q| ≤ 9 / 16)
    (h0 : x - q ≠ 0) : cellR q x * denR q (x - q) = Real.Gamma (3 + (x - q)) := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, x = t + q := ⟨x - q, by ring⟩
  rw [add_sub_cancel_right] at t1 t2 h0 ⊢
  have s1 : Real.Gamma (3 + t) = (t + 2) * Real.Gamma (t + 2) := by
    rw [show 3 + t = (t + 2) + 1 by ring, Real.Gamma_add_one (by linarith only [t1])]
  have s2 : Real.Gamma (t + 2) = (t + 1) * Real.Gamma (t + 1) := by
    rw [show t + 2 = (t + 1) + 1 by ring, Real.Gamma_add_one (by linarith only [t1])]
  have s3 : Real.Gamma (t + 1) = t * Real.Gamma t := Real.Gamma_add_one h0
  have s4 : Real.Gamma t = (t - 1) * Real.Gamma (t - 1) := by
    have := Real.Gamma_add_one (s := t - 1) (by linarith only [t2])
    rwa [sub_add_cancel] at this
  have s5 : Real.Gamma (t - 1) = (t - 2) * Real.Gamma (t - 2) := by
    have := Real.Gamma_add_one (s := t - 2) (by linarith only [t2])
    rwa [show t - 2 + 1 = t - 1 by ring] at this
  have hq : q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [cellR, denR, denA] <;> norm_num
  · rw [show t + -2 = t - 2 by ring, s1, s2, s3, s4, s5]; ring
  · rw [show t + -1 = t - 1 by ring, s1, s2, s3, s4]; ring
  · rw [s1, s2, s3]; ring
  · rw [s1, s2]; ring
  · rw [s1]; ring
  · rw [add_comm]

end Mathri.Tgamma
