/-
The polynomial of the binary32 `tgamma` kernel against `Γ` on `[5/2, 7/2]`, as a check on rationals
that a generated certificate decides (`Mathri.Tgamma.F32.Cert`): `Γ(3 + h) = 2·exp(log Γ(3 + h) -
log 2)` as a Taylor model (`Mathri.Real.lgTM`, `Mathri.Real.tmExp`), and the program's polynomial
`P` within `E` of it on `|h| ≤ 1/2`, bounded on `m` pieces (`Mathri.Real.pbnd`), with `Lo ≤ Γ(3 + h)`
(`baseOK_spec`).
-/
module

public import Mathri.Real.LogGammaTM

@[expose] public section

namespace Mathri.Tgamma

open Mathri.Real

/-- The Taylor model of `log Γ(3 + h) - log 2` on `[-1/2, 1/2]`. -/
def lg3 (N n K : ℕ) : TMod := tmUp K (lgTM 3 (1 / 2) (by norm_num) N n K)

/-- The Taylor model of `Γ(3 + h)` on `[-1/2, 1/2]`. -/
def g3 (N n K D M : ℕ) : TMod := tmUp K (tmSmul 2 (tmExp (1 / 2) D K M (lg3 N n K)))

theorem tm_g3 (N n K D M : ℕ) (hM : 0 < M) (hU : pabs (lg3 N n K).p (1 / 2) + (lg3 N n K).e ≤ 1) :
    TM (1 / 2) (fun h => Real.Gamma (3 + h)) (g3 N n K D M) := by
  have hL := tm_up (tm_lgTM (c := 3) (r := 1 / 2) (by norm_num) (by norm_num) (by norm_num) N n K) K
  have hE := tm_up (tm_smul 2 (tm_exp hL D K M hM hU)) K
  intro h hh
  have := hE h hh
  have hG : Real.Gamma (3 + h) = 2 * Real.exp (Real.log (Real.Gamma (3 + h)) - Real.log (Real.Gamma 3)) := by
    have hp : 0 < 3 + h := by
      have := (abs_le.1 hh).1; push_cast at this; linarith
    have h3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
    rw [Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos hp), Real.exp_log (by rw [h3]; norm_num), h3]
    ring
  simp only at this ⊢
  push_cast at this
  rw [hG]; exact this

/-- `G` is a Taylor model of `Γ(3 + h)` on `|h| ≤ 1/2`. -/
def GammaTM (G : TMod) : Prop := TM (1 / 2) (fun h => Real.Gamma (3 + h)) G

/-- The bound of `p` on the piece `[a + i·w, a + (i + 1)·w]`, from its center. -/
def pieceB (p : List ℚ) (a w : ℚ) (i : ℕ) : ℚ := pabs (pshift p (a + i * w + w / 2)) (w / 2)

/-- A bound on every piece bounds `p` on their union. -/
theorem abs_pv_le_of_pieces {p : List ℚ} {a w B : ℚ} (hw : 0 < w) {m : ℕ} (hm : 0 < m)
    (h : ∀ i < m, pieceB p a w i ≤ B) {s : ℝ} (h1 : (a : ℝ) ≤ s) (h2 : s ≤ a + m * w) :
    |pv p s| ≤ B := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  -- the piece of s
  set j : ℕ := min (⌊(s - a) / w⌋.toNat) (m - 1) with hjd
  have hj : j < m := by omega
  have hq0 : 0 ≤ (s - a) / w := div_nonneg (by linarith) hwR.le
  have hcast : ((⌊(s - a) / w⌋.toNat : ℕ) : ℝ) = ((⌊(s - a) / w⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.2 hq0)
  have hfl : ((⌊(s - a) / w⌋.toNat : ℕ) : ℝ) ≤ (s - a) / w := by
    rw [hcast]; exact Int.floor_le _
  have hfl2 : (s - a) / w < ((⌊(s - a) / w⌋.toNat : ℕ) : ℝ) + 1 := by
    rw [hcast]; exact Int.lt_floor_add_one _
  have hjle : (j : ℝ) ≤ (s - a) / w := by
    have : j ≤ ⌊(s - a) / w⌋.toNat := min_le_left _ _
    exact (Nat.cast_le.2 this).trans hfl
  have hjge : (s - a) / w ≤ j + 1 := by
    rcases le_or_gt (⌊(s - a) / w⌋.toNat) (m - 1) with hle | hgt
    · have : j = ⌊(s - a) / w⌋.toNat := min_eq_left hle
      rw [this]; linarith
    · have hjm : j = m - 1 := min_eq_right hgt.le
      have : (s - a) / w ≤ m := by rw [div_le_iff₀ hwR]; linarith
      have : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hjm, this]; linarith
  have hc : |s - ((a + j * w + w / 2 : ℚ) : ℝ)| ≤ ((w / 2 : ℚ) : ℝ) := by
    have e1 : (j : ℝ) * w ≤ s - a := by rwa [le_div_iff₀ hwR] at hjle
    have e2 : s - a ≤ (j + 1) * w := by rwa [div_le_iff₀ hwR] at hjge
    push_cast
    rw [abs_le]; constructor <;> nlinarith
  have hb := abs_pv_le hc (pshift p (a + j * w + w / 2))
  rw [pv_pshift] at hb
  have hB : ((pieceB p a w j : ℚ) : ℝ) ≤ B := by exact_mod_cast h j hj
  unfold pieceB at hB
  rw [show ((a + j * w + w / 2 : ℚ) : ℝ) + (s - ((a + j * w + w / 2 : ℚ) : ℝ)) = s by ring] at hb
  linarith

/-- The two polynomials the check bounds on pieces of `[-1/2, 1/2]`: `P - G` and `G - L0`. -/
def dP (P : List ℚ) (G : TMod) : List ℚ := padd P (psmul (-1) G.p)
def dL (G : TMod) (L0 : ℚ) : List ℚ := padd G.p [-L0]

/-- **The check**, from bounds on `mE` and `mL` pieces: `P` within `E` of `Γ(3 + h)`, and
`Lo ≤ Γ(3 + h)`, on `|h| ≤ 1/2`. -/
theorem base_spec {P : List ℚ} {G : TMod} {E Lo L0 : ℚ} {mE mL : ℕ} (hG0 : GammaTM G)
    (hmE : 0 < mE) (hmL : 0 < mL)
    (hE : ∀ i < mE, pieceB (dP P G) (-1 / 2) (1 / mE) i ≤ E - G.e)
    (hL : ∀ i < mL, pieceB (dL G L0) (-1 / 2) (1 / mL) i ≤ L0 - Lo - G.e) {h : ℝ}
    (hh : |h| ≤ 1 / 2) : |pv P h - Real.Gamma (3 + h)| ≤ E ∧ (Lo : ℝ) ≤ Real.Gamma (3 + h) := by
  have hG := hG0 h (by push_cast; exact hh)
  simp only at hG
  have hs1 : (((-1 / 2 : ℚ)) : ℝ) ≤ h := by have := (abs_le.1 hh).1; push_cast; linarith
  have hs2 : ∀ m : ℕ, 0 < m → h ≤ ((-1 / 2 : ℚ) : ℝ) + m * ((1 / m : ℚ) : ℝ) := by
    intro m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have := (abs_le.1 hh).2; push_cast; field_simp; linarith
  have b1 := abs_pv_le_of_pieces (by positivity) hmE hE hs1 (hs2 mE hmE)
  have b2 := abs_pv_le_of_pieces (by positivity) hmL hL hs1 (hs2 mL hmL)
  unfold dP at b1
  unfold dL at b2
  rw [pv_padd, pv_psmul] at b1
  rw [pv_padd] at b2
  simp only [pv_cons, pv_nil, mul_zero, add_zero] at b2
  push_cast at b1 b2
  constructor
  · have e : pv P h - Real.Gamma (3 + h) = (pv P h + -1 * pv G.p h) - (Real.Gamma (3 + h) - pv G.p h) := by
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  · have := (abs_le.1 b2).1
    have := (abs_le.1 hG).1
    linarith

end Mathri.Tgamma
