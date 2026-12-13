/-
The checks behind the obligations of the binary64 `atan2` accurate path's data
(`Mathri.Atan2.A2AccInst`): `T` and `PI2` against FloatLib's rational enclosures of the arctangent
and of `π/4`, which the kernel evaluates (`a2TabOK`, `a2PiOK`); the seeds and `Q` are those of the
binary64 `atan` (`A2AccInst.of_checks`).
-/
module

public import Mathri.Atan2.F64.CR.AccInst
public import Mathri.Atan.F64.CR.AccTab

@[expose] public section

namespace Mathri.Atan2

open FloatLib.Numerics Mathri.Atan

/-- `T[j]` within `3/4` of both ends of the enclosure of `arctan(j/128)·2^254` of degree `d`. -/
def a2TabOK (d j t : ℕ) : Bool :=
  let E := Enclosure.atan ((j : ℚ) / 128) d
  decide (|(t : ℚ) - E.lo * 2 ^ 254| ≤ 3 / 4) && decide (|(t : ℚ) - E.hi * 2 ^ 254| ≤ 3 / 4)

/-- `PI2` within `1` of both ends of the enclosure of `(π/2)·2^254` of degree `d`. -/
def a2PiOK (d : ℕ) (PI2 : ℕ) : Bool :=
  let E := Enclosure.piQuarter d
  decide (|(PI2 : ℚ) - 2 * E.lo * 2 ^ 254| ≤ 1) && decide (|(PI2 : ℚ) - 2 * E.hi * 2 ^ 254| ≤ 1)

private theorem a2_close_of_encl {v lo hi a c : ℝ} (hl : lo ≤ a) (hh : a ≤ hi) (h1 : |v - lo| ≤ c)
    (h2 : |v - hi| ≤ c) : |v - a| ≤ c := by
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [hl, hh, h1.1, h1.2, h2.1, h2.2]

private theorem a2TabOK_real {d : ℕ} {T : List ℕ} {j : ℕ} (h : a2TabOK d j (T.getD j 0) = true) :
    |(T.getD j 0 : ℝ) - Real.arctan (j / 128) * 2 ^ 254| ≤ 3 / 4 := by
  simp only [a2TabOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨c1, c2⟩ := Enclosure.contains_atan ((j : ℚ) / 128) d
  have h1' : |((T.getD j 0 : ℚ) : ℝ) - (((Enclosure.atan ((j : ℚ) / 128) d).lo * 2 ^ 254 : ℚ) : ℝ)|
      ≤ ((3 / 4 : ℚ) : ℝ) := by exact_mod_cast h1
  have h2' : |((T.getD j 0 : ℚ) : ℝ) - (((Enclosure.atan ((j : ℚ) / 128) d).hi * 2 ^ 254 : ℚ) : ℝ)|
      ≤ ((3 / 4 : ℚ) : ℝ) := by exact_mod_cast h2
  push_cast at h1' h2' c1 c2
  have hF : (0 : ℝ) ≤ 2 ^ 254 := by positivity
  exact a2_close_of_encl (mul_le_mul_of_nonneg_right c1 hF) (mul_le_mul_of_nonneg_right c2 hF)
    h1' h2'

private theorem a2PiOK_real {d PI2 : ℕ} (h : a2PiOK d PI2 = true) :
    |(PI2 : ℝ) - Real.pi / 2 * 2 ^ 254| ≤ 1 := by
  simp only [a2PiOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨c1, c2⟩ := Enclosure.contains_piQuarter d
  have h1' : |((PI2 : ℚ) : ℝ) - ((2 * (Enclosure.piQuarter d).lo * 2 ^ 254 : ℚ) : ℝ)| ≤ 1 := by
    exact_mod_cast h1
  have h2' : |((PI2 : ℚ) : ℝ) - ((2 * (Enclosure.piQuarter d).hi * 2 ^ 254 : ℚ) : ℝ)| ≤ 1 := by
    exact_mod_cast h2
  push_cast at h1' h2'
  have e : Real.pi / 2 * 2 ^ 254 = 2 * (Real.pi / 4) * 2 ^ 254 := by ring
  have hF : (0 : ℝ) ≤ 2 * 2 ^ 254 := by positivity
  rw [e]
  refine a2_close_of_encl ?_ ?_ h1' h2'
  · linarith only [mul_le_mul_of_nonneg_left c1 hF]
  · linarith only [mul_le_mul_of_nonneg_left c2 hF]

/-- The obligations from the kernel's checks, with the seeds and `Q` of the binary64 `atan`. -/
theorem A2AccInst.of_checks {E : ArcAccData} (hE : ArcAccInst E) {D : A2AccData} {d : ℕ}
    (hRD : D.RD = E.RD) (hQ : D.Q = E.Q) (ht : arcHolds (a2TabOK d) D.T 0 129)
    (hpi : a2PiOK d D.PI2 = true) : A2AccInst D :=
  A2AccInst.of_arc hE hRD hQ (fun j h => a2TabOK_real (ht j (Nat.zero_le j) (by omega)))
    (a2PiOK_real hpi)

end Mathri.Atan2
