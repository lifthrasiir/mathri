/-
The cells of `log Γ` of the accurate path of the correctly rounded binary64 `lgamma` and `tgamma`:
on `|z| ≤ r` around a center `c > r`, a polynomial `P(z) = Σ A k·z^k/2^192` (the coefficients signed
multiples of `2^-192`) within `2^-150` of `log Γ(c + z)`.

The check (`GCellA.ok`), on rationals: the Taylor model `Mathri.Real.lgTMK` of
`log Γ(c + h) - log Γ(c)` and FloatLib's enclosure `[lo, hi]` of `log Γ(c)` give

    |P(z) - log Γ(c + z)| ≤ pabs(P - lo - T, r) + T.e + (hi - lo)

(`GCellA.ok_spec`). The centers are `2^e·(1 + i/8)`, `r = 2^e/16` (`1` for `c = 32`); the program
finds the cell of `a` by rounding `8·(a/2^e - 1)`.
-/
module

public import Mathri.Real.LogGammaTMK
public import Mathri.Real.ListPoly
public import FloatLib.Numerics.Enclosure.Special.Gamma

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real FloatLib.Numerics

/-- A cell: center `c`, radius `r`, the coefficients `A` (times `2^192`), and the parameters of the
Taylor model (`N` terms, enclosures at precision `n`, midpoints at `2^-K`, partial sums of `ζ` at
`2^-B`) and of the enclosure of `log Γ(c)` (precision `p`). -/
structure GCellA where
  c : ℚ
  r : ℚ
  A : List ℤ
  N : ℕ
  n : ℕ
  K : ℕ
  B : ℕ
  p : ℕ

namespace GCellA

/-- The polynomial, on rationals. -/
def P (g : GCellA) : List ℚ := g.A.map fun a => (a : ℚ) / 2 ^ 192

/-- The Taylor model of `log Γ(c + h) - log Γ(c)` on `|h| ≤ r`. -/
def T (g : GCellA) : TMod :=
  if h : 0 < g.c then lgTMK g.B g.c g.r h g.N g.n g.K else ⟨[], 0⟩

/-- The enclosure of `log Γ(c)`. -/
def I (g : GCellA) : RationalInterval := Enclosure.lgamma g.c g.p

/-- `P - lo - T`. -/
def D (g : GCellA) : List ℚ := padd g.P (psmul (-1) (padd [g.I.lo] g.T.p))

/-- The bound on `|P(z) - log Γ(c + z)|`. -/
def err (g : GCellA) : ℚ := pabs g.D g.r + g.T.e + (g.I.hi - g.I.lo)

/-- The check of a cell. -/
def ok (g : GCellA) : Bool :=
  decide (0 < g.r) && decide (g.r < g.c) && decide (g.err ≤ 1 / 2 ^ 150)

end GCellA

/-- **A cell of `log Γ`**: within `2^-150` of `log Γ(c + z)` on `|z| ≤ r`. -/
theorem GCellA.ok_spec {g : GCellA} (hok : g.ok = true) {z : ℝ} (hz : |z| ≤ g.r) :
    |pv g.P z - Real.log (Real.Gamma (g.c + z))| ≤ 1 / 2 ^ 150 := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hr, hrc⟩, herr⟩ := hok
  have hc : 0 < g.c := hr.trans hrc
  have hT : g.T = lgTMK g.B g.c g.r hc g.N g.n g.K := by simp [T, hc]
  have htm := tm_lgTMK g.B hc hr.le hrc g.N g.n g.K z hz
  rw [← hT] at htm
  have hpole : ∀ m : ℕ, g.c ≠ -(m : ℚ) := fun m e => by
    have : (0 : ℚ) ≤ m := Nat.cast_nonneg m; linarith only [this, e, hc]
  obtain ⟨hI1, hI2⟩ := (Enclosure.lgamma_spec hpole g.p).1
  rw [lgamma_eq_log_abs] at hI1 hI2
  have hcR : (0 : ℝ) < g.c := by exact_mod_cast hc
  rw [abs_of_pos (Real.Gamma_pos_of_pos hcR)] at hI1 hI2
  have hD : pv g.D z = pv g.P z - (g.I.lo + pv g.T.p z) := by
    rw [D, pv_padd, pv_psmul, pv_padd]; simp only [pv_cons, pv_nil]; push_cast; ring
  have hb := abs_pv_le hz g.D
  have herrR : (pabs g.D g.r : ℝ) + g.T.e + (g.I.hi - g.I.lo) ≤ 1 / 2 ^ 150 := by
    have := (Rat.cast_le (K := ℝ)).2 herr
    simpa [err] using this
  have e : pv g.P z - Real.log (Real.Gamma (g.c + z)) =
      pv g.D z + (g.I.lo - Real.log (Real.Gamma g.c)) -
        (Real.log (Real.Gamma (g.c + z)) - Real.log (Real.Gamma g.c) - pv g.T.p z) := by
    rw [hD]; ring
  have h2 : |(g.I.lo : ℝ) - Real.log (Real.Gamma g.c)| ≤ g.I.hi - g.I.lo := by
    unfold I at *
    rw [abs_le]; constructor <;> linarith only [hI1, hI2]
  rw [e]
  have a := abs_sub (pv g.D z + (g.I.lo - Real.log (Real.Gamma g.c)))
    (Real.log (Real.Gamma (g.c + z)) - Real.log (Real.Gamma g.c) - pv g.T.p z)
  have b := abs_add_le (pv g.D z) (g.I.lo - Real.log (Real.Gamma g.c))
  linarith only [a, b, hb, h2, htm, herrR]

end Mathri.Lgamma
