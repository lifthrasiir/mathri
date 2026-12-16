/-
The words of a tier of the binary32 `asinhf_pN`, `acoshf_pN` and `atanhf_pN`
(`Mathri.Asinh.F32.Pn.Fn`, `AhWords`) and the obligations of the polynomials of its small arms
(`AsFit`, `AcFit`, `AtFit`), checked by the kernel in the tier's `Data` (what they give is in
`Mathri.Asinh.F32.Pn.FitReal`):

* `asinh`: with `w = 1 + t·Q(t)`, `t = a²`, `sinh(a·w)/a - 1` to degree 9 is the polynomial `E`
  in `t` (`shH`); `|E| ≤ ε` puts `a·w` within `(ε + 2^-28)·a` of `arsinh a` (`as_fit`), since
  `sinh x - x` grows.
* `acosh`: `arcosh(1 + t) = 2·arsinh b`, `b = √(t/2)`, and `√(2t)·(1 + t·R(t)) = 2b·w` with
  `w = 1 + 2u·R(2u)`, `u = b²` (`ac_fit`).
* `atanh`: `w = 1 + t·Q(t)` against the series of `artanh a/a` to degree 15 (`thS`), whose
  remainder is at most `a^17/(1 - a)` (`at_fit`).
-/
module

public import Mathri.Log2.F32.PnKernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.Log2

/-- The words of a tier: the log kernel `L` (`C = RN(log 2)` and `P`), and the polynomials of the
small arms, `Qs` (`asinh`), `Qt` (`atanh`) and `R` (`acosh`), lowest degree first. -/
structure AhWords where
  L : LP32Words
  qs : List Nat
  qt : List Nat
  rc : List Nat

/-- The rationals `qs` as reals. -/
def qR (qs : List ℚ) : List ℝ := qs.map (fun q : ℚ => (q : ℝ))

/-- `sinh(a·w)/a` to degree 9, `t = a²`. -/
noncomputable def shH (w t : ℝ) : ℝ :=
  w + t * w ^ 3 / 6 + t ^ 2 * w ^ 5 / 120 + t ^ 3 * w ^ 7 / 5040 + t ^ 4 * w ^ 9 / 362880

/-- `artanh a/a` to degree 15, `t = a²`. -/
noncomputable def thS (t : ℝ) : ℝ :=
  1 + t / 3 + t ^ 2 / 5 + t ^ 3 / 7 + t ^ 4 / 9 + t ^ 5 / 11 + t ^ 6 / 13 + t ^ 7 / 15

/-- The obligations of the small arm of `asinhf`: the words `ws` decode to `Q`, and `sinh(a·w)/a`
is within `ε` of `1` for `a² ≤ B`. -/
structure AsFit (ws : List Nat) (Q E : List ℚ) (B ε : ℚ) : Prop where
  dec : lp32Dec ws Q = true
  eq : ∀ t : ℝ, hornR (qR E) t = shH (1 + t * hornR (qR Q) t) t - 1
  bnd : ∀ t ∈ Set.Icc (0 : ℝ) B, |hornR (qR E) t| ≤ ε

/-- The obligations of the small arm of `acoshf`, in `u = (x - 1)/2 ≤ B`. -/
structure AcFit (ws : List Nat) (R E : List ℚ) (B ε : ℚ) : Prop where
  dec : lp32Dec ws R = true
  eq : ∀ u : ℝ, hornR (qR E) u = shH (1 + 2 * u * hornR (qR R) (2 * u)) u - 1
  bnd : ∀ u ∈ Set.Icc (0 : ℝ) B, |hornR (qR E) u| ≤ ε

/-- The obligations of the small arm of `atanhf`, against the series, for `a² ≤ B`. -/
structure AtFit (ws : List Nat) (Q D : List ℚ) (B ε : ℚ) : Prop where
  dec : lp32Dec ws Q = true
  eq : ∀ t : ℝ, hornR (qR D) t = 1 + t * hornR (qR Q) t - thS t
  bnd : ∀ t ∈ Set.Icc (0 : ℝ) B, |hornR (qR D) t| ≤ ε

end Mathri.Asinh
