/-
The FMA-free binary32 `sinpif_p1` and `cospif_p1`: the program of `Mathri.Pi.F32.PolyFn` with each
FMA of the reduction a product and a sum (`nf = true`), on the binary64 kernels of
`Mathri.Pi.F32.P1.NoFma.PolyCert`.
-/
module

public import Mathri.Pi.F32.Spec
public import Mathri.Pi.F32.P1.NoFma.PolyCert

@[expose] public section

namespace Mathri.Pi.F32.P1.NoFma

open Mathri.Pi Mathri.Pi.F32.P1.NoFma.PolyCert

theorem bound (fn : PiFn) (p : ℤ) (h : match fn with
    | .tan => (6 / 5 + 26 / 25 : ℝ) + 2 ≤ 2 ^ p ∧ (4 : ℝ) ≤ 2 ^ p
    | _ => (6 / 5 : ℝ) ≤ 2 ^ p ∧ (103 / 100 : ℝ) ≤ 2 ^ p ∧ (2 : ℝ) ≤ 2 ^ p) :
    PQBound εs εc εa fn p := by
  have e : ∀ x : ℝ, x / 2 ^ 24 * 2 ^ 24 = x := fun x => by ring
  cases fn <;> simp only [PQBound, εs, εc, εa, e] at h ⊢
  · exact h
  · exact ⟨h.1, h.2.1⟩
  · rw [show (6 / 5 / 2 ^ 24 + 26 / 25 / 2 ^ 24 : ℝ) * 2 ^ 24 = 6 / 5 + 26 / 25 by ring]
    exact h

def sinpif_p1 : CertifiedPi32 where
  which := .sin
  fn := pqFn true ksIR kcIR wPI32 .sin "mathri_sinpif_p1"
  p := some 1
  theorem_ := "Mathri.Pi.F32.P1.NoFma.sinpif_p1"
  sound := pqFn_spec ksIR_ok kcIR_ok ker_ok (bound .sin 1 (by norm_num)) _

def cospif_p1 : CertifiedPi32 where
  which := .cos
  fn := pqFn true ksIR kcIR wPI32 .cos "mathri_cospif_p1"
  p := some 1
  theorem_ := "Mathri.Pi.F32.P1.NoFma.cospif_p1"
  sound := pqFn_spec ksIR_ok kcIR_ok ker_ok (bound .cos 1 (by norm_num)) _

end Mathri.Pi.F32.P1.NoFma
