/-
The FMA-free binary32 `sinpi`, `cospi` and `tanpi` in binary32 arithmetic: the program of
`Mathri.Pi.F32.PolyFn` with each FMA a product and a sum (`nf = true`), on the kernels of
`Mathri.Pi.F32.NoFma.PolyCert`. `mathri_{sin,cos}pif_p2` and `mathri_tanpif_p3`.
-/
module

public import Mathri.Pi.F32.Spec
public import Mathri.Pi.F32.NoFma.PolyCert

@[expose] public section

namespace Mathri.Pi.F32.NoFma

open Mathri.Pi Mathri.Pi.F32.NoFma.PolyCert

theorem bound (fn : PiFn) (p : ℤ) (h : match fn with
    | .tan => (84 / 25 + 129 / 50 : ℝ) + 2 ≤ 2 ^ p ∧ (4 : ℝ) ≤ 2 ^ p
    | _ => (84 / 25 : ℝ) ≤ 2 ^ p ∧ (179 / 100 : ℝ) ≤ 2 ^ p ∧ (2 : ℝ) ≤ 2 ^ p) :
    PQBound εs εc εa fn p := by
  have e : ∀ x : ℝ, x / 2 ^ 24 * 2 ^ 24 = x := fun x => by ring
  cases fn <;> simp only [PQBound, εs, εc, εa, e] at h ⊢
  · exact h
  · exact ⟨h.1, h.2.1⟩
  · rw [show (84 / 25 / 2 ^ 24 + 129 / 50 / 2 ^ 24 : ℝ) * 2 ^ 24 = 84 / 25 + 129 / 50 by ring]
    exact h

def sinpif_p2 : CertifiedPi32 where
  which := .sin
  fn := pqFn true ksIR kcIR wPI32 .sin "mathri_sinpif_p2"
  p := some 2
  theorem_ := "Mathri.Pi.F32.NoFma.sinpif_p2"
  sound := pqFn_spec ksIR_ok kcIR_ok ker_ok (bound .sin 2 (by norm_num)) _

def cospif_p2 : CertifiedPi32 where
  which := .cos
  fn := pqFn true ksIR kcIR wPI32 .cos "mathri_cospif_p2"
  p := some 2
  theorem_ := "Mathri.Pi.F32.NoFma.cospif_p2"
  sound := pqFn_spec ksIR_ok kcIR_ok ker_ok (bound .cos 2 (by norm_num)) _

def tanpif_p3 : CertifiedPi32 where
  which := .tan
  fn := pqFn true ksIR kcIR wPI32 .tan "mathri_tanpif_p3"
  p := some 3
  theorem_ := "Mathri.Pi.F32.NoFma.tanpif_p3"
  sound := pqFn_spec ksIR_ok kcIR_ok ker_ok (bound .tan 3 (by norm_num)) _

end Mathri.Pi.F32.NoFma
