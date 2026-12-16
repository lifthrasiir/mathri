/-
The instances of the binary64 `log2_pN` and `log_pN` (`Mathri.Log2.LR64Inst`) serve their FMA-free
programs: the obligations hold for any program of the polynomial with the same coefficients
(`LR64Inst.ofQc`).
-/
module

public import Mathri.Log2.F64.PnCore

@[expose] public section

namespace Mathri.Log2

/-- An instance's obligations hold for any program of its polynomial with the same coefficients. -/
theorem LR64Inst.ofQc {b2 : Bool} {P : LR64Words} {Q : LRQ} {c c0 φ : ℚ} {p : ℕ}
    (hI : LR64Inst b2 P Q c c0 φ p) (Q' : LRQ) (h : Q'.Qc = Q.Qc) : LR64Inst b2 P Q' c c0 φ p where
  dec := hI.dec
  base := hI.base
  tab := hI.tab
  φb := hI.φb
  poly := by rw [h]; exact hI.poly
  acc := hI.acc

end Mathri.Log2
