/-
The kernel of the CellPoly `mathri_expf_cr` in any rounding mode `m` (`Mathri.Exp.efKerM` with
the coefficients of tools/cellpoly), against the real value of its own polynomial: for a finite
binary32 `x` with `-150 < x/log 2 < 129`, the reduction in `m` (`Mathri.Exp.efRedM`) gives `k` and a
binary64 `r` with `|r| ≤ 1/63` and `|r - (x/log 2 - k/64)| ≤ 2^-56`, and the result is within
`2^-51·Q` of

    Q = T[k mod 64]·2^⌊k/64⌋·(1 + P(r)),     P(r) = r·(c1 + r·(c2 + … + r·c5))

(`efCPKer_spec`), from the core of `mathri_exp2f_cr` in any mode (`Mathri.Exp2.e2CoreCP_spec`).
-/
module

public import Mathri.Exp.F32.AnyMode.Red
public import Mathri.Exp2.F32.CR.Err
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats
open Mathri.IR (Mode)

/-- **The kernel in any mode**, against the real value of its polynomial at the reduced `r`. -/
theorem efCPKer_spec (m : Mode) {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : CPInst E.W c1 c2 c3 c4 c5) (hR : EfRedInst E n il) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : -150 < F32.val x / Real.log 2) (hhi : F32.val x / Real.log 2 < 129) :
    ∃ k : ℤ, ∃ r : ℝ, |r| ≤ 1 / 63 ∧ |r - (F32.val x / Real.log 2 - k / 64)| ≤ 1 / 2 ^ 56 ∧
      Fin64 (efKerM m E x) ∧
      |val (efKerM m E x) - e2CPQ E.W c1 c2 c3 c4 c5 k r| ≤
        1 / 2 ^ 51 * e2CPQ E.W c1 c2 c3 c4 c5 k r := by
  obtain ⟨k, hk1, hk2, hrf, hra, hrd, hbits⟩ := efRedM m hR hx hlo hhi
  obtain ⟨hf, he, -⟩ := e2CoreCP_spec m hI (toNatBits_lt64 _) (by omega) (by omega) hbits hrf hra
  exact ⟨k, _, hra, hrd, hf, he⟩

end Mathri.Exp
