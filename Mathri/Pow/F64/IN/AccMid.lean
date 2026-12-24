/-
`pow_in`'s accurate path with the double-double mid path in front (`paAccInMid`): the mid path's
word where it encloses `x^y` (`Mathri.Pow.paMidIn_spec`), else the integer path `paAccInIR`'s
(`PaInRef`).
-/
module

public import Mathri.Pow.F64.CR.AccMidSpec
public import Mathri.Pow.F64.IN.AccCall
import Mathri.IR.LinNoFail

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (L64Words L64Inst l2TabOKG DdWords ddQOK)
open Mathri.Exp2 (E64Words E64Inst)

/-- `pow_in`'s accurate path: the double-double mid path (without FMA for `nf`), with the integer
path `paAccInIR D` (the C function `pow_accurate_in_int`) behind it. -/
def paAccInMid (nf : Bool) (L : L64Words) (E : E64Words) (Q : DdWords) (D : PAccData) :
    Exp [.u64, .u64, .u64] .u64 :=
  if nf then paMidAccIR "pow_mid_in_nofma" "pow_accurate_in_int" (paMidInNIR L E Q)
    (paAccInIR D [.u64, .u64, .u64])
  else paMidAccIR "pow_mid_in" "pow_accurate_in_int" (paMidInIR L E Q)
    (paAccInIR D [.u64, .u64, .u64])

/-- `paAccInMid` never fails. -/
theorem paAccInMid_nf (pool : ℕ → Binary32) (nf : Bool) (L : L64Words) (E : E64Words)
    (Q : DdWords) (D : PAccData) (ρ : Env [.u64, .u64, .u64]) :
    (paAccInMid nf L E Q D).failsP pool ρ = false := by
  have h : ∀ ρ, (paAccInIR D [.u64, .u64, .u64]).failsP pool ρ = false := fun ρ =>
    Exp.failsP_of_hasFail _ _ (Mathri.IR.Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ
  cases nf
  · exact paMidAccIR_fails _ _ pool (fun ρ => match ρ with
        | .cons W (.cons Y (.cons Ew .nil)) => paMidInIR_fails L E Q pool W Y Ew) h _
  · exact paMidAccIR_fails _ _ pool (fun ρ => match ρ with
        | .cons W (.cons Y (.cons Ew .nil)) => paMidInNIR_fails L E Q pool W Y Ew) h _

/-- **`paAccInMid` is the integer path unless the mid path encloses `x^y`.** -/
theorem paAccInMid_ref (pool : ℕ → Binary32) (nf : Bool) {L : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) (D : PAccData) : PaInRef pool D (paAccInMid nf L E Q D) := by
  intro ax y hx hpos fy
  unfold pcAccF paAccInMid
  cases nf
  · simp only [Bool.false_eq_true, ite_false, paMidAccIR_eval, paMidInIR_eval]
    split_ifs with h
    · exact Or.inl rfl
    · exact Or.inr (paMidIn_spec hI htab hE hQ hx hpos fy h)
  · simp only [ite_true, paMidAccIR_eval, paMidInNIR_eval]
    split_ifs with h
    · exact Or.inl rfl
    · exact Or.inr (paMidInN_spec hI htab hE hQ hx hpos fy h)

end Mathri.Pow
