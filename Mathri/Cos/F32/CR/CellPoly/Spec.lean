/-
The CellPoly `cosf` in round-to-nearest (docs/cellpoly.md, docs/cosf.md): a function that rounds
`cos x` in `.nearest` on every finite input (`Mathri.Sin.CosSpec32RM .nearest`) keeps the family's
promise `.cr` (`CosSpecCR`). The program and its proof are those of the CellPoly `sinf`
(`Mathri.Sin.F32.CR.CellPoly.Spec`), with `cos = true`.
-/
module

public import Mathri.Cos.Spec
public import Mathri.Sin.F32.CR.CellPoly.Spec

@[expose] public section

namespace Mathri.Cos

open FloatLib.Floats

/-- **Round-to-nearest**: the promise `.cr` of `cosf` (`CosSpecCR`). -/
theorem cosSpecCR_of_RM {f : Binary32 → Binary32} (h : Mathri.Sin.CosSpec32RM .nearest f) :
    CosSpecCR f :=
  ⟨fun x hx => Mathri.Sin.scp_rn (h.1 x hx) (Real.abs_cos_le_one _), h.2⟩

/-- **Round-to-nearest from the promise `.cr`**: the current `mathri_cosf_cr` keeps
`CosSpec32RM .nearest`. -/
theorem cosSpecRM_of_CR {W : Mathri.Sin.ScpWords} {E : List (ℕ × ℕ)} {H : Mathri.IR.ExHash}
    {near : List (ℕ × ℕ)} {cq : List ℚ} {a : Mathri.Sin.ScpAcc} {b : ℚ} {rest : List ℚ}
    (h : Mathri.Sin.ScpOK true W E H near cq a b rest) {f : Binary32 → Binary32}
    (hf : CosSpecCR f) : Mathri.Sin.CosSpec32RM .nearest f := by
  refine ⟨fun x hx => ?_, hf.2⟩
  have hg : 2 ^ (-150 : ℤ) < |Real.cos (F32.val x)| := by
    by_cases h0 : F32.val x = 0
    · rw [h0, Real.cos_zero, abs_one]; norm_num
    · simpa [Mathri.Sin.scpFun] using Mathri.Sin.scpFun_gt h hx h0
  exact Mathri.Sin.scp_isRound_rn (Real.abs_cos_le_one _) hg (hf.1 x hx)

end Mathri.Cos
