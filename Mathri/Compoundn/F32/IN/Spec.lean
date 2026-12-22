/-
**`compoundnf_in` encloses `(1 + x)^n` strictly** (axiom `Mathri.TMD.compoundnf_in_tmd`).

The core (`Mathri.Compoundn.cmIN_spec`) returns a word of `Mathri.Pow.InN`: `n = 1` exactly, then
`compoundnf_cr`'s fast path with Ziv's test for intervals, and the slow path
(`cmSlowIn_spec`, through `cmSlowInBody_eval`) where it hands over. The shell (`cmfGI_dom`,
`cmfGI_ends`) does the rest.
-/
module

public import Mathri.Compoundn.F32.IN.Fn
public import Mathri.Compoundn.F32.IN.Shell
public import Mathri.Log2.F64.CR.AccSpec
import Mathri.Compoundn.F32.IN.Slow

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Pow
open Mathri.Log2 (L2Words CPWords CPC CPInst CPAcc l2TabOK L64Words L64Inst L64AccData L64AccOK)

/-- **`compoundnf_in`**: around a `log2f_cr` kernel, an exponential core within `3·2^-53` and the
accurate data of `pow`, the shell encloses `(1 + x)^n` strictly. -/
theorem compoundnf_inG {W : L2Words} {C : CPWords} {c : CPC}
    (htab : l2TabOK W.R W.Lh W.Ll = true) (hIc : CPInst C c) (hacc : CPAcc c)
    {ecF : BitVec 64 → Binary64 → Binary64}
    (hE : ∀ t : Binary64, Fin64 t → -151 ≤ val t → val t < 128 →
      Fin64 (cmE ecF t) ∧ |val (cmE ecF t) - (2 : ℝ) ^ val t| ≤ 3 / 2 ^ 53 * (2 : ℝ) ^ val t)
    {LW : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst LW c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK LW DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) :
    CompoundnSpec32In (fun x n => ((cmfGIW (cmIN W C ecF (cmSlowInF D)) x n).1,
      (cmfGIW (cmIN W C ecF (cmSlowInF D)) x n).2.1)) := by
  have hslow : ∀ x n, CompoundnDom32 x n → n ≠ 1#64 →
      -152 ≤ (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x) →
      (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x) ≤ 1289 / 10 →
      InN (cmSlowInF D x n).toNat ((1 + F32.val x) ^ n.toInt) := by
    intro x n hd h1 ht1 ht2
    have e : cmSlowInF D x n = cmSlowIn D x n := by
      unfold cmSlowInF
      exact cmSlowInBody_eval hI hDL hD hRn hLin hd ht1 ht2
    rw [e]
    exact cmSlowIn_spec hI hDL hD hRn hd h1 ht1 ht2
  have hends := cmfGI_ends (cmIN W C ecF (cmSlowInF D))
  refine ⟨fun x n hd => ?_, ?_, ?_⟩
  · dsimp only
    exact cmfGI_dom _ hd (cmIN_spec htab hIc hacc hE hslow hd)
  · dsimp only
    exact hends.1
  · dsimp only
    exact hends.2

end Mathri.Compoundn
