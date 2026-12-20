/-
`mathri_rootnf_p0` without FMA: within an ulp with no axiom. The core of the FMA-free `powf_p0`
(`Mathri.Pow.F32.Inst.magP0`: the kernel of `log2f`, the core of `exp2f`, `E` within `2^-41`) on
`|x|` and `1/(double)n`, in the shell of `rootnf`.
-/
module

public import Mathri.Rootn.F32.P0.Spec
public import Mathri.Pow.F32.Inst

@[expose] public section

namespace Mathri.Rootn

open Mathri.F64 FloatLib.Floats Mathri.Pow
open Mathri.Exp2 (E2Words E2Inst)

/-- **The faithful core of `rootnf` without FMA** (`Mathri.Pow.pwMag` with the tail `RN32(E)`). -/
theorem rootMagNF_p0 {lg : Binary32 → Binary64} (hL : PwLogSpec lg) {E : E2Words}
    {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5) {ax : BitVec 32}
    (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax)) {n : BitVec 64} (hn : n ≠ 0) :
    (pwMag lg E pwTailP0 ax (ydOf n)).toNat < 2 ^ 31 ∧
      Close32 (ofW32 (pwMag lg E pwTailP0 ax (ydOf n))) (F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)) 0 := by
  obtain ⟨hyf, hyb, -⟩ := ydOf_spec hn
  have hy : |val (ydOf n)| ≤ 2 ^ (128 : ℤ) := by
    have : |1 / (n.toInt : ℝ)| ≤ 1 := by
      have h1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (fun h => hn (BitVec.eq_of_toInt_eq (by rw [h]; rfl)))
      rw [abs_div, abs_one, div_le_one (by linarith)]; exact h1
    have := abs_sub_abs_le_abs_sub (val (ydOf n)) (1 / (n.toInt : ℝ))
    have h2 : (1 : ℝ) + 1 / 2 ^ 51 ≤ 2 ^ (128 : ℤ) := by norm_num
    linarith
  obtain ⟨htf, hlo, hhi, hmid⟩ := pwCore_specG hL hE hxf hx0 hyf hy
  have hc : CoreSpec (F32.val (ofW32 ax)) (val (ydOf n)) (pwT lg ax (ydOf n)) (pwE E) := by
    refine ⟨htf, hlo, hhi, fun a b => ?_⟩
    obtain ⟨f, e⟩ := hmid a b
    have hR := Real.rpow_pos_of_pos hx0 (val (ydOf n))
    exact ⟨f, e.trans (mul_le_mul_of_nonneg_right (by norm_num) hR.le)⟩
  exact rootWord_p0 hx0 (Mathri.Log2.abs_logb2_le hxf hx0) hn hc

/-- **`rootnf` within an ulp without FMA**, with no axiom. -/
theorem rootnfNF_p0 {lg : Binary32 → Binary64} (hL : PwLogSpec lg) {E : E2Words}
    {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5) :
    RootnSpec32 (rootnfQG (pwMag lg E pwTailP0)) 0 := by
  rw [rootnfQG_eq]
  refine ⟨fun x n hd => ?_, rootnfG_ends _⟩
  refine (rootnfG_dom _ (fun z r => r ≠ 0 ∧ Close32 z r 0)
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, close32_neg hm h.1 h.2⟩)
    (fun hn ax h1 h2 => ?_) hd).2
  obtain ⟨hm, hc⟩ := rootMagNF_p0 hL hE h1 h2 hn
  exact ⟨hm, (Real.rpow_pos_of_pos h2 _).ne', hc⟩

end Mathri.Rootn

namespace Mathri.Rootn.F32.P0.NoFma

open Mathri.Rootn Mathri.Pow Mathri.IR

def rootnf_p0 : CertifiedRootnf where
  fn := ⟨"mathri_rootnf_p0", rootnfQIRG "rootnf_p0_slow" Pow.F32.Inst.magP0⟩
  p := 0
  theorem_ := "Mathri.Rootn.F32.P0.NoFma.rootnf_p0"
  sound := by
    have h : (⟨"mathri_rootnf_p0", rootnfQIRG "rootnf_p0_slow" Pow.F32.Inst.magP0⟩ : Fn2N).run =
        rootnfQG (pwMag (pwLog Log2.F32.Inst.W) Exp2.F32.Inst.W pwTailP0) :=
      funext fun x => funext fun n => rootnfQIRG_eval _ Pow.F32.Inst.magP0_ok x n
    rw [h]
    exact rootnfNF_p0 (pwLog_spec Log2.F32.Inst.inst) Exp2.F32.Inst.inst

end Mathri.Rootn.F32.P0.NoFma
