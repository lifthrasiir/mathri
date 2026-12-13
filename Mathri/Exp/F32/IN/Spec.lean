/-
`expf_in`: the interval shell of `Mathri.Exp2.F32.IN.Fn` around the binary32 `exp` kernel, a
strict enclosure of `e^x` (`Mathri.F32.EnclX`) under the strict axiom `Mathri.TMD.expf_in_tmd`
(`efInFn_spec`).

The thresholds: from `0x1.62e430p6` up (above `128·log 2`) `[largest finite, +∞]`; below
`-0x1.9d1d9ep6` (`x ≤ -0x1.9d1da0p6 < -149·log 2`) `[+0, 2^-149]`, strictly inside. From the lower threshold up
`e^x ≥ 2^-149`, so the kernel's value rounds to a nonzero binary32.
-/
module

public import Mathri.Exp2.F32.IN.Spec
public import Mathri.Exp.F32.Spec
public import Mathri.Exp.F32.IN.TMD
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 8000

/-- The lower threshold of `expf_in`: below it, `x ≤ -149·log 2`. -/
def wLoEI32 : Nat := 0xc2ce8ecf

private theorem wLoEI_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits wLoEI32 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wLoEI32 : Binary32) = -13536975 / 2 ^ 17 := by
  have := Mathri.F32.of_decodes (w := wLoEI32) (q := -13536975 / 2 ^ 17) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- Below the lower threshold, `x/log 2 < -149`. -/
private theorem efI_lo {x : Binary32} (hx : F32.Fin32 x)
    (h : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoEI32 : Binary32)) :
    F32.val x / Real.log 2 < -149 := by
  rw [wLoEI_spec.2] at h
  have h1 := f32_succ17 hx (m := 13536975) (by norm_num) (by push_cast; linarith)
  have := log2_hi
  have : -149 * (Mathri.Real.ln2Hi : ℝ) > -(13536975 + 1) / 2 ^ 17 := by
    unfold Mathri.Real.ln2Hi; norm_num
  push_cast at h1
  rw [div_lt_iff₀ Mathri.Real.log2_pos]
  linarith

/-- From the lower threshold up, `x/log 2 ≥ -149`. -/
private theorem efI_lo' {x : Binary32}
    (h : F32.val (ExecFloat.Binary.ofNatBits wLoEI32 : Binary32) ≤ F32.val x) :
    -149 ≤ F32.val x / Real.log 2 := by
  rw [wLoEI_spec.2] at h
  rw [le_div_iff₀ Mathri.Real.log2_pos]
  have := log2_lo
  have : (-13536975 : ℝ) / 2 ^ 17 ≥ -149 * Mathri.Real.ln2Lo := by
    unfold Mathri.Real.ln2Lo; norm_num
  linarith

/-- From the upper threshold up, `x/log 2 ≥ 128`. -/
private theorem efI_hi {x : Binary32}
    (h : F32.val (ExecFloat.Binary.ofNatBits wHiE32 : Binary32) ≤ F32.val x) :
    128 ≤ F32.val x / Real.log 2 := by
  rw [wHiE_spec.2] at h
  rw [le_div_iff₀ Mathri.Real.log2_pos]
  have := log2_hi
  have : 128 * (Mathri.Real.ln2Hi : ℝ) < 11629080 / 2 ^ 17 := by
    unfold Mathri.Real.ln2Hi; norm_num
  linarith

/-- The interval program around the kernel of `E`. -/
def efInFn (E : EfWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, e2InIRG wHiE32 wLoEI32 (efKerIR E) ex H⟩

private theorem efInFn_run (E : EfWords) (ex : List (BitVec 32 × BitVec 32)) (name : String) (H : ExHash)
    (x : Binary32) : (efInFn E ex name H).run x =
      ((e2InFG wHiE32 wLoEI32 (efKerF E) ex x).1, (e2InFG wHiE32 wLoEI32 (efKerF E) ex x).2.1) := by
  rw [Fn1I.run, show (efInFn E ex name H).body = e2InIRG wHiE32 wLoEI32 (efKerIR E) ex H from rfl,
    e2InIRG_eval wHiE32 wLoEI32 (efKerIR_eval E) ex H x]

/-- **The strict enclosure of `e^x`**, given the strict axiom, with its hard cases as exceptions. -/
theorem efInFn_spec {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il)
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.ExpfInTMD hard)
    (hhard : e2InHardOK wHiE32 wLoEI32 (efKerF E) ex hard = true)
    (hsgn : hard.all (fun p => decide (p.2.1 < 2 ^ 31)) = true) :
    ExpSpec32In (efInFn E ex name H).run := by
  obtain ⟨hHf, -⟩ := wHiE_spec
  obtain ⟨hLf, -⟩ := wLoEI_spec
  refine ⟨fun x hx => ?_, in_special (efInFn_run E ex name H)⟩
  rw [efInFn_run]
  refine e2InFG_enclX (F := Real.exp) (B := Mathri.TMD.expfB) hHf hLf
    (fun x _ h => by rw [Mathri.Real.exp_eq_two_rpow]; exact max_lt_two_rpow (efI_hi h))
    (fun x hx h => by rw [Mathri.Real.exp_eq_two_rpow]; exact two_rpow_lt_m149 (efI_lo hx h))
    (fun x _ h => exp_tiny_lt h) (fun x hx h2 h1 _ => ?_) (fun x hx h2 h1 h3 => ?_) hex hhard hsgn
    x hx
  · have hlo : -150 < F32.val x / Real.log 2 := by linarith [efI_lo' h2]
    have hhi := ef_hi hx h1
    obtain ⟨kf, -⟩ := efKer_spec hI hx hlo (by linarith)
    obtain ⟨rf, rv, kb⟩ := efMain hI hx hlo hhi
    have hf : (2 : ℝ) ^ (-149 : ℤ) ≤ Real.exp (F32.val x) := by
      rw [Mathri.Real.exp_eq_two_rpow]; exact two_rpow_ge_m149 (efI_lo' h2)
    exact ⟨kf, rf, rv, kb, gt_m150_of_rel (c := 13 / 2 ^ 55) hf kb (by norm_num), hf⟩
  · have l0 := Mathri.Real.log2_pos
    have hlo := efI_lo' h2
    have hhi := ef_hi hx h1
    rw [le_div_iff₀ l0] at hlo
    rw [div_le_iff₀ l0] at hhi
    exact htmd x hx (by linarith) (by nlinarith) h3

end Mathri.Exp
