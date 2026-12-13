/-
`logf_in`: the interval shell of `Mathri.Log2.F32.IN.Fn` around the binary32 `log` kernel, a
strict enclosure of `log x` under the strict axiom `Mathri.TMD.logf_in_tmd` (`lfInFn_spec`).
-/
module

public import Mathri.Log2.F32.IN.Spec
public import Mathri.Log.F32.Spec
public import Mathri.Log.F32.IN.TMD

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Exp2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

/-- The kernel's value is finite (as in `lfMain`). -/
private theorem lfKer_fin {W : L2Words} {c1 c2 c3 c4 c5 c6 c7 : ℚ} (hI : L2Inst W c1 c2 c3 c4 c5 c6 c7)
    {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) : Fin64 (lfKerF W x) := by
  obtain ⟨hf, hb⟩ := l2Ker_spec hI hx hpos
  obtain ⟨fL, hL⟩ := ln2w_spec
  set ℓ2 := Real.logb 2 (F32.val x)
  set c : ℝ := if |F32.val x - 1| < 1 / 32 then 7 else 7 / 4 with hcd
  have hc0 : 0 ≤ c := by rw [hcd]; split_ifs <;> norm_num
  have hc7 : c ≤ 7 := by rw [hcd]; split_ifs <;> norm_num
  have hℓ150 : |ℓ2| ≤ 150 := abs_logb2_le hx hpos
  have hη : η ≤ 1 / 2 ^ 1000 := by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : u = 1 / 2 ^ 53 := by norm_num
  rw [hu] at hb
  set y2 := val (l2KerF W x)
  set L := val (F64.f64w wLn2)
  have hy2 : |y2| ≤ 152 := by
    have := abs_sub_abs_le_abs_sub y2 ℓ2
    have : c * (1 / 2 ^ 53) * |ℓ2| ≤ 1 := by nlinarith only [hc7, hc0, hℓ150, abs_nonneg ℓ2]
    linarith only [hb, this, ‹|y2| - |ℓ2| ≤ |y2 - ℓ2|›, hℓ150, hη]
  have hL1 : |L| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub L (Real.log 2)
    rw [abs_of_pos Mathri.Real.log2_pos] at this
    linarith only [this, hL, Mathri.Real.log2_lt]
  exact mul_fin hf fL (by
    rw [abs_mul]
    have : |y2| * |L| ≤ 152 * 1 := mul_le_mul hy2 hL1 (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num))

/-- The interval program around the kernel of `W`. -/
def lfInFn (W : L2Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, l2InShellIR (lfKerIR W) ex H⟩

private theorem lfInFn_run (W : L2Words) (ex : List (BitVec 32 × BitVec 32)) (name : String) (H : ExHash)
    (x : Binary32) : (lfInFn W ex name H).run x =
      ((l2InShell (lfKerF W) ex x).1, (l2InShell (lfKerF W) ex x).2.1) := by
  rw [Fn1I.run, show (lfInFn W ex name H).body = l2InShellIR (lfKerIR W) ex H from rfl,
    l2InShellIR_eval (lfKerIR_eval W) ex H x]

/-- **The strict enclosure of `log x`**, given the strict axiom, with its inexact hard cases as
exceptions. -/
theorem lfInFn_spec {W : L2Words} {c1 c2 c3 c4 c5 c6 c7 : ℚ} (hI : L2Inst W c1 c2 c3 c4 c5 c6 c7)
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : ExHash} {hard : List (ℕ × ℕ × ℕ)}
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.LogfInTMD hard)
    (hhard : l2InHardOK (lfKerF W) ex hard = true)
    (hone : l2InHardOK (lfKerF W) ex [(0x3f800000, 0, 0)] = true) :
    LogSpec32In (lfInFn W ex name H).run := by
  refine ⟨fun x hx hpos => ?_, l2InShell_ends (lfInFn_run W ex name H)⟩
  rw [lfInFn_run]
  refine l2InShell_enclX (F := Real.log) (B := Mathri.TMD.logfB) Real.log_one
    (fun x hx hpos h1 => ?_) htmd hex hhard hone x hx hpos
  obtain ⟨rf, rv, -, kb⟩ := lfMain hI hx hpos
  obtain ⟨-, -, hl⟩ := log_ok x hx hpos
  refine ⟨lfKer_fin hI hx hpos, rf, rv, kb h1, gt_m150_of_abs
    (c := (if |F32.val x - 1| < 1 / 32 then (9 : ℝ) else 4) / 2 ^ 53)
    ((show (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 ^ 26 by norm_num).trans (hl h1)) (kb h1)
    (by split_ifs <;> norm_num), lt_of_lt_of_le (by norm_num) (hl h1)⟩

end Mathri.Log
