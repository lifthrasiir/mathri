/-
The double-double stage of the correctly rounded binary64 powers as a `Mathri.Pow.F64.Stage`, which
`Mathri.Pow.F64.CR.LnInst` puts between the fast path and the integer path.
-/
module

public import Mathri.Pow.F64.CR.Stage
public import Mathri.Pow.F64.CR.DdFn
public import Mathri.Pow.F64.CR.DdTable
public import Mathri.Exp2.F64.P0.Table
import Mathri.Pow.F64.CR.DdZiv
import Mathri.Pow.F64.Core
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.Dd

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `2^X` for `|X| ≤ 1013` is far below the overflow threshold. -/
theorem rpow_lt_ovf {X : ℝ} (h : |X| ≤ 1013) : |(2 : ℝ) ^ X| < ovf64 := by
  rw [abs_of_pos (Mathri.Real.two_rpow_pos _), ovf64_def]
  have h1 : (2 : ℝ) ^ X ≤ 2 ^ ((1013 : ℕ) : ℝ) :=
    Mathri.Real.two_rpow_le (by push_cast; exact (abs_le.1 h).2)
  rw [Real.rpow_natCast] at h1
  have h2 : (2 : ℝ) ^ 1013 + 2 ^ 970 < 2 ^ 1024 := by norm_num
  linarith only [h1, h2]

/-- **The double-double stage**, on the table `T` of the logarithm and the table `E` of `exp2_p0`. -/
def stage {T E : List (BitVec 64)} (hT : ddTabOK T = true) (hE : Mathri.Exp2.p0TabOK E = true)
    (hE' : ddExpOK E = true) : Stage where
  ir := ddIR T E
  run := ddRun T E
  eval x y ρ := ddIR_eval T E x y ρ
  noFail := rfl
  sound x y fx hx hx1 fy y1 y2 h := by
    have hpow : powR (val x) (val y) = (2 : ℝ) ^ (val y * Real.logb 2 (val x)) :=
      pd_rpow (lt_of_lt_of_le (two_zpow_pos _) hx)
    obtain ⟨f, v, hX⟩ := ddRun_spec hT hE hE' fx hx hx1 fy y1 y2 h
    rw [hpow]
    exact ⟨rpow_lt_ovf hX, f, v⟩

end Mathri.Pow.F64.Dd
