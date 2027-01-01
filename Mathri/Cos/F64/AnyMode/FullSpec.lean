/-
The programs of `Mathri.Sin.F64.AnyMode.Full` for `cos`, at the row `i + 64`: those of the `_pN` are faithful or
within 4 ulps in the directed modes on every finite `x` (`ahCos_spec`, `ahCos_sum`), that of `_cr` is NaN or
rounded in the mode (`ahCosCR_spec`), and the interval version on the same `h + l` encloses strictly in every
mode (`ahCosIn_spec`).
-/
module

public import Mathri.Sin.F64.AnyMode.Full
public import Mathri.Cos.F64.AnyMode.NoFma.Spec
import Mathri.Cos.F64.Lower
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Cos

open Mathri.IR Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

theorem ahCos_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wAhE2) (ahHL T.ws m 64#32 x).1 (ahHL T.ws m 64#32 x).2
        (Real.cos (val x)) (408 / 2 ^ 69) (371 / 2 ^ 69) ∧
      ∃ e B, NearDD (ahE x) (ahHL T.ws m 64#32 x).1 (ahHL T.ws m 64#32 x).2 (Real.cos (val x)) e B := by
  have := ahHL_near hok hcr m 64#32 hx hlo (by
    rw [sin_row]; exact d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)) (by
    rw [sin_row]; exact fun h => (cos_low_rel (onGrid_val hx) h).2)
  rwa [sin_row] at this

private theorem ahF_cos (ws : List (BitVec 64)) (fix : Bool) (m : Mode) (x : Binary64) :
    ahF ws true fix m x = if alt64Cond wAnLo x then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
      else ahEnd fix m (ahHL ws m 64#32 x).1 (ahHL ws m 64#32 x).2 := rfl

/-- **`cos` in the directed modes**, faithful. -/
theorem ahCos_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x) :
    Fin64 (ahF T.ws true true m x) ∧
      |val (ahF T.ws true true m x) - Real.cos (val x)| ≤ ulp (Real.cos (val x)) := by
  rw [ahF_cos]
  split_ifs with h
  · exact cos_tiny_ulp ((anLo_cond hx).1 h)
  · exact (ahCos_near hok hcr m hx ((anLo_cond hx).2 h)).1.faithful (by norm_num) hm

/-- **`cos` within 4 ulps**, in every mode. -/
theorem ahCos_sum {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) {x : Binary64} (hx : Fin64 x) :
    Fin64 (ahF T.ws true false m x) ∧
      |val (ahF T.ws true false m x) - Real.cos (val x)| ≤ 2 ^ (2 : ℤ) * ulp (Real.cos (val x)) := by
  rw [ahF_cos]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := cos_tiny_ulp ((anLo_cond hx).1 h)
    refine ⟨h1, h2.trans (le_mul_of_one_le_left ?_ (by norm_num))⟩
    exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  · exact sum_near m (ahCos_near hok hcr m hx ((anLo_cond hx).2 h)).1

/-- **`cos` rounded in a directed mode, or NaN**, everywhere but at `±0`. -/
theorem ahCosCR_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (hl : ¬ alt64Cond 1#64 x) :
    ahCR T.ws true m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.cos (val x)) (ahCR T.ws true m x) := by
  have e : ahCR T.ws true m x = if alt64Cond wAnLo x then oneStepM m false
      else zivDD m (ahE x) (ahHL T.ws m 64#32 x).1 (ahHL T.ws m 64#32 x).2 := rfl
  rw [e]
  by_cases h : alt64Cond wAnLo x
  · have := anNfCosCR_spec hok hcr hm hx hl
    rw [ite_eq_left h] at this ⊢
    exact this
  · rw [ite_eq_right h]
    obtain ⟨_, _, H⟩ := (ahCos_near hok hcr m hx ((anLo_cond hx).2 h)).2
    exact zivDD_near H

/-- **`cos_in` in every mode** (axiom `Mathri.TMD.cos_in_tmd`). -/
theorem ahCosIn_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (name : String) (m : Mode) :
    CosSpec64In ((cosInFnM (ahHLIR T.ws 64#32) wAhE2 name).runM m) :=
  cosInM_spec m (ahHLIR_evalM T.ws 64#32 m) (fun hx hlo => (ahCos_near hok hcr m hx hlo).1) name

end Mathri.Cos
