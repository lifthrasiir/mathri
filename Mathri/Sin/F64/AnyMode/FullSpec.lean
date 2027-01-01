/-
The programs of `Mathri.Sin.F64.AnyMode.Full` for `sin`: those of the `_pN` are faithful or within 4 ulps in the
directed modes on every finite `x` (`ahSin_spec`, `ahSin_sum`), that of `_cr` is NaN or rounded in the mode
(`ahSinCR_spec`), and the interval version on the same `h + l` encloses strictly in every mode (`ahSinIn_spec`).
-/
module

public import Mathri.Sin.F64.AnyMode.Full
public import Mathri.Sin.F64.AnyMode.NoFma.In
import Mathri.Sin.F64.Core
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.TinyStep
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

theorem ahSin_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wAhE) (ahHL T.ws m 0#32 x).1 (ahHL T.ws m 0#32 x).2
        (Real.sin (val x)) (408 / 2 ^ 69) (371 / 2 ^ 69) := by
  have e : val x + (0#32).toNat * Real.pi / 128 = val x := by simp
  have low : 1 / 2 ^ 61 ≤ |Real.sin (val x)| := sin_low_all hx hlo
  have := ahHL_near hok hcr m 0#32 hx hlo (by rwa [e]) (by
    rw [e]; exact fun h => (sin_low_rel (onGrid_val hx) hlo h).2)
  rwa [e] at this

private theorem ahF_sin (ws : List (BitVec 64)) (fix : Bool) (m : Mode) (x : Binary64) :
    ahF ws false fix m x = if alt64Cond wAnLo x then x
      else ahEnd fix m (ahHL ws m 0#32 x).1 (ahHL ws m 0#32 x).2 := rfl

/-- **`sin` in the directed modes**, faithful; `x` itself at `±0`. -/
theorem ahSin_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x) :
    Fin64 (ahF T.ws false true m x) ∧
      |val (ahF T.ws false true m x) - Real.sin (val x)| ≤ ulp (Real.sin (val x)) ∧
      (val x = 0 → ahF T.ws false true m x = x) := by
  rw [ahF_sin]
  split_ifs with h
  · exact ⟨hx, sin_tiny_ulp ((anLo_cond hx).1 h), fun _ => rfl⟩
  · have hlo := (anLo_cond hx).2 h
    obtain ⟨h1, h2⟩ := (ahSin_near hok hcr m hx hlo).faithful (by norm_num) hm
    refine ⟨h1, h2, fun h0 => ?_⟩
    rw [h0, abs_zero] at hlo; norm_num at hlo

/-- **`sin` within 4 ulps**, in every mode; `x` itself at `±0`. -/
theorem ahSin_sum {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) {x : Binary64} (hx : Fin64 x) :
    Fin64 (ahF T.ws false false m x) ∧
      |val (ahF T.ws false false m x) - Real.sin (val x)| ≤ 2 ^ (2 : ℤ) * ulp (Real.sin (val x)) ∧
      (val x = 0 → ahF T.ws false false m x = x) := by
  rw [ahF_sin]
  split_ifs with h
  · refine ⟨hx, (sin_tiny_ulp ((anLo_cond hx).1 h)).trans (le_mul_of_one_le_left ?_ (by norm_num)), fun _ => rfl⟩
    exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  · have hlo := (anLo_cond hx).2 h
    obtain ⟨h1, h2⟩ := sum_near m (ahSin_near hok hcr m hx hlo)
    refine ⟨h1, h2, fun h0 => ?_⟩
    rw [h0, abs_zero] at hlo; norm_num at hlo

/-- **`sin` rounded in a directed mode, or NaN**, from `2^-1020` up. -/
theorem ahSinCR_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (hl : ¬ alt64Cond 0x0030000000000000#64 x) :
    ahCR T.ws false m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.sin (val x)) (ahCR T.ws false m x) := by
  have e : ahCR T.ws false m x = if alt64Cond wAnLo x then ahTinyStep m x
      else zivDD m (ExecFloat.Binary.ofNatBits wAhE) (ahHL T.ws m 0#32 x).1 (ahHL T.ws m 0#32 x).2 := rfl
  rw [e]
  by_cases h : alt64Cond wAnLo x
  · rw [ite_eq_left h]
    have hlt := (anLo_cond hx).1 h
    have hge := ge_of_not_tiny hx hl
    have hx0 : val x ≠ 0 := abs_pos.1 ((zpow_pos (by norm_num : (0 : ℝ) < 2) _).trans_le hge)
    have both := sin_just_below hx0 hlt
    exact .inr (fmaStepM_isRound hm hx hge (hlt.le.trans ((by norm_num : (1 : ℝ) / 2 ^ 27 ≤ 1).trans
      (one_le_zpow₀ (by norm_num) (by norm_num)))) both.1 both.2)
  · rw [ite_eq_right h]
    exact zivDD_near (ahSin_near hok hcr m hx ((anLo_cond hx).2 h))

/-- **`sin_in` in every mode** (axiom `Mathri.TMD.sin_in_tmd`). -/
theorem ahSinIn_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (name : String) (m : Mode) :
    SinSpec64In ((sinInFnM (ahHLIR T.ws 0#32) wAhE name).runM m) :=
  sinInM_spec m (ahHLIR_evalM T.ws 0#32 m)
    (fun hx hlo => ahSin_near hok hcr m hx (le_trans (by norm_num) hlo)) name

end Mathri.Sin
