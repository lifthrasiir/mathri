/-
`mathri_atanpif_p0`, `_p2` and `_p13` in scalar code, with FMA: the row of `mathri_atanpif_cr` on `2^-5 ≤ |x| < 4`,
cut after the coefficient of `r^4`, `r^3` and `r` (`Mathri.Atanpi.Trunc`), and `atanpif_p0` of
`Mathri.Atanpi.F32.P0.CastInst`, called cold, elsewhere. No axiom. Outside round-to-nearest they run
`mathri_atanpif_cr` (`…_any`).
-/
module

public import Mathri.Atanpi.F32.TruncFn
public import Mathri.Atanpi.F32.TruncRows
public import Mathri.Atanpi.F32.P0.CastInst
public import Mathri.Atanpi.F32.CR.Row.Rows
public import Mathri.Atanpi.F32.CR.Row.Gen

@[expose] public section

namespace Mathri.Atanpi.F32.TruncInst

open Mathri.IR Mathri.Atanpi Mathri.Atanpi.Trunc TruncRows

/-! ## `p0` -/

/-- `mathri_atanpif_p0`, for scalar code. -/
def p0 : CertifiedAtanpif where
  fn := ⟨"mathri_atanpif_p0", trIR (kIR4 CR.Row.Data.T) P0.CastInst.atanpif_p0.fn "atanpif_rest"⟩
  p := 0
  theorem_ := "Mathri.Atanpi.F32.TruncInst.p0"
  sound := trFn_spec (ε := (1 : ℕ) / 2 ^ 28 + 1 / 2 ^ 48) "atanpif_rest" "mathri_atanpif_p0" (kIR4_eval lenT) (.inl ⟨rfl, by norm_num⟩)
      (fun h0 h1 _ hW => trOK_acc (by norm_num) ideal4 rows4 (by norm_num) le_rfl CR.Row.rows CR.Row.Gen.k0_ok
        (by positivity) ((div_le_one Real.pi_pos).2 (by linarith only [Real.pi_gt_three])) h0 h1 hW)
      (by decide) P0.CastInst.atanpif_p0.sound

theorem p0_any (m : Mode) : AtanpiSpec32 (p0.fn.runAlt atanpifCrFma.fn m) 0 :=
  atanpif_alt p0 atanpifCrFma atanpifCrFma_any (by decide) m

/-! ## `p2` -/

/-- `mathri_atanpif_p2`, for scalar code. -/
def p2 : CertifiedAtanpif where
  fn := ⟨"mathri_atanpif_p2", trIR (kIR3 CR.Row.Data.T) P0.CastInst.atanpif_p0.fn "atanpif_rest"⟩
  p := 2
  theorem_ := "Mathri.Atanpi.F32.TruncInst.p2"
  sound := trFn_spec (ε := (9 : ℕ) / 2 ^ 26 + 1 / 2 ^ 48) "atanpif_rest" "mathri_atanpif_p2" (kIR3_eval lenT) (.inr ⟨by norm_num, by norm_num⟩)
      (fun h0 h1 _ hW => trOK_acc (by norm_num) ideal3 rows3 (by norm_num) le_rfl CR.Row.rows CR.Row.Gen.k0_ok
        (by positivity) ((div_le_one Real.pi_pos).2 (by linarith only [Real.pi_gt_three])) h0 h1 hW)
      (by decide) P0.CastInst.atanpif_p0.sound

theorem p2_any (m : Mode) : AtanpiSpec32 (p2.fn.runAlt atanpifCrFma.fn m) 2 :=
  atanpif_alt p2 atanpifCrFma atanpifCrFma_any (by decide) m

/-! ## `p13` -/

/-- `mathri_atanpif_p13`, for scalar code. -/
def p13 : CertifiedAtanpif where
  fn := ⟨"mathri_atanpif_p13", trIR (kIR1 CR.Row.Data.T) P0.CastInst.atanpif_p0.fn "atanpif_rest"⟩
  p := 13
  theorem_ := "Mathri.Atanpi.F32.TruncInst.p13"
  sound := trFn_spec (ε := (3 : ℕ) / 2 ^ 13 + 1 / 2 ^ 48) "atanpif_rest" "mathri_atanpif_p13" (kIR1_eval lenT) (.inr ⟨by norm_num, by norm_num⟩)
      (fun h0 h1 _ hW => trOK_acc (by norm_num) ideal1 rows1 (by norm_num) le_rfl CR.Row.rows CR.Row.Gen.k0_ok
        (by positivity) ((div_le_one Real.pi_pos).2 (by linarith only [Real.pi_gt_three])) h0 h1 hW)
      (by decide) P0.CastInst.atanpif_p0.sound

theorem p13_any (m : Mode) : AtanpiSpec32 (p13.fn.runAlt atanpifCrFma.fn m) 13 :=
  atanpif_alt p13 atanpifCrFma atanpifCrFma_any (by decide) m

end Mathri.Atanpi.F32.TruncInst
