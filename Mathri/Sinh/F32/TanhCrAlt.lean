/-
`tanhf` correctly rounded in every mode is faithful in every mode: `mathri_tanhf_cr` with FMA as a
`p0` program proved in every mode (`TanhSpec32` at `0`). `mathri_tanhf_p3`, `_p6` and `_p17` with
FMA run it outside round-to-nearest (`Mathri.Registry.altModes32`), in place of the slower
`mathri_tanhf_p0`.
-/
module

public import Mathri.Sinh.F32.P2.Alt
public import Mathri.Sinh.F32.CR.GenTanh
public import Mathri.Sinh.F32.P3.GenTanh
public import Mathri.Sinh.F32.P6.GenTanh
public import Mathri.Sinh.F32.P17.GenTanh
import Mathri.F32.RoundUlp

@[expose] public section

namespace Mathri.Sinh.F32.TanhCrAlt

open Mathri.F32 FloatLib.Floats

/-- `tanhf` correctly rounded in a mode is faithful. -/
theorem tanhSpec32_of_RM {m : Mathri.IR.Mode} {f : Binary32 → Binary32} (h : TanhSpec32RM m f) :
    TanhSpec32 f 0 := by
  refine ⟨fun x hx => ?_, h.2⟩
  by_cases h0 : val x = 0
  · rw [h.2.2.2.2 x hx h0, h0, Real.tanh_zero, sub_zero, abs_zero, zpow_zero, one_mul]
    exact ⟨hx, (ulp_spec 0).elim fun c hc => hc.2.1 ▸ (two_zpow_pos c).le⟩
  have hb : |Real.tanh (val x)| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith only [Real.neg_one_lt_tanh (val x), Real.tanh_lt_one (val x)]
  obtain ⟨hf, he⟩ := (h.1 x hx h0).err_ulp hb
  exact ⟨hf, by rw [zpow_zero, one_mul]; exact he⟩

/-- `mathri_tanhf_cr` with FMA as a `p0` program. Its `theorem_` is the `cr` program's, so that the
printer finds it among the correctly rounded ones. -/
def tanhfFma : CertifiedTanhf where
  fn := CR.GenTanh.fn
  p := 0
  theorem_ := CR.GenTanh.cr.theorem_
  sound := (funext CR.GenTanh.fn.runM_nearest : CR.GenTanh.fn.runM .nearest = CR.GenTanh.fn.run) ▸
    tanhSpec32_of_RM (CR.GenTanh.spec .nearest)

theorem tanhfFma_any (m : Mathri.IR.Mode) : TanhSpec32 (tanhfFma.fn.runM m) tanhfFma.p :=
  tanhSpec32_of_RM (CR.GenTanh.spec m)

/-! The programs that run `cr` outside round-to-nearest keep their promise in every mode. -/

theorem tanhf_p3_any (m : Mathri.IR.Mode) :
    TanhSpec32 (P3.GenTanh.tanhf_p3.fn.runAlt tanhfFma.fn m) 3 :=
  tanhf_alt P3.GenTanh.tanhf_p3 tanhfFma tanhfFma_any (show (0 : ℤ) ≤ 3 by decide) m

theorem tanhf_p6_any (m : Mathri.IR.Mode) :
    TanhSpec32 (P6.GenTanh.tanhf_p6.fn.runAlt tanhfFma.fn m) 6 :=
  tanhf_alt P6.GenTanh.tanhf_p6 tanhfFma tanhfFma_any (show (0 : ℤ) ≤ 6 by decide) m

theorem tanhf_p17_any (m : Mathri.IR.Mode) :
    TanhSpec32 (P17.GenTanh.tanhf_p17.fn.runAlt tanhfFma.fn m) 17 :=
  tanhf_alt P17.GenTanh.tanhf_p17 tanhfFma tanhfFma_any (show (0 : ℤ) ≤ 17 by decide) m


end Mathri.Sinh.F32.TanhCrAlt
