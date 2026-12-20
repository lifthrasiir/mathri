/-
`mathri_atanpi_in`, with FMA and without: `Mathri.Atanpi.atanpi64InIR` around the cold call of the
truncating accurate path `atanpi_accurate_in` (`Mathri.Atanpi.atanpiColdIR` with `z`), which
encloses `atanpi x` (`acc_spec`: the tiny path `Mathri.Atanpi.tiny_in` below `2^-60`,
`Mathri.Atanpi.atanpiAccIn_spec` above, both under the axiom `Mathri.TMD.atanpi_in_tmd`).
-/
module

public import Mathri.Atanpi.F64.IN.Spec
public import Mathri.Atan.F64.CR.AccData
public import Mathri.Atan.F64.CR.FastData
import Mathri.Atan.F64.CR.Inst
import Mathri.Atanpi.F64.AccSpec
import Mathri.Atanpi.F64.CR.Spec
import Mathri.Atanpi.F64.IN.TMD
import Mathri.Atanpi.F64.TinySpec
import Mathri.Atan.F64.SpecWord
import Mathri.F64.Bits
import Mathri.Log2.F64.IN.AccOut

@[expose] public section

namespace Mathri.Atanpi.F64.IN.Gen

open Mathri.IR Mathri.Atan Mathri.Atanpi Mathri.F64 FloatLib.Floats

/-- The cold truncating accurate path, built once and shared by both programs. -/
def body : Exp [.u64] .f64 := atanpiColdIR Mathri.Atan.F64.CR.AccData.D true

private theorem call_ir :
    ArcAccIR (apCall "atanpi_accurate_in" body) (atanpiColdF Mathri.Atan.F64.CR.AccData.D · true) :=
  apCall_ir Mathri.Atan.F64.CR.AccData.D "atanpi_accurate_in" true

private theorem acc_spec : AtanpiInAccSpec (atanpiColdF Mathri.Atan.F64.CR.AccData.D · true) := by
  intro x hx h4 hw h1
  beta_reduce
  have hb := sp64_bits x
  have h0 : val x ≠ 0 := fun e => by
    have := abs_ge4 hx h4
    rw [e, abs_zero] at this
    exact absurd this (not_le.2 (by positivity))
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny60
  · rw [atanpiColdF_tiny _ (by rw [hb]; exact ht) true, hb]
    have hE : arcE (ExecFloat.Binary.toNatBits x) ≤ 1000 := by unfold arcE wTiny60 at *; omega
    have hlt : |val x| < 2 ^ 60 := by
      have h1 := sp64_abs_le_of hx (c := wTiny60) (by unfold wTiny60; norm_num) ht
      have h2 : max (wordAbs wTiny60) (1 / 2 ^ 55) ≤ 1 :=
        max_le (by unfold wordAbs wTiny60; norm_num) (by norm_num)
      linarith only [h1, h2]
    obtain ⟨f, e⟩ := tiny_in (G := atanpiR) hx ht h4 atanpi_tiny atanpiR_neg (k := 118)
      (by norm_num) (Mathri.TMD.atanpi_in_tmd x hx h0 h1 hlt)
    refine ⟨f, ?_⟩
    rw [toNatBits_ofNatBits64 _ (tpOut_lt true _ hE)]
    exact e
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wTiny60 at ht; omega
    obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
    have hlo : 1 / 2 ^ 60 ≤ |val x| := by
      rw [hxa, show (1 : ℝ) / 2 ^ 60 = wordAbs wTiny60 by unfold wordAbs wTiny60; norm_num]
      exact sp64_le (by unfold wTiny60; norm_num) (by omega)
    have hhi : |val x| < 2 ^ 54 := by rw [hxa, ← sp64_wa_huge]; exact sp64_lt hn hw
    obtain ⟨hP, f, e⟩ := atanpiAccIn_spec Mathri.Atan.F64.CR.AccData.inst hx hlo hhi h1
    rw [atanpiColdF_acc Mathri.Atan.F64.CR.Inst.lin (by rw [hb]; exact ht) (by rw [hb]; exact hP)
      true, hb]
    have hlt : atanpiAccIn Mathri.Atan.F64.CR.AccData.D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 := by
      have := (Mathri.Log2.c64BitsZ_spec (k := 0) hP.2 (atanpiN_lt hP.1)
        (arcS (ExecFloat.Binary.toNatBits x)) (by norm_num)).1
      simpa [atanpiAccIn] using this
    rw [show atanpiAccG true Mathri.Atan.F64.CR.AccData.D (ExecFloat.Binary.toNatBits x) =
      atanpiAccIn Mathri.Atan.F64.CR.AccData.D (ExecFloat.Binary.toNatBits x) from rfl,
      toNatBits_ofNatBits64 _ hlt]
    exact ⟨f, e⟩

/-- `mathri_atanpi_in` with FMA. -/
def atanpi_in : CertifiedAtanpiIn where
  fn := atanpi64InFn true Mathri.Atan.F64.CR.FastData.W (apCall "atanpi_accurate_in" body)
    "mathri_atanpi_in"
  theorem_ := "Mathri.Atanpi.F64.IN.Gen.atanpi_in"
  sound := by exact atanpi64InFn_spec Mathri.Atan.F64.CR.FastData.inst call_ir acc_spec _

/-- `mathri_atanpi_in` without FMA. -/
def atanpi_inNoFma : CertifiedAtanpiIn where
  fn := atanpi64InFn false Mathri.Atan.F64.CR.FastData.W (apCall "atanpi_accurate_in" body)
    "mathri_atanpi_in"
  theorem_ := "Mathri.Atanpi.F64.IN.Gen.atanpi_inNoFma"
  sound := by exact atanpi64InFn_spec Mathri.Atan.F64.CR.FastData.inst call_ir acc_spec _

end Mathri.Atanpi.F64.IN.Gen
