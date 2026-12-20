/-
`mathri_asinpi_in`, with FMA and without: `Mathri.Atanpi.asinpi64InIR` around the cold call of the
truncating accurate path `asinpi_accurate_in` (`Mathri.Atanpi.asinpiColdIR` with `z`), which
encloses `asinpi x` (`acc_spec`: the tiny path `Mathri.Atanpi.tiny_in` below `2^-60`,
`Mathri.Atanpi.asinpiAccIn_spec` above, both under the axiom `Mathri.TMD.asinpi_in_tmd`).
-/
module

public import Mathri.Atanpi.F64.IN.AsinSpec
public import Mathri.Atan.F64.CR.AccData
import Mathri.Atan.F64.CR.Inst
import Mathri.Atanpi.F64.AccSpecSin
import Mathri.Atanpi.F64.CR.Spec
import Mathri.Atanpi.F64.CR.AsinSpec
import Mathri.Atanpi.F64.IN.TMD
import Mathri.Atanpi.F64.TinySpec
import Mathri.Atan.F64.SpecWord
import Mathri.F64.Bits
import Mathri.Log2.F64.IN.AccOut

@[expose] public section

namespace Mathri.Atanpi.F64.IN.AsinGen

open Mathri.IR Mathri.Atan Mathri.Atanpi Mathri.F64 FloatLib.Floats

/-- The cold truncating accurate path, built once and shared by both programs. -/
def body : Exp [.u64] .f64 := asinpiColdIR Mathri.Atan.F64.CR.AccData.D true

private theorem call_ir :
    ArcAccIR (apCall "asinpi_accurate_in" body) (asinpiColdF Mathri.Atan.F64.CR.AccData.D · true) :=
  apCall_ir' _ _

private theorem acc_spec : AsinpiInAccSpec (asinpiColdF Mathri.Atan.F64.CR.AccData.D · true) := by
  intro x hx h4 h1
  beta_reduce
  have hb := sp64_bits x
  have h0 : val x ≠ 0 := fun e => by
    have := abs_ge4 hx h4
    rw [e, abs_zero] at this
    exact absurd this (not_le.2 (by positivity))
  have hn1 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∨
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52 := by omega
  have hlt1 : |val x| < 1 := by
    rcases hn1 with hn | hn
    · obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
      rw [hxa, ← sp64_wa_one]; exact sp64_lt hn h1
    · have h := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) (by omega)
      rw [sp64_wa_as, max_eq_left (by norm_num)] at h
      exact lt_of_le_of_lt h (by norm_num)
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny60
  · rw [asinpiColdF_tiny _ (by rw [hb]; exact ht) true, hb]
    have hE : arcE (ExecFloat.Binary.toNatBits x) ≤ 1000 := by unfold arcE wTiny60 at *; omega
    obtain ⟨f, e⟩ := tiny_in (G := fun t => Real.arcsin t / Real.pi) hx ht h4 asinpi_tiny asinpiR_odd
      (k := 117) (by norm_num) (Mathri.TMD.asinpi_in_tmd x hx h0 hlt1)
    refine ⟨f, ?_⟩
    rw [toNatBits_ofNatBits64 _ (tpOut_lt true _ hE)]
    exact e
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wTiny60 at ht; omega
    obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
    have hlo : 1 / 2 ^ 60 ≤ |val x| := by
      rw [hxa, show (1 : ℝ) / 2 ^ 60 = wordAbs wTiny60 by unfold wordAbs wTiny60; norm_num]
      exact sp64_le (by unfold wTiny60; norm_num) (by omega)
    obtain ⟨hP, f, e⟩ := asinpiAccIn_spec Mathri.Atan.F64.CR.AccData.inst hx hlo hlt1
    rw [asinpiColdF_acc Mathri.Atan.F64.CR.Inst.lin (by rw [hb]; exact ht) (by rw [hb]; exact hP)
      true, hb]
    have hlt : asinpiAccG true Mathri.Atan.F64.CR.AccData.D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 :=
      accG_lt hP.2.2 (mulIP_lt hP.2.1) _ true
    rw [toNatBits_ofNatBits64 _ hlt]
    exact ⟨f, e⟩

/-- `mathri_asinpi_in` with FMA. -/
def asinpi_in : CertifiedAsinpiIn where
  fn := asinpi64InFn true (apCall "asinpi_accurate_in" body) "mathri_asinpi_in"
  theorem_ := "Mathri.Atanpi.F64.IN.AsinGen.asinpi_in"
  sound := by exact asinpi64InFn_spec call_ir acc_spec _

/-- `mathri_asinpi_in` without FMA. -/
def asinpi_inNoFma : CertifiedAsinpiIn where
  fn := asinpi64InFn false (apCall "asinpi_accurate_in" body) "mathri_asinpi_in"
  theorem_ := "Mathri.Atanpi.F64.IN.AsinGen.asinpi_inNoFma"
  sound := by exact asinpi64InFn_spec call_ir acc_spec _

end Mathri.Atanpi.F64.IN.AsinGen
