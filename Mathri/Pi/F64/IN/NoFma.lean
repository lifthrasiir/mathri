/-
The binary64 `sinpi_in`, `cospi_in` and `tanpi_in` without FMA, with a fast path: the program of
`Mathri.Pi.F64.IN.Fn` (`inFnG`) with the rest of the correctly rounded `sinpi`, `cospi` and `tanpi`
without FMA (`ppnRestCRIRK`: the double-double `t·π/128` without FMA, `ppnDD`) and the kernel of
`sin_in` without FMA (`Mathri.NoFma.nfKerZ`), at the table entry `k` (`sinpi`) or `k + 64`
(`cospi`), or that of `tan_in` without FMA (`Mathri.Tan.nfTanKerZIn`, `tanpi`); the accurate path
when its test fails.
-/
module

public import Mathri.Tan.F64.TableRot
public import Mathri.Pi.F64.IN.Spec
public import Mathri.Pi.F64.CR.NoFma
public import Mathri.Sin.F64.IN.NoFma
public import Mathri.Tan.F64.IN.NoFma
import Mathri.Pi.F64.Spec
import Mathri.Pi.F64.Red

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.NoFma Mathri.F64 Mathri.IR Mathri.TMD FloatLib.Floats Formats.BinaryInterchange

/-- The kernel of `sin_in` without FMA, as a call of `sin_in_nf_kernel` (at the entry `K + 64` for
`cospi`). -/
def inNfKerIR (ws : List (BitVec 64)) (cos : Bool) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  if cos then Mathri.Cos.kerCallAt "sin_in_nf_kernel" (nfKerZIR ws) 64#32
  else kerCall "sin_in_nf_kernel" (nfKerZIR ws)

private theorem inNfKerIR_eval (ws : List (BitVec 64)) (cos : Bool) :
    D1KerIR (inNfKerIR ws cos) (crKerG (nfKerZ ws) cos) := by
  cases cos
  · exact kerCall_eval _ (nfKerZIR_eval ws)
  · exact Mathri.Cos.kerCallAt_eval _ _ (nfKerZIR_eval ws)

/-- The rest of `sinpi_in` or `cospi_in` without FMA: the kernel of `sin_in` without FMA on
`ppnDD`, else the accurate path. -/
def inNfRest (ws : List (BitVec 64)) (cos : Bool) :=
  ppRestCRK (ppKtD ppnDD (crKerG (nfKerZ ws) cos)) (ppFnOf cos) (accZF cos)

def inNfRestIR (ws : List (BitVec 64)) (cos : Bool) : Exp RestCtx .f64 :=
  ppnRestCRIRK (inNfKerIR ws cos) (ppFnOf cos) (accZCallP cos _)

theorem inNfRestIR_ok (ws : List (BitVec 64)) (cos : Bool) :
    RestIROK (inNfRestIR ws cos) (inNfRest ws cos) :=
  ppnRestCRIRK_ok (inNfKerIR_eval ws cos) _ fun w ρ => accZCallP_top cos _ w ρ

set_option maxHeartbeats 1000000 in
/-- **The rest of `sinpi_in` or `cospi_in` without FMA keeps the promise** (axioms
`Mathri.TMD.sinpi_in_tmd`, `cospi_in_tmd`). -/
theorem inNfRest_ok {ws : List (BitVec 64)} (hk : NfKerZOK (nfKerZ ws)) (cos : Bool) :
    RestZOK (ppFnOf cos) (inNfRest ws cos) := by
  intro x hx h1 h2 hne
  obtain ⟨-, haf, hav, hlo, hhi⟩ := ppFG_main (ppFnOf cos) (fun _ _ => x) (fun _ => x) hx h1 h2
  set a := absW x
  rw [← hav] at hlo hhi
  have hn2 : ∀ n : ℤ, 2 * val a ≠ n := fun n h => by
    rw [hav] at h
    cases cos
    · exact hne ⟨n, h⟩
    · exact hne ⟨n, h⟩
  obtain ⟨-, K, m, hidx, hft, htb, hz, hX⟩ := pp_t_in haf hlo hhi hn2
  have hd : PPDDOK ppnDD (1 / 2 ^ 69) (1 / 2 ^ 126) :=
    PPDDOK.mono @ppnDD_ok (by norm_num) (by norm_num)
  obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := hd hft htb hz
  have hrb := pp_r_le htb
  have hgA := onGrid_val haf
  have hA0 : 0 ≤ val a := le_trans (two_zpow_pos _).le hlo
  set t := (ppRed a).1
  set i := ppIdx (ppRed a).2
  set r := val t * Real.pi / 128
  have hk' : ¬ Fin64 (crKerG (nfKerZ ws) cos i (ppnDD t).1 (ppnDD t).2) ∨
      TruncOK (crKerG (nfKerZ ws) cos i (ppnDD t).1 (ppnDD t).2) (pifR (ppFnOf cos) |val x|) := by
    rw [← hav]
    cases cos
    · have hS : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * val a)| :=
        sin_pi_lower64 hgA hlo (fun n h => hn2 (2 * n) (by rw [h]; push_cast; ring))
      have hsX : Real.sin (Real.pi * val a) = Real.sin (K * Real.pi / 128 + r) := by
        rw [hX, Real.sin_add_int_mul_two_pi]
      exact hk hidx frh frl hh hl hrh0 hsX hrb hred hS
    · have hC : 1 / 2 ^ 61 ≤ |Real.cos (Real.pi * val a)| :=
        cos_pi_lower64 hgA hA0 (fun n h => hn2 (2 * n + 1) (by rw [h]; push_cast; ring))
      have hS' : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * val a + Real.pi / 2)| := by
        rw [Real.sin_add_pi_div_two]; exact hC
      have hsX : Real.sin (Real.pi * val a + Real.pi / 2) =
          Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + r) := by
        rw [hX]; push_cast
        rw [show K * Real.pi / 128 + r + m * (2 * Real.pi) + Real.pi / 2 =
          (K + 64) * Real.pi / 128 + r + m * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
      have := hk (Mathri.Cos.idx_add64 hidx) frh frl hh hl hrh0 hsX hrb hred hS'
      rwa [Real.sin_add_pi_div_two] at this
  unfold inNfRest ppRestCRK ppKtD
  simp only
  split_ifs with hf
  · rcases hk' with h | h
    · exact absurd (fin_of_test' hf) h
    · exact truncOK_sgn _ hx h1 h
  · rw [hav] at hlo hhi
    exact accZCallP_eval cos _ (.cons _ .nil) rfl hx
      (by rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]; exact hlo) hhi hne

/-- `sinpi_in` or `cospi_in` without FMA, on the table `ws`. -/
def inNfFastFn (ws : List (BitVec 64)) (cos : Bool) (name : String) : Fn1DI :=
  inFnG (ppFnOf cos) (inNfRestIR ws cos) name

/-- **`sinpi_in` and `cospi_in` without FMA, with their fast path** (axioms
`Mathri.TMD.sinpi_in_tmd`, `cospi_in_tmd`, `pix_in_tmd`), on a table whose kernel of `sin_in`
without FMA keeps its promise. -/
theorem inNfFastFn_spec {ws : List (BitVec 64)} (hk : NfKerZOK (nfKerZ ws)) (cos : Bool)
    (name : String) : PiSpec64In (ppFnOf cos) (inNfFastFn ws cos name).run :=
  inFnG_spec _ (inNfRestIR_ok ws cos) (inNfRest_ok hk cos) name

/-! ## `tanpi_in` -/

/-- The rest of `tanpi_in` without FMA: the kernel of `tan_in` without FMA
(`Mathri.Tan.nfTanKerZIn`, as the C function `tan_in_nf_kernel`) on `ppnDD`, else the accurate
path. -/
def inNfTanRestIR (ws : List (BitVec 64)) : Exp RestCtx .f64 :=
  ppnRestCRIRK (kerCall "tan_in_nf_kernel" (Mathri.Tan.nfTanKerZInIR ws)) .tan (accZCallTP _)

theorem inNfTanRestIR_ok {ws : List (BitVec 64)} (hw : Mathri.Tan.tabRot ws = true) :
    RestIROK (inNfTanRestIR ws) (inTanRestD ppnDD (Mathri.Tan.nfTanKerZIn (c64FKPN true ws))) :=
  ppnRestCRIRK_ok (kerCall_eval _ (Mathri.Tan.nfTanKerZInIR_eval hw)) _
    fun w ρ => accZCallTP_top _ w ρ

/-- `tanpi_in` without FMA, on the table `ws`. -/
def inNfTanFn (ws : List (BitVec 64)) (name : String) : Fn1DI := inFnG .tan (inNfTanRestIR ws) name

/-- **`tanpi_in` without FMA, with its fast path** (axioms `Mathri.TMD.tanpi_in_tmd`,
`pix_in_tmd`), on a table whose pair kernel without FMA keeps its promise. -/
theorem inNfTanFn_spec {ws : List (BitVec 64)} (hw : Mathri.Tan.tabRot ws = true)
    (hk : C64NfKerPOK (c64FKPN true ws)) (name : String) :
    PiSpec64In .tan (inNfTanFn ws name).run :=
  inFnG_spec _ (inNfTanRestIR_ok hw)
    (inTanRestD_ok (PPDDOK.mono @ppnDD_ok (by norm_num) (by norm_num) :
      PPDDOK ppnDD (1 / 2 ^ 69) (1 / 2 ^ 126)) (Mathri.Tan.nfTanKerZIn_ok hk)) name

end Mathri.Pi
