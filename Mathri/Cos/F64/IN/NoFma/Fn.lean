/-
The binary64 `cos_in` without FMA in stages: `sin_in`'s (`Mathri.Sin.F64.IN.NoFma.Fn`) at the row
`k + 64`, from `2^-27` up.
-/
module

public import Mathri.Cos.F64.IN.NoFma
public import Mathri.Sin.F64.IN.NoFma.Fn
import Mathri.Cos.F64.Lower

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.NoFma Mathri.F64 Mathri.IR FloatLib.Floats Formats.BinaryInterchange

set_option compiler.extract_closed false in
/-- `cos_in` without FMA on the pair kernel: the fallback. -/
def c64CosInNfPairFn : Fn1DI :=
  c64CosInFnG "cos_in_nf_pair"
    (nfCosFastIR (kerCallAt "sin_in_nf_pair_kernel" (nfKerZPIR Mathri.Sin.F64.TableData.T.ws) 64#32))
    (accCInCall _)

/-- **`cos_in` without FMA on the pair kernel** (axiom `Mathri.TMD.cos_in_tmd`). -/
theorem c64CosInNfPairFn_spec : CosSpec64In c64CosInNfPairFn.run :=
  c64CosInFnG_spec (nfCosFastIR_eval (kerCallAt_eval _ _ (nfKerZPIR_eval _)))
    (nfCosFastZ_ok (nfKerZP_ok (nfFKP_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok)))
    (fun ρ _ hw hx hlo => accCInCall_eval _ ρ hw hx hlo) _

private theorem nfIn_cos {ws : List (BitVec 64)} (hk : NfKerPOK (nfCRKP ws)) :
    NfInOK 996 64#32 (nfCRKP ws) (41 / 2 ^ 64) (1 / 2 ^ 10) Real.cos := by
  intro x hx hlo
  rw [show (2 : ℝ) ^ (((996 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 27 by norm_num] at hlo
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfRed_ok hx (le_trans (by norm_num) hlo)
  have hlow := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  have h := hk (idx_add64 hidx) frh frl hh hl hrh0 (X := val x + Real.pi / 2)
    (r := val x - K * Real.pi / 128) (by congr 1; push_cast; ring) hr hred
    (by rwa [Real.sin_add_pi_div_two])
  rw [Real.sin_add_pi_div_two] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hlow, (Real.abs_cos_le_one _).trans (by norm_num)⟩

set_option compiler.extract_closed false in
/-- The binary64 `cos_in` without FMA, in stages. -/
def c64CosInNfFn (name : String) : Fn1DI :=
  nfInFn name 0x3e40000000000000#64 64#32 "sin_in_nf_hl" (nfCRKPIR Mathri.Sin.F64.TableData.T.ws)
    wNbrS "cos_in_nf_pair" .dontCare c64CosInNfPairFn "cos_in_nf_pair" c64CosInNfPairFn

/-- **The binary64 `cos_in` without FMA** (axiom `Mathri.TMD.cos_in_tmd`). -/
theorem c64CosInNfFn_spec (name : String) : CosSpec64In (c64CosInNfFn name).run := by
  have hs := c64CosInNfPairFn_spec
  rw [show (c64CosInNfFn name).run = _ from
    funext (nfInFn_run (nfCRKPIR_ok _) name _ _ _ _ _ _ _ _ _)]
  have key := nfInF_cases (lo := 0x3e40000000000000#64) (T0 := 996) rfl (by norm_num) (by norm_num)
    wNbrS_ok (nfIn_cos (nfCRKP_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok))
    c64CosInNfPairFn.run c64CosInNfPairFn.run
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases key x with ⟨h, -⟩ | h | ⟨-, -, h⟩
    · rw [h]; exact hs.1 x hx
    · rw [h]; exact hs.1 x hx
    · exact h
  · rcases key x with ⟨h, -⟩ | h | ⟨h, -⟩
    · rw [h]; exact hs.2 x hx
    · rw [h]; exact hs.2 x hx
    · exact absurd h hx

end Mathri.Cos
