/-
The binary64 `cos_in` without FMA, with a fast path: the program of `Mathri.Cos.F64.IN.Fn`
(`c64CosInFnG`) with the fast path of the correctly rounded `cos` without FMA (`nfCosFast`:
Payne–Hanek without FMA on `|x|`, the kernel at the table entry `k + 64`) and the kernel of `sin_in`
without FMA (`Mathri.NoFma.nfKerZ`). Below `2^-26` the fast path gives up and the accurate path
answers.
-/
module

public import Mathri.Cos.F64.IN.Fn
public import Mathri.Cos.F64.CR.NoFma
public import Mathri.Sin.F64.IN.NoFma
import Mathri.Cos.F64.Lower

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.NoFma Mathri.F64 Mathri.IR FloatLib.Floats Formats.BinaryInterchange

/-- **A `sin_in` kernel without FMA at `K + 64` is a `cos_in` kernel.** -/
private theorem cosKerNfZ {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : NfKerZOK ker)
    {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh) (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80)
    (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hr : |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - (x - K * Real.pi / 128)| ≤
      1 / 2 ^ 69 * |x - K * Real.pi / 128| + 1 / 2 ^ 126)
    (hlow : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    ¬ Fin64 (ker (i + 64#32) rh rl) ∨ TruncOK (ker (i + 64#32) rh rl) (Real.cos x) := by
  have h := hk (X := x + Real.pi / 2) (r := x - K * Real.pi / 128) (idx_add64 hi) frh frl hh hl hrh0
    (by congr 1; push_cast; ring) hr hred (by rwa [Real.sin_add_pi_div_two])
  rwa [Real.sin_add_pi_div_two] at h

set_option maxRecDepth 10000 in
/-- **The fast path without FMA is a strict truncation of `cos x` or not finite.** -/
theorem nfCosFastZ_ok {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : NfKerZOK ker) :
    CosFastZOK (nfCosFast ker) := by
  intro x hx _
  have c2 : (0x3e50000000000000#64).toNat = 997 * 2 ^ 52 := rfl
  have e26 : (2 : ℝ) ^ ((997 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 26 := by norm_num
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  unfold nfCosFast
  rw [F64.word64_abs_toNat, c2]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52
  · simp only [ht, ↓reduceIte]
    exact Or.inl (by decide)
  simp only [ht, ↓reduceIte]
  have hlo := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
  rw [e26] at hlo
  have hlow := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfPH_spec hx hlo
  rw [← Real.cos_abs] at hlow ⊢
  exact cosKerNfZ hk hidx frh frl hh hl hrh0 hr hred hlow

set_option compiler.extract_closed false in
/-- The FMA-free `cos_in`, on the faithful family's table: the kernel is the `sin_in` one without
FMA, `sin_in_nf_kernel`, printed once for both. -/
def c64CosInNfFastFn (name : String) : Fn1DI :=
  c64CosInFnG name
    (nfCosFastIR (kerCallAt "sin_in_nf_kernel" (nfKerZIR Mathri.Sin.F64.TableData.T.ws) 64#32))
    (accCInCall _)

/-- **The binary64 `cos_in` without FMA, with its fast path** (axiom `Mathri.TMD.cos_in_tmd`). -/
theorem c64CosInNfFastFn_spec (name : String) : CosSpec64In (c64CosInNfFastFn name).run :=
  c64CosInFnG_spec (nfCosFastIR_eval (kerCallAt_eval _ _ (nfKerZIR_eval _)))
    (nfCosFastZ_ok (nfKerZ_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok))
    (fun ρ _ hw hx hlo => accCInCall_eval _ ρ hw hx hlo) name

end Mathri.Cos
