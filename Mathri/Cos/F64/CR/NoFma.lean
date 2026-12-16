/-
The correctly rounded binary64 `cos` for targets without FMA, as `Mathri.NoFma.nfCRFn` for `sin`:
the program of `Mathri.Cos.F64.CR.Fn` with the fast path of the `sin` one without FMA (Payne–Hanek on
`|x|` and the kernel `nfCRKer` with its Ziv test) at the table entry `k + 64`, and Cody–Waite
without FMA below 64 (`nfCosFastC`). The reduction is proved from `2^-26`: below, down to `2^-27`,
the fast path gives up and the accurate path answers.
-/
module

public import Mathri.Cos.F64.CR.Fn
public import Mathri.Cos.F64.NoFma
public import Mathri.Sin.F64.NoFma.FnCW
import Mathri.Cos.F64.Lower

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.NoFma Mathri.F64 Mathri.IR FloatLib.Floats Formats.BinaryInterchange

/-- **A correctly rounded `sin` kernel without FMA at `K + 64` is a correctly rounded `cos`
kernel.** -/
private theorem cosKerNfCR {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : NfCRKerOK ker)
    {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh) (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80)
    (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hr : |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - (x - K * Real.pi / 128)| ≤
      1 / 2 ^ 69 * |x - K * Real.pi / 128| + 1 / 2 ^ 126)
    (hlow : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    ¬ Fin64 (ker (i + 64#32) rh rl) ∨
      (Fin64 (ker (i + 64#32) rh rl) ∧ val (ker (i + 64#32) rh rl) = Model.roundAt fmt (Real.cos x)) := by
  have h := hk (X := x + Real.pi / 2) (r := x - K * Real.pi / 128) (idx_add64 hi) frh frl hh hl hrh0
    (by congr 1; push_cast; ring) hr hred (by rwa [Real.sin_add_pi_div_two])
  rwa [Real.sin_add_pi_div_two] at h

/-- The fast path: NaN below `2^-26`, else Payne–Hanek without FMA on `|x|` and the kernel at
`k + 64`. -/
def nfCosFast (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x3e50000000000000#64).toNat then ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else ker ((nfPHR x).1 + 64#32) (nfPHR x).2.1 (nfPHR x).2.2

set_option maxRecDepth 10000 in
/-- **The fast path is correctly rounded or not finite.** -/
theorem nfCosFast_ok {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : NfCRKerOK ker) :
    CosFastOK (nfCosFast ker) := by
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
  exact cosKerNfCR hk hidx frh frl hh hl hrh0 hr hred hlow

/-- The fast path as a program on `[ax, ax, x]`, for a kernel program. -/
def nfCosFastIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) :
    Exp [.u64, .u64, .f64] .f64 :=
  .ite (.ult (v# 0) (.word (0x3e50000000000000#64))) (.ofBits64 (.word (0x7ff8000000000000#64)))
    (nfPHIR kerIR)

theorem nfCosFastIR_eval {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR (fun i => ker (i + 64#32))) :
    CosFastIR (nfCosFastIR kerIR) (nfCosFast ker) := by
  intro x
  unfold nfCosFastIR nfCosFast
  simp only [Exp.evalP, Env.get, nfPHIR_eval_ux hk, decide_eq_true_eq]
  have hs : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat ≥
      (0x8000000000000000#64).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.not_le.2 (lt_of_le_of_lt Nat.and_le_right (by decide))
  simp only [not_le.1 hs, ↓reduceIte]

/-- The fast path with Cody–Waite without FMA below 64. -/
def nfCosFastC (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x3e50000000000000#64).toNat then ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x4050000000000000#64).toNat then
    ker ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (nfCWF x).1)).setWidth 32 + 64#32) (nfCWF x).2.1
      (nfCWF x).2.2
  else nfCosFast ker x

set_option maxRecDepth 10000 in
/-- **The fast path is correctly rounded or not finite.** -/
theorem nfCosFastC_ok {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : NfCRKerOK ker) :
    CosFastOK (nfCosFastC ker) := by
  intro x hx hlo
  have c2 : (0x3e50000000000000#64).toNat = 997 * 2 ^ 52 := rfl
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  unfold nfCosFastC
  rw [F64.word64_abs_toNat, c2]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52
  · simp only [ht, ↓reduceIte]
    exact Or.inl (by decide)
  simp only [ht, ↓reduceIte]
  by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1029 * 2 ^ 52
  · -- Cody–Waite
    have c3 : (0x4050000000000000#64).toNat = 1029 * 2 ^ 52 := rfl
    rw [c3]
    have hhi := abs_lt_of_word hx (T := 1029) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1029 : ℕ) - 1023 : ℤ) = 64 by norm_num] at hhi
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfCW_oks hx hlo hhi
    simp only [hc, ↓reduceIte]
    exact cosKerNfCR hk (cw_idx hidx) frh frl hh hl hrh0 hr hred
      (d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx))
  · have c3 : (0x4050000000000000#64).toNat = 1029 * 2 ^ 52 := rfl
    rw [c3]
    simp only [hc, ↓reduceIte]
    exact nfCosFast_ok hk hx hlo

/-- The fast path with Cody–Waite as a program on `[ax, ax, x]`. -/
def nfCosFastCIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) :
    Exp [.u64, .u64, .f64] .f64 :=
  .ite (.ult (v# 0) (.word (0x3e50000000000000#64))) (.ofBits64 (.word (0x7ff8000000000000#64)))
    (.ite (.ult (v# 0) (.word (0x4050000000000000#64))) (nfCWIR kerIR) (nfCosFastIR kerIR))

theorem nfCosFastCIR_eval {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR (fun i => ker (i + 64#32))) :
    CosFastIR (nfCosFastCIR kerIR) (nfCosFastC ker) := by
  intro x
  have h := nfCosFastIR_eval hk x
  unfold nfCosFastCIR nfCosFastC
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [nfCWIR_eval hk, h]

set_option compiler.extract_closed false in
/-- The function, on the faithful family's table: the kernel is the `sin` one without FMA,
`sin_nfcr_kernel`, printed once for both. -/
def nfCosCRFn (name : String) : Fn1D :=
  c64CosCRFnG name (nfCosFastCIR (kerCallAt "sin_nfcr_kernel" (nfCRKerIR Mathri.Sin.F64.TableData.T.ws) 64#32))
    (accCallC _)

/-- **The correctly rounded binary64 `cos` without FMA, with its fast path.** -/
theorem nfCosCRFn_spec (name : String) : CosSpec64CR (nfCosCRFn name).run :=
  c64CosCRFnG_spec (nfCosFastCIR_eval (kerCallAt_eval _ _ (nfCRKerIR_eval _)))
    (nfCosFastC_ok (nfCRKer_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok))
    (fun ρ _ hw hx hlo => accCallC_eval _ ρ hw hx hlo) name

/-- The variant of a correctly rounded binary64 `cos`. -/
def cosCROf (c : CertifiedCos64CR) : CertifiedCos64CR :=
  ⟨nfCosCRFn c.fn.name, "Mathri.Cos.nfCosCRFn_spec", nfCosCRFn_spec c.fn.name⟩

end Mathri.Cos
