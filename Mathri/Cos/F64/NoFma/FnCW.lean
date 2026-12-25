/-
The binary64 `cos` without FMA with a Cody–Waite reduction, for the `pN` kernels: the `sin`
program of `Mathri.Sin.F64.NoFma.FnCW` with the kernel at the table entry `k + 64`, `1` below
`2^-27`, and Payne–Hanek on `|x| ≥ 64`.
-/
module

public import Mathri.Sin.F64.NoFma.FnCW
public import Mathri.Cos.F64.NoFma
import Mathri.F64.Word
import Mathri.Cos.F64.Lower

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.NoFma Mathri.IR Mathri.F64 FloatLib.Floats

/-- The whole function, for a Cody–Waite reduction `cw` (`NfCWOK`) and a `sin` kernel `ker`
(`D1KerOK`). -/
def nfCCosG (cw : Binary64 → Binary64 × Binary64 × Binary64)
    (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x7ff0000000000000#64).toNat then
    if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x3e40000000000000#64).toNat then ExecFloat.Binary.ofNatBits wONE
    else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x4050000000000000#64).toNat then
      ker ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cw x).1)).setWidth 32 + 64#32)
        (cw x).2.1 (cw x).2.2
    else ker ((nfPHR x).1 + 64#32) (nfPHR x).2.1 (nfPHR x).2.2
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

set_option maxRecDepth 10000 in
/-- **The model is a `cos` within `2^p` ulps** for every `sin` kernel within `2^p` ulps, from a
Cody–Waite reduction at least as precise as the kernel asks, `ε ≥ 2^-62`. -/
private theorem nfCCosG_spec {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} {ε : ℝ} (hcw : NfCWOK cw ε)
    (hk : D1KerOK ker p ε) (hε : 1 / 2 ^ 62 ≤ ε) (hp : 0 ≤ p) : CosSpec64 (nfCCosG cw ker) p := by
  have hp1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
  have hax : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    intro x
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have c2 : (0x3e40000000000000#64).toNat = 996 * 2 ^ 52 := rfl
  have c3 : (0x4050000000000000#64).toNat = 1029 * 2 ^ 52 := rfl
  have e27 : (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 := by norm_num
  have e7 : (2 : ℝ) ^ ((1029 : ℕ) - 1023 : ℤ) = 64 := by norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hfw := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    unfold nfCCosG
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    rw [hax, c1, c2, c3]
    simp only [hf1, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52
    · -- tiny
      simp only [ht, ↓reduceIte]
      have := abs_lt_of_word hx (T := 996) (by norm_num) (by omega)
      rw [e27] at this
      have ht := d1_cos_tiny (this.trans (by norm_num))
      have hu : 0 ≤ ulp (Real.cos (val x)) := (abs_nonneg _).trans ht
      obtain ⟨f1, v1⟩ := d5_one
      rw [v1]; push_cast
      exact ⟨f1, ht.trans (le_mul_of_one_le_left hu hp1)⟩
    simp only [ht, ↓reduceIte]
    have hlo := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
    rw [e27] at hlo
    have hlow := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
    by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1029 * 2 ^ 52
    · -- Cody–Waite
      simp only [hc, ↓reduceIte]
      have hhi := abs_lt_of_word hx (T := 1029) (by norm_num) (by omega)
      rw [e7] at hhi
      obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := hcw hx hlo (hhi.trans (by norm_num))
      exact cosKer hk (K := K) (cw_idx hidx) frh frl hh hl hrh0 hr hred hlow
    -- Payne–Hanek, on `|x|`
    simp only [hc, ↓reduceIte]
    have hlo7 := (le_abs_of_word hx (T := 1029) (by norm_num) (by omega)).1
    rw [e7] at hlo7
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ :=
      nfPH_ker hx (le_trans (by norm_num) hlo7) hε
    rw [← Real.cos_abs] at hlow ⊢
    exact cosKer hk hidx frh frl hh hl hrh0 hr hred hlow
  · -- NaN and infinities
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
      by_contra h; exact hx ((fin_iff_word64 x).2 h)
    unfold nfCCosG
    have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    rw [hax, c1]
    simp only [hf1, ↓reduceIte]
    decide

/-- The whole program, for a Cody–Waite program (with its kernel) and a kernel program: the
dispatch of `nfCIR` with `ax` in both word slots, and `1` below `2^-27`. -/
def nfCCosIR (cwIR : Exp [.u64, .u64, .f64] .f64)
    (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) : Exp [.f64] .f64 :=
  .note (.rem "cos is even; ax is the word of |x|") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
  (.let_ "a" (v# 0)
    (.ite (.ult (v# 0) (.word (0x7ff0000000000000#64)))
      (.note (.rem
          "\nNaN and infinities give NaN; below 2^-27 the result is 1;\nCody-Waite reduction \
              below 64, else Payne-Hanek") <|
       .ite (.ult (v# 0) (.word (0x3e40000000000000#64))) (.f64 wONE)
        (.ite (.ult (v# 0) (.word (0x4050000000000000#64))) cwIR (nfPHIR kerIR)))
      (.flag .invalid (v# 2) (.ofBits64 (.word (0x7ff8000000000000#64))))))

/-- The function of a Cody–Waite program and a kernel program. -/
def nfCCosFn (name : String) (cwIR : Exp [.u64, .u64, .f64] .f64)
    (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) : Fn1D :=
  ⟨name, nfCCosIR cwIR kerIR⟩

private theorem nfCCosFn_run {cwIR : Exp [.u64, .u64, .f64] .f64}
    {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {cw : Binary64 → Binary64 × Binary64 × Binary64} {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    (hc : D1CWIR cwIR cw (fun i => ker (i + 64#32))) (hk : D1KerIR kerIR (fun i => ker (i + 64#32)))
    (name : String) (x : Binary64) : (nfCCosFn name cwIR kerIR).run x = nfCCosG cw ker x := by
  unfold nfCCosFn Fn1D.run Exp.eval nfCCosIR
  simp only [Exp.evalP, Env.get, nfPHIR_eval_ux hk, decide_eq_true_eq]
  rw [hc]
  unfold nfCCosG
  have hs : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat ≥
      (0x8000000000000000#64).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.not_le.2 (lt_of_le_of_lt Nat.and_le_right (by decide))
  simp only [not_le.1 hs, ↓reduceIte]

/-- **The program is a `cos` within `2^p` ulps** for a `sin` kernel within `2^p` ulps and a
Cody–Waite reduction as precise as it asks. -/
theorem nfCCosFn_spec {cwIR : Exp [.u64, .u64, .f64] .f64}
    {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {cw : Binary64 → Binary64 × Binary64 × Binary64} {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    {p : ℤ} {ε : ℝ} (hc : D1CWIR cwIR cw (fun i => ker (i + 64#32)))
    (hk : D1KerIR kerIR (fun i => ker (i + 64#32))) (hcw : NfCWOK cw ε) (hok : D1KerOK ker p ε)
    (hε : 1 / 2 ^ 62 ≤ ε) (hp : 0 ≤ p) (name : String) :
    CosSpec64 (nfCCosFn name cwIR kerIR).run p := by
  have e : (nfCCosFn name cwIR kerIR).run = nfCCosG cw ker := funext (nfCCosFn_run hc hk name)
  rw [e]; exact nfCCosG_spec hcw hok hε hp

end Mathri.Cos
