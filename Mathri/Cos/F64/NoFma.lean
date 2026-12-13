/-
The binary64 `cos` for targets without FMA: the fast faithful `sin` program without FMA
(`Mathri.Sin.F64.NoFma.Fn`), Payne–Hanek on every `|x| ≥ 2^-26` and its kernel at the table entry
`k + 64`, as `Mathri.Cos.F64.Fn` does for the family with FMA. It serves every `cos` of accuracy
`p ≥ 0`, with no axiom.
-/
module

public import Mathri.Sin.F64.NoFma
public import Mathri.Cos.F64.Fn
import Mathri.Cos.F64.Lower

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.NoFma Mathri.IR Mathri.F64 FloatLib.Floats

/-- The whole function, for a kernel `ker` (`D1KerOK`). -/
def nfCosG (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x7ff0000000000000#64).toNat then
    if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x3e50000000000000#64).toNat then ExecFloat.Binary.ofNatBits wONE
    else ker ((nfPHR x).1 + 64#32) (nfPHR x).2.1 (nfPHR x).2.2
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

set_option maxRecDepth 10000 in
/-- **The model is a `cos` within `2^p` ulps** for every `sin` kernel within `2^p` ulps that takes
a reduction within `2^-62` (`nfPH_spec` gives `2^-69`). -/
private theorem nfCosG_spec {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} {ε : ℝ}
    (hk : D1KerOK ker p ε) (hε : 1 / 2 ^ 62 ≤ ε) (hp : 0 ≤ p) : CosSpec64 (nfCosG ker) p := by
  have hp1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
  have hax : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    intro x
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have c2 : (0x3e50000000000000#64).toNat = 997 * 2 ^ 52 := rfl
  have e26 : (2 : ℝ) ^ ((997 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 26 := by norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hfw := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    unfold nfCosG
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    rw [hax, c1, c2]
    simp only [hf1, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52
    · -- tiny
      simp only [ht, ↓reduceIte]
      have := abs_lt_of_word hx (T := 997) (by norm_num) (by omega)
      rw [e26] at this
      have ht := d1_cos_tiny this
      have hu : 0 ≤ ulp (Real.cos (val x)) := (abs_nonneg _).trans ht
      obtain ⟨f1, v1⟩ := d5_one
      rw [v1]; push_cast
      exact ⟨f1, ht.trans (le_mul_of_one_le_left hu hp1)⟩
    simp only [ht, ↓reduceIte]
    have hlo := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
    rw [e26] at hlo
    have hlow := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
    -- Payne–Hanek, on `|x|`
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfPH_spec hx hlo
    replace hl : |val (nfPHR x).2.2| ≤ 1 / 2 ^ 50 * |val (nfPHR x).2.1| + 1 / 2 ^ 70 := by
      have := abs_nonneg (val (nfPHR x).2.1); linarith
    replace hred : |val (nfPHR x).2.1 + val (nfPHR x).2.2 - (|val x| - K * Real.pi / 128)| ≤
        ε * |(|val x|) - K * Real.pi / 128| + 1 / 2 ^ 125 := by
      have := abs_nonneg (|val x| - K * Real.pi / 128)
      have := mul_le_mul_of_nonneg_right hε this
      linarith
    rw [← Real.cos_abs] at hlow ⊢
    exact cosKer hk hidx frh frl hh hl hrh0 hr hred hlow
  · -- NaN and infinities
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
      by_contra h; exact hx ((fin_iff_word64 x).2 h)
    unfold nfCosG
    have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    rw [hax, c1]
    simp only [hf1, ↓reduceIte]
    decide

set_option maxRecDepth 100000 in
/-- Payne–Hanek without FMA with any word in place of `ux`: the sign test reads that word. -/
theorem nfPHIR_eval_ux {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) (x : Binary64)
    (ux : BitVec 64) :
    (nfPHIR kerIR).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (.cons ux (.cons x .nil))) =
      if ux.toNat < (0x8000000000000000#64).toNat then
        ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2
      else -ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2 := by
  simp only [nfPHIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rw [hk]
  rfl

/-- The whole program, for a kernel program: `nfIR` with `ax` in both word slots, and `1` below
`2^-26`. -/
def nfCosIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) : Exp [.f64] .f64 :=
  .let_ (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
  (.let_ (v# 0)
    (.ite (.ult (v# 0) (.word (0x7ff0000000000000#64)))
      (.ite (.ult (v# 0) (.word (0x3e50000000000000#64))) (.f64 wONE) (nfPHIR kerIR))
      (.flag .invalid (v# 2) (.ofBits64 (.word (0x7ff8000000000000#64))))))

private theorem nfCosIR_run {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR (fun i => ker (i + 64#32)))
    (x : Binary64) : (nfCosIR kerIR).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      nfCosG ker x := by
  unfold nfCosIR
  simp only [Exp.evalP, Env.get, nfPHIR_eval_ux hk, decide_eq_true_eq]
  unfold nfCosG
  have hs : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat ≥
      (0x8000000000000000#64).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.not_le.2 (lt_of_le_of_lt Nat.and_le_right (by decide))
  simp only [not_le.1 hs, ↓reduceIte]

/-- The fast `cos` without FMA under the name `name`: its kernel is the `sin` one,
`sin_nf_kernel`, printed once for both. -/
def cosFastFn (name : String) : Fn1D :=
  ⟨name, nfCosIR (kerCallAt "sin_nf_kernel" (nfKerIR Mathri.Sin.F64.TableData.T.ws) 64#32)⟩

/-- **The fast `cos` without FMA is within `2^p` ulps** of `cos` on every input, for every `p ≥ 0`,
with no axiom. -/
theorem cosFast_spec (name : String) (p : ℤ) (hp : 0 ≤ p) : CosSpec64 (cosFastFn name).run p := by
  have e : (cosFastFn name).run = nfCosG (nfKer Mathri.Sin.F64.TableData.T.ws) :=
    funext (nfCosIR_run (kerCallAt_eval _ _ (nfKerIR_eval _)))
  rw [e]
  exact nfCosG_spec (kerOK_mono (nfKer_ok Mathri.Sin.F64.TableData.T_ok) hp) le_rfl hp

/-- The variant of a binary64 `cos` with an FMA, when its accuracy allows. -/
def cosOf (c : CertifiedCos64) : Option CertifiedCos64 :=
  if h : 0 ≤ c.p then
    some ⟨cosFastFn c.fn.name, c.p, "Mathri.Cos.cosFast_spec", cosFast_spec c.fn.name c.p h⟩
  else none

end Mathri.Cos
