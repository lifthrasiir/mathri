/-
The binary64 `tan` without FMA with a Cody–Waite reduction: the `sin` program of
`Mathri.Sin.F64.NoFma.FnCW` with a `tan` kernel (`nfCTanG_gen`). For the `pN` kernels, the quotient
kernel `tanKerD` (a `sin` kernel at the table entries `k` and `k + 64`, divided once), from a `sin`
kernel within `E·|sin X|` (`nfCTanG_spec`).
-/
module

public import Mathri.Sin.F64.NoFma.FnCW
public import Mathri.Tan.F64.Div
public import Mathri.Tan.F64.NoFma
import Mathri.F64.Word
import Mathri.Sin.F64.Core
import Mathri.Cos.F64.Lower

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.Cos Mathri.NoFma Mathri.IR Mathri.F64 FloatLib.Floats

set_option maxRecDepth 10000 in
/-- **The quotient kernel is within `2^p` ulps** of `tan x` for a `sin` kernel within `E·|sin X|`,
on a reduction as precise as the kernel asks. -/
private theorem tanKerD_red {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {ε E : ℝ} {p : ℤ}
    (hk : D1KerRel ker ε E) (hE0 : 0 ≤ E) (hE : E ≤ 1 / 4)
    (hp : (2 * E * (1 + 2 * E) + 1 / 2 ^ 53 * (1 + 2 * E * (1 + 2 * E)) + 1 / 2 ^ 139) * 2 ^ 53 ≤
      2 ^ p)
    {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ} (hi : (i.toNat : ℤ) % 256 = K % 256)
    (frh : Fin64 rh) (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80)
    (hl : |val rl| ≤ 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 70) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hr : |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - (x - K * Real.pi / 128)| ≤ ε * |x - K * Real.pi / 128| + 1 / 2 ^ 125)
    (hS : 1 / 2 ^ 61 ≤ |Real.sin x|) (hC : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    Fin64 (tanKerD ker i rh rl) ∧ |val (tanKerD ker i rh rl) - Real.tan x| ≤ 2 ^ p * ulp (Real.tan x) := by
  obtain ⟨fs, es⟩ := hk (X := x) (r := x - K * Real.pi / 128) hi frh frl hh hl hrh0
    (by congr 1; ring) hr hred hS
  have hS' : 1 / 2 ^ 61 ≤ |Real.sin (x + Real.pi / 2)| := by rwa [Real.sin_add_pi_div_two]
  obtain ⟨fc, ec⟩ := hk (X := x + Real.pi / 2) (r := x - K * Real.pi / 128) (idx_add64 hi) frh frl
    hh hl hrh0 (by congr 1; push_cast; ring) hr hred hS'
  rw [Real.sin_add_pi_div_two] at ec
  have hCp : 0 < |Real.cos x| := lt_of_lt_of_le (by norm_num) hC
  obtain ⟨hc0, hq⟩ := quot_rel es ec hE0 hE (abs_pos.1 hCp)
  rw [← Real.tan_eq_sin_div_cos] at hq
  have hTl : 1 / 2 ^ 61 ≤ |Real.tan x| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, le_div_iff₀ hCp]
    have := Real.abs_cos_le_one x
    calc 1 / 2 ^ 61 * |Real.cos x| ≤ 1 / 2 ^ 61 * 1 := mul_le_mul_of_nonneg_left this (by norm_num)
      _ ≤ |Real.sin x| := by linarith only [hS]
  have ha : 2 * E * (1 + 2 * E) ≤ 1 := by
    have h1 : 2 * E ≤ 1 / 2 := by linarith only [hE]
    have h2 : 1 + 2 * E ≤ 2 := by linarith only [hE]
    calc 2 * E * (1 + 2 * E) ≤ 1 / 2 * 2 := mul_le_mul h1 h2 (by linarith only [hE0]) (by norm_num)
      _ = 1 := by norm_num
  have fq : Fin64 (tanKerD ker i rh rl) := by
    refine div_fin fs fc hc0 (fin_le ?_)
    have := abs_le_of_sub hq
    have : 2 * E * (1 + 2 * E) * |Real.tan x| ≤ |Real.tan x| :=
      mul_le_of_le_one_left (abs_nonneg _) ha
    have hT : |Real.tan x| ≤ 2 ^ 61 := by
      rw [Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ hCp]
      calc |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
        _ = 2 ^ 61 * (1 / 2 ^ 61) := by norm_num
        _ ≤ 2 ^ 61 * |Real.cos x| := by gcongr
    linarith
  refine ⟨fq, ?_⟩
  unfold tanKerD at fq ⊢
  rw [div_val fc fq]
  exact ulp_of_rel64 (rel_round64 hq hTl) hp

set_option maxRecDepth 10000 in
/-- **The model is a `tan` within `2^p` ulps** for a kernel within `2^p` ulps on the Cody–Waite
branch (`hcw`) and on Payne–Hanek's reduction (`TanNfKerOK`). -/
theorem nfCTanG_gen {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ}
    (hcw : ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → |val x| < 64 →
      1 / 2 ^ 61 ≤ |Real.sin (val x)| → 1 / 2 ^ 61 ≤ |Real.cos (val x)| →
      Fin64 (ker ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cw x).1)).setWidth 32) (cw x).2.1
        (cw x).2.2) ∧
      |val (ker ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cw x).1)).setWidth 32) (cw x).2.1
        (cw x).2.2) - Real.tan (val x)| ≤ 2 ^ p * ulp (Real.tan (val x)))
    (hph : TanNfKerOK ker p) (hp : 0 ≤ p) : TanSpec64 (nfCSinG cw ker) p := by
  have hp1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
  have hax : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    intro x
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]
  have hux : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := fun x => by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have c2 : (0x3e50000000000000#64).toNat = 997 * 2 ^ 52 := rfl
  have c3 : (0x4050000000000000#64).toNat = 1029 * 2 ^ 52 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have e26 : (2 : ℝ) ^ ((997 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 26 := by norm_num
  have e7 : (2 : ℝ) ^ ((1029 : ℕ) - 1023 : ℤ) = 64 := by norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hfw := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    unfold nfCSinG
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    rw [hax, c1, c2, c3, hux, c4]
    simp only [hf1, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52
    · -- tiny
      simp only [ht, ↓reduceIte]
      have := abs_lt_of_word hx (T := 997) (by norm_num) (by omega)
      rw [e26] at this
      have ht := tan_tiny this
      have hu : 0 ≤ ulp (Real.tan (val x)) := (abs_nonneg _).trans ht
      exact ⟨hx, ht.trans (le_mul_of_one_le_left hu hp1)⟩
    simp only [ht, ↓reduceIte]
    have hlo := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
    rw [e26] at hlo
    have hS := d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx)
    have hC := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
    by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1029 * 2 ^ 52
    · -- Cody–Waite
      simp only [hc, ↓reduceIte]
      have hhi := abs_lt_of_word hx (T := 1029) (by norm_num) (by omega)
      rw [e7] at hhi
      exact hcw hx hlo hhi hS hC
    -- Payne–Hanek
    simp only [hc, ↓reduceIte]
    obtain ⟨-, hpos, hneg⟩ := le_abs_of_word hx (T := 997) (by norm_num) (by omega)
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfPH_spec hx hlo
    have hS' : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
      rcases abs_choice (val x) with h | h <;> rw [h]
      · exact hS
      · rw [Real.sin_neg, abs_neg]; exact hS
    have hC' : 1 / 2 ^ 61 ≤ |Real.cos (|val x|)| := by rwa [Real.cos_abs]
    obtain ⟨hf, he⟩ := hph hidx frh frl hh hl hrh0 (x := |val x|) hr hred hS' hC'
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · simp only [hs, ↓reduceIte]
      rw [abs_of_nonneg (hpos hs)] at he
      exact ⟨hf, he⟩
    · simp only [hs, ↓reduceIte]
      have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
      rw [hn, Real.tan_neg] at he
      refine ⟨neg_fin hf, ?_⟩
      rw [val_neg hf, ← ulp_neg, show -val (ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2) -
        Real.tan (val x) = -(val (ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2) -
          -Real.tan (val x)) by ring, abs_neg]
      exact he
  · -- NaN and infinities
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
      by_contra h; exact hx ((fin_iff_word64 x).2 h)
    unfold nfCSinG
    have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    rw [hax, c1]
    simp only [hf1, ↓reduceIte]
    decide
  · -- zeros
    unfold nfCSinG
    have hfw := (fin_iff_word64 x).1 hx
    have ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52 := by
      by_contra hc
      have := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
      rw [h0, abs_zero] at this
      have : (0 : ℝ) < 2 ^ ((997 : ℕ) - 1023 : ℤ) := two_zpow_pos _
      linarith
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    rw [hax, c1, c2]
    simp only [hf1, ht, ↓reduceIte]


set_option maxRecDepth 10000 in
/-- **The model is a `tan` within `2^p` ulps** for a `sin` kernel within `E·|sin X|`, from a
Cody–Waite reduction at least as precise as the kernel asks, `ε ≥ 2^-62`. -/
theorem nfCTanG_spec {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {ε E : ℝ} {p : ℤ} (hcw : NfCWOK cw ε)
    (hk : D1KerRel ker ε E) (hε : 1 / 2 ^ 62 ≤ ε) (hE0 : 0 ≤ E) (hE : E ≤ 1 / 4)
    (hpE : (2 * E * (1 + 2 * E) + 1 / 2 ^ 53 * (1 + 2 * E * (1 + 2 * E)) + 1 / 2 ^ 139) * 2 ^ 53 ≤
      2 ^ p) (hp : 0 ≤ p) : TanSpec64 (nfCSinG cw (tanKerD ker)) p := by
  refine nfCTanG_gen (fun {x} hx hlo hhi hS hC => ?_)
    (fun {i K rh rl x} hi frh frl hh hl hrh0 hr hred hS hC => ?_) hp
  · obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ :=
      hcw hx (le_trans (by norm_num) hlo) (hhi.trans (by norm_num))
    exact tanKerD_red hk hE0 hE hpE (K := K) (cw_idx hidx) frh frl hh hl hrh0 hr hred hS hC
  · have h1 := abs_nonneg (val rh)
    have h2 := abs_nonneg (x - K * Real.pi / 128)
    have h3 := mul_le_mul_of_nonneg_right (le_trans (by norm_num) hε : (1 : ℝ) / 2 ^ 69 ≤ ε) h2
    exact tanKerD_red hk hE0 hE hpE hi frh frl hh (by linarith only [hl, h1]) hrh0 hr
      (by linarith only [hred, h3]) hS hC

/-- The function: the program `nfCFn` with the quotient kernel, printed once as the C function
`tname` around the `sin` kernel `kname`, on the Cody–Waite program `cw` (`nfCWIR` or `nfCW5IR`). -/
def nfCTanFn (name tname kname : String)
    (cw : ({Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) → Exp [.u64, .u64, .f64] .f64)
    (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) : Fn1D :=
  nfCFn name (cw (kerCall tname (tanKerDIR kname kerIR))) (kerCall tname (tanKerDIR kname kerIR))

/-- **The binary64 `tan` without FMA within `2^p` ulps**, for a `sin` kernel within `E·|sin X|`. -/
theorem nfCTanFn_spec {cwP : ({Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) → Exp [.u64, .u64, .f64] .f64}
    {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {ε E : ℝ} {p : ℤ}
    (hcp : ∀ {kIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
      {k : BitVec 32 → Binary64 → Binary64 → Binary64}, D1KerIR kIR k → D1CWIR (cwP kIR) cw k)
    (hcw : NfCWOK cw ε) (hir : D1KerIR kerIR ker) (hk : D1KerRel ker ε E) (hε : 1 / 2 ^ 62 ≤ ε)
    (hE0 : 0 ≤ E) (hE : E ≤ 1 / 4)
    (hpE : (2 * E * (1 + 2 * E) + 1 / 2 ^ 53 * (1 + 2 * E * (1 + 2 * E)) + 1 / 2 ^ 139) * 2 ^ 53 ≤
      2 ^ p) (hp : 0 ≤ p) (name tname kname : String) :
    TanSpec64 (nfCTanFn name tname kname cwP kerIR).run p := by
  have hki : D1KerIR (kerCall tname (tanKerDIR kname kerIR)) (tanKerD ker) :=
    kerCall_eval _ (tanKerDIR_eval kname hir)
  have e : (nfCTanFn name tname kname cwP kerIR).run = nfCSinG cw (tanKerD ker) :=
    funext (nfCFn_run (hcp hki) hki name)
  rw [e]
  exact nfCTanG_spec hcw hk hε hE0 hE hpE hp

end Mathri.Tan
