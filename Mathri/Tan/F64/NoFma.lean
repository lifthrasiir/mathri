/-
The faithful binary64 `tan` for targets without FMA: the fast `sin` program without FMA
(`Mathri.NoFma.nfFn`: Payne–Hanek on every `|x| ≥ 2^-26`, `x` itself below), with a kernel that runs
the two parts of the correctly rounded kernel without FMA (`Mathri.NoFma.nfCRKP`) at the table
entries `k` and `k + 64` and divides them as double-doubles without FMA (`nfTanQ`). It serves every
`tan` of accuracy `p ≥ 0`, with no axiom.
-/
import Mathri.Tan.F64.NoFma.Quot
import Mathri.Tan.F64.Fn
import Mathri.Sin.F64.CR.NoFma.FastKernelIR
import Mathri.Sin.F64.NoFma.FnIR
import Mathri.Sin.F64.CR.FastTable

namespace Mathri.Tan

set_option exponentiation.threshold 2000

open Mathri.Sin Mathri.Cos Mathri.NoFma Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- **A `tan` kernel's promise without FMA**: on the reduction `nfPH_spec` gives, and where
`|sin x|` and `|cos x|` are at least `2^-61`, within `2^p` ulps of `tan x`. -/
def TanNfKerOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) → |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - (x - K * Real.pi / 128)| ≤ 1 / 2 ^ 69 * |x - K * Real.pi / 128| + 1 / 2 ^ 126 →
    1 / 2 ^ 61 ≤ |Real.sin x| → 1 / 2 ^ 61 ≤ |Real.cos x| →
    Fin64 (ker i rh rl) ∧ |val (ker i rh rl) - Real.tan x| ≤ 2 ^ p * ulp (Real.tan x)

/-- The quotient without FMA of a pair kernel at `i` and `i + 64`, before its final rounding. -/
def nfTanPair (kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) (i : BitVec 32)
    (rh rl : Binary64) : Binary64 × Binary64 :=
  nfTanQ (kp i rh rl).1 (kp i rh rl).2 (kp (i + 64#32) rh rl).1 (kp (i + 64#32) rh rl).2

set_option maxRecDepth 10000 in
/-- **The pair's quotient is within `2^-56` relative of `tan x`.** -/
theorem nfTanPair_spec {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64}
    (hk : NfKerPOK kp) {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh) (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80)
    (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hr : |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - (x - K * Real.pi / 128)| ≤
      1 / 2 ^ 69 * |x - K * Real.pi / 128| + 1 / 2 ^ 126)
    (hS : 1 / 2 ^ 61 ≤ |Real.sin x|) (hC : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    Fin64 (nfTanPair kp i rh rl).1 ∧ Fin64 (nfTanPair kp i rh rl).2 ∧
      |val (nfTanPair kp i rh rl).1 + val (nfTanPair kp i rh rl).2 - Real.tan x| ≤
        1 / 2 ^ 56 * |Real.tan x| := by
  obtain ⟨fs1, fs2, es, ls⟩ := hk (X := x) (r := x - K * Real.pi / 128) hi frh frl hh hl hrh0
    (by congr 1; ring) hr hred hS
  have hS' : 1 / 2 ^ 61 ≤ |Real.sin (x + Real.pi / 2)| := by rwa [Real.sin_add_pi_div_two]
  obtain ⟨fc1, fc2, ec, lc⟩ := hk (X := x + Real.pi / 2) (r := x - K * Real.pi / 128)
    (idx_add64 hi) frh frl hh hl hrh0 (by congr 1; push_cast; ring) hr hred hS'
  rw [Real.sin_add_pi_div_two] at ec lc
  rw [Real.tan_eq_sin_div_cos]
  exact tqn_spec fs1 fs2 fc1 fc2 hS (Real.abs_sin_le_one x) hC (Real.abs_cos_le_one x) es ls ec lc

/-- The faithful kernel without FMA: `RN(q + ql)`. -/
def nfTanKer (kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) (i : BitVec 32)
    (rh rl : Binary64) : Binary64 :=
  (nfTanPair kp i rh rl).1 + (nfTanPair kp i rh rl).2

set_option maxRecDepth 10000 in
/-- **The faithful kernel without FMA is within one ulp.** -/
theorem nfTanKer_ok {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64}
    (hk : NfKerPOK kp) : TanNfKerOK (nfTanKer kp) 0 := by
  intro i K rh rl x hi frh frl hh hl hrh0 hr hred hS hC
  obtain ⟨f1, f2, e⟩ := nfTanPair_spec hk hi frh frl hh hl hrh0 hr hred hS hC
  set q := (nfTanPair kp i rh rl).1
  set ql := (nfTanPair kp i rh rl).2
  have hT : |Real.tan x| ≤ 2 ^ 61 := by
    rw [Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hC)]
    have := Real.abs_sin_le_one x
    calc |Real.sin x| ≤ 1 := this
      _ = 2 ^ 61 * (1 / 2 ^ 61) := by norm_num
      _ ≤ 2 ^ 61 * |Real.cos x| := by gcongr
  have hz : |val q + val ql| ≤ 2 ^ 62 := by
    have := abs_sub_abs_le_abs_sub (val q + val ql) (Real.tan x); nlinarith
  have fs : Fin64 (q + ql) := add_fin f1 f2 (hz.trans (by norm_num))
  unfold nfTanKer
  refine ⟨fs, ?_⟩
  rw [add_val fs, zpow_zero, one_mul]
  refine faithful (e.trans ?_)
  have := half_ulp64 (Real.tan x)
  have : 1 / 2 ^ 56 * |Real.tan x| ≤ 1 / 2 ^ 54 * |Real.tan x| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  linarith

set_option maxRecDepth 10000 in
/-- **The model is a `tan` within `2^p` ulps** for a kernel within one ulp, `p ≥ 0`. -/
theorem nfTanG_spec {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ}
    (hk : TanNfKerOK ker 0) (hp : 0 ≤ p) : TanSpec64 (nfSinG ker) p := by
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
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have e26 : (2 : ℝ) ^ ((997 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 26 := by norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hfw := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    unfold nfSinG
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    rw [hax, c1, c2, hux, c4]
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
    -- Payne–Hanek
    obtain ⟨-, hpos, hneg⟩ := le_abs_of_word hx (T := 997) (by norm_num) (by omega)
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfPH_spec hx hlo
    have hS' : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
      rcases abs_choice (val x) with h | h <;> rw [h]
      · exact hS
      · rw [Real.sin_neg, abs_neg]; exact hS
    have hC' : 1 / 2 ^ 61 ≤ |Real.cos (|val x|)| := by rwa [Real.cos_abs]
    obtain ⟨hf, he⟩ := hk hidx frh frl hh hl hrh0 (x := |val x|) hr hred hS' hC'
    rw [zpow_zero, one_mul] at he
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · simp only [hs, ↓reduceIte]
      rw [abs_of_nonneg (hpos hs)] at he
      exact ⟨hf, he.trans (le_mul_of_one_le_left ((abs_nonneg _).trans he) hp1)⟩
    · simp only [hs, ↓reduceIte]
      have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
      rw [hn, Real.tan_neg] at he
      refine ⟨neg_fin hf, ?_⟩
      rw [val_neg hf, show -val (ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2) -
        Real.tan (val x) = -(val (ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2) -
          -Real.tan (val x)) by ring, abs_neg]
      rw [ulp_neg] at he
      exact he.trans (le_mul_of_one_le_left ((abs_nonneg _).trans he) hp1)
  · -- NaN and infinities
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
      by_contra h; exact hx ((fin_iff_word64 x).2 h)
    unfold nfSinG
    have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    rw [hax, c1]
    simp only [hf1, ↓reduceIte]
    decide
  · -- zeros
    unfold nfSinG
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

/-! ## The program -/

/-- The faithful kernel without FMA as a program, in the context `[rl, rh, i, …]`:

    (sh, sl) = pair(i, rh, rl); (ch, cl) = pair(i + 64, rh, rl)
    q = sh / ch; chh = hi(ch, 27); qh = hi(q, 26); p = chh·qh
    pe = chh·(q - qh) + (ch - chh)·q; t = (sh - p) - pe; t2 = (t + sl) - q·cl
    q + t2 / (ch + cl) -/
def nfTanKerIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  -- [sl, sh, rl, rh, i]
  .unpack (.call (ps := [.u32, .f64, .f64]) "sin_nf_pair" .hot (nfCRKPIR ws (Γ := []))
    (.tcons (.var (.succ (.succ .zero))) (.tcons (.var (.succ .zero)) (.tcons (.var .zero) .tnil))))
  -- [cl, ch, sl, sh, rl, rh, i]
  (.unpack (Γ := .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ)
    (.call (ps := [.u32, .f64, .f64]) "sin_nf_pair" .hot (nfCRKPIR ws (Γ := []))
      (.tcons (.iadd (.var (.succ (.succ (.succ (.succ .zero))))) (.word 64#32))
        (.tcons (.var (.succ (.succ (.succ .zero)))) (.tcons (.var (.succ (.succ .zero))) .tnil))))
    (.let_ (.div64 (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))
    (.let_ (.ofBits64 (.shl (.shr (.bits64 (.var (.succ (.succ .zero)))) 27) 27))
    (.let_ (.ofBits64 (.shl (.shr (.bits64 (.var (.succ .zero))) 26) 26))
    (.let_ (.mul64 (.var (.succ .zero)) (.var .zero))
    (.let_ (.add64 (.mul64 (.var (.succ (.succ .zero))) (.sub64 (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))) (.mul64 (.sub64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ (.succ .zero)))) (.var (.succ (.succ (.succ .zero))))))
    (.let_ (.sub64 (.sub64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.var (.succ .zero))) (.var .zero))
    (.let_ (.sub64 (.add64 (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.add64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.div64 (.var .zero) (.add64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

set_option maxRecDepth 100000 in
theorem nfTanKerIR_eval (ws : List (BitVec 64)) : D1KerIR (nfTanKerIR ws) (nfTanKer (nfCRKP ws)) := by
  intro Γ i rh rl ρ
  simp only [nfTanKerIR, Exp.evalP, Env.get, Env.pushT, nfTanKer, nfTanPair, nfTanQ,
    hi, hiWord]
  rfl

/-- The faithful `tan` without FMA under the name `name`, printed with the kernel `tan_nf_kernel`. -/
def nfTanFn (name : String) : Fn1D :=
  nfFn name (kerCall "tan_nf_kernel" (nfTanKerIR Mathri.Sin.F64.TableData.T.ws))

/-- **The `tan` without FMA is within `2^p` ulps** of `tan` on every input, for every `p ≥ 0`,
with no axiom. -/
theorem nfTanFn_spec (name : String) (p : ℤ) (hp : 0 ≤ p) : TanSpec64 (nfTanFn name).run p := by
  have e : (nfTanFn name).run = nfSinG (nfTanKer (nfCRKP Mathri.Sin.F64.TableData.T.ws)) :=
    funext (nfFn_run (kerCall_eval _ (nfTanKerIR_eval _)) name)
  rw [e]
  exact nfTanG_spec (nfTanKer_ok (nfCRKP_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok)) hp

/-- The variant of a binary64 `tan` with an FMA, when its accuracy allows. -/
def tanOf (c : CertifiedTan64) : Option CertifiedTan64 :=
  if h : 0 ≤ c.p then
    some ⟨nfTanFn c.fn.name, c.p, "Mathri.Tan.nfTanFn_spec", nfTanFn_spec c.fn.name c.p h⟩
  else none

end Mathri.Tan
