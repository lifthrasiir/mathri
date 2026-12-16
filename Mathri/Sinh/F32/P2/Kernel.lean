/-
The kernel of the binary32 `sinhf_p2` and `coshf_p2` off its polynomial, in binary32 with FMA, on
`r` (`|r| ≤ 0.3466`) and `w = ±2^-2n`:

    cP = 1 + w,  cM = 1 - w,  s = r·r
    qo  = fma(s, fma(s, E6, E4), E2)          -- (cosh r - 1)/s
    e35 = fma(s, E5, E3)                      -- (sinh r/r - 1)/s
    V = fma(cM, r, w),  G = (cM·r)·s,  X = fma(G, e35, V)
    T = fma(cP·s, qo, X)

`1 + T` approximates `(1 + w)·cosh r + (1 - w)·sinh r = e^r + w·e^-r`: with `E2 … E6` the
coefficients of `mathri_expf_p1`'s polynomial `p ≈ e^r`, `1 + s·qo` and `r·(1 + s·e35)` are its even
and odd parts. `shT_spec` bounds the rounding error by an explicit function `shKE` of `r`, `w` and
the errors of `cP` and `cM`, which the certificates bound with `interval`.
-/
module

public import Mathri.Sinh.F32.P2.Err
public import Mathri.Sinh.Spec
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 FloatLib.Floats

/-! ## The kernel -/

theorem one32_dec : Fin32 one32 ∧ val one32 = 1 := by
  have h := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  push_cast at h; exact h

/-- `T` from `r` and `w`, on the coefficients `e2 … e6`. -/
def shT (e2 e3 e4 e5 e6 r w : Binary32) : Binary32 :=
  ExecFloat.Binary.fma ((one32 + w) * (r * r))
    (ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma (r * r) e6 e4) e2)
    (ExecFloat.Binary.fma (((one32 - w) * r) * (r * r)) (ExecFloat.Binary.fma (r * r) e5 e3)
      (ExecFloat.Binary.fma (one32 - w) r w))

/-! ## The exact values and the errors -/

section
variable (E2 E3 E4 E5 E6 R W ecP ecM : ℝ)

/-- `T` in exact arithmetic. -/
def shTT : ℝ :=
  ((1 + W) * (R * R)) * ((R * R) * ((R * R) * E6 + E4) + E2) +
    ((((1 - W) * R) * (R * R)) * ((R * R) * E5 + E3) + ((1 - W) * R + W))

/-- Of `s`. -/
noncomputable def shES : ℝ := fe R 0 R 0 0 0
/-- Of `fma(s, E6, E4)`. -/
noncomputable def shET1 : ℝ := fe (R * R) (shES R) E6 0 E4 0
/-- Of `qo`. -/
noncomputable def shEQO : ℝ := fe (R * R) (shES R) ((R * R) * E6 + E4) (shET1 E4 E6 R) E2 0
/-- Of `e35`. -/
noncomputable def shE35 : ℝ := fe (R * R) (shES R) E5 0 E3 0
/-- Of `V`. -/
noncomputable def shEV : ℝ := fe (1 - W) ecM R 0 W 0
/-- Of `cM·r`. -/
noncomputable def shECMR : ℝ := fe (1 - W) ecM R 0 0 0
/-- Of `G`. -/
noncomputable def shEG : ℝ := fe ((1 - W) * R) (shECMR R W ecM) (R * R) (shES R) 0 0
/-- Of `X`. -/
noncomputable def shEX : ℝ :=
  fe (((1 - W) * R) * (R * R)) (shEG R W ecM) ((R * R) * E5 + E3) (shE35 E3 E5 R)
    ((1 - W) * R + W) (shEV R W ecM)
/-- Of `cP·s`. -/
noncomputable def shECPS : ℝ := fe (1 + W) ecP (R * R) (shES R) 0 0
/-- Of `T`. -/
noncomputable def shKE : ℝ :=
  fe ((1 + W) * (R * R)) (shECPS R W ecP) ((R * R) * ((R * R) * E6 + E4) + E2)
    (shEQO E2 E4 E6 R) ((((1 - W) * R) * (R * R)) * ((R * R) * E5 + E3) + ((1 - W) * R + W))
    (shEX E3 E5 R W ecM)

/-- `T` in exact arithmetic is `w + (1 + w)·(c - 1) + (1 - w)·o`, with `c = 1 + s·qo` and
`o = r·(1 + s·e35)` the even and odd parts of the polynomial. -/
theorem shTT_eq : shTT E2 E3 E4 E5 E6 R W =
    W + (1 + W) * (R ^ 2 * (E2 + R ^ 2 * E4 + R ^ 4 * E6)) +
      (1 - W) * (R * (1 + R ^ 2 * E3 + R ^ 4 * E5)) := by
  unfold shTT; ring

end

/-! ## The rounding errors -/

private theorem abs_le_of {x : ℝ} {a : ℝ} (h1 : -a ≤ x) (h2 : x ≤ a) : |x| ≤ a := abs_le.2 ⟨h1, h2⟩

/-- **The kernel's rounding error**, on `|r| ≤ 1/2`, `|w| ≤ 1`, coefficients at most `1` in
magnitude and `cP`, `cM` within `2^-20` of `1 + w`, `1 - w`. -/
theorem shT_spec {e2 e3 e4 e5 e6 r w : Binary32} {E2 E3 E4 E5 E6 ecP ecM : ℝ}
    (f2 : Fin32 e2 ∧ val e2 = E2) (f3 : Fin32 e3 ∧ val e3 = E3) (f4 : Fin32 e4 ∧ val e4 = E4)
    (f5 : Fin32 e5 ∧ val e5 = E5) (f6 : Fin32 e6 ∧ val e6 = E6)
    (b2 : |E2| ≤ 1) (b3 : |E3| ≤ 1) (b4 : |E4| ≤ 1) (b5 : |E5| ≤ 1) (b6 : |E6| ≤ 1)
    (hr : Fin32 r) (hR : |val r| ≤ 1 / 2) (hw : Fin32 w) (hW : |val w| ≤ 1)
    (hcP : Fin32 (one32 + w) ∧ |val (one32 + w) - (1 + val w)| ≤ ecP)
    (hcM : Fin32 (one32 - w) ∧ |val (one32 - w) - (1 - val w)| ≤ ecM)
    (hecP : ecP ≤ 1 / 2 ^ 20) (hecM : ecM ≤ 1 / 2 ^ 20) (hecP0 : 0 ≤ ecP) (hecM0 : 0 ≤ ecM) :
    Fin32 (shT e2 e3 e4 e5 e6 r w) ∧
      |val (shT e2 e3 e4 e5 e6 r w) - shTT E2 E3 E4 E5 E6 (val r) (val w)| ≤
        shKE E2 E3 E4 E5 E6 (val r) (val w) ecP ecM := by
  obtain ⟨f2, v2⟩ := f2; obtain ⟨f3, v3⟩ := f3; obtain ⟨f4, v4⟩ := f4
  obtain ⟨f5, v5⟩ := f5; obtain ⟨f6, v6⟩ := f6
  set R := val r with hRd
  set W := val w with hWd
  have hR' := abs_le.1 hR
  have hW' := abs_le.1 hW
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  -- the magnitudes
  have mR : |R| ≤ 4 := hR.trans (by norm_num)
  have mW : |W| ≤ 4 := hW.trans (by norm_num)
  have m0 : |(0 : ℝ)| ≤ 4 := by norm_num
  have m1 : |(1 : ℝ)| ≤ 4 := by norm_num
  have m2 : |E2| ≤ 4 := b2.trans (by norm_num)
  have m3 : |E3| ≤ 4 := b3.trans (by norm_num)
  have m4 : |E4| ≤ 4 := b4.trans (by norm_num)
  have m5 : |E5| ≤ 4 := b5.trans (by norm_num)
  have m6 : |E6| ≤ 4 := b6.trans (by norm_num)
  have hS0 : 0 ≤ R * R := mul_self_nonneg R
  have hS1 : R * R ≤ 1 / 4 := by nlinarith only [hR'.1, hR'.2]
  have mS : |R * R| ≤ 4 := abs_le_of (by linarith only [hS0]) (by linarith only [hS1])
  have mCP : |1 + W| ≤ 4 := abs_le_of (by linarith only [hW'.1]) (by linarith only [hW'.2])
  have mCM : |1 - W| ≤ 4 := abs_le_of (by linarith only [hW'.2]) (by linarith only [hW'.1])
  have mT1 : |R * R * E6 + E4| ≤ 4 := by
    have : |R * R * E6| ≤ 1 / 4 * 1 := by
      rw [abs_mul]; exact mul_le_mul (by rw [abs_of_nonneg hS0]; exact hS1) b6 (abs_nonneg _)
        (by norm_num)
    have := abs_add_le (R * R * E6) E4; linarith only [this, ‹|R * R * E6| ≤ 1 / 4 * 1›, b4]
  have mQO : |R * R * (R * R * E6 + E4) + E2| ≤ 4 := by
    have h1 : |R * R * E6 + E4| ≤ 5 / 4 := by
      have : |R * R * E6| ≤ 1 / 4 * 1 := by
        rw [abs_mul]; exact mul_le_mul (by rw [abs_of_nonneg hS0]; exact hS1) b6 (abs_nonneg _)
          (by norm_num)
      have := abs_add_le (R * R * E6) E4; linarith only [this, ‹|R * R * E6| ≤ 1 / 4 * 1›, b4]
    have : |R * R * (R * R * E6 + E4)| ≤ 1 / 4 * (5 / 4) := by
      rw [abs_mul]; exact mul_le_mul (by rw [abs_of_nonneg hS0]; exact hS1) h1 (abs_nonneg _)
        (by norm_num)
    have := abs_add_le (R * R * (R * R * E6 + E4)) E2
    linarith only [this, ‹|R * R * (R * R * E6 + E4)| ≤ 1 / 4 * (5 / 4)›, b2]
  have mE35 : |R * R * E5 + E3| ≤ 4 := by
    have : |R * R * E5| ≤ 1 / 4 * 1 := by
      rw [abs_mul]; exact mul_le_mul (by rw [abs_of_nonneg hS0]; exact hS1) b5 (abs_nonneg _)
        (by norm_num)
    have := abs_add_le (R * R * E5) E3; linarith only [this, ‹|R * R * E5| ≤ 1 / 4 * 1›, b3]
  have mCMR : |(1 - W) * R| ≤ 4 := by
    rw [abs_mul]
    have : |1 - W| ≤ 2 := abs_le_of (by linarith only [hW'.2]) (by linarith only [hW'.1])
    nlinarith only [this, hR, abs_nonneg (1 - W), abs_nonneg R]
  have mG : |(1 - W) * R * (R * R)| ≤ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hS0]
    have : |1 - W| ≤ 2 := abs_le_of (by linarith only [hW'.2]) (by linarith only [hW'.1])
    have k := mul_le_mul this hR (abs_nonneg _) (by norm_num)
    nlinarith only [k, hS1, hS0, abs_nonneg (1 - W), abs_nonneg R]
  have mV : |(1 - W) * R + W| ≤ 4 := by
    have k : |(1 - W) * R| ≤ 2 * (1 / 2) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le_of (by linarith only [hW'.2]) (by linarith only [hW'.1])) hR
        (abs_nonneg _) (by norm_num)
    have := abs_add_le ((1 - W) * R) W; linarith only [this, k, hW]
  have mCPS : |(1 + W) * (R * R)| ≤ 4 := by
    rw [abs_mul, abs_of_nonneg hS0]
    have : |1 + W| ≤ 2 := abs_le_of (by linarith only [hW'.1]) (by linarith only [hW'.2])
    nlinarith only [this, hS1, hS0, abs_nonneg (1 + W)]
  have mX : |(1 - W) * R * (R * R) * (R * R * E5 + E3) + ((1 - W) * R + W)| ≤ 4 := by
    have k1 : |(1 - W) * R * (R * R)| ≤ 1 / 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hS0]
      have : |1 - W| ≤ 2 := abs_le_of (by linarith only [hW'.2]) (by linarith only [hW'.1])
      have k := mul_le_mul this hR (abs_nonneg _) (by norm_num)
      nlinarith only [k, hS1, hS0, abs_nonneg (1 - W), abs_nonneg R]
    have k2 : |R * R * E5 + E3| ≤ 5 / 4 := by
      have : |R * R * E5| ≤ 1 / 4 * 1 := by
        rw [abs_mul]; exact mul_le_mul (by rw [abs_of_nonneg hS0]; exact hS1) b5 (abs_nonneg _)
          (by norm_num)
      have := abs_add_le (R * R * E5) E3; linarith only [this, ‹|R * R * E5| ≤ 1 / 4 * 1›, b3]
    have k3 : |(1 - W) * R * (R * R) * (R * R * E5 + E3)| ≤ 1 / 4 * (5 / 4) := by
      rw [abs_mul]; exact mul_le_mul k1 k2 (abs_nonneg _) (by norm_num)
    have k4 : |(1 - W) * R + W| ≤ 2 := by
      have k : |(1 - W) * R| ≤ 2 * (1 / 2) := by
        rw [abs_mul]
        exact mul_le_mul (abs_le_of (by linarith only [hW'.2]) (by linarith only [hW'.1])) hR
          (abs_nonneg _) (by norm_num)
      have := abs_add_le ((1 - W) * R) W; linarith only [this, k, hW]
    have := abs_add_le ((1 - W) * R * (R * R) * (R * R * E5 + E3)) ((1 - W) * R + W)
    linarith only [this, k3, k4]
  -- the levels of the errors
  have L1a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 20 := le_rfl
  have L1b : (1 : ℝ) / 2 ^ 20 ≤ 1 / 16 := by norm_num
  have L2a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 16 := by norm_num
  have L2b : (1 : ℝ) / 2 ^ 16 ≤ 1 / 16 := by norm_num
  have L3a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 12 := by norm_num
  have L3b : (1 : ℝ) / 2 ^ 12 ≤ 1 / 16 := by norm_num
  have L4a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 8 := by norm_num
  have L4b : (1 : ℝ) / 2 ^ 8 ≤ 1 / 16 := by norm_num
  have L5a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 4 := by norm_num
  have L5b : (1 : ℝ) / 2 ^ 4 ≤ 1 / 16 := by norm_num
  have z20 : (0 : ℝ) ≤ 1 / 2 ^ 20 := by norm_num
  have z16 : (0 : ℝ) ≤ 1 / 2 ^ 16 := by norm_num
  have z12 : (0 : ℝ) ≤ 1 / 2 ^ 12 := by norm_num
  have q16 : (16 : ℝ) * (1 / 2 ^ 20) = 1 / 2 ^ 16 := by norm_num
  have q12 : (16 : ℝ) * (1 / 2 ^ 16) = 1 / 2 ^ 12 := by norm_num
  have q8 : (16 : ℝ) * (1 / 2 ^ 12) = 1 / 2 ^ 8 := by norm_num
  have q4 : (16 : ℝ) * (1 / 2 ^ 8) = 1 / 2 ^ 4 := by norm_num
  have hecP' : ecP ≤ 1 / 2 ^ 16 := hecP.trans (by norm_num)
  have hecM' : ecM ≤ 1 / 2 ^ 16 := hecM.trans (by norm_num)
  have hecP'' : ecP ≤ 1 / 2 ^ 12 := hecP.trans (by norm_num)
  -- `s`
  obtain ⟨lS, sS⟩ := fe_lvl mR mR m0 z20 z20 z20 h0 h0 L1a L1b
  obtain ⟨fS, eS⟩ := mul_step hr hr (exact_le rfl) (exact_le rfl) sS
  have eS' : |val (r * r) - R * R| ≤ shES R := eS
  have pS : 0 ≤ shES R := fe_nonneg h0 h0 h0
  have lS' : shES R ≤ 1 / 2 ^ 16 := by rw [← q16]; exact lS
  -- `fma(s, E6, E4)`
  obtain ⟨lT1, sT1⟩ := fe_lvl mS m6 m4 lS' z16 z16 pS h0 L2a L2b
  obtain ⟨fT1, eT1⟩ := fma_step fS f6 f4 eS' (exact_le v6) (exact_le v4) sT1
  have pT1 : 0 ≤ shET1 E4 E6 R := fe_nonneg pS h0 h0
  have lT1' : shET1 E4 E6 R ≤ 1 / 2 ^ 12 := by rw [← q12]; exact lT1
  -- `qo`
  obtain ⟨lQO, sQO⟩ := fe_lvl mS mT1 m2 (lS'.trans (by norm_num)) lT1' z12 pS pT1 L3a L3b
  obtain ⟨fQO, eQO⟩ := fma_step fS fT1 f2 eS' eT1 (exact_le v2) sQO
  have pQO : 0 ≤ shEQO E2 E4 E6 R := fe_nonneg pS pT1 h0
  have lQO' : shEQO E2 E4 E6 R ≤ 1 / 2 ^ 8 := by rw [← q8]; exact lQO
  -- `e35`
  obtain ⟨l35, s35⟩ := fe_lvl mS m5 m3 lS' z16 z16 pS h0 L2a L2b
  obtain ⟨f35, e35⟩ := fma_step fS f5 f3 eS' (exact_le v5) (exact_le v3) s35
  have p35 : 0 ≤ shE35 E3 E5 R := fe_nonneg pS h0 h0
  have l35' : shE35 E3 E5 R ≤ 1 / 2 ^ 12 := by rw [← q12]; exact l35
  -- `V`
  obtain ⟨lV, sV⟩ := fe_lvl mCM mR mW hecM' z16 z16 hecM0 h0 L2a L2b
  obtain ⟨fV, eV⟩ := fma_step hcM.1 hr hw hcM.2 (exact_le rfl) (exact_le rfl) sV
  have pV : 0 ≤ shEV R W ecM := fe_nonneg hecM0 h0 h0
  have lV' : shEV R W ecM ≤ 1 / 2 ^ 12 := by rw [← q12]; exact lV
  -- `cM·r`
  obtain ⟨lCMR, sCMR⟩ := fe_lvl mCM mR m0 hecM' z16 z16 hecM0 h0 L2a L2b
  obtain ⟨fCMR, eCMR⟩ := mul_step hcM.1 hr hcM.2 (exact_le rfl) sCMR
  have pCMR : 0 ≤ shECMR R W ecM := fe_nonneg hecM0 h0 h0
  have lCMR' : shECMR R W ecM ≤ 1 / 2 ^ 12 := by rw [← q12]; exact lCMR
  -- `G`
  obtain ⟨lG, sG⟩ := fe_lvl mCMR mS m0 lCMR' (lS'.trans (by norm_num)) z12 pCMR pS
    L3a L3b
  obtain ⟨fG, eG⟩ := mul_step fCMR fS eCMR eS' sG
  have pG : 0 ≤ shEG R W ecM := fe_nonneg pCMR pS h0
  have lG' : shEG R W ecM ≤ 1 / 2 ^ 8 := by rw [← q8]; exact lG
  -- `X`
  obtain ⟨lX, sX⟩ := fe_lvl mG mE35 mV lG' (l35'.trans (by norm_num)) (lV'.trans (by norm_num))
    pG p35 L4a L4b
  obtain ⟨fX, eX⟩ := fma_step fG f35 fV eG e35 eV sX
  have pX : 0 ≤ shEX E3 E5 R W ecM := fe_nonneg pG p35 pV
  have lX' : shEX E3 E5 R W ecM ≤ 1 / 2 ^ 4 := by rw [← q4]; exact lX
  -- `cP·s`
  obtain ⟨lCPS, sCPS⟩ := fe_lvl mCP mS m0 hecP' lS' z16 hecP0 pS L2a L2b
  obtain ⟨fCPS, eCPS⟩ := mul_step hcP.1 fS hcP.2 eS' sCPS
  have pCPS : 0 ≤ shECPS R W ecP := fe_nonneg hecP0 pS h0
  have lCPS' : shECPS R W ecP ≤ 1 / 2 ^ 12 := by rw [← q12]; exact lCPS
  -- `T`
  obtain ⟨-, sT⟩ := fe_lvl mCPS mQO mX (lCPS'.trans (by norm_num)) (lQO'.trans (by norm_num))
    lX' pCPS pQO L5a L5b
  obtain ⟨fT, eT⟩ := fma_step fCPS fQO fX eCPS eQO eX sT
  exact ⟨fT, eT⟩

end Mathri.Sinh
