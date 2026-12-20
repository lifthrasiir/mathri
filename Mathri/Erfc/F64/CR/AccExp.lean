/-
The exponential part of the accurate path of the binary64 `erfc_cr` above `7/16`: from the word `w`
of `7/16 ≤ x < 27.25`, `Y = Mathri.Erfc.ecY I w` lies at most `2` below
`(2048 - x²/log 2)·2^128` (`x² = M'²·2^-108` exactly, `I ≈ 2^148/log 2` as for the binary64 `exp`,
`Mathri.Exp.AE64Inst`), and the kernel of `exp2`'s accurate path (`Mathri.Exp2.a64KerY_spec`) gives
`V = 2^128 + R` with `V ≤ e^(-x²)·2^(2176 - J) ≤ V + 20`, `J = ⌊Y/2^128⌋` (`ecExp_spec`).
-/
module

public import Mathri.Erfc.F64.CR.AccCell
public import Mathri.Exp.F64.CR.AccRed
public import Mathri.Exp2.F64.CR.AccKernel
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 Mathri.Exp2 FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem inst_real {I : ℕ} (h : Mathri.Exp.AE64Inst I) :
    (I : ℝ) ≤ 2 ^ 148 / Real.log 2 ∧ 2 ^ 148 / Real.log 2 ≤ (I : ℝ) + 2 := by
  obtain ⟨l1, l2⟩ := Mathri.Exp.ln2_mem192
  have hl0 : (0 : ℝ) < Mathri.Exp.ln2Lo192 := by unfold Mathri.Exp.ln2Lo192; norm_num
  have a1 : 2 ^ 148 / (Mathri.Exp.ln2Hi192 : ℝ) ≤ 2 ^ 148 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < 2)) l2
  have a2 : 2 ^ 148 / Real.log 2 ≤ 2 ^ 148 / (Mathri.Exp.ln2Lo192 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hl0 l1
  have i1 : (I : ℝ) ≤ 2 ^ 148 / (Mathri.Exp.ln2Hi192 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 h.lo; push_cast at this; exact this
  have i2 : 2 ^ 148 / (Mathri.Exp.ln2Lo192 : ℝ) ≤ (I : ℝ) + 2 := by
    have := (Rat.cast_le (K := ℝ)).2 h.hi; push_cast at this; exact this
  exact ⟨i1.trans a1, a2.trans i2⟩

/-- `⌊A·I/2^128⌋` against `A·(2^148/log 2)/2^128`, for `A < 2^118`. -/
private theorem prodI {I A : ℕ} (hI : Mathri.Exp.AE64Inst I) (hA : A < 2 ^ 118) :
    ((A * I / 2 ^ 128 : ℕ) : ℝ) ≤ A * (2 ^ 148 / Real.log 2) / 2 ^ 128 ∧
      (A : ℝ) * (2 ^ 148 / Real.log 2) / 2 ^ 128 ≤ ((A * I / 2 ^ 128 : ℕ) : ℝ) + 2 := by
  obtain ⟨i1, i2⟩ := inst_real hI
  have hS : (0 : ℝ) < 2 ^ 128 := by positivity
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hAr : (A : ℝ) < 2 ^ 118 := by exact_mod_cast hA
  have f1 : ((A * I / 2 ^ 128 : ℕ) : ℝ) * 2 ^ 128 ≤ (A : ℝ) * I := by
    have := Nat.div_mul_le_self (A * I) (2 ^ 128); exact_mod_cast this
  have f2 : (A : ℝ) * I < (((A * I / 2 ^ 128 : ℕ) : ℝ) + 1) * 2 ^ 128 := by
    have h := Nat.lt_div_mul_add (a := A * I) (b := 2 ^ 128) (by positivity)
    have : ((A * I : ℕ) : ℝ) < ((A * I / 2 ^ 128 * 2 ^ 128 + 2 ^ 128 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this ⊢; linarith only [this]
  have m1 : (A : ℝ) * I ≤ A * (2 ^ 148 / Real.log 2) := mul_le_mul_of_nonneg_left i1 hA0
  have m2 : (A : ℝ) * (2 ^ 148 / Real.log 2) ≤ A * I + 2 * A := by
    have := mul_le_mul_of_nonneg_left i2 hA0; linarith only [this]
  constructor
  · rw [le_div_iff₀ hS]; linarith only [f1, m1]
  · rw [div_le_iff₀ hS]; linarith only [f2, m2, hAr]

set_option maxRecDepth 4000 in
/-- `M' < 27.25·2^54` below `27.25`. -/
theorem ecM_lt {w : ℕ} (h1 : 0x3fdc000000000000 ≤ w) (h2 : w < 0x403b400000000000) :
    ecM w < 0x6d0000000000000 := by
  unfold ecM ecE
  have hE1 : 1021 ≤ w / 2 ^ 52 % 2048 := by omega
  have hE2 : w / 2 ^ 52 % 2048 ≤ 1027 := by omega
  have hF : w / 2 ^ 52 % 2048 < 1027 ∨ w % 2 ^ 52 < 0xb400000000000 := by omega
  have hf : w % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  generalize w / 2 ^ 52 % 2048 = E at hE1 hE2 hF
  generalize w % 2 ^ 52 = f at hF hf
  interval_cases E <;> simp only [Nat.reduceSub, Nat.reducePow] at hF ⊢ <;> omega

/-- `2^δ ≤ 1 + 2δ` for `0 ≤ δ ≤ 1`. -/
private theorem two_rpow_small {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : (2 : ℝ) ^ δ ≤ 1 + 2 * δ := by
  rw [Mathri.Real.two_rpow_eq]
  have hl := (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hl1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith only [this]
  have ht : |δ * Real.log 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith only [h1, hl1, hl, h0]
  have := Real.abs_exp_sub_one_le ht
  rw [abs_of_nonneg (by positivity : 0 ≤ δ * Real.log 2)] at this
  have e1 := le_abs_self (Real.exp (δ * Real.log 2) - 1)
  nlinarith only [this, e1, mul_nonneg h0 (sub_nonneg.2 hl1.le)]

/-- **The exponential part.** -/
theorem ecExp_spec {D : A64Data} (hD : A64DataOK D = true) {I : ℕ} (hI : Mathri.Exp.AE64Inst I)
    {cells : List XACell} (hL : XALayout cells = true) {x : Binary64} (fx : Fin64 x)
    (h1 : 0x3fdc000000000000 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x403b400000000000) :
    976 ≤ ecY I (ExecFloat.Binary.toNatBits x) / 2 ^ 128 ∧
      ecY I (ExecFloat.Binary.toNatBits x) / 2 ^ 128 ≤ 2047 ∧
      2 ^ 128 ≤ 2 ^ 128 + (a64KerY D (ecY I (ExecFloat.Binary.toNatBits x))).1 ∧
      2 ^ 128 + (a64KerY D (ecY I (ExecFloat.Binary.toNatBits x))).1 < 2 ^ 129 ∧
      ((2 ^ 128 + (a64KerY D (ecY I (ExecFloat.Binary.toNatBits x))).1 : ℕ) : ℝ) ≤
        Real.exp (-(val x) ^ 2) * 2 ^ ((2176 : ℤ) - (ecY I (ExecFloat.Binary.toNatBits x) / 2 ^ 128 : ℕ)) ∧
      Real.exp (-(val x) ^ 2) * 2 ^ ((2176 : ℤ) - (ecY I (ExecFloat.Binary.toNatBits x) / 2 ^ 128 : ℕ)) ≤
        ((2 ^ 128 + (a64KerY D (ecY I (ExecFloat.Binary.toNatBits x))).1 : ℕ) : ℝ) + 20 := by
  set w := ExecFloat.Binary.toNatBits x
  obtain ⟨hxv, hM59, -⟩ := ec_word hL fx h1 (by omega)
  have hMl := ecM_lt h1 h2
  set M := ecM w
  have hL1 : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have hL0 : (0 : ℝ) < Real.log 2 := by linarith only [hL1]
  -- `A = M'²`, `x² = A/2^108`
  set A := M * M with hAd
  have hA : A < 2 ^ 118 := by
    calc A < 2 ^ 59 * 2 ^ 59 := Nat.mul_lt_mul'' hM59 hM59
      _ = 2 ^ 118 := by norm_num
  obtain ⟨p1, p2⟩ := prodI hI hA
  set P := A * I / 2 ^ 128 with hPd
  have hx2 : (val x) ^ 2 / Real.log 2 * 2 ^ 128 = (A : ℝ) * (2 ^ 148 / Real.log 2) / 2 ^ 128 := by
    rw [hxv, hAd, Nat.cast_mul, div_pow]
    have e1 : (2 : ℝ) ^ 148 = (2 ^ 54) ^ 2 * 2 ^ 20 * 2 ^ 20 := by norm_num
    have e2 : (2 : ℝ) ^ 128 = (2 ^ 54) ^ 2 * 2 ^ 20 := by norm_num
    rw [e1, e2]
    have ha : (0 : ℝ) < 2 ^ 54 := by positivity
    have hb : (0 : ℝ) < 2 ^ 20 := by positivity
    generalize (2 : ℝ) ^ 54 = a at ha ⊢
    generalize (2 : ℝ) ^ 20 = b at hb ⊢
    have hl : Real.log 2 ≠ 0 := hL0.ne'
    generalize Real.log 2 = l at hl ⊢
    generalize (M : ℝ) = m
    field_simp
  have hMr : (M : ℝ) < 0x6d0000000000000 := by exact_mod_cast hMl
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hx2b : (A : ℝ) * (2 ^ 148 / Real.log 2) / 2 ^ 128 < 2143 * 2 ^ 127 := by
    rw [← hx2, hxv]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL0]
    have hMM : (M : ℝ) * M < 0x6d0000000000000 * 0x6d0000000000000 := by nlinarith only [hMr, hM0]
    have : ((M : ℝ) / 2 ^ 54) ^ 2 * 2 ^ 128 = (M : ℝ) * M * 2 ^ 20 := by ring
    rw [this]; nlinarith only [hMM, hL1]
  have hP : P < 2143 * 2 ^ 127 := by
    have : (P : ℝ) < 2143 * 2 ^ 127 := lt_of_le_of_lt p1 hx2b
    exact_mod_cast this
  clear_value P A
  have hY : ecY I w = 2 ^ 139 - 2 - P := by rw [hPd, hAd]; rfl
  set Y := ecY I w
  have hYr : (Y : ℝ) = 2 ^ 139 - 2 - P := by
    have h3 : Y + 2 + P = 2 ^ 139 := by rw [hY]; omega
    have h4 : ((Y + 2 + P : ℕ) : ℝ) = ((2 ^ 139 : ℕ) : ℝ) := by rw [h3]
    push_cast at h4; linarith only [h4]
  -- `Y ≤ Yt ≤ Y + 2`, `Yt = (2048 - x²/log 2)·2^128`
  set Yt := (2048 - (val x) ^ 2 / Real.log 2) * 2 ^ 128
  have hYt : Yt = 2 ^ 139 - (A : ℝ) * (2 ^ 148 / Real.log 2) / 2 ^ 128 := by
    rw [← hx2]; ring
  have y1 : (Y : ℝ) ≤ Yt := by rw [hYt, hYr]; linarith only [p2]
  have y2 : Yt ≤ (Y : ℝ) + 2 := by rw [hYt, hYr]; linarith only [p1]
  -- `J`
  set J := Y / 2 ^ 128
  have hJ1 : 976 ≤ J := by
    have : 976 * 2 ^ 128 ≤ Y := by rw [hY]; omega
    exact (Nat.le_div_iff_mul_le (by positivity)).2 this
  have hJ2 : J ≤ 2047 := by
    have : Y < 2048 * 2 ^ 128 := by rw [hY]; omega
    have := (Nat.div_lt_iff_lt_mul (by positivity)).2 this
    omega
  have hYJ : (Y : ℝ) = (J : ℝ) * 2 ^ 128 + ((Y % 2 ^ 128 : ℕ) : ℝ) := by
    have := Nat.div_add_mod' Y (2 ^ 128)
    have h' : ((J * 2 ^ 128 + Y % 2 ^ 128 : ℕ) : ℝ) = (Y : ℝ) := congrArg _ this
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'; linarith only [h']
  -- the kernel
  obtain ⟨k1, k2⟩ := a64KerY_spec hD Y
  set f : ℝ := ((Y % 2 ^ 128 : ℕ) : ℝ) / 2 ^ 128
  set R := (a64KerY D Y).1
  have hf0 : 0 ≤ f := by positivity
  have hf1 : f < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.mod_lt Y (by positivity)
  have hF1 : (1 : ℝ) ≤ 2 ^ f := by
    have := Mathri.Real.two_rpow_le hf0; rwa [Real.rpow_zero] at this
  have hF2 : (2 : ℝ) ^ f < 2 := by
    have := Mathri.Real.two_rpow_lt hf1; rwa [Real.rpow_one] at this
  -- `e^(-x²)·2^(2176 - J) = 2^128·2^(f + δ)`
  set δ := (Yt - Y) / 2 ^ 128
  have hδ0 : 0 ≤ δ := div_nonneg (by linarith only [y1]) (by positivity)
  have hδ1 : δ ≤ 1 / 2 ^ 127 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [y2]
  have hW : Real.exp (-(val x) ^ 2) * 2 ^ ((2176 : ℤ) - (J : ℕ)) = 2 ^ 128 * 2 ^ (f + δ) := by
    have e1 : Real.exp (-(val x) ^ 2) = (2 : ℝ) ^ (Yt / 2 ^ 128 - 2048) := by
      rw [Mathri.Real.two_rpow_eq]; congr 1
      simp only [Yt]; field_simp; ring
    have e2 : (2 : ℝ) ^ ((2176 : ℤ) - (J : ℕ)) = (2 : ℝ) ^ ((2176 : ℝ) - J) := by
      rw [← Mathri.Real.two_rpow_int]; push_cast; ring_nf
    have e3 : (2 : ℝ) ^ (128 : ℕ) = (2 : ℝ) ^ (128 : ℝ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [e1, e2, e3, ← Mathri.Real.two_rpow_add, ← Mathri.Real.two_rpow_add]
    congr 1
    simp only [δ, f]
    rw [show ((Y % 2 ^ 128 : ℕ) : ℝ) = (Y : ℝ) - J * 2 ^ 128 by rw [hYJ]; ring]
    field_simp; ring
  have hV1 : 2 ^ 128 * (2 : ℝ) ^ f - 11 ≤ 2 ^ 128 + (R : ℝ) := k1
  have hV2 : 2 ^ 128 + (R : ℝ) ≤ 2 ^ 128 * (2 : ℝ) ^ f := k2
  have hFd : (2 : ℝ) ^ (f + δ) = 2 ^ f * 2 ^ δ := Mathri.Real.two_rpow_add f δ
  have hD1 : (1 : ℝ) ≤ 2 ^ δ := by
    have := Mathri.Real.two_rpow_le hδ0; rwa [Real.rpow_zero] at this
  have hD2 : (2 : ℝ) ^ δ ≤ 1 + 2 * δ := two_rpow_small hδ0 (by linarith only [hδ1])
  have hRlt : (R : ℝ) < 2 ^ 128 := by
    have : 2 ^ 128 * (2 : ℝ) ^ f < 2 ^ 128 * 2 := by nlinarith only [hF2]
    linarith only [this, hV2]
  refine ⟨hJ1, hJ2, by omega, ?_, ?_, ?_⟩
  · have : R < 2 ^ 128 := by exact_mod_cast hRlt
    omega
  · rw [hW, hFd]; push_cast
    have : 2 ^ 128 * (2 : ℝ) ^ f ≤ 2 ^ 128 * (2 ^ f * 2 ^ δ) := by
      have h0 : (0 : ℝ) ≤ 2 ^ 128 * 2 ^ f := by positivity
      nlinarith only [h0, hD1]
    linarith only [this, hV2]
  · rw [hW, hFd]; push_cast
    have a1 : 2 ^ 128 * ((2 : ℝ) ^ f * 2 ^ δ) ≤ 2 ^ 128 * 2 ^ f * (1 + 2 * δ) := by
      have h0 : (0 : ℝ) ≤ 2 ^ 128 * 2 ^ f := by positivity
      nlinarith only [h0, hD2]
    have a2 : 2 ^ 128 * (2 : ℝ) ^ f * (2 * δ) ≤ 2 ^ 129 * 2 * (1 / 2 ^ 127) := by
      have : 2 ^ 128 * (2 : ℝ) ^ f ≤ 2 ^ 129 := by nlinarith only [hF2]
      have h0 : (0 : ℝ) ≤ 2 ^ 128 * 2 ^ f := by positivity
      nlinarith only [this, hδ1, hδ0, h0]
    norm_num at a2
    nlinarith only [a1, a2, hV1]

end Mathri.Erfc
