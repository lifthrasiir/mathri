/-
The binary64 Payne–Hanek reduction without FMA, for every `|x| ≥ 2^-26` (no Cody–Waite range):
the integer part of `Mathri.Sin.F64.PH` (which holds down to `e = 997`) and the floating-point
steps of `nfPHF`. As `Mathri.Sin.F64.PHR`.
-/
module

public import Mathri.Sin.F64.PHR
public import Mathri.Sin.F64.NoFma.PHF

@[expose] public section

namespace Mathri.NoFma

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The reduction from the word of `x`: `(k, rh, rl)`. -/
def nfPHR (x : Binary64) : BitVec 32 × Binary64 × Binary64 :=
  let I := d1PHI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
  let F := nfPHF (cvt64F I.2.1) (cvt64F I.2.2.1) (cvt64F I.2.2.2)
  (I.1, F.1, F.2)

set_option maxRecDepth 10000 in
/-- The word of a finite `x` with `|x| ≥ 2^-26`: biased exponent `E ∈ [997, 2046]` and
`|x| = (2^52 + w mod 2^52)·2^(E-1075)`. -/
theorem nf_word {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    997 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ∧
      ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≤ 2046 ∧
      |val x| = ((2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) : ℝ) *
        2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) := by
  have he : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≠ 0 := by
    intro h0
    have hE := (fields_of_word (ExecFloat.Binary.toModel x)).2.1
    have hb : ExecFloat.Binary.toNatBits x = (ExecFloat.Binary.toModel x).bits.toNat := rfl
    have h := model_abs_toReal_lt_of_expField_eq_zero _ (by rw [hE]; exact h0)
    have h' : |val x| < 2 ^ (-1022 : ℤ) := h
    have : (2 : ℝ) ^ (-1022 : ℤ) < 1 / 2 ^ 26 := by
      rw [show (1 : ℝ) / 2 ^ 26 = 2 ^ (-26 : ℤ) by norm_num]
      exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  have hv := val_of_word x hx he
  have habs : |val x| = ((2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) : ℝ) *
      2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) := by
    rw [hv, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _), Nat.abs_cast]
    split_ifs <;> simp
  refine ⟨?_, ?_, habs⟩
  all_goals
    have hM := abs_val_lt_1024 hx
    have hf52 := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 2 ^ 52 > 0 by norm_num)
    generalize ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = E at habs he ⊢
    generalize ExecFloat.Binary.toNatBits x % 2 ^ 52 = f at habs hf52
    have hM1 : ((2 ^ 52 + f : ℕ) : ℝ) < 2 ^ 53 := by exact_mod_cast (by omega : 2 ^ 52 + f < 2 ^ 53)
    have hM0 : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + f : ℕ) : ℝ) := by
      push_cast; have : (0 : ℝ) ≤ f := Nat.cast_nonneg _
      linarith
    have hp := two_zpow_pos ((E : ℤ) - 1075)
  · have : (2 : ℝ) ^ (-26 : ℤ) < 2 ^ ((E : ℤ) - 1022) := by
      calc (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 := by norm_num
        _ ≤ |val x| := hlo
        _ = _ := habs
        _ < 2 ^ 53 * 2 ^ ((E : ℤ) - 1075) := mul_lt_mul_of_pos_right hM1 hp
        _ = 2 ^ ((E : ℤ) - 1022) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  · have : (2 : ℝ) ^ ((E : ℤ) - 1023) < 2 ^ (1024 : ℤ) := by
      calc (2 : ℝ) ^ ((E : ℤ) - 1023) = 2 ^ 52 * 2 ^ ((E : ℤ) - 1075) := by
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hM0 hp.le
        _ = |val x| := habs.symm
        _ < _ := hM
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega

/-- The final bounds, on real numbers: `X·128/π - K = V + ε`. -/
private theorem nfPH_fin {X K V ε y : ℝ} (hred : X * (128 / Real.pi) - K = V + ε) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 2 ^ 130) (hV : |V + ε| ≤ 1 / 2 + 1 / 2 ^ 130)
    (hy : |y - V * (Real.pi / 128)| ≤ 1 / 2 ^ 75 * |V| + 1 / 2 ^ 127) :
    |X - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |y - (X - K * Real.pi / 128)| ≤ 1 / 2 ^ 69 * |X - K * Real.pi / 128| + 1 / 2 ^ 126 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  have hr : X - K * Real.pi / 128 = (V + ε) * (Real.pi / 128) := by
    rw [← hred]; field_simp
  have hq : 0 < Real.pi / 128 := by positivity
  have hra : |X - K * Real.pi / 128| = |V + ε| * (Real.pi / 128) := by
    rw [hr, abs_mul, abs_of_pos hq]
  rw [hra, hr]
  have hVe := abs_nonneg (V + ε)
  constructor
  · calc |V + ε| * (Real.pi / 128) ≤ (1 / 2 + 1 / 2 ^ 130) * (Real.pi / 128) :=
          mul_le_mul_of_nonneg_right hV hq.le
      _ ≤ _ := by nlinarith
  · have e : y - (V + ε) * (Real.pi / 128) = (y - V * (Real.pi / 128)) - ε * (Real.pi / 128) := by ring
    rw [e]
    have h1 := abs_sub (y - V * (Real.pi / 128)) (ε * (Real.pi / 128))
    have h2 : |ε * (Real.pi / 128)| ≤ 1 / 2 ^ 130 * (1 / 32) := by
      rw [abs_mul, abs_of_nonneg hε0, abs_of_pos hq]
      exact mul_le_mul hε1 (by linarith) hq.le (by norm_num)
    have h3 : |V| ≤ |V + ε| + 1 / 2 ^ 130 := by
      have := abs_sub (V + ε) ε; rw [add_sub_cancel_right, abs_of_nonneg hε0] at this; linarith
    have h4 : |V + ε| * (3 / 128) ≤ |V + ε| * (Real.pi / 128) :=
      mul_le_mul_of_nonneg_left (by linarith) hVe
    linarith only [h1, h2, h3, h4, hy, hVe]

set_option maxRecDepth 20000 in
/-- **The Payne–Hanek reduction without FMA** for `|x| ≥ 2^-26`, of `X = |x|`: as `d1PH_spec`,
within `2^-69·|r| + 2^-126`. -/
theorem nfPH_spec {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    ∃ K : ℤ, ((nfPHR x).1.toNat : ℤ) % 256 = K % 256 ∧
      Fin64 (nfPHR x).2.1 ∧ Fin64 (nfPHR x).2.2 ∧
      |(|val x|) - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (nfPHR x).2.1| ≤ 1 / 80 ∧
      |val (nfPHR x).2.2| ≤ 1 / 2 ^ 51 * |val (nfPHR x).2.1| + 1 / 2 ^ 76 ∧
      (val (nfPHR x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (nfPHR x).2.1|) ∧
      |val (nfPHR x).2.1 + val (nfPHR x).2.2 - (|val x| - K * Real.pi / 128)| ≤
        1 / 2 ^ 69 * |(|val x|) - K * Real.pi / 128| + 1 / 2 ^ 126 := by
  obtain ⟨hE1, hE2, habs⟩ := nf_word hx hlo
  have hR : nfPHR x = ((d1PHI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64)).1, (nfPHF (cvt64F (d1PHI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64)).2.1) (cvt64F (d1PHI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64)).2.2.1) (cvt64F (d1PHI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64)).2.2.2)).1, (nfPHF (cvt64F (d1PHI (BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)).2.1) (cvt64F (d1PHI (BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)).2.2.1) (cvt64F (d1PHI (BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)).2.2.2)).2) := rfl
  rw [hR]
  -- the word of `|x|`
  have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 64 % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨k1, k2, k3, k4⟩ := d1PH_int (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
    0x7fffffffffffffff#64) (by rw [hax]; omega) (by rw [hax]; omega)
  generalize d1PHI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) = I
    at k1 k2 k3 k4 ⊢
  rw [hax, show ExecFloat.Binary.toNatBits x % 2 ^ 64 % 2 ^ 63 % 2 ^ 52 =
      ExecFloat.Binary.toNatBits x % 2 ^ 52 by omega,
    show ExecFloat.Binary.toNatBits x % 2 ^ 64 % 2 ^ 63 / 2 ^ 52 =
      ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 by omega] at k1 k2 k3 k4
  have hf52 := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 2 ^ 52 > 0 by norm_num)
  generalize ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = E at hE1 hE2 habs k1 k2 k3 k4
  generalize ExecFloat.Binary.toNatBits x % 2 ^ 52 = f at hf52 habs k1 k2 k3 k4
  -- the integer identity
  obtain ⟨K, hK, hid⟩ := d1_ident (f + 2 ^ 52) d1Bn (2046 - E)
  have hG := Nat.mod_lt ((f + 2 ^ 52) * (d1Bn / 2 ^ (2046 - E) % 2 ^ 192) + 2 ^ 183)
    (show 2 ^ 192 > 0 by positivity)
  generalize ((f + 2 ^ 52) * (d1Bn / 2 ^ (2046 - E) % 2 ^ 192) + 2 ^ 183) % 2 ^ 192 = G
    at k1 k2 k3 k4 hK hid hG
  refine ⟨K, by rw [k1, ← hK]; omega, ?_⟩
  -- the conversions and the floating-point steps
  have hL := Nat.mod_lt G (show 2 ^ 184 > 0 by positivity)
  obtain ⟨hf2, hv2⟩ := cvt_nat (a := I.2.1) (by rw [k2]; omega)
  obtain ⟨hf1, hv1⟩ := cvt_nat (a := I.2.2.1) (by rw [k3]; omega)
  obtain ⟨hf0, hv0⟩ := cvt_nat (a := I.2.2.2) (by rw [k4]; omega)
  obtain ⟨hrhf, hrlf, hrh, hrl, hrh0, herr⟩ := nfPHF_spec hf2 hf1 hf0 hv2 hv1 hv0
    (by rw [k2]; omega) (by rw [k3]; omega) (by rw [k4]; omega)
  refine ⟨hrhf, hrlf, ?_⟩
  generalize (nfPHF (cvt64F I.2.1) (cvt64F I.2.2.1) (cvt64F I.2.2.2)).1 = rh at hrhf hrh hrl hrh0 herr ⊢
  generalize (nfPHF (cvt64F I.2.1) (cvt64F I.2.2.1) (cvt64F I.2.2.2)).2 = rl at hrlf hrl herr ⊢
  rw [k2, k3, k4] at herr
  -- the real reduction
  generalize G % 2 ^ 184 = L at hL hid herr
  have hpow : (2 : ℝ) ^ ((E : ℤ) - 1075) * 128 * 2 ^ (2046 - E) * 2 ^ 184 = 2 ^ 1162 := by
    have h : (2 : ℝ) ^ ((E : ℤ) - 1075) * 2 ^ (7 : ℤ) * 2 ^ (((2046 - E : ℕ) : ℤ)) * 2 ^ (184 : ℤ) =
        2 ^ (1162 : ℤ) := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      congr 1; omega
    rw [zpow_natCast, show (2 : ℝ) ^ (7 : ℤ) = 128 by norm_num] at h
    rw [show (2 : ℝ) ^ (184 : ℤ) = 2 ^ (184 : ℕ) from zpow_natCast 2 184,
      show (2 : ℝ) ^ (1162 : ℤ) = 2 ^ (1162 : ℕ) from zpow_natCast 2 1162] at h
    exact h
  have hX : |val x| * 128 * 2 ^ (2046 - E) * 2 ^ 184 = ((f + 2 ^ 52 : ℕ) : ℝ) * 2 ^ 1162 := by
    rw [habs, ← hpow, add_comm (2 ^ 52) f]; ring
  have hid' : ((f + 2 ^ 52 : ℕ) : ℝ) * d1Bn + 2 ^ (2046 - E) * (2 ^ 184 / 2) =
      K * (2 ^ (2046 - E) * 2 ^ 184) + L * 2 ^ (2046 - E) +
        ((f + 2 ^ 52 : ℕ) : ℝ) * ((d1Bn % 2 ^ (2046 - E) : ℕ) : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hid
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [show (2 : ℝ) ^ 184 / 2 = 2 ^ 183 by norm_num]
    push_cast
    linarith only [h]
  obtain ⟨ε, hε0, hε1, hred⟩ := d1PH_red (T := 2 ^ 1162) (A := 2 ^ 184) (by positivity) hX
    d1Bn_bounds.1 d1Bn_bounds.2 hid' (Nat.mod_lt _ (by positivity)) (by omega)
  -- the chunks
  have hdec : L = L / 2 ^ 131 * 2 ^ 131 + L / 2 ^ 79 % 2 ^ 52 * 2 ^ 79 + L / 2 ^ 27 % 2 ^ 52 * 2 ^ 27 +
      L % 2 ^ 27 := by omega
  have hρ : L % 2 ^ 27 < 2 ^ 27 := Nat.mod_lt _ (by positivity)
  generalize L / 2 ^ 131 = n2 at hdec herr
  generalize L / 2 ^ 79 % 2 ^ 52 = n1 at hdec herr
  generalize L / 2 ^ 27 % 2 ^ 52 = n0 at hdec herr
  generalize L % 2 ^ 27 = ρ at hdec hρ
  have hdec' : (L : ℝ) / 2 ^ 184 =
      (n2 : ℝ) / 2 ^ 53 + n1 / 2 ^ 105 + n0 / 2 ^ 157 + ρ / 2 ^ 184 := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hdec
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [h]; ring
  have hρ' : (ρ : ℝ) / 2 ^ 184 ≤ 1 / 2 ^ 157 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (ρ : ℝ) ≤ 2 ^ 27 := by exact_mod_cast hρ.le
    nlinarith only [this]
  have hρ0 : (0 : ℝ) ≤ ρ / 2 ^ 184 := by positivity
  have hL' : (L : ℝ) / 2 ^ 184 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hL.le
  have hL0 : (0 : ℝ) ≤ L / 2 ^ 184 := by positivity
  have hε1' : ε ≤ 1 / 2 ^ 131 := by
    have : (2 : ℝ) ^ 53 / 2 ^ 184 = 1 / 2 ^ 131 := by norm_num
    linarith only [hε1, this]
  obtain ⟨hA, hB⟩ := nfPH_fin (X := |val x|) (K := (K : ℝ)) (ε := ε + ρ / 2 ^ 184)
    (y := val rh + val rl) (by rw [hred, hdec']; ring) (by linarith only [hε0, hρ0])
    (by linarith only [hε1', hρ']) (by
      rw [show (n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157 + (ε + ρ / 2 ^ 184) =
        L / 2 ^ 184 - 1 / 2 + ε by rw [hdec']; ring, abs_le]
      constructor <;> linarith only [hL', hL0, hε0, hε1']) herr
  push_cast
  exact ⟨hA, hrh, hrl, hrh0, hB⟩

end Mathri.NoFma
