/-
The table of `0.5/√r` (`CR/FastTab.lean`): `rsqrt512 r` is within `1/1000` relatively of `1/(2√r)`
(`rsqrt512_spec`), from the certificate of the entries, the words of `r` and of the result, and reals.
-/
module

public import Mathri.Hypot.F64.CR.FastTab
public import Mathri.F64.Ops
import Mathri.Hypot.F64.CR.Hard

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

private theorem rsqrt_entry_ok {j : ℕ} (hj : j < 512) :
    rsqrtEntryOK j (rsqrt512Tab.getD j 0#64) = true := by
  have h := rsqrt512Tab_ok
  unfold rsqrt512TabOK at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 j (List.mem_range.2 hj)

theorem rsqrt_len : rsqrt512Tab.length = 512 := by
  have h := rsqrt512Tab_ok
  unfold rsqrt512TabOK at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- Algebraic identity for `4 · (sig·2^(ey+511-q-1075))² · ((mant+2^52)·2^(er-1075))`. -/
private theorem rsqrt_prod_eq {sig mant ey q b er : ℕ}
    (hey : ey = 1021 ∨ ey = 1022) (hq : q ≤ 936) (her : er = 2 * q + b) (hb : b = 0 ∨ b = 1) :
    4 * ((sig : ℝ) * 2 ^ (((ey + 511 - q : ℕ) : ℤ) - 1075)) ^ 2 *
        (((mant + 2 ^ 52 : ℕ) : ℝ) * 2 ^ ((er : ℤ) - 1075)) =
      2 * (sig : ℝ) ^ 2 * ((mant + 2 ^ 52 : ℕ) : ℝ) *
        (if b == 1 then (2 : ℝ) else 1) / (2 ^ 44 * 256 * 2 ^ (2 * (1075 - ey))) := by
  have h1 : ((2 : ℝ) ^ (((ey + 511 - q : ℕ) : ℤ) - 1075)) ^ 2 =
      2 ^ (2 * (((ey + 511 - q : ℕ) : ℤ) - 1075)) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]; norm_cast
  have hsb : (2 : ℝ) ^ ((er : ℤ) - 1075) =
      (if b == 1 then (2 : ℝ) else 1) * 2 ^ (2 * (q : ℤ) - 1075) := by
    rcases hb with rfl | rfl
    · simp only [beq_iff_eq, zero_ne_one, ↓reduceIte, one_mul]
      congr 1; omega
    · simp only [beq_self_eq_true, ↓reduceIte]
      rw [show (2 : ℝ) * 2 ^ (2 * (q : ℤ) - 1075) = 2 ^ (1 + (2 * (q : ℤ) - 1075)) by
        rw [zpow_add₀ (by norm_num), zpow_one]]
      congr 1; omega
  rw [mul_pow, h1, hsb]
  have hpow : (2 : ℝ) ^ (2 * (((ey + 511 - q : ℕ) : ℤ) - 1075)) * 2 ^ (2 * (q : ℤ) - 1075) =
      1 / (2 ^ 44 * 256 * 2 ^ (2 * (1075 - ey))) * (1 / 2) := by
    rw [← zpow_add₀ (by norm_num)]
    have hexp : 2 * (((ey + 511 - q : ℕ) : ℤ) - 1075) + (2 * (q : ℤ) - 1075) =
        -(53 + ((2 * (1075 - ey) : ℕ) : ℤ)) := by
      rcases hey with rfl | rfl <;> omega
    rw [hexp, zpow_neg, zpow_add₀ (by norm_num), zpow_ofNat, zpow_natCast]
    ring
  calc 4 * ((sig : ℝ) ^ 2 * 2 ^ (2 * (((ey + 511 - q : ℕ) : ℤ) - 1075))) *
        (((mant + 2 ^ 52 : ℕ) : ℝ) * ((if b == 1 then (2 : ℝ) else 1) * 2 ^ (2 * (q : ℤ) - 1075)))
      = 4 * (sig : ℝ) ^ 2 * ((mant + 2 ^ 52 : ℕ) : ℝ) * (if b == 1 then (2 : ℝ) else 1) *
          (2 ^ (2 * (((ey + 511 - q : ℕ) : ℤ) - 1075)) * 2 ^ (2 * (q : ℤ) - 1075)) := by ring
    _ = 4 * (sig : ℝ) ^ 2 * ((mant + 2 ^ 52 : ℕ) : ℝ) * (if b == 1 then (2 : ℝ) else 1) *
          (1 / (2 ^ 44 * 256 * 2 ^ (2 * (1075 - ey))) * (1 / 2)) := by rw [hpow]
    _ = _ := by ring

/-- The table entry `j`: the exponent `ey + 511` and the fraction `f` of its word, with the certificate. -/
private theorem rsqrt_entry_spec {j b m : ℕ} (hj : j < 512) (hjb : (j >>> 8) &&& 1 = b)
    (hjm : j &&& 255 = m) :
    ∃ ey f : ℕ, (rsqrt512Tab.getD j 0#64).toNat = (ey + 511) * 2 ^ 52 + f ∧ f < 2 ^ 52 ∧
      (ey = 1021 ∨ ey = 1022) ∧
      999 * 999 * 256 * 2 ^ (2 * (1075 - ey)) ≤
        2 * 1000 * 1000 * (f + 2 ^ 52) * (f + 2 ^ 52) * (256 + m) * (if b == 1 then 2 else 1) ∧
      2 * 1000 * 1000 * (f + 2 ^ 52) * (f + 2 ^ 52) * (257 + m) * (if b == 1 then 2 else 1) ≤
        1001 * 1001 * 256 * 2 ^ (2 * (1075 - ey)) := by
  have heok := rsqrt_entry_ok hj
  unfold rsqrtEntryOK at heok
  rw [hjb, hjm] at heok
  generalize (rsqrt512Tab.getD j 0#64).toNat = w at heok ⊢
  have hw_ge : ¬ w < 511 * 2 ^ 52 := by
    intro hlt
    simp only [hlt, ↓reduceIte] at heok
    exact Bool.noConfusion heok
  simp only [hw_ge, ↓reduceIte] at heok
  obtain ⟨ey, hE⟩ : ∃ e, e = (w - 511 * 2 ^ 52) / 2 ^ 52 := ⟨_, rfl⟩
  obtain ⟨f, hF⟩ : ∃ f, f = (w - 511 * 2 ^ 52) % 2 ^ 52 := ⟨_, rfl⟩
  rw [← hE, ← hF] at heok
  refine ⟨ey, f, by omega, by omega, ?_⟩
  clear hE hF hw_ge hjb hjm hj
  by_cases hey : ey = 1021 ∨ ey = 1022
  · refine ⟨hey, ?_⟩
    rcases hey with rfl | rfl <;>
      simpa only [bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq] using heok
  · push Not at hey
    rw [ite_eq_left (by rw [bne_iff_ne.2 hey.1, bne_iff_ne.2 hey.2]; rfl)] at heok
    exact Bool.noConfusion heok

private theorem rsqrt_sub {q ey f : ℕ} (hq : q ≤ 936) (hf : f < 2 ^ 52) (hey : ey = 1021 ∨ ey = 1022) :
    (2 ^ 64 - q * 2 ^ 52 + ((ey + 511) * 2 ^ 52 + f)) % 2 ^ 64 = (ey + 511 - q) * 2 ^ 52 + f := by
  omega

/-- The word of `rsqrt512 r` and its value. -/
private theorem rsqrt512_word {r : Binary64} {n j ey f : ℕ} (hn : ExecFloat.Binary.toNatBits r = n)
    (h63 : n < 2 ^ 63) (hj : n / 2 ^ 44 % 512 = j)
    (hw : (rsqrt512Tab.getD j 0#64).toNat = (ey + 511) * 2 ^ 52 + f) (hf : f < 2 ^ 52)
    (hey : ey = 1021 ∨ ey = 1022) (hq : n / 2 ^ 53 ≤ 936) :
    Fin64 (rsqrt512 r) ∧ val (rsqrt512 r) =
      ((f + 2 ^ 52 : ℕ) : ℝ) * 2 ^ (((ey + 511 - n / 2 ^ 53 : ℕ) : ℤ) - 1075) := by
  have hur : (BitVec.ofNat 64 n >>> 44 &&& 511#64).toNat % 512 = j := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftRight_eq_div_pow,
      show (511#64).toNat = 2 ^ 9 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, ← hj]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by norm_num))
  have hsh : ((BitVec.ofNat 64 n >>> 53) <<< 52).toNat = n / 2 ^ 53 * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
  have hry_eq : rsqrt512 r =
      ExecFloat.Binary.ofNatBits ((ey + 511 - n / 2 ^ 53) * 2 ^ 52 + f) := by
    unfold rsqrt512
    dsimp only
    rw [hn, hur, BitVec.toNat_sub, hsh, hw, rsqrt_sub hq hf hey]
  rw [hry_eq]
  generalize n / 2 ^ 53 = q at hq ⊢
  clear hry_eq hur hsh hw hj hn h63
  have hb := toNatBits_ofNatBits_lt ((ey + 511 - q) * 2 ^ 52 + f) (by omega)
  have hdiv : ((ey + 511 - q) * 2 ^ 52 + f) / 2 ^ 52 = ey + 511 - q := by
    rw [mul_comm _ (2 ^ 52), Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hf, add_zero]
  have fy0 : Fin64 (ExecFloat.Binary.ofNatBits ((ey + 511 - q) * 2 ^ 52 + f) : Binary64) := by
    unfold Fin64; rw [fin_iff_word64, hb, hdiv]; omega
  refine ⟨fy0, ?_⟩
  rw [val_of_word _ fy0 (by rw [hb, hdiv]; omega), hb]
  rw [show ((ey + 511 - q) * 2 ^ 52 + f) / 2 ^ 63 = 0 by omega,
    show ((ey + 511 - q) * 2 ^ 52 + f) % 2 ^ 52 = f by omega, hdiv,
    Nat.mod_eq_of_lt (by omega : ey + 511 - q < 2048)]
  simp only [show ¬ (0 = 1) from by norm_num, ite_false, one_mul]
  push_cast; ring

/-- The certificate, on the reals. -/
private theorem rsqrt_cert {sig mant m b ey : ℕ} {y R : ℝ}
    (hcertLo : 999 * 999 * 256 * 2 ^ (2 * (1075 - ey)) ≤
      2 * 1000 * 1000 * sig * sig * (256 + m) * (if b == 1 then 2 else 1))
    (hcertHi : 2 * 1000 * 1000 * sig * sig * (257 + m) * (if b == 1 then 2 else 1) ≤
      1001 * 1001 * 256 * 2 ^ (2 * (1075 - ey)))
    (hm_lo : (256 + m) * 2 ^ 44 ≤ mant + 2 ^ 52) (hm_hi : mant + 2 ^ 52 ≤ (257 + m) * 2 ^ 44)
    (hprod : 4 * y ^ 2 * R = 2 * (sig : ℝ) ^ 2 * ((mant + 2 ^ 52 : ℕ) : ℝ) *
      (if b == 1 then (2 : ℝ) else 1) / (2 ^ 44 * 256 * 2 ^ (2 * (1075 - ey)))) :
    (999 / 1000 : ℝ) ^ 2 ≤ 4 * y ^ 2 * R ∧ 4 * y ^ 2 * R ≤ (1001 / 1000 : ℝ) ^ 2 := by
  -- Cast certificate inequalities to ℝ
  have hcs2 : ((if b == 1 then (2 : ℕ) else 1 : ℕ) : ℝ) = if b == 1 then (2 : ℝ) else 1 := by
    split_ifs <;> norm_num
  have hcertLoR : (999 : ℝ) ^ 2 * 256 * 2 ^ (2 * (1075 - ey)) ≤
      2 * 1000 ^ 2 * (sig : ℝ) ^ 2 * (256 + m : ℝ) * (if b == 1 then (2 : ℝ) else 1) := by
    have h' : ((999 * 999 * 256 * 2 ^ (2 * (1075 - ey)) : ℕ) : ℝ) ≤
        ((2 * 1000 * 1000 * sig * sig * (256 + m) * (if b == 1 then 2 else 1) : ℕ) : ℝ) := by
      exact_mod_cast hcertLo
    push_cast [hcs2] at h'
    calc (999 : ℝ) ^ 2 * 256 * 2 ^ (2 * (1075 - ey))
        = 255488256 * 2 ^ (2 * (1075 - ey)) := by ring
      _ ≤ 2000000 * (sig : ℝ) * (sig : ℝ) * (256 + (m : ℝ)) * (if b == 1 then (2 : ℝ) else 1) := h'
      _ = _ := by ring
  have hcertHiR : 2 * 1000 ^ 2 * (sig : ℝ) ^ 2 * (257 + m : ℝ) * (if b == 1 then (2 : ℝ) else 1) ≤
      (1001 : ℝ) ^ 2 * 256 * 2 ^ (2 * (1075 - ey)) := by
    have h' : ((2 * 1000 * 1000 * sig * sig * (257 + m) * (if b == 1 then 2 else 1) : ℕ) : ℝ) ≤
        ((1001 * 1001 * 256 * 2 ^ (2 * (1075 - ey)) : ℕ) : ℝ) := by
      exact_mod_cast hcertHi
    push_cast [hcs2] at h'
    calc 2 * 1000 ^ 2 * (sig : ℝ) ^ 2 * (257 + (m : ℝ)) * (if b == 1 then (2 : ℝ) else 1)
        = 2000000 * (sig : ℝ) * (sig : ℝ) * (257 + (m : ℝ)) * (if b == 1 then (2 : ℝ) else 1) := by ring
      _ ≤ 256512256 * 2 ^ (2 * (1075 - ey)) := h'
      _ = _ := by ring
  have hmlR : (256 + m : ℝ) * 2 ^ 44 ≤ ((mant + 2 ^ 52 : ℕ) : ℝ) := by
    have : (((256 + m) * 2 ^ 44 : ℕ) : ℝ) ≤ ((mant + 2 ^ 52 : ℕ) : ℝ) := by exact_mod_cast hm_lo
    push_cast at this ⊢; linarith only [this]
  have hmhR : ((mant + 2 ^ 52 : ℕ) : ℝ) ≤ (257 + m : ℝ) * 2 ^ 44 := by
    have : ((mant + 2 ^ 52 : ℕ) : ℝ) ≤ (((257 + m) * 2 ^ 44 : ℕ) : ℝ) := by exact_mod_cast hm_hi
    push_cast at this ⊢; linarith only [this]
  have hden_pos : (0 : ℝ) < 2 ^ 44 * 256 * 2 ^ (2 * (1075 - ey)) := by positivity
  have hs2_pos : (0 : ℝ) < if b == 1 then (2 : ℝ) else 1 := by split_ifs <;> norm_num
  have hsq_lo : (999 / 1000 : ℝ) ^ 2 ≤ 4 * y ^ 2 * R := by
    rw [hprod, le_div_iff₀ hden_pos]
    have hm1 := mul_le_mul_of_nonneg_left hmlR (show 0 ≤ 2 * (sig : ℝ) ^ 2 by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hm1 hs2_pos.le
    have h1 := mul_le_mul_of_nonneg_right hcertLoR (show (0 : ℝ) ≤ 2 ^ 44 / 1000 ^ 2 by positivity)
    calc (999 / 1000 : ℝ) ^ 2 * (2 ^ 44 * 256 * 2 ^ (2 * (1075 - ey)))
        = (999 : ℝ) ^ 2 * 256 * 2 ^ (2 * (1075 - ey)) * (2 ^ 44 / 1000 ^ 2) := by ring
      _ ≤ 2 * 1000 ^ 2 * (sig : ℝ) ^ 2 * (256 + (m : ℝ)) * (if b == 1 then (2 : ℝ) else 1) * (2 ^ 44 / 1000 ^ 2) := h1
      _ = 2 * (sig : ℝ) ^ 2 * ((256 + (m : ℝ)) * 2 ^ 44) * (if b == 1 then (2 : ℝ) else 1) := by ring
      _ ≤ _ := hm2
  have hsq_hi : 4 * y ^ 2 * R ≤ (1001 / 1000 : ℝ) ^ 2 := by
    rw [hprod, div_le_iff₀ hden_pos]
    have hm1 := mul_le_mul_of_nonneg_left hmhR (show 0 ≤ 2 * (sig : ℝ) ^ 2 by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hm1 hs2_pos.le
    have h1 := mul_le_mul_of_nonneg_right hcertHiR (show (0 : ℝ) ≤ 2 ^ 44 / 1000 ^ 2 by positivity)
    calc 2 * (sig : ℝ) ^ 2 * ((mant + 2 ^ 52 : ℕ) : ℝ) * (if b == 1 then (2 : ℝ) else 1)
        ≤ 2 * (sig : ℝ) ^ 2 * ((257 + (m : ℝ)) * 2 ^ 44) * (if b == 1 then (2 : ℝ) else 1) := hm2
      _ = 2 * 1000 ^ 2 * (sig : ℝ) ^ 2 * (257 + (m : ℝ)) * (if b == 1 then (2 : ℝ) else 1) * (2 ^ 44 / 1000 ^ 2) := by ring
      _ ≤ (1001 : ℝ) ^ 2 * 256 * 2 ^ (2 * (1075 - ey)) * (2 ^ 44 / 1000 ^ 2) := h1
      _ = (1001 / 1000 : ℝ) ^ 2 * (2 ^ 44 * 256 * 2 ^ (2 * (1075 - ey))) := by ring
  exact ⟨hsq_lo, hsq_hi⟩

/-- From the square to the root. -/
private theorem rsqrt_root {y R : ℝ} (hy0_pos : 0 < y) (hr_pos : 0 < R)
    (hsq_lo : (999 / 1000 : ℝ) ^ 2 ≤ 4 * y ^ 2 * R) (hsq_hi : 4 * y ^ 2 * R ≤ (1001 / 1000 : ℝ) ^ 2) :
    |y - 1 / (2 * Real.sqrt R)| ≤ 1 / 1000 * (1 / (2 * Real.sqrt R)) := by
  have hsr_pos : 0 < Real.sqrt R := Real.sqrt_pos.2 hr_pos
  have hsq_eq : 4 * y ^ 2 * R = (2 * y * Real.sqrt R) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hr_pos.le]; ring
  rw [hsq_eq] at hsq_lo hsq_hi
  have hp2 : 0 ≤ 2 * y * Real.sqrt (R) := by positivity
  have hlo1 : 999 / 1000 ≤ 2 * y * Real.sqrt (R) := by
    by_contra hlt; push Not at hlt
    have := mul_self_lt_mul_self hp2 hlt
    rw [← sq, ← sq] at this; linarith only [this, hsq_lo]
  have hhi1 : 2 * y * Real.sqrt (R) ≤ 1001 / 1000 := by
    by_contra hlt; push Not at hlt
    have := mul_self_lt_mul_self (by norm_num) hlt
    rw [← sq, ← sq] at this; linarith only [this, hsq_hi]
  have hd2 : 0 < 2 * Real.sqrt (R) := by positivity
  rw [abs_le]
  constructor
  · have h1 : (999 / 1000 : ℝ) / (2 * Real.sqrt (R)) ≤ y := by
      rw [div_le_iff₀ hd2]; linarith only [hlo1]
    have h2 : -(1 / 1000 * (1 / (2 * Real.sqrt (R)))) =
        (999 / 1000 : ℝ) / (2 * Real.sqrt (R)) - 1 / (2 * Real.sqrt (R)) := by ring
    linarith only [h1, h2]
  · have h1 : y ≤ (1001 / 1000 : ℝ) / (2 * Real.sqrt (R)) := by
      rw [le_div_iff₀ hd2]; linarith only [hhi1]
    have h2 : 1 / 1000 * (1 / (2 * Real.sqrt (R))) =
        (1001 / 1000 : ℝ) / (2 * Real.sqrt (R)) - 1 / (2 * Real.sqrt (R)) := by ring
    linarith only [h1, h2]

/-- **`rsqrt512 r` is within `1/1000` relatively of `1 / (2·√r)`** on `[2^-960, 2^850]`. -/
theorem rsqrt512_spec {r : Binary64} (fr : Fin64 r)
    (hlo : (2 : ℝ) ^ (-960 : ℤ) ≤ val r) (hhi : val r ≤ 2 ^ (850 : ℤ)) :
    Fin64 (rsqrt512 r) ∧
      |val (rsqrt512 r) - 1 / (2 * Real.sqrt (val r))| ≤
        1 / 1000 * (1 / (2 * Real.sqrt (val r))) := by
  have hnorm : (2 : ℝ) ^ (-1022 : ℤ) ≤ val r :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hlo
  obtain ⟨h63, h52, hrv, hrlo, hrhi⟩ := word_of fr hnorm
  obtain ⟨n, hn⟩ : ∃ n, ExecFloat.Binary.toNatBits r = n := ⟨_, rfl⟩
  rw [hn] at h63 h52 hrv hrlo hrhi
  have her_hi : n / 2 ^ 52 ≤ 1873 := by
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hrlo.trans hhi)
    omega
  obtain ⟨ey, f, hw, hf, hey, c1, c2⟩ := rsqrt_entry_spec (j := n / 2 ^ 44 % 512) (b := n / 2 ^ 52 % 2)
    (m := n / 2 ^ 44 % 256) (Nat.mod_lt _ (by norm_num))
    (by rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; omega)
    (by rw [show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; omega)
  obtain ⟨fy0, vy0⟩ := rsqrt512_word hn h63 rfl hw hf hey (by omega)
  have hr_pos : 0 < val r := (two_zpow_pos _).trans_le hlo
  have hy0_pos : 0 < val (rsqrt512 r) := by rw [vy0]; positivity
  obtain ⟨s1, s2⟩ := rsqrt_cert (mant := n % 2 ^ 52) (y := val (rsqrt512 r)) (R := val r) c1 c2
    (by clear * -; omega) (by clear * -; omega) (by
      rw [vy0, hrv]
      exact rsqrt_prod_eq hey (by omega) (by omega) (by omega))
  exact ⟨fy0, rsqrt_root hy0_pos hr_pos s1 s2⟩

end Mathri.Hypot.F64
