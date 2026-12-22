/-
The core of `compoundnf_in` (`cmIN`): the word of `Mathri.Pow.InN` for `(1 + x)^n`.

    n = 1                  → `cmOneIn`: [x, x⁺] for x ≥ 2^53, [1, 1⁺] or [1⁻, 1] for |x| < 2^-29,
                             otherwise the word of the exact binary64 `1 + x` (`cmTailW`)
    t < -151               → [0, 2^-149]
    t ≥ 128                → [max, +∞]
    otherwise              → Ziv's test for intervals on `E` (`cmZivIn`), else the slow path

with `t` and `E` those of `compoundnf_cr` (`Mathri.Compoundn.cmCR`): `E` within `2^-37·(1 + x)^n`
(`cmIN_spec`).
-/
module

public import Mathri.Compoundn.F32.IN.Tail
public import Mathri.Compoundn.F32.P0.Spec
import Mathri.Compoundn.F32.CR.Slow
import Mathri.Pow.F32.CR.ZivW
import Mathri.Pow.F32.CR.SpecN
import Mathri.Pow.F32.Kernel
import Mathri.Pow.F32.IN.Mag
import Mathri.Rootn.F32.CR.Grid
import Mathri.Rootn.F32.IN.TailSpec
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Interval

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow
open Mathri.Log2 (L2Words CPWords CPC CPInst CPAcc l2TabOK)
open Mathri.F32 (wordOf wordAbs32 word_cmp32 val_word_sign)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `n = 1`: the word of `1 + x`. -/
def cmOneIn (x : Binary32) : BitVec 32 :=
  let B := ExecFloat.Binary.toNatBits x
  if 0x5a000000 ≤ B ∧ B < 2 ^ 31 then wordOf x
  else if B % 2 ^ 31 < 0x31000000 then (if B < 2 ^ 31 then 0x3f800000#32 else 0x3f7fffff#32)
  else cmTailW (f64w wOne64 + extF x)

/-- The core around the slow path `slow`. -/
def cmIN (W : L2Words) (C : CPWords) (ecF : BitVec 64 → Binary64 → Binary64)
    (slow : Binary32 → BitVec 64 → BitVec 32) (x : Binary32) (n : BitVec 64) : BitVec 32 :=
  if decide (n = 1#64) then cmOneIn x else
  let t := cvt64F n * cmLU W C (wordOf x) x
  if decide (t < f64w wM151) then 0#32
  else if decide (t < f64w w128) then cmZivIn (cmE ecF t) (slow x n)
  else 0x7f800000#32

/-! ## The proof -/

private theorem wa53 : wordAbs32 0x5a000000 = 2 ^ 53 := by unfold wordAbs32; norm_num
private theorem wa29 : wordAbs32 0x31000000 = 1 / 2 ^ 29 := by unfold wordAbs32; norm_num

/-- **`n = 1`**: the word encloses `1 + x`. -/
theorem cmOneIn_spec {x : Binary32} (hx : F32.Fin32 x) (hx1 : -1 < F32.val x)
    (hx0 : F32.val x ≠ 0) : InN (cmOneIn x).toNat (1 + F32.val x) := by
  set B := ExecFloat.Binary.toNatBits x with hB
  have hBl := F32.bits32_lt x
  have hwx : (wordOf x).toNat = B := F32.wordOf_toNat x
  unfold cmOneIn
  dsimp only
  rw [← hB]
  by_cases h2 : 0x5a000000 ≤ B ∧ B < 2 ^ 31
  · rw [ite_eq_left h2, hwx]
    have hxs : 0 ≤ F32.val x := (val_word_sign x hx).1 h2.2
    have hfin := F32.word_fin hx
    rw [← hB, Nat.mod_eq_of_lt h2.2] at hfin
    have hv : F32.val x = F32.wordVal B := F32.val_eq_wordVal hx h2.2
    have hxw : (ExecFloat.Binary.ofNatBits B : Binary32) = x := ExecFloat.Binary.ofNatBits_toNatBits x
    refine ⟨B, B + 1, by omega, .inl ⟨rfl, .inl rfl⟩, enclX_step hfin ?_ ?_⟩
    · rw [hxw]; linarith only
    · by_cases hk : B + 1 = 0x7f800000
      · exact .inl hk
      right
      rw [Mathri.Rootn.valW (by omega), Mathri.Rootn.wordVal_succ, hv, Mathri.Rootn.wordVal_eq]
      have hs : 30 ≤ Mathri.Rootn.sW B := by
        unfold Mathri.Rootn.sW; rw [ite_eq_right (by omega)]; omega
      have h1 : (2 : ℝ) ^ (30 : ℤ) ≤ 2 ^ Mathri.Rootn.sW B :=
        zpow_le_zpow_right₀ (by norm_num) hs
      have h2 : (1 : ℝ) < 2 ^ (30 : ℤ) := by norm_num
      linarith only [h1, h2]
  rw [ite_eq_right h2]
  by_cases h3 : B % 2 ^ 31 < 0x31000000
  · rw [ite_eq_left h3]
    have h29 := (word_cmp32 hx (c := 0x31000000) (by norm_num)).1 h3
    rw [wa29] at h29
    obtain ⟨h29a, h29b⟩ := abs_lt.1 h29
    by_cases hs : B < 2 ^ 31
    · rw [ite_eq_left hs]
      have hxp : 0 < F32.val x := lt_of_le_of_ne ((val_word_sign x hx).1 hs) (Ne.symm hx0)
      exact in_up (by linarith only [hxp]) (by linarith only [h29b])
    · rw [ite_eq_right hs]
      have hxn : F32.val x < 0 := lt_of_le_of_ne ((val_word_sign x hx).2.1 (by omega)) hx0
      exact in_dn (by linarith only [h29a]) (by linarith only [hxn])
  rw [ite_eq_right h3]
  have h29 : 1 / 2 ^ 29 ≤ |F32.val x| := by
    have := word_cmp32 hx (c := 0x31000000) (by norm_num)
    rw [wa29] at this
    rcases Nat.lt_or_eq_of_le (not_lt.1 h3) with h | h
    · exact (this.2.2 h).le
    · exact (this.2.1 h.symm).ge
  have hx53 : F32.val x < 2 ^ 53 := by
    by_cases hs : B < 2 ^ 31
    · have := (word_cmp32 hx (c := 0x5a000000) (by norm_num)).1 (by omega)
      rw [wa53] at this
      linarith only [this, le_abs_self (F32.val x)]
    · have := (val_word_sign x hx).2.1 (by omega)
      linarith only [this, show (0 : ℝ) < 2 ^ 53 by positivity]
  obtain ⟨fX, vX⟩ := cm_onePlus hx hx1 h29 hx53
  have := cmTailW_spec fX (by rw [vX]; linarith only [hx1]) (by rw [vX]; linarith only [hx53])
  rwa [vX] at this

/-- **The core**: the word encloses `(1 + x)^n`, given a slow path whose word does where
`n ≠ 1` and `-152 ≤ n·log2 (1 + x) ≤ 128.9`. -/
theorem cmIN_spec {W : L2Words} {C : CPWords} {c : CPC} (htab : l2TabOK W.R W.Lh W.Ll = true)
    (hI : CPInst C c) (hacc : CPAcc c) {ecF : BitVec 64 → Binary64 → Binary64}
    (hE : ∀ t : Binary64, Fin64 t → -151 ≤ val t → val t < 128 →
      Fin64 (cmE ecF t) ∧ |val (cmE ecF t) - (2 : ℝ) ^ val t| ≤ 3 / 2 ^ 53 * (2 : ℝ) ^ val t)
    {slow : Binary32 → BitVec 64 → BitVec 32}
    (hslow : ∀ x n, CompoundnDom32 x n → n ≠ 1#64 →
      -152 ≤ (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x) →
      (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x) ≤ 1289 / 10 →
      InN (slow x n).toNat ((1 + F32.val x) ^ n.toInt))
    {x : Binary32} {n : BitVec 64} (hd : CompoundnDom32 x n) :
    InN (cmIN W C ecF slow x n).toNat ((1 + F32.val x) ^ n.toInt) := by
  unfold cmIN
  by_cases h1 : n = 1#64
  · rw [ite_eq_left (decide_eq_true h1), h1, show (1#64 : BitVec 64).toInt = 1 by decide,
      zpow_one]
    exact cmOneIn_spec hd.1 hd.2.1 hd.2.2.1
  rw [ite_eq_right (by simpa using h1)]
  obtain ⟨htf, hR, hlo, hhi, hmid⟩ := cmT_spec htab hI hacc hd
  have hsl := hslow x n hd h1
  unfold Log2p1.log2p1R at hR hlo hhi hmid
  rw [hR] at hsl ⊢
  dsimp only
  generalize cvt64F n * cmLU W C (wordOf x) x = t at htf hlo hhi hmid
  generalize (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x) = P at hR hlo hhi hmid hsl
  have hR0 : (0 : ℝ) < 2 ^ P := Mathri.Real.two_rpow_pos _
  obtain ⟨hM151f, hM151⟩ := wM151_spec
  obtain ⟨h128f, h128⟩ := w128_spec
  by_cases h1 : t < f64w wM151
  · -- `[0, 2^-149]`
    have h1' : val t < -151 := by rw [lt_iff htf hM151f, hM151] at h1; exact h1
    simp only [decide_eq_true h1, ite_true, BitVec.toNat_ofNat]
    refine in_zero hR0 ?_
    calc (2 : ℝ) ^ P < 2 ^ ((-150 : ℤ) : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; exact hlo h1')
      _ = 2 ^ (-150 : ℤ) := Mathri.Real.two_rpow_int _
      _ ≤ 1 / 2 ^ 149 := by norm_num
  have h1' : -151 ≤ val t := by rw [lt_iff htf hM151f, hM151] at h1; exact not_lt.1 h1
  simp only [decide_eq_false h1, Bool.false_eq_true, ite_false]
  by_cases h2 : t < f64w w128
  · have h2' : val t < 128 := by rw [lt_iff htf h128f, h128] at h2; exact h2
    simp only [decide_eq_true h2, ite_true]
    have hd' := abs_le.1 (hmid h1' h2')
    obtain ⟨hEf, hEb⟩ := hE t htf h1' h2'
    have hEr := cm_E_rel (hmid h1' h2') hEb
    have hP1 : -152 ≤ P := by linarith only [hd'.2, h1']
    have hP2 : P ≤ 129 := by linarith only [hd'.1, h2']
    have hR1 : 1 / 2 ^ 160 ≤ (2 : ℝ) ^ P := by
      calc (1 : ℝ) / 2 ^ 160 = 2 ^ ((-160 : ℤ) : ℝ) := by
            rw [Mathri.Real.two_rpow_int]; norm_num
        _ ≤ 2 ^ P := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hP1])
    have hR2 : (2 : ℝ) ^ P ≤ 2 ^ 130 := by
      calc (2 : ℝ) ^ P ≤ 2 ^ ((130 : ℤ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hP2])
        _ = 2 ^ 130 := by rw [Mathri.Real.two_rpow_int]; norm_num
    exact cmZivIn_spec hEf hR1 hR2 hEr
      (hsl (by linarith only [hd'.2, h1']) (by linarith only [hd'.1, h2']))
  · -- `[max, +∞]`
    have h2' : 128 ≤ val t := by rw [lt_iff htf h128f, h128] at h2; exact not_lt.1 h2
    simp only [decide_eq_false h2, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
    refine in_inf ?_
    have hP := hhi h2'
    have h3 : (2 : ℝ) ^ ((128 : ℤ) : ℝ) * 2 ^ (-(1 / 2 ^ 38 : ℝ)) ≤ 2 ^ P := by
      rw [← Mathri.Real.two_rpow_add]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hP])
    have h4 := two_rpow_neg_ge (d := 1 / 2 ^ 38) (by norm_num)
    rw [Mathri.Real.two_rpow_int] at h3
    generalize (2 : ℝ) ^ (-(1 / 2 ^ 38 : ℝ)) = q at h3 h4
    have h5 : (2 : ℝ) ^ (128 : ℤ) * (1 - 1 / 2 ^ 38) ≤ (2 : ℝ) ^ (128 : ℤ) * q :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : (2 : ℝ) ^ 128 - 2 ^ 104 < (2 : ℝ) ^ (128 : ℤ) * (1 - 1 / 2 ^ 38) := by norm_num
    linarith only [h3, h5, h6]

end Mathri.Compoundn
