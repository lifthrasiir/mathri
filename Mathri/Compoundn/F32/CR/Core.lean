/-
The fast path of `compoundnf_cr` (`cmCR`): the computation of `compoundnf_p0` without FMA
(`Mathri.Compoundn.cmMag`) with Ziv's test in place of its rounding.

    t = RN((double)n · L)          L ≈ log2 (1 + x), the arms of `log2p1f_cr`
    t < -151                       → +0
    t ≥ 128                        → +∞
    otherwise E ≈ 2^t (the exponential core within `3·2^-53`),
      lo = RN32(E·(1 - 2^-36)),  hi = RN32(E·(1 + 2^-36))
      lo = hi                      → hi
      otherwise                    → the slow path

`|t - n·log2 (1 + x)| ≤ 2^-39` between the two ends (`Mathri.Compoundn.cmT_spec`), so `E` is
within `2^-37` of `(1 + x)^n` relatively and Ziv's test of width `2^-36`
(`Mathri.Pow.pw_zivW`) gives `RN((1 + x)^n)` when it passes. The slow path runs where
`-152 ≤ n·log2 (1 + x) ≤ 128.9` (`cmCR_spec`).
-/
module

public import Mathri.Compoundn.F32.P0.Spec
import Mathri.Pow.F32.CR.ZivW
import Mathri.Pow.F32.CR.SpecN
import Mathri.Pow.F32.Kernel

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow
open Mathri.Log2 (L2Words CPWords CPC CPInst CPAcc l2TabOK)
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `1 - 2^-36` and `1 + 2^-36` in binary64. -/
def wClo : Nat := 0x3feffffffffe0000
def wChi : Nat := 0x3ff0000000010000

/-- Ziv's test on `E`, else the slow path's word `s`. -/
def cmZiv (e : Binary64) (s : BitVec 32) : BitVec 32 :=
  let lo := wordOf (rndF (e * f64w wClo))
  let hi := wordOf (rndF (e * f64w wChi))
  if decide (hi = lo) then hi else s

/-- The fast path around the slow path `slow`. -/
def cmCR (W : L2Words) (C : CPWords) (ecF : BitVec 64 → Binary64 → Binary64)
    (slow : Binary32 → BitVec 64 → BitVec 32) (x : Binary32) (n : BitVec 64) : BitVec 32 :=
  let t := cvt64F n * cmLU W C (wordOf x) x
  if decide (t < f64w wM151) then 0#32
  else if decide (t < f64w w128) then cmZiv (cmE ecF t) (slow x n)
  else 0x7f800000#32

/-! ## The proof -/

theorem wClo_spec : Fin64 (f64w wClo) ∧ val (f64w wClo) = 1 - 1 / 2 ^ 36 := by
  obtain ⟨f, v⟩ := of_decodes (w := wClo) (q := 68719476735 / 68719476736) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem wChi_spec : Fin64 (f64w wChi) ∧ val (f64w wChi) = 1 + 1 / 2 ^ 36 := by
  obtain ⟨f, v⟩ := of_decodes (w := wChi) (q := 68719476737 / 68719476736) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- `E` within `3·2^-53` of `2^t`, and `t` within `2^-39` of `P`: `E` within `2^-37` of `2^P`. -/
theorem cm_E_rel {e t P : ℝ} (hd : |t - P| ≤ 1 / 2 ^ 39)
    (he : |e - (2 : ℝ) ^ t| ≤ 3 / 2 ^ 53 * (2 : ℝ) ^ t) :
    |e - (2 : ℝ) ^ P| ≤ 1 / 2 ^ 36 / 2 * (2 : ℝ) ^ P := by
  have hR0 : (0 : ℝ) < 2 ^ P := Mathri.Real.two_rpow_pos _
  have h2t : (2 : ℝ) ^ t = 2 ^ P * 2 ^ (t - P) := by
    rw [← Mathri.Real.two_rpow_add]; congr 1; ring
  have hs := two_rpow_sub_one_39 hd
  rw [h2t] at he
  generalize (2 : ℝ) ^ (t - P) = q at he hs
  generalize (2 : ℝ) ^ P = R at he hR0 ⊢
  have hq := abs_le.1 hs
  have hq1 : R * q ≤ R * (1 + 1 / 2 ^ 38) :=
    mul_le_mul_of_nonneg_left (by linarith only [hq.2]) hR0.le
  have hq2 : R * (1 - 1 / 2 ^ 38) ≤ R * q :=
    mul_le_mul_of_nonneg_left (by linarith only [hq.1]) hR0.le
  have he' := abs_le.1 he
  have h3 : 3 / 2 ^ 53 * (R * q) ≤ 3 / 2 ^ 53 * (R * (1 + 1 / 2 ^ 38)) :=
    mul_le_mul_of_nonneg_left hq1 (by norm_num)
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [he'.1, he'.2, hq1, hq2, h3, hR0]

/-- `+∞` is `RN` of a real from the overflow threshold up. -/
private theorem rn32_ovf {r : ℝ} (h : ovf32 ≤ r) : RN32 (ofW32 0x7f800000#32) r := by
  have h0 : 0 < r := lt_of_lt_of_le (by rw [ovf32_eq]; norm_num) h
  refine ⟨fun hr => ?_, fun _ => ?_⟩
  · rw [abs_of_pos h0] at hr; exact absurd h (not_le.2 hr)
  · unfold infOf32; rw [ite_eq_right (not_lt.2 h0.le)]; rfl

/-- **The fast path**: the word of `RN((1 + x)^n)`, below `2^31`, given a slow path that returns
it where `-152 ≤ n·log2 (1 + x) ≤ 128.9`. -/
theorem cmCR_spec {W : L2Words} {C : CPWords} {c : CPC} (htab : l2TabOK W.R W.Lh W.Ll = true)
    (hI : CPInst C c) (hacc : CPAcc c) {ecF : BitVec 64 → Binary64 → Binary64}
    (hE : ∀ t : Binary64, Fin64 t → -151 ≤ val t → val t < 128 →
      Fin64 (cmE ecF t) ∧ |val (cmE ecF t) - (2 : ℝ) ^ val t| ≤ 3 / 2 ^ 53 * (2 : ℝ) ^ val t)
    {slow : Binary32 → BitVec 64 → BitVec 32}
    (hslow : ∀ x n, CompoundnDom32 x n →
      -152 ≤ (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x) →
      (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x) ≤ 1289 / 10 →
      (slow x n).toNat < 2 ^ 31 ∧ RN32 (ofW32 (slow x n)) ((1 + F32.val x) ^ n.toInt))
    {x : Binary32} {n : BitVec 64} (hd : CompoundnDom32 x n) :
    (cmCR W C ecF slow x n).toNat < 2 ^ 31 ∧
      RN32 (ofW32 (cmCR W C ecF slow x n)) ((1 + F32.val x) ^ n.toInt) := by
  obtain ⟨htf, hR, hlo, hhi, hmid⟩ := cmT_spec htab hI hacc hd
  have hsl := hslow x n hd
  unfold Log2p1.log2p1R at hR hlo hhi hmid
  rw [hR] at hsl ⊢
  unfold cmCR
  dsimp only
  generalize cvt64F n * cmLU W C (wordOf x) x = t at htf hlo hhi hmid
  generalize (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x) = P at hR hlo hhi hmid hsl
  have hR0 : (0 : ℝ) < 2 ^ P := Mathri.Real.two_rpow_pos _
  obtain ⟨hM151f, hM151⟩ := wM151_spec
  obtain ⟨h128f, h128⟩ := w128_spec
  by_cases h1 : t < f64w wM151
  · -- `+0`
    have h1' : val t < -151 := by rw [lt_iff htf hM151f, hM151] at h1; exact h1
    simp only [decide_eq_true h1, ite_true, BitVec.toNat_ofNat]
    refine ⟨by norm_num, rn32_tiny hR0 ?_⟩
    calc (2 : ℝ) ^ P < 2 ^ ((-150 : ℤ) : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; exact hlo h1')
      _ = 2 ^ (-150 : ℤ) := Mathri.Real.two_rpow_int _
  have h1' : -151 ≤ val t := by rw [lt_iff htf hM151f, hM151] at h1; exact not_lt.1 h1
  simp only [decide_eq_false h1, Bool.false_eq_true, ite_false]
  by_cases h2 : t < f64w w128
  · have h2' : val t < 128 := by rw [lt_iff htf h128f, h128] at h2; exact h2
    simp only [decide_eq_true h2, ite_true]
    have hd' := abs_le.1 (hmid h1' h2')
    obtain ⟨hEf, hEb⟩ := hE t htf h1' h2'
    have hEr := cm_E_rel (hmid h1' h2') hEb
    obtain ⟨hRlo, hRhi⟩ := pw_R_bounds (Yl := P) (by linarith only [hd'.2, h1'])
      (by linarith only [hd'.1, h2'])
    unfold cmZiv
    dsimp only
    generalize cmE ecF t = e at hEf hEr
    obtain ⟨fL, vL⟩ := wClo_spec
    obtain ⟨fH, vH⟩ := wChi_spec
    by_cases hp : wordOf (rndF (e * f64w wChi)) = wordOf (rndF (e * f64w wClo))
    · rw [ite_eq_left (decide_eq_true hp)]
      obtain ⟨hb, hrn⟩ := pw_zivW hEf (δ := 1 / 2 ^ 36) (by norm_num) (by norm_num) fL vL fH vH
        hRlo hRhi hEr hp
      have hw : (wordOf (rndF (e * f64w wChi))).toNat =
          ExecFloat.Binary.toNatBits (rndF (e * f64w wChi)) := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (F32.bits32_lt _)
      have hofw : ofW32 (wordOf (rndF (e * f64w wChi))) = rndF (e * f64w wChi) := by
        show ExecFloat.Binary.ofNatBits (wordOf (rndF (e * f64w wChi))).toNat = _
        rw [hw]; exact ExecFloat.Binary.ofNatBits_toNatBits _
      rw [hofw, hw]
      exact ⟨hb, hrn⟩
    · rw [ite_eq_right (by simpa using hp)]
      exact hsl (by linarith only [hd'.2, h1']) (by linarith only [hd'.1, h2'])
  · -- `+∞`
    have h2' : 128 ≤ val t := by rw [lt_iff htf h128f, h128] at h2; exact not_lt.1 h2
    simp only [decide_eq_false h2, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
    refine ⟨by norm_num, rn32_ovf ?_⟩
    have hP := hhi h2'
    have h3 : (2 : ℝ) ^ ((128 : ℤ) : ℝ) * 2 ^ (-(1 / 2 ^ 38 : ℝ)) ≤ 2 ^ P := by
      rw [← Mathri.Real.two_rpow_add]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hP])
    have h4 := two_rpow_neg_ge (d := 1 / 2 ^ 38) (by norm_num)
    rw [Mathri.Real.two_rpow_int] at h3
    generalize (2 : ℝ) ^ (-(1 / 2 ^ 38 : ℝ)) = q at h3 h4
    have h5 : (2 : ℝ) ^ (128 : ℤ) * (1 - 1 / 2 ^ 38) ≤ (2 : ℝ) ^ (128 : ℤ) * q :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : ovf32 ≤ (2 : ℝ) ^ (128 : ℤ) * (1 - 1 / 2 ^ 38) := by rw [ovf32_eq]; norm_num
    linarith only [h3, h5, h6]

end Mathri.Compoundn
