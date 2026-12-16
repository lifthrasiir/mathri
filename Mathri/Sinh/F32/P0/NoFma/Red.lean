/-
The reduction of the FMA-free binary32 `sinh`, `cosh` and `tanh` (`Mathri.Sinh.nfKer`): for a
binary64 `a` with `0 ≤ a ≤ 90`,

    t = RN(RN(a·INV) + SH)        is SH + N with |a - N·log 2| ≤ 0.3466   (`Mathri.Exp.ef64_s`)
    r = RN(a - RN((t - SH)·LN2))  within 2^-44 of a - N·log 2, and a itself when N = 0
    hi, lo                        2^N/2 and 2^-N/2, by the word of t

(`nfRed`).
-/
module

public import Mathri.Sinh.F32.P0.NoFma.Fn
public import Mathri.Real.Exp2
import Mathri.Exp.F64.Red
import Mathri.F64.Err
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp FloatLib.Floats

set_option exponentiation.threshold 2000

theorem nfInv_spec : Fin64 (f64w nfInv) ∧
    val (f64w nfInv) = 3248660424278399 / 2251799813685248 := by
  obtain ⟨f, v⟩ := of_decodes (w := nfInv) (q := 3248660424278399 / 2251799813685248)
    (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem nfLn2_spec : Fin64 (f64w nfLn2) ∧
    val (f64w nfLn2) = 6243314768165359 / 9007199254740992 := by
  obtain ⟨f, v⟩ := of_decodes (w := nfLn2) (q := 6243314768165359 / 9007199254740992)
    (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- `INV` against `1/log 2` and `LN2` against `log 2`. -/
private theorem nf_consts :
    |1 - 3248660424278399 / 2251799813685248 * Real.log 2| ≤ 1 / 2 ^ 52 ∧
      |6243314768165359 / 9007199254740992 - Real.log 2| ≤ 1 / 2 ^ 53 ∧
      6931 / 10000 ≤ Real.log 2 ∧ Real.log 2 ≤ 693148 / 1000000 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  have hL : ((Mathri.Real.ln2Lo : ℚ) : ℝ) = 235865763225513294137944142764154484399 / 2 ^ 128 := by
    unfold Mathri.Real.ln2Lo; push_cast; ring
  have hH : ((Mathri.Real.ln2Hi : ℚ) : ℝ) = 235865763225513294137944142764154484401 / 2 ^ 128 := by
    unfold Mathri.Real.ln2Hi; push_cast; ring
  rw [hL] at l1; rw [hH] at l2
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [l1, l2]

/-- The word of `t` gives `hi = 2^N/2` and `lo = 2^-N/2`. -/
private theorem nf_hilo {t : Binary64} {N : ℕ} (hN : N ≤ 1000)
    (hb : (ExecFloat.Binary.toNatBits t : ℤ) % 4503599627370496 = 2251799813685248 + N) :
    Fin64 (ExecFloat.Binary.ofNatBits (bits64 t <<< 52 + nfHalfW).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (bits64 t <<< 52 + nfHalfW).toNat : Binary64) = 2 ^ N / 2 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (nfHalfW - bits64 t <<< 52).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (nfHalfW - bits64 t <<< 52).toNat : Binary64) =
        1 / (2 ^ N * 2) := by
  have hw := toNatBits_lt64 t
  set w := ExecFloat.Binary.toNatBits t with hwd
  have hm : w % 4503599627370496 = 2251799813685248 + N := by omega
  have hk : (bits64 t <<< 52).toNat = N * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, ← hwd]
    omega
  have hH : nfHalfW.toNat = 1022 * 2 ^ 52 := rfl
  have hhi : (bits64 t <<< 52 + nfHalfW).toNat =
      (if false = true then 2 ^ 63 else 0) + (1022 + N) * 2 ^ 52 + 0 := by
    rw [BitVec.toNat_add, hk, hH]; simp only [Bool.false_eq_true, ite_false]; omega
  have hlo : (nfHalfW - bits64 t <<< 52).toNat =
      (if false = true then 2 ^ 63 else 0) + (1022 - N) * 2 ^ 52 + 0 := by
    rw [BitVec.toNat_sub, hk, hH]; simp only [Bool.false_eq_true, ite_false]; omega
  rw [hhi, hlo]
  obtain ⟨f1, v1⟩ := val_ofNatBits_normal false (1022 + N) 0 (by omega) (by omega) (by norm_num)
  obtain ⟨f2, v2⟩ := val_ofNatBits_normal false (1022 - N) 0 (by omega) (by omega) (by norm_num)
  refine ⟨f1, ?_, f2, ?_⟩
  · rw [v1, show (((1022 + N : ℕ) : ℤ) - 1075) = (N : ℤ) - 53 by push_cast; ring,
      zpow_sub₀ two_ne_zero, zpow_natCast]
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; push_cast; field_simp; ring
  · rw [v2, show (((1022 - N : ℕ) : ℤ) - 1075) = -((N : ℤ) + 53) by
        push_cast [Nat.cast_sub (by omega : N ≤ 1022)]; ring,
      zpow_neg, zpow_add₀ two_ne_zero, zpow_natCast]
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; push_cast; field_simp; ring

/-- **The reduction**, on `0 ≤ a ≤ 90`. -/
theorem nfRed {a : Binary64} (fa : Fin64 a) (ha0 : 0 ≤ val a) (ha1 : val a ≤ 90) :
    ∃ N : ℕ, N ≤ 130 ∧ |val a - N * Real.log 2| ≤ 3466 / 10000 ∧
      Fin64 (nfR a) ∧ |val (nfR a) - (val a - N * Real.log 2)| ≤ 1 / 2 ^ 44 ∧
      (N = 0 → val (nfR a) = val a) ∧
      Fin64 (nfHi a) ∧ val (nfHi a) = 2 ^ N / 2 ∧ Fin64 (nfLo a) ∧ val (nfLo a) = 1 / (2 ^ N * 2) := by
  obtain ⟨fI, vI⟩ := nfInv_spec
  obtain ⟨fL, vL⟩ := nfLn2_spec
  obtain ⟨cI, cL, g1, g2⟩ := nf_consts
  obtain ⟨k, -, hkx, fkd, vkd, hbits⟩ := ef64_s fa fI rfl rfl
    (by rw [abs_of_nonneg ha0]; linarith only [ha1]) (by rw [vI]; norm_num)
  rw [vI] at hkx
  obtain ⟨k1, k2⟩ := abs_le.1 hkx
  have hk0 : 0 ≤ k := by
    have : (-1 : ℝ) < k := by nlinarith only [k1, ha0]
    have : (-1 : ℤ) < k := by exact_mod_cast this
    omega
  have hk1 : k ≤ 130 := by
    have : (k : ℝ) < 131 := by nlinarith only [k2, ha1]
    have : k < (131 : ℤ) := by exact_mod_cast this
    omega
  set N := k.toNat with hNd
  have hkN : (k : ℝ) = N := by rw [hNd]; exact_mod_cast (Int.toNat_of_nonneg hk0).symm
  have hN : N ≤ 130 := by omega
  have hNr : (N : ℝ) ≤ 130 := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  rw [hkN] at k1 k2 vkd
  -- |a - N·log 2| ≤ 0.3466
  have hred : |val a - N * Real.log 2| ≤ 3466 / 10000 := by
    have e : val a - N * Real.log 2 =
        (val a * (3248660424278399 / 2251799813685248) - N) * Real.log 2 +
        val a * (1 - 3248660424278399 / 2251799813685248 * Real.log 2) := by ring
    have h1 : |(val a * (3248660424278399 / 2251799813685248) - N) * Real.log 2| ≤
        (1 / 2 + 1 / 2 ^ 30) * (693148 / 1000000) := by
      rw [abs_mul, abs_of_pos (a := Real.log 2) (by linarith only [g1])]
      exact mul_le_mul (abs_le.2 ⟨by linarith only [k2], by linarith only [k1]⟩) g2
        (by linarith only [g1]) (by norm_num)
    have h2 : |val a * (1 - 3248660424278399 / 2251799813685248 * Real.log 2)| ≤
        90 * (1 / 2 ^ 52) := by
      rw [abs_mul, abs_of_nonneg ha0]; exact mul_le_mul ha1 cI (abs_nonneg _) (by norm_num)
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [h1, h2]
  -- r
  have hkd : |val (a * f64w nfInv + f64w wSH52 - f64w wSH52)| ≤ 130 := by
    rw [vkd, abs_of_nonneg hN0]; exact hNr
  have hL1 : |val (f64w nfLn2)| ≤ 1 := by rw [vL]; norm_num
  obtain ⟨fm, em, -⟩ := rn_mul fkd fL hkd hL1 (by norm_num)
  set m := (a * f64w nfInv + f64w wSH52 - f64w wSH52) * f64w nfLn2 with hmd
  rw [vkd, vL] at em
  have em' := weaken_η em
  have hNc : |(N : ℝ) * (6243314768165359 / 9007199254740992)| ≤ 90 + 1 / 2 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith only [hNr]
  have hm : |val m - N * (6243314768165359 / 9007199254740992)| ≤ 1 / 2 ^ 45 := by
    linarith only [em', hNc]
  have hma : |val m| ≤ 91 := by
    have := abs_le_of_sub hm
    linarith only [this, hNc]
  have haa : |val a| ≤ 90 := by rw [abs_of_nonneg ha0]; exact ha1
  obtain ⟨fr, er, -⟩ := rn_sub fa fm haa hma (by norm_num)
  have hfr : Fin64 (nfR a) := fr
  have hrv : val (nfR a) = val (a - m) := rfl
  -- the distance of `a - m` to `a - N·log 2`
  have hNL : |(N : ℝ) * (6243314768165359 / 9007199254740992) - N * Real.log 2| ≤
      130 / 2 ^ 53 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hN0]
    exact (mul_le_mul hNr cL (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hD : |val a - val m - (val a - N * Real.log 2)| ≤ 1 / 2 ^ 45 + 130 / 2 ^ 53 := by
    have e : val a - val m - (val a - N * Real.log 2) =
        -(val m - N * (6243314768165359 / 9007199254740992)) -
          ((N : ℝ) * (6243314768165359 / 9007199254740992) - N * Real.log 2) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_; rw [abs_neg]; linarith only [hm, hNL]
  have hamd : |val a - val m| ≤ 1 := by
    have := abs_le_of_sub hD; linarith only [this, hred]
  have er' := weaken_η er
  have hr : |val (nfR a) - (val a - N * Real.log 2)| ≤ 1 / 2 ^ 44 := by
    rw [hrv]
    have e : val (a - m) - (val a - N * Real.log 2) =
        (val (a - m) - (val a - val m)) + (val a - val m - (val a - N * Real.log 2)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have : 1 / 9007199254740992 * |val a - val m| ≤ 1 / 9007199254740992 := by
      have := mul_le_mul_of_nonneg_left hamd (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
      linarith only [this]
    linarith only [er', hD, this]
  -- N = 0
  have hz : N = 0 → val (nfR a) = val a := by
    intro h0
    have hm0 : val m = 0 := by
      have hk0' : val (a * f64w nfInv + f64w wSH52 - f64w wSH52) = 0 := by rw [vkd, h0]; simp
      rw [hmd, mul_exact fm (by rw [hk0', zero_mul]; exact_mod_cast onGrid_int 0 (by norm_num)),
        hk0', zero_mul]
    rw [hrv, sub_exact fr (by rw [hm0, sub_zero]; exact onGrid_val fa), hm0, sub_zero]
  obtain ⟨f1, v1, f2, v2⟩ := nf_hilo (t := a * f64w nfInv + f64w wSH52) (N := N) (by omega)
    (by rw [hNd, Int.toNat_of_nonneg hk0]; exact hbits)
  exact ⟨N, hN, hred, hfr, hr, hz, f1, v1, f2, v2⟩

end Mathri.Sinh
