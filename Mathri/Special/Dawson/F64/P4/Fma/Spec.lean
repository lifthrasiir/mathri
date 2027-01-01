/-
The program of the binary64 `dawson` with FMA (`Mathri.Special.Dawson.F64.Fma.daFFn`) is within 16 ulp of `F(x)` in every
rounding mode.
-/
module

public import Mathri.Special.Dawson.Spec
public import Mathri.Special.Dawson.F64.Spec
public import Mathri.Special.Dawson.F64.Fma.Fn
public import Mathri.Special.Dawson.F32.Data
import Mathri.Special.Dawson.F64.Kernel
import Mathri.Special.Dawson.F64.Fma.Cells
import Mathri.Special.Dawson.F64.Fma.Kernel
import Mathri.Special.Dawson.Real
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.Dawson.F64.Fma

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Dawson FloatLib.Floats
open Mathri.Special.Dawson.F32.Data (Q words)

private theorem wa {w : ℕ} {q : ℝ} (h : wordAbs w = q) (hw : 2 ^ 52 ≤ w) {x : Binary64}
    (hx : Fin64 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < w → |val x| < q) ∧
      (¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < w → q ≤ |val x|) :=
  ⟨fun hl => h ▸ (word_cmp hx hw).1 hl, fun hg => h ▸ word_ge hx hw hg⟩

private theorem close4 {y F : ℝ} (hF : 0 < F) (h : |y - F| ≤ 1 / 2 ^ 49 * F) :
    |y - F| ≤ 2 ^ (4 : ℤ) * ulp F := by
  have := ulp_ge F
  rw [abs_of_pos hF, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  rw [show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num]; linarith only [h, this]

/-- `F(x) = x·(1 - …)` next to `0`. -/
private theorem near_pos {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2 ^ 27) :
    |a - dawsonR a| ≤ 2 ^ (4 : ℤ) * ulp (dawsonR a) := by
  have h := abs_small_sub_le 0 (X := 1 / 2 ^ 27) h0 (by push_cast; exact h1)
  have e : pv (smallL (0 + 1)) (a ^ 2) = 1 := by simp [smallL, smallC, List.range_succ]
  have e2 : ((2 * |smallC 0| * (1 / 2 ^ 27) ^ (2 * 0 + 2) : ℚ) : ℝ) = 1 / 2 ^ 53 := by
    simp [smallC]; norm_num
  rw [e, mul_one, e2] at h
  have h2 := (abs_le.1 h).2
  have hU := ulp_ge (dawsonR a)
  have h3 := le_abs_self (dawsonR a)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hU
  rw [show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num]
  norm_num at h h2 hU ⊢
  linarith only [h, h2, hU, h3, h0]

/-- The kernel, on a positive `a` with the word `A`. -/
private theorem kerF_spec (m : Mode) {a : Binary64} (fa : Fin64 a) {A : ℕ} (hA64 : A < 2 ^ 63)
    (hA : val a = wordAbs A) (h27 : w27 ≤ A) :
    Fin64 (kerF m Q words a (BitVec.ofNat 64 A)) ∧
      |val (kerF m Q words a (BitVec.ofNat 64 A)) - dawsonR (val a)| ≤
        2 ^ (4 : ℤ) * ulp (dawsonR (val a)) := by
  have hAn : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
  have e1 : wordAbs w27 = 1 / 2 ^ 27 := by unfold wordAbs w27; norm_num
  have e2 : wordAbs w716 = 7 / 16 := by unfold wordAbs w716; norm_num
  have e3 : wordAbs wCells = 161 / 16 := by unfold wordAbs wCells; norm_num
  have e4 : wordAbs w230 = 2 ^ 30 := by unfold wordAbs w230; norm_num
  have h52 : 2 ^ 52 ≤ A := le_trans (by unfold w27; norm_num) h27
  have hlo : 1 / 2 ^ 27 ≤ val a := by
    rw [hA, ← e1]; exact sp64_le (by unfold w27; norm_num) h27
  have hF := dawsonR_pos (lt_of_lt_of_le (by positivity) hlo)
  unfold kerF
  rw [hAn]
  by_cases h1 : A < w716
  · rw [ite_eq_left h1]
    obtain ⟨f, e⟩ := smallF_spec m fa hlo (by rw [hA, ← e2]; exact (sp64_lt h52 h1).le)
    exact ⟨f, close4 hF e⟩
  rw [ite_eq_right h1]
  by_cases h2 : A < wCells
  · rw [ite_eq_left h2]
    obtain ⟨f, e⟩ := cellF_spec m fa hA (not_lt.1 h1) h2
    exact ⟨f, close4 hF e⟩
  rw [ite_eq_right h2]
  by_cases h3 : A < w230
  · rw [ite_eq_left h3]
    obtain ⟨f, e⟩ := farF_spec m fa
      (by rw [hA, ← e3]; exact sp64_le (by unfold wCells; norm_num) (not_lt.1 h2))
      (by rw [hA, ← e4]; exact (sp64_lt h52 h3).le)
    exact ⟨f, close4 hF e⟩
  · rw [ite_eq_right h3]
    exact huge64_spec m fa (by rw [hA, ← e4]; exact sp64_le (by unfold w230; norm_num) (not_lt.1 h3))

private theorem ulp_neg' (v : ℝ) : ulp (-v) = ulp v := by
  unfold ulp Formats.BinaryInterchange.Model.ulpAt; simp

/-- **Every finite input.** -/
theorem daFM_fin (m : Mode) {x : Binary64} (hx : Fin64 x) : Fin64 (daFM m Q words x) ∧
    |val (daFM m Q words x) - dawsonR (val x)| ≤ 2 ^ (4 : ℤ) * ulp (dawsonR (val x)) := by
  have hlt := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  have hsg := val_word_sign x hx
  set A := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hA
  have hB : (bits64 x &&& 0x7fffffffffffffff#64) = BitVec.ofNat 64 A :=
    BitVec.eq_of_toNat_eq (by rw [word64_abs_toNat, BitVec.toNat_ofNat]; omega)
  have hAn : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
  unfold daFM
  dsimp only
  rw [hB, hAn, sp64_bits, ite_eq_left (by omega : A < 0x7ff0000000000000)]
  -- the odd symmetry
  have odd : ∀ {y : ℝ}, |-y - dawsonR (-val x)| ≤ 2 ^ (4 : ℤ) * ulp (dawsonR (-val x)) →
      |y - dawsonR (val x)| ≤ 2 ^ (4 : ℤ) * ulp (dawsonR (val x)) := by
    intro y h
    rw [dawsonR_neg, ulp_neg', show -y - -dawsonR (val x) = -(y - dawsonR (val x)) by ring,
      abs_neg] at h
    exact h
  by_cases h1 : A < w27
  · rw [ite_eq_left h1]
    have hb := ((wa (w := w27) (q := 1 / 2 ^ 27) (by unfold wordAbs w27; norm_num)
      (by unfold w27; norm_num) hx).1 h1).le
    refine ⟨hx, ?_⟩
    rcases le_total 0 (val x) with h | h
    · rw [abs_of_nonneg h] at hb; exact near_pos h hb
    · rw [abs_of_nonpos h] at hb; exact odd (near_pos (by linarith only [h]) hb)
  rw [ite_eq_right h1]
  have h52 : 2 ^ 52 ≤ A := le_trans (by unfold w27; norm_num) (not_lt.1 h1)
  have hv := (sp64_abs hx h52).2.2.2
  by_cases hs : ExecFloat.Binary.toNatBits x < 0x8000000000000000
  · rw [ite_eq_left hs]
    rw [abs_of_nonneg (hsg.1 hs)] at hv
    exact kerF_spec m hx (by omega) hv (not_lt.1 h1)
  · rw [ite_eq_right hs]
    rw [abs_of_nonpos (hsg.2.1 (by omega)), ← val_neg hx] at hv
    obtain ⟨f, e⟩ := kerF_spec m (neg_fin hx) (by omega) hv (not_lt.1 h1)
    refine ⟨neg_fin f, odd ?_⟩
    rw [val_neg f, neg_neg]
    rwa [val_neg hx] at e

/-- **The program keeps its promise** in every mode. -/
theorem daFFn_spec (m : Mode) (name : String) : DawsonSpec64 ((daFFn Q words name).runM m) 4 := by
  rw [show (daFFn Q words name).runM m = daFM m Q words from funext fun x => daFFn_runM m Q words name x]
  refine ⟨fun x hx => daFM_fin m hx, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h := sp64_nan_word hx
    unfold daFM
    dsimp only
    rw [word64_abs_toNat,
      ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000),
      ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000)]
    decide
  · unfold daFM inf64
    dsimp only
    rw [word64_abs_toNat, sp64_bits, sp64_inf_val]
    rfl
  · unfold daFM ninf64
    dsimp only
    rw [word64_abs_toNat, sp64_bits, sp64_ninf_val]
    rfl
  · have hz := sp64_zero hx h0
    unfold daFM
    dsimp only
    rw [word64_abs_toNat, hz, ite_eq_left (by norm_num), ite_eq_left (by unfold w27; norm_num)]

end Mathri.Special.Dawson.F64.Fma
