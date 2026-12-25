/-
The neighbour test (`Mathri.F64.nbr_ab`) on the kernel value `s + l` of a row of `erf` or `erfc` with
FMA (docs/erf.md): with `w` a little less than half a unit of the binade of `s`,

    lo = s + (l - w),  hi = s + (l + w)

enclose the function strictly when they are neighbours in one binade (`Mathri.Erf.RowVal.nbr`), with no
axiom. How much less is the row's own: `w = 2^i·(1 - 3/2·(C - 1))` for the constant `C` of the row's
rounding test, one subtraction from the exponent of `s` on the words.
-/
module

public import Mathri.Erf.F64.Row.Fn
public import Mathri.Erf.F64.Row.Test
public import Mathri.F64.NbrIR
public import Mathri.F64.NbrS
import Mathri.F64.Interval
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `53·2^52 - 3·(the word of 1)`. -/
def wNbrC : BitVec 64 := 0x4380000000000000#64

/-- The constant of `Mathri.F64.nbrHalf` from the word of `C`: `53·2^52 + 3/2·(C - 1)·2^53`. -/
def rowNK (wc : BitVec 64) : BitVec 64 := wc + wc <<< 1 + wNbrC

/-- The ends of a kernel value. -/
def rowNbr (k : Binary64 × Binary64) (wc : BitVec 64) : Binary64 × Binary64 :=
  nbrAB (rowNK wc) k.1 k.1 k.2

/-- The words of `[1, 7/6]`. -/
private theorem word_const {wc : ℕ} (hw : wc < 2 ^ 64) (fc : Fin64 (f64w wc)) (h1 : 1 ≤ val (f64w wc))
    (h2 : val (f64w wc) ≤ 7 / 6) : ∃ d : ℕ, wc = 0x3ff0000000000000 + d ∧ 3 * d ≤ 2 ^ 51 ∧
      val (f64w wc) - 1 = d / 2 ^ 52 := by
  have hb : ExecFloat.Binary.toNatBits (f64w wc) = wc := bits_lt64 wc hw
  have hp := (word_pos fc (by linarith only [h1])).2
  have h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [zpow_zero] at h0
  have hn := pos_word fc (h0.trans h1)
  rw [hb] at hp hn
  have hv := val_word fc (by rw [hb]; omega)
  rw [hb, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)] at hv
  rw [hv] at h1 h2
  have e1 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
  have e2 : wordAbs 0x3ff2aaaaaaaaaaab = 5254199565265579 / 4503599627370496 := by
    unfold wordAbs; norm_num
  have g1 : 0x3ff0000000000000 ≤ wc := by
    by_contra hc
    have := wordAbs_lt (by omega) (not_le.1 hc)
    linarith only [this, e1, h1]
  have g2 : wc ≤ 0x3ff2aaaaaaaaaaab := by
    by_contra hc
    have := wordAbs_lt (by norm_num) (not_le.1 hc)
    linarith only [this, e2, h2]
  obtain ⟨d, rfl⟩ : ∃ d, wc = 0x3ff0000000000000 + d := ⟨wc - 0x3ff0000000000000, by omega⟩
  have hd : wordAbs (0x3ff0000000000000 + d) = 1 + d / 2 ^ 52 := by
    unfold wordAbs
    rw [show (0x3ff0000000000000 + d) / 2 ^ 52 = 1023 by omega,
      show (0x3ff0000000000000 + d) % 2 ^ 52 = d by omega]
    push_cast
    norm_num
    ring
  refine ⟨d, rfl, ?_, by rw [hv, hd]; ring⟩
  rw [hd] at h2
  have h3 : (6 * d : ℝ) ≤ 2 ^ 52 := by linarith only [h2]
  have h4 : 6 * d ≤ 2 ^ 52 := by exact_mod_cast h3
  omega

/-- **The neighbour test of a row.** -/
theorem RowVal.nbr {k : Binary64 × Binary64} {wc : BitVec 64} {f : ℝ} (h : RowVal k wc.toNat f)
    (hn : nbrOKS (rowNbr k wc).1 (rowNbr k wc).2) : EnclX (rowNbr k wc).1 (rowNbr k wc).2 f := by
  obtain ⟨E, L, lo, fs, fl, fc, hE, h0, hlo, hf, hL, hL8, hE2, hc1, hc2, he, hk⟩ := h
  obtain ⟨d, hd, hd2, hv⟩ := word_const wc.isLt fc (le_trans (by norm_num) hc1) hc2
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE
  have hL0 : 0 ≤ L := (abs_nonneg _).trans hL
  have l0 : 0 < lo := lt_of_lt_of_le (by positivity) h0
  have hE4 : lo / 2 ^ 40 ≤ lo / 8 := div_le_div_of_nonneg_left l0.le (by norm_num) (by norm_num)
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · have h1 : val (f64w wc.toNat) = 1 := by
        have : ((0 : ℕ) : ℝ) / 2 ^ 52 = 0 := by norm_num
        rw [this] at hv; linarith only [hv]
      rw [h1, sub_self, zero_mul, mul_one] at he
      have := mul_nonneg (show (0 : ℝ) ≤ 2 ^ 54 * (1001 / 1000) by norm_num) hE0
      linarith only [he, this]
    · exact h
  have hK : (rowNK wc).toNat = 53 * 2 ^ 52 + 3 * d := by
    unfold rowNK wNbrC
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, hd, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_ofNat]
    omega
  -- the size of `s`
  have hs1 : lo - L - E ≤ |val k.1| := by
    have h1 := abs_sub_abs_le_abs_sub f (f - val k.1)
    rw [show f - (f - val k.1) = val k.1 by ring] at h1
    have h2 : |f - val k.1| ≤ E + L := by
      rw [show f - val k.1 = val k.2 - (val k.1 + val k.2 - f) by ring]
      exact (abs_sub _ _).trans (by linarith only [hE, hL])
    linarith only [h1, h2, hlo]
  have hs2 : |val k.1| ≤ 8 := by
    have h1 := abs_sub_abs_le_abs_sub (val k.1) f
    have h2 : |val k.1 - f| ≤ E + L := by
      rw [show val k.1 - f = (val k.1 + val k.2 - f) - val k.2 by ring]
      exact (abs_sub _ _).trans (by linarith only [hE, hL])
    linarith only [h1, h2, hf, hlo, hE2, hE4, hL8]
  obtain ⟨S, hS⟩ : ∃ S, S = |val k.1| := ⟨_, rfl⟩
  rw [← hS] at hs1 hs2
  have hS2 : lo / 2 ≤ S := by linarith only [hs1, hE2, hE4, hL8, l0]
  have hS0 : 0 < S := by linarith only [hS2, l0]
  have hc : (3 / 2 * (val (f64w wc.toNat) - 1) / 2 ^ 54 : ℝ) = ((3 * d : ℕ) : ℝ) / 2 ^ 107 := by
    rw [hv]; push_cast; ring
  rw [hc] at hk
  have hq : 0 ≤ ((3 * d : ℕ) : ℝ) / 2 ^ 107 - 1 / 2 ^ 100 := by
    by_contra hneg
    have h1 : 0 < lo - L - E := by linarith only [hE2, hE4, hL8, l0]
    have h2 := mul_neg_of_neg_of_pos (not_le.1 hneg) h1
    have h3 : 0 ≤ L / 2 ^ 53 := by positivity
    linarith only [h2, h3, hk, hE0]
  have hk2 := hk.trans (mul_le_mul_of_nonneg_left hs1 hq)
  have hb : (2 : ℝ) ^ (3 : ℤ) ≤ 2 ^ (1001 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hb1 : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-181 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hb2 : (2 : ℝ) ^ (-181 : ℤ) = 1 / 2 ^ 180 / 2 := by norm_num
  unfold rowNbr at hn ⊢
  refine nbr_ab (D := 3 * d) (ε := E / S) (κ := L / S) hK (by omega) hd2 fs fs fl
    (by rw [← hS]; exact hb1.trans (by rw [hb2]; linarith only [hS2, h0])) (by rw [← hS]; linarith only [hS0])
    (by rw [← hS]; linarith only [hs2, hb, show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num])
    (by rw [div_le_iff₀ hS0]; linarith only [hL8, hS2, hS0])
    (by rw [← hS, div_mul_cancel₀ _ hS0.ne']; exact hL)
    (by rw [← hS, div_mul_cancel₀ _ hS0.ne']; exact hE) ?_ hn
  have e1 : (E / S + (L / S / 2 ^ 53 + 1 / 2 ^ 100)) * S = E + L / 2 ^ 53 + S / 2 ^ 100 := by
    field_simp
    ring
  rw [← hS, e1]
  linarith only [hk2]

/-! ## The program -/

/-- The word `w` of a kernel value, `s` and the word of `C` given. -/
def rowNwIR {Γ : List Ty} (s : Exp Γ .f64) (wc : Var Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.isub (.and (.bits64 s) (.word 0x7ff0000000000000#64))
    (.iadd (.iadd (.var wc) (.shl (.var wc) 1)) (.word wNbrC)))

theorem rowNwIR_eval {Γ : List Ty} (s : Exp Γ .f64) (wc : Var Γ .u64) (ρ : Env Γ) :
    (rowNwIR s wc).evalP rwPool ρ = nbrHalf (rowNK (ρ.get wc)) (s.evalP rwPool ρ) := rfl

/-- The interval program `g` as a function `name`, not a cold one. -/
def dirCallDI {Γ : List Ty} (g : Fn1DI) (name : String) (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["x"]) name .dontCare g.body (.tcons x .tnil)

end Mathri.Erf
