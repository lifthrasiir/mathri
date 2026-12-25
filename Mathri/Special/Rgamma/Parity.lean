/-
The sign of `1/Γ(x)` at a negative non-integer binary64 `x`, `64 ≤ |x| ≤ 2^52`, in binary64: that of
`x - 2M`, `M` the integer nearest to `x/2` (`parD`, exact: `parD_spec`).
-/
module

public import Mathri.IR
public import Mathri.F64.Bits
public import Mathri.Special.Rgamma.Real
import Mathri.Tgamma.F64.Red
import Mathri.F64.EFT
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.Rgamma

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `M = RN(x/2 + 1.5·2^52) - 1.5·2^52`. -/
def parM (x : Binary64) : Binary64 :=
  (x * d64 0x3fe0000000000000 + d64 0x4338000000000000) - d64 0x4338000000000000

/-- `x - 2M`. -/
def parD (x : Binary64) : Binary64 := x - (parM x + parM x)

/-- `parD` of the variable `X`. -/
def parIR {Γ : List Ty} (X : Var Γ .f64) : Exp Γ .f64 :=
  .let_ "" (.sub64 (.add64 (.mul64 (.var X) (.f64 0x3fe0000000000000)) (.f64 0x4338000000000000))
      (.f64 0x4338000000000000))
    (.sub64 (.var (.succ X)) (.add64 (v# 0) (v# 0)))

theorem parIR_eval {Γ : List Ty} (X : Var Γ .f64) (ρ : Env Γ) :
    (parIR X).eval ρ = parD (ρ.get X) := rfl

/-- `x - 2M` is exact, and at most `1`. -/
theorem parD_exact {x : Binary64} (fx : Fin64 x) (h1 : 64 ≤ |val x|) (h2 : |val x| ≤ 2 ^ 52) :
    Fin64 (parD x) ∧ ∃ M : ℤ, val (parD x) = val x - 2 * M ∧ |val x - 2 * M| ≤ 1 := by
  obtain ⟨-, -, -, fh, eh⟩ := Tgamma.tg_consts
  push_cast at eh
  change Fin64 (d64 0x3fe0000000000000) at fh
  change val (d64 0x3fe0000000000000) = _ at eh
  have big : (2 : ℝ) ^ 60 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨E, g1, g2⟩ := exists_binade (v := val x) (by
    intro h; rw [h, abs_zero] at h1; norm_num at h1)
  have hE : 6 ≤ E := by
    have : (2 : ℝ) ^ (6 : ℤ) < 2 ^ (E + 1) := lt_of_le_of_lt (by norm_num; exact h1) g2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have hgr : OnGrid (val x * val (d64 0x3fe0000000000000)) := by
    obtain ⟨m, e, hv, hm, -⟩ := onGrid_val fx
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) 6 (by norm_num; exact h1)
    rw [eh]
    have hm0 : (2 : ℝ) ^ (6 : ℤ) < 2 ^ (e + 53) := by
      rw [show e + 53 = e + (53 : ℤ) by rfl, zpow_add₀ (by norm_num)]
      have h3 : |val x| < 2 ^ e * 2 ^ (53 : ℤ) := by
        rw [hv, abs_mul, abs_of_pos (two_zpow_pos e), mul_comm]
        gcongr
        exact_mod_cast hm
      norm_num at h3 ⊢
      linarith only [h1, h3]
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hm0
    refine ⟨m, e - 1, ?_, hm, by omega⟩
    rw [hv, zpow_sub_one₀ (by norm_num)]; ring
  have f1 : Fin64 (x * d64 0x3fe0000000000000) := mul_fin fx fh (by
    rw [eh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine le_trans ?_ big
    norm_num at h2 ⊢
    linarith only [h2])
  have v1 : val (x * d64 0x3fe0000000000000) = val x / 2 := by rw [mul_exact f1 hgr, eh]; ring
  obtain ⟨M, hM, -, -, fM, vM⟩ := Tgamma.tg_rint f1 (by
    rw [v1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num at h2 ⊢; linarith only [h2])
  change Fin64 (parM x) at fM
  change val (parM x) = _ at vM
  rw [v1] at hM
  have hM2 : |val x - 2 * M| ≤ 1 := by
    rw [show val x - 2 * M = 2 * (val x / 2 - M) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hM]
  have hMb : |((2 * M : ℤ) : ℝ)| ≤ 2 ^ 52 + 1 := by
    have := abs_sub_abs_le_abs_sub (2 * (M : ℝ)) (val x)
    rw [abs_sub_comm] at this
    push_cast
    linarith only [this, hM2, h2]
  have gM : OnGrid (val (parM x) + val (parM x)) := by
    rw [vM, show (M : ℝ) + M = ((2 * M : ℤ) : ℝ) by push_cast; ring]
    refine onGrid_int _ ?_
    have : |((2 * M : ℤ) : ℝ)| < 2 ^ 53 := lt_of_le_of_lt hMb (by norm_num)
    exact_mod_cast this
  have f2 : Fin64 (parM x + parM x) := add_fin fM fM (by
    rw [vM, show (M : ℝ) + M = ((2 * M : ℤ) : ℝ) by push_cast; ring]
    exact (hMb.trans (by norm_num)).trans big)
  have v2 : val (parM x + parM x) = 2 * M := by rw [add_exact f2 gM, vM]; ring
  have hE2 : E ≤ 52 := by
    by_contra hc
    have a1 : (2 : ℝ) ^ (53 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at a1 h2
    linarith only [a1, h2, g1]
  have g3 : OnGrid (val x - ((2 * M : ℤ) : ℝ)) :=
    Tgamma.sub_int_grid (onGrid_val fx) (E := E) (by omega) hE2 (fun _ => g1) (by
      push_cast
      have : (1 : ℝ) ≤ 2 ^ (E + 1) := one_le_zpow₀ (by norm_num) (by omega)
      linarith only [this, hM2])
  push_cast at g3
  have f3 : Fin64 (parD x) := sub_fin fx f2 (by
    rw [v2]; exact (hM2.trans (by norm_num)).trans big)
  exact ⟨f3, M, by unfold parD at f3 ⊢; rw [sub_exact f3 (by rw [v2]; exact g3), v2], hM2⟩

/-- **The sign of `Γ`.** -/
theorem parD_spec {x : Binary64} (fx : Fin64 x) (h1 : val x ≤ -64) (h2 : |val x| ≤ 2 ^ 52)
    (hni : ∀ j : ℤ, val x ≠ j) : parD x < d64 0 ↔ Real.Gamma (val x) < 0 := by
  obtain ⟨f, M, hv, hM⟩ := parD_exact fx (by rw [abs_of_neg (by linarith only [h1])]; linarith only [h1]) h2
  obtain ⟨f0, v0⟩ : Fin64 (d64 0) ∧ val (d64 0) = ((0 : ℚ) : ℝ) := of_decodes (by decide +kernel)
  rw [lt_iff f f0, hv, v0, Rat.cast_zero, gamma_neg_even (by linarith only [h1]) hni hM]

end Mathri.Special.Rgamma
