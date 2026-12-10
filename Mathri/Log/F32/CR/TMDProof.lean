/-
The statement of the axiom `Mathri.TMD.logf_tmd`, proved in the kernel (`logf_tmd_proved`): every
positive finite binary32 `x` is a hard case of `Mathri.TMD.logfHard` (`hard_word`), an input near an
excepted lane checked directly (`Mathri.Log.F32.CR.Cert.goodCells`), or kept from the midpoints of
the output by the lanes of `Mathri.Log.F32.CR.Cert` (`Mathri.Log.F32.CR.good_main`).

The default build keeps the axiom: the certificates take minutes of kernel time. The optional
target `MathriTMD` builds this module and checks it against the axiom.
-/
import Mathri.Log.F32.CR.TMDNear
import Mathri.F32.Cmp

namespace Mathri.Log.F32.CR

open Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 4000

theorem lookup_mem {hard : List (ℕ × ℕ)} {w y : ℕ} (h : hard.lookup w = some y) :
    (w, y) ∈ hard := by
  induction hard with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hw : w = a
    · subst hw; simp [List.lookup] at h; subst h; simp
    · have : (w == a) = false := by simpa using hw
      simp [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The hard cases, each checked directly. -/
theorem hard_word (x : Binary32) {y : ℕ}
    (hl : logfHard.lookup (ExecFloat.Binary.toNatBits x) = some y) :
    Model.roundAt fmt (Real.log (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  have hm := List.all_eq_true.1 Cert.hard_cover _ (lookup_mem hl)
  obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1 hm
  have hcw : c.1 = ExecFloat.Binary.toNatBits x := by simpa using hcw
  have hx : x = ExecFloat.Binary.ofNatBits c.1 := by
    rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hx]
  exact hard_cell (List.all_eq_true.1 Cert.hard_ok c hc) (by rw [hcw]; exact hl)

/-- Two normal significands with their scales: `A·2^a = B·2^b` only for `a = b`, `A = B`. -/
theorem mant_eq {A B : ℕ} {a b : ℤ} (hA1 : 2 ^ 23 ≤ A) (hA2 : A < 2 ^ 24) (hB1 : 2 ^ 23 ≤ B)
    (hB2 : B < 2 ^ 24) (h : (A : ℝ) * 2 ^ a = B * 2 ^ b) : a = b ∧ A = B := by
  have key : ∀ {A B : ℕ} {a b : ℤ}, A < 2 ^ 24 → 2 ^ 23 ≤ B → a < b →
      (A : ℝ) * 2 ^ a < B * 2 ^ b := by
    intro A B a b hA hB hab
    have hA' : (A : ℝ) < 2 ^ 24 := by exact_mod_cast hA
    have hB' : (2 : ℝ) ^ 23 ≤ B := by exact_mod_cast hB
    have hp : (0 : ℝ) < 2 ^ a := zpow_pos (by norm_num) _
    have hq : (2 : ℝ) ^ (a + 1) ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add_one₀ (by norm_num)] at hq
    calc (A : ℝ) * 2 ^ a < 2 ^ 24 * 2 ^ a := mul_lt_mul_of_pos_right hA' hp
      _ = 2 ^ 23 * (2 ^ a * 2) := by ring
      _ ≤ B * 2 ^ b := mul_le_mul hB' hq (by positivity) (by positivity)
  have hab : a = b := by
    rcases lt_trichotomy a b with h' | h' | h'
    · exact absurd h (key hA2 hB1 h').ne
    · exact h'
    · exact absurd h (key hB2 hA1 h').ne'
  subst hab
  refine ⟨rfl, ?_⟩
  have := mul_right_cancel₀ (zpow_pos (by norm_num : (0 : ℝ) < 2) a).ne' h
  exact_mod_cast this

/-- The word of a positive binary32 `N·2^(K-23)`, normal. -/
theorem word_of_val (x : Binary32) (hx : Fin32 x) {N E dd : ℕ}
    (hv : val x = N * 2 ^ ((E : ℤ) - 151 + dd - 23)) (hK : -126 ≤ (E : ℤ) - 151 + dd)
    (hN1 : 2 ^ 23 ≤ N) (hN2 : N < 2 ^ 24) :
    ExecFloat.Binary.toNatBits x = (E + dd - 24) * 2 ^ 23 + (N - 2 ^ 23) := by
  have hw := bits32_lt' x
  have hp : (0 : ℝ) < 2 ^ ((E : ℤ) - 151 + dd - 23) := zpow_pos (by norm_num) _
  have hN : (2 : ℝ) ^ 23 ≤ N := by exact_mod_cast hN1
  have hpos : (2 : ℝ) ^ ((E : ℤ) - 151 + dd) ≤ val x := by
    have e : (2 : ℝ) ^ ((E : ℤ) - 151 + dd) = 2 ^ 23 * 2 ^ ((E : ℤ) - 151 + dd - 23) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    rw [hv, e]; exact mul_le_mul_of_nonneg_right hN hp.le
  have hpos0 : 0 < val x := lt_of_lt_of_le (zpow_pos (by norm_num) _) hpos
  by_cases hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · exfalso
    have h := abs_val_lt_of_word32 (x := x) (by omega)
    have h2 : (2 : ℝ) ^ (-126 : ℤ) ≤ 2 ^ ((E : ℤ) - 151 + dd) :=
      zpow_le_zpow_right₀ (by norm_num) hK
    have h3 := (le_abs_self (val x)).trans_lt h
    linarith only [h2, h3, hpos]
  have hv' := val_of_word x hx hE0
  generalize ExecFloat.Binary.toNatBits x = w at hw hE0 hv' ⊢
  have hS : w / 2 ^ 31 = 0 := by
    by_contra hS
    have hS1 : w / 2 ^ 31 = 1 := by omega
    simp only [hS1, ↓reduceIte] at hv'
    have : (0 : ℝ) ≤ ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) := by
      positivity
    linarith only [this, hv', hpos0]
  simp only [show ¬w / 2 ^ 31 = 1 by omega, ↓reduceIte, one_mul] at hv'
  rw [hv] at hv'
  obtain ⟨h1, h2⟩ := mant_eq hN1 hN2 (by omega) (by omega) hv'
  omega

/-- A finite binary32 is below `2^128`. -/
theorem val_lt_128 (x : Binary32) (hx : Fin32 x) : val x < 2 ^ 128 := by
  have hw := bits32_lt' x
  by_cases hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · have h := (le_abs_self (val x)).trans_lt (abs_val_lt_of_word32 (x := x) (by omega))
    have : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith only [h, this]
  have h255 := expField_ne_255 x hx
  rw [val_of_word x hx hE0]
  generalize ExecFloat.Binary.toNatBits x = w at hw hE0 h255 ⊢
  have hA : ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) < 2 ^ 24 := by
    have : 2 ^ 23 + w % 2 ^ 23 < 2 ^ 24 := by omega
    exact_mod_cast this
  have hq : (2 : ℝ) ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) ≤ 2 ^ (104 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hp : (0 : ℝ) < 2 ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) := zpow_pos (by norm_num) _
  have hAq : ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) < 2 ^ 128 := by
    calc _ < (2 : ℝ) ^ 24 * 2 ^ (104 : ℤ) := mul_lt_mul hA hq hp (by norm_num)
      _ = 2 ^ 128 := by norm_num
  split_ifs
  · have : (0 : ℝ) ≤ ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) := by
      positivity
    linarith only [this, hAq]
  · linarith only [hAq]

/-- Every positive input outside the hard cases. -/
theorem good_word (x : Binary32) (hx : Fin32 x) (hpos : 0 < val x)
    (hl : logfHard.lookup (ExecFloat.Binary.toNatBits x) = none) : Good (val x) := by
  by_cases hg : Cert.goodCells.any (·.1 == ExecFloat.Binary.toNatBits x) = true
  · obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1 hg
    have hcw : c.1 = ExecFloat.Binary.toNatBits x := by simpa using hcw
    have hx' : x = ExecFloat.Binary.ofNatBits c.1 := by
      rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [hx']; exact good_cell (List.all_eq_true.1 Cert.good_ok c hc)
  · apply good_main (onGrid_val hx) hpos (val_lt_128 x hx)
    intro N E dd hv hK hN1 hN2
    rw [← word_of_val x hx hv hK hN1 hN2]
    simp only [Cert.listed, hl, Option.isSome_none, Bool.false_or]
    exact Bool.eq_false_of_ne_true hg

end Mathri.Log.F32.CR

namespace Mathri.TMD

/-- **The statement of the axiom `logf_tmd`, proved**, with no axiom beyond Lean's. -/
theorem logf_tmd_proved : LogfTMD logfHard := by
  intro x hx hpos
  split
  · rename_i y hy; exact Mathri.Log.F32.CR.hard_word x hy
  · rename_i hy; exact Mathri.Log.F32.CR.good_word x hx hpos hy

end Mathri.TMD
