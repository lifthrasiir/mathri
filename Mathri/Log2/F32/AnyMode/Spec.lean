/-
`mathri_log2f_p0` (`l2qFnW`) is faithful in every rounding mode (`l2qFnW_faithful`), with no axiom:
the kernel in mode `m` is within `0.6·2^-26·|log2 x| + 16η` of `log2 x` (`l2qKerM_spec`), and the
last rounding, on the words, is at least as close as rounding to nearest
(`Mathri.F32.rndWF_spec`), so faithful (`Mathri.F32.faithful_of_le`). At `x = 1` the shell returns
`+0` (`l2ShellW`). The other inputs do not round.
-/
module

public import Mathri.Log2.F32.AnyMode.Poly
import Mathri.Log2.F32.Spec
import Mathri.Sin.F32.P0.Faithful
public import Mathri.F32.Decode
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (word_abs_toNat inf32 ninf32)

set_option exponentiation.threshold 2000

/-- The ends and the non-finite inputs, for any kernel. -/
theorem l2ShellW_ends (ker : Binary32 → Binary64) : Log2SpecEnds32 (l2ShellW ker) := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hmain : ∀ x : Binary32,
      ¬ (1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000) →
      ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x7f7fffff#32).toNat :=
    fun x h h' => h ((l2Test _ (hw x)).1 h')
  have hne : ∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ∀ c : BitVec 32,
      (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
      ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
    intro x hx c hc hxc
    have : x = ExecFloat.Binary.ofNatBits c.toNat := by
      rw [← hxc, Mathri.F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [this, hc] at hx; exact Bool.false_ne_true hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx h0
    obtain ⟨-, -, h3, -⟩ := F32.val_word_sign x hx
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra h; exact h3 h h0
    have ht := hmain x (by omega)
    have ha : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (1#32).toNat := by
      rw [word_abs_toNat _ (hw x), hz]; decide
    unfold l2ShellW; simp only [ht, ha, ite_false, ite_true]; rfl
  · intro x hx hneg
    obtain ⟨h1, -, h3, h4⟩ := F32.val_word_sign x hx
    have hs : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; push Not at h; linarith [h1 h]
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
      intro h; linarith [h4 h]
    have ht := hmain x (by omega)
    have ha : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (1#32).toNat := by
      rw [word_abs_toNat _ (hw x)]; simp only [BitVec.toNat_ofNat]; omega
    have hi : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [Mathri.F32.word32_toNat] at this
      simp only [BitVec.toNat_ofNat] at this; omega
    unfold l2ShellW; simp only [ht, ha, hi, ite_false]; decide
  · intro x hx
    have hnf : ¬ F32.Fin32 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hnf ((F32.fin_iff_word x).2 h)
    have ht := hmain x (by have := hw x; omega)
    have ha : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (1#32).toNat := by
      rw [word_abs_toNat _ (hw x)]; simp only [BitVec.toNat_ofNat]; omega
    unfold l2ShellW
    simp only [ht, ha, hne x hx 0x7f800000#32 (by decide), ite_false]
    decide
  · unfold l2ShellW inf32; simp +decide only [ite_true, ite_false]
  · unfold l2ShellW ninf32; simp +decide only [ite_false]

/-- The main path of the shell on a positive finite input. -/
private theorem l2ShellW_pos (ker : Binary32 → Binary64) {x : Binary32} (hx : F32.Fin32 x)
    (hpos : 0 < F32.val x) :
    l2ShellW ker x =
      if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x3f800000#32 then
        ExecFloat.Binary.ofNatBits 0
      else F32.rndWF (ker x) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have ht := (l2Test _ hw).2 (word_pos hx hpos)
  unfold l2ShellW; simp only [ht, ite_true]

/-- **Faithful in every mode**, for any binary64 kernel within `e·|g x| + 16η` of a function `g`
with `e ≤ 2^-26`, `g 1 = 0`, and `2^-26 ≤ |g x| ≤ 150` at the other positive finite inputs. -/
theorem l2ShellW_faithful {ker : Binary32 → Binary64} {g : ℝ → ℝ} {e : ℝ} (he : e ≤ 1 / 2 ^ 26)
    (hg : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → |g (F32.val x)| ≤ 150 ∧
      (F32.val x = 1 → g (F32.val x) = 0) ∧ (F32.val x ≠ 1 → 1 / 2 ^ 26 ≤ |g (F32.val x)|))
    (hk : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → Fin64 (ker x) ∧
      |val (ker x) - g (F32.val x)| ≤ e * |g (F32.val x)| + 16 * η)
    {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    F32.Fin32 (l2ShellW ker x) ∧
      |F32.val (l2ShellW ker x) - g (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (g (F32.val x)) := by
  rw [l2ShellW_pos _ hx hpos, zpow_zero, one_mul]
  obtain ⟨hg150, hg1, hgne⟩ := hg x hx hpos
  obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  split_ifs with h1
  · -- `x = 1`: `+0`
    have hx1 : F32.val x = 1 := by
      have hb : ExecFloat.Binary.toNatBits x = 0x3f800000 := by
        have := congrArg BitVec.toNat h1
        rwa [Mathri.F32.word32_toNat] at this
      obtain ⟨-, hv⟩ := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      rw [← hb, ExecFloat.Binary.ofNatBits_toNatBits] at hv
      rw [hv]; norm_num
    refine ⟨hzf, ?_⟩
    rw [hzv, hg1 hx1]; push_cast; rw [sub_zero, abs_zero]
    obtain ⟨c, -, hu, -⟩ := F32.ulp_spec 0
    rw [hu]; positivity
  obtain ⟨hf, hb⟩ := hk x hx hpos
  set G := g (F32.val x) with hGd
  set y := val (ker x) with hyd
  have hη : η ≤ 1 / 2 ^ 1000 := by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη0 : 0 ≤ η := by positivity
  generalize η = E at hb hη hη0
  have hG0 := abs_nonneg G
  have heG : e * |G| ≤ 1 / 2 ^ 26 * 150 := mul_le_mul he hg150 hG0 (by norm_num)
  have hy : |y| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [F32.posMax_eq]
    have := abs_le_of_sub hb
    have : (150 : ℝ) + 1 / 2 ^ 26 * 150 + 16 ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    linarith
  obtain ⟨f', hw⟩ := F32.rndWF_spec hf hy
  refine ⟨f', F32.faithful_of_le hw ?_⟩
  by_cases hx1 : F32.val x = 1
  · have hG : G = 0 := hg1 hx1
    rw [hG] at hb ⊢
    rw [sub_zero, abs_zero, mul_zero, zero_add] at hb
    obtain ⟨c, hc, hu, -⟩ := F32.ulp_spec 0
    rw [sub_zero, hu]
    have h1 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
    have h2 : 16 * (1 : ℝ) / 2 ^ 1000 ≤ 2 ^ (-149 : ℤ) / 2 := by norm_num
    generalize (2 : ℝ) ^ (-149 : ℤ) = P at h1 h2
    generalize (2 : ℝ) ^ c = Q at h1 ⊢
    linarith
  · refine le_trans ?_ (F32.half_ulp_rel G)
    have hlo := hgne hx1
    have h8 : 16 * E ≤ 1 / 2 ^ 26 * |G| := by
      have : (16 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 26 * (1 / 2 ^ 26) := by norm_num
      have := mul_le_mul_of_nonneg_left hlo (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 26)
      linarith
    have he' : e * |G| ≤ 1 / 2 ^ 26 * |G| := mul_le_mul_of_nonneg_right he hG0
    have e25 : (2 : ℝ) ^ (-25 : ℤ) * |G| = 1 / 2 ^ 26 * |G| + 1 / 2 ^ 26 * |G| := by
      rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 26 + 1 / 2 ^ 26 by norm_num]; ring
    rw [e25]
    linarith

/-- **`mathri_log2f_p0` is faithful in every rounding mode**, with no axiom. -/
theorem l2qFnW_faithful {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) (name : String) (m : Mode) :
    Log2Spec32 ((l2qFnW W q1 q2 q3 name).runM m) 0 := by
  have hrun : (l2qFnW W q1 q2 q3 name).runM m = l2ShellW (l2KerGM m W (l2qTailM m q1 q2 q3)) :=
    funext (l2qFnW_runM m W q1 q2 q3 name)
  rw [hrun]
  exact ⟨fun x hx hpos => l2ShellW_faithful (e := 6 / 10 / 2 ^ 26) (by norm_num) logb2_ok
    (fun x hx hpos => l2qKerM_spec m htab hI hx hpos) hx hpos, l2ShellW_ends _⟩

/-- The same in round-to-nearest, for `Mathri.Log2.CertifiedLog2f`. -/
theorem l2qFnW_faithful_rn {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) (name : String) :
    Log2Spec32 (l2qFnW W q1 q2 q3 name).run 0 := by
  have h := l2qFnW_faithful htab hI name .nearest
  rwa [show (l2qFnW W q1 q2 q3 name).runM .nearest = (l2qFnW W q1 q2 q3 name).run from
    funext (Fn1.runM_nearest _)] at h

end Mathri.Log2
