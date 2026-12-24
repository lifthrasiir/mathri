/-
The programs `Mathri.Log.LK.lkFn` give the rounding of a function `g`, in every rounding mode, where
the slow program `f` does: at an argument `a` with `g` within `2^-43` of `λ·log a` by the bracket test
on the kernel (`lkShell_isRound`), or because it is `f x`.

The logarithms (`logFn`) keep every promise of `f`: the rounding of `λ·log x` (`logShell_pos`), and
`f x` itself on the inputs that are not positive and finite (`logShell_ends`).
-/
module

public import Mathri.Log.F32.CR.LK.Err
public import Mathri.Log2.Spec
import Mathri.Log2.F32.Spec
import Mathri.Log2.F32.Red
import Mathri.F32.Word
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Log.LK

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- **Where the test holds**, for a `g` near `λ·log a`. -/
theorem lkShell_isRound (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {t : Binary32 → Bool}
    {a : Binary32 → Binary64} {f rest : Binary32 → Binary32} {x : Binary32} {g : ℝ} (ht : t x = true)
    (fv : Fin64 (a x)) (h1 : (2 : ℝ) ^ (-150 : ℤ) ≤ val (a x)) (h2 : val (a x) < (2 : ℝ) ^ (129 : ℤ))
    (hg : |g - lam * Real.log (val (a x))| ≤ 1 / 2 ^ 43) (hf : F32.IsRound m g (f x)) :
    F32.IsRound m g (lkShell m W t a f rest x) := by
  unfold lkShell
  rw [ite_eq_left ht]
  split_ifs with h3
  · exact hf
  · exact lk_isRound m h hg fv h1 h2 h3

/-- Where the test fails. -/
theorem lkShell_rest (m : Mode) (W : Words) {t : Binary32 → Bool} (a : Binary32 → Binary64)
    (f rest : Binary32 → Binary32) {x : Binary32} (ht : t x = false) :
    lkShell m W t a f rest x = rest x := by
  unfold lkShell
  rw [ite_eq_right (by rw [ht]; exact Bool.false_ne_true)]

/-! ## The logarithms -/

/-- The test of the logarithms holds exactly on the positive finite inputs. -/
theorem lkPos_iff {x : Binary32} : lkPos x = true ↔ F32.Fin32 x ∧ 0 < F32.val x := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  unfold lkPos wordF
  rw [decide_eq_true_eq, Mathri.Log2.l2Test _ hw]
  constructor
  · intro ht
    have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
    obtain ⟨h1, -, h3, -⟩ := F32.val_word_sign x hx
    exact ⟨hx, lt_of_le_of_ne (h1 (by omega)) (h3 (by omega)).symm⟩
  · exact fun h => Mathri.Log2.word_pos h.1 h.2

/-- **On a positive finite input.** -/
theorem logShell_pos (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {f : Binary32 → Binary32}
    {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x)
    (hf : F32.IsRound m (lam * Real.log (F32.val x)) (f x)) :
    F32.IsRound m (lam * Real.log (F32.val x)) (lkShell m W lkPos (extM m) f f x) := by
  obtain ⟨fv, vv⟩ := extM_spec m hx
  have lo := Mathri.Log2.f32_pos_ge hx hpos
  have hi := F32.abs_val_lt x hx
  rw [abs_of_pos hpos] at hi
  rw [← vv] at lo hi
  exact lkShell_isRound m h (lkPos_iff.2 ⟨hx, hpos⟩) fv
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans lo)
    (hi.trans_le (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    (by rw [vv, sub_self, abs_zero]; positivity) hf

/-- **The special inputs** are those of `f`. -/
theorem logShell_ends (m : Mode) (W : Words) {f : Binary32 → Binary32}
    (h : Mathri.Log2.Log2SpecEnds32 f) :
    Mathri.Log2.Log2SpecEnds32 (lkShell m W lkPos (extM m) f f) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have he : ∀ x : Binary32, ¬ (F32.Fin32 x ∧ 0 < F32.val x) →
      lkShell m W lkPos (extM m) f f x = f x := fun x hx =>
    lkShell_rest m W _ f f (by rw [Bool.eq_false_iff]; exact fun h => hx (lkPos_iff.1 h))
  refine ⟨fun x hx h0 => ?_, fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [he x fun h => by rw [h0] at h; exact lt_irrefl _ h.2]; exact h1 x hx h0
  · rw [he x fun h => lt_asymm h0 h.2]; exact h2 x hx h0
  · rw [he x fun hf => ?_]
    · exact h3 x hx
    · have := Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN
        (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf.1)
  · rw [he _ fun h => absurd h.1 (by decide)]; exact h4
  · rw [he _ fun h => absurd h.1 (by decide)]; exact h5

end Mathri.Log.LK
