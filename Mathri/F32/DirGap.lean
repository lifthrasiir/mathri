/-
Two reals with no binary32 between them round alike in the directed modes (`roundAtM_gap`), and a
binary32 that is the rounding of one is that of the other (`isRound_gap`): what
`Mathri.F64.roundAtM_gap` is for binary64.
-/
module

public import Mathri.F32.Directed
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

private theorem onGrid_roundAtM (m : Mode) (z : ℝ) : OnGrid (Model.roundAt fmt z m) :=
  (onGrid_iff _).1 (Model.genericFormat_roundAt fmt z m)

private theorem roundAtM_of_onGrid (m : Mode) {x : ℝ} (h : OnGrid x) : Model.roundAt fmt x m = x :=
  Model.roundAt_of_genericFormat fmt ((onGrid_iff x).2 h) m

/-- Toward zero is down on the nonnegative reals. -/
private theorem rz_down {v : ℝ} (hv : 0 ≤ v) :
    Model.roundAt fmt v .towardZero = Model.roundAt fmt v .down := by
  have h1 := ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) v).1 hv)
  have h2 := round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) v
  rw [show Model.roundAt fmt v .towardZero =
    round (β := binaryRadix) (fexp := Model.fexpOf fmt) truncRound v from rfl]
  exact le_antisymm (h2.2.2 _ h1.1 h1.2.1) (h1.2.2 _ h2.1 h2.2.1)

/-- Toward zero is up on the nonpositive reals. -/
private theorem rz_up {v : ℝ} (hv : v ≤ 0) :
    Model.roundAt fmt v .towardZero = Model.roundAt fmt v .up := by
  have h1 := ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) v).2 hv)
  have h2 := round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) v
  rw [show Model.roundAt fmt v .towardZero =
    round (β := binaryRadix) (fexp := Model.fexpOf fmt) truncRound v from rfl]
  exact le_antisymm (h1.2.2 _ h2.1 h2.2.1) (h2.2.2 _ h1.1 h1.2.1)

private theorem down_gap {a b : ℝ} (hab : a ≤ b) (h : ∀ g, OnGrid g → a ≤ g → g ≤ b → False) :
    Model.roundAt fmt a .down = Model.roundAt fmt b .down := by
  refine le_antisymm (Model.roundAt_mono fmt hab .down) ?_
  have pb := round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) b
  have hg : OnGrid (Model.roundAt fmt b .down) := onGrid_roundAtM _ _
  have hle : Model.roundAt fmt b .down ≤ b := pb.2.1
  have hlt : Model.roundAt fmt b .down ≤ a := by
    by_contra hn
    exact h _ hg (le_of_lt (not_le.1 hn)) hle
  have := Model.roundAt_mono fmt hlt .down
  rwa [roundAtM_of_onGrid .down hg] at this

private theorem up_gap {a b : ℝ} (hab : a ≤ b) (h : ∀ g, OnGrid g → a ≤ g → g ≤ b → False) :
    Model.roundAt fmt a .up = Model.roundAt fmt b .up := by
  refine le_antisymm (Model.roundAt_mono fmt hab .up) ?_
  have pa := round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) a
  have hg : OnGrid (Model.roundAt fmt a .up) := onGrid_roundAtM _ _
  have hle : a ≤ Model.roundAt fmt a .up := pa.2.1
  have hlt : b ≤ Model.roundAt fmt a .up := by
    by_contra hn
    exact h _ hg hle (le_of_lt (not_le.1 hn))
  have := Model.roundAt_mono fmt hlt .up
  rwa [roundAtM_of_onGrid .up hg] at this

/-- **No grid point between `u` and `v`**: they round alike in every directed mode. -/
theorem roundAtM_gap {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {u v : ℝ}
    (h : ∀ g, OnGrid g → min u v ≤ g → g ≤ max u v → False) :
    Model.roundAt fmt u m = Model.roundAt fmt v m := by
  have key : ∀ a b : ℝ, a ≤ b → (∀ g, OnGrid g → a ≤ g → g ≤ b → False) →
      Model.roundAt fmt a m = Model.roundAt fmt b m := by
    intro a b hab hg
    rcases hm with rfl | rfl | rfl
    · exact down_gap hab hg
    · exact up_gap hab hg
    · rcases lt_or_ge 0 a with ha | ha
      · rw [rz_down ha.le, rz_down (ha.le.trans hab)]
        exact down_gap hab hg
      · have hb : b < 0 := by
          by_contra hn
          exact hg 0 onGrid_zero ha (not_lt.1 hn)
        rw [rz_up (hab.trans hb.le), rz_up hb.le]
        exact up_gap hab hg
  rcases le_total u v with huv | huv
  · rw [min_eq_left huv, max_eq_right huv] at h
    exact key u v huv h
  · rw [min_eq_right huv, max_eq_left huv] at h
    exact (key v u huv h).symm

/-- **The rounding of `v` is that of `u`**, in a directed mode, with no grid point between the two and
their signs equal. -/
theorem isRound_gap {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {u v : ℝ} {y : Binary32}
    (h : ∀ g, OnGrid g → min u v ≤ g → g ≤ max u v → False) (hs : v < 0 ↔ u < 0) (hy : IsRound m v y) :
    IsRound m u y := by
  unfold IsRound at hy ⊢
  rw [roundAtM_gap hm h]
  simpa only [hs] using hy

end Mathri.F32
