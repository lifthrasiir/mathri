/-
One binary32 program for every rounding mode, made of two: a program correctly rounded to nearest
(`f`, e.g. a table program under a `_tmd` axiom) in round-to-nearest-even, and a program correctly
rounded in every mode (`g`, e.g. a CellPoly program under a `_cell` axiom) in the other five
(`dualFn`, `dualFn_spec`). The C is one `if`/`else` on the test of the mode: only one of the two
programs runs.

The program tells the modes apart by arithmetic, as MathriIR has no access to the mode:

    z = (opq(1) + 2^-53) + 1.5·2^-53,   round-to-nearest-even  ⟺  z = 1 + 2^-52

The first sum is a tie: ties-to-even gives 1, ties-away, up and away `1 + 2^-52`; down and toward
zero give 1. From 1 the second sum, `1 + 0.75·2^-52`, gives `1 + 2^-52` to nearest and 1 down or
toward zero; from `1 + 2^-52` it gives `1 + 2·2^-52` to nearest, up and away (`rneIR_evalM`). The
opaque `opq` keeps the C compiler from folding the test as round-to-nearest; it costs two additions
and a comparison, off the path of `x`, and one well-predicted branch.

A family's promise to nearest (`Model.roundAt fmt v` with `Fin32 y`) and the promise in the mode
`.nearest` (`IsRound .nearest v y`) agree where `2^-150 < |v| ≤ maxR` (`isRound_nearest_of_rn`,
`rn_of_isRound_nearest`); from `2^128` up the rounding to nearest is `±∞` (`isRound_nearest_inf`,
`isRound_nearest_ninf`).
-/
module

public import Mathri.IR.Mode
public import Mathri.F32.Directed
public import Mathri.F32.Special
import Mathri.F32.Grid
import Mathri.F32.Ops
import Mathri.F32.Ends
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- The test of round-to-nearest-even, as a MathriIR expression. -/
def rneIR {Γ : List Ty} : Exp Γ .bool :=
  .eq (.bits64 (.add64 (.add64 (.opq64 (.f64 0x3ff0000000000000)) (.f64 0x3ca0000000000000))
      (.f64 0x3ca8000000000000))) (.word 0x3ff0000000000001#64)

/-- **The test holds exactly in round-to-nearest-even.** -/
theorem rneIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ) :
    (rneIR : Exp Γ .bool).evalM m pool ρ = decide (m = .nearest) := by
  cases m <;> float_decide [rneIR, Exp.evalM]

/-- The program `f` in round-to-nearest-even, `g` in the other modes. -/
def dualFn (name : String) (f g : Fn1) : Fn1 := ⟨name, .ite rneIR f.body g.body⟩

theorem dualFn_runM (name : String) (f g : Fn1) (m : Mode) :
    (dualFn name f g).runM m = if m = .nearest then f.run else g.runM m := by
  funext x
  simp only [Fn1.runM, dualFn, Exp.evalM, rneIR_evalM, decide_eq_true_eq]
  split_ifs with h
  · subst h; exact Fn1.runM_nearest f x
  · rfl

/-- **A promise in every mode** from the promise of `f` to nearest and that of `g` in the other
modes. -/
theorem dualFn_spec (P : Mode → (Binary32 → Binary32) → Prop) (name : String) {f g : Fn1}
    (hf : P .nearest f.run) (hg : ∀ m, m ≠ .nearest → P m (g.runM m)) (m : Mode) :
    P m ((dualFn name f g).runM m) := by
  rw [dualFn_runM]
  split_ifs with h
  · subst h; exact hf
  · exact hg m h

/-! ## Round-to-nearest -/

/-- A nonzero binary32 is at least `2^-149` in magnitude. -/
theorem min_le_abs_val {x : Binary32} (hx : Fin32 x) (h0 : val x ≠ 0) :
    2 ^ (-149 : ℤ) ≤ |val x| := by
  obtain ⟨n, e, hv, -, he⟩ := onGrid_val hx
  rw [hv] at h0 ⊢
  have hn : n ≠ 0 := by rintro rfl; simp at h0
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    _ = 1 * 2 ^ e := (one_mul _).symm
    _ ≤ |(n : ℝ)| * 2 ^ e := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- `2^-150 < 2^-149`. -/
theorem half_min_lt_min : (2 : ℝ) ^ (-150 : ℤ) < 2 ^ (-149 : ℤ) :=
  zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

/-- **A finite correct rounding to nearest is `IsRound .nearest`** for a value above half the least
binary32 in magnitude (no zero result). -/
theorem isRound_nearest_of_rn {v : ℝ} {y : Binary32} (hy : Fin32 y)
    (he : val y = Model.roundAt fmt v .nearest) (hv : 2 ^ (-150 : ℤ) < |v|) :
    IsRound .nearest v y := by
  have hle : |Model.roundAt fmt v .nearest| ≤ maxR := he ▸ abs_val_le_max hy
  unfold IsRound
  simp only [hle, ↓reduceIte]
  exact ⟨hy, he, fun h0 => absurd h0 (rn_ne_zero hv)⟩

/-- `maxR` is a binary32 value. -/
private theorem onGrid_maxR : OnGrid maxR := by
  rw [maxR, posMax_eq]
  exact ⟨2 ^ 24 - 1, 104, by norm_num, by norm_num, by norm_num⟩

/-- **`IsRound .nearest` is a finite correct rounding to nearest** where `|v| ≤ maxR`. -/
theorem rn_of_isRound_nearest {v : ℝ} (hv : |v| ≤ maxR) {y : Binary32}
    (h : IsRound .nearest v y) : Fin32 y ∧ val y = Model.roundAt fmt v .nearest := by
  obtain ⟨a1, a2⟩ := abs_le.1 hv
  have r1 := Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 onGrid_maxR) .nearest ▸
    Model.roundAt_mono fmt a2 .nearest
  have r2 := Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 (onGrid_neg onGrid_maxR))
    .nearest ▸ Model.roundAt_mono fmt a1 .nearest
  have hle : |Model.roundAt fmt v .nearest| ≤ maxR := abs_le.2 ⟨r2, r1⟩
  unfold IsRound at h
  simp only [hle, ↓reduceIte] at h
  exact ⟨h.1, h.2.1⟩

private theorem maxR_lt : maxR < 2 ^ 128 := by rw [maxR, posMax_eq]; norm_num

private theorem round_128 : Model.roundAt fmt ((2 : ℝ) ^ 128) .nearest = 2 ^ 128 ∧
    Model.roundAt fmt (-(2 : ℝ) ^ 128) .nearest = -2 ^ 128 :=
  ⟨Model.roundAt_of_genericFormat fmt
      ((onGrid_iff _).2 ⟨1, 128, by norm_num, by norm_num, by norm_num⟩) _,
    Model.roundAt_of_genericFormat fmt
      ((onGrid_iff _).2 ⟨-1, 128, by norm_num, by norm_num, by norm_num⟩) _⟩

/-- **From `2^128` up, the rounding to nearest is `+∞`.** -/
theorem isRound_nearest_inf {v : ℝ} (hv : 2 ^ 128 ≤ v) : IsRound .nearest v inf32 := by
  have hr := round_128.1 ▸ Model.roundAt_mono fmt hv .nearest
  have hmax := maxR_lt
  unfold IsRound
  rw [ite_eq_right (by rw [abs_of_pos (by linarith only [hr])]; linarith only [hr, hmax]),
    ite_eq_left (by linarith only [hr]), ite_eq_right (by decide)]
  rfl

/-- **Down from `-2^128`, the rounding to nearest is `-∞`.** -/
theorem isRound_nearest_ninf {v : ℝ} (hv : v ≤ -2 ^ 128) : IsRound .nearest v ninf32 := by
  have hr := round_128.2 ▸ Model.roundAt_mono fmt hv .nearest
  have hmax := maxR_lt
  unfold IsRound
  rw [ite_eq_right (by rw [abs_of_neg (by linarith only [hr])]; linarith only [hr, hmax]),
    ite_eq_right (by linarith only [hr]), ite_eq_right (by decide)]
  rfl

end Mathri.F32
