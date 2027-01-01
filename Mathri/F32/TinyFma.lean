/-
The rounding of `x + x·c` by one binary32 FMA, for a tiny `c`, in any rounding mode (`isRound_fma`). Where
`f(x) = x·(1 ± ε)` with `ε` below half an ulp, as `sinh x`, `tanh x`, `arsinh x` and `artanh x` below `2^-12`,
the correctly rounded result in every mode is that of `x·(1 ± 2^-28)`, which the families prove of the
binary64 product rounded to binary32. The FMA has the same exact value and rounds it once.
-/
module

public import Mathri.F32.CellPoly
import Mathri.Exp2.F32.CR.RedM
import Mathri.F32.Grid
import Mathri.F32.EFT
import Mathri.F32.Directed
import Mathri.F64.Mode
import Mathri.F64.Err

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `x + x·c` in the mode `m`, rounded once. -/
def tinyF (m : Mode) (c x : Binary32) : Binary32 := ExecFloat.Binary.fma x c x m

/-- A binary32 FMA with the exact value of `y`, a binary64 of `2^-149 ≤ |y| ≤ 1`, rounds as `y` does. -/
theorem isRound_fma (m : Mode) {x c : Binary32} {y : Binary64} {v : ℝ} (hx : Fin32 x) (hc : Fin32 c)
    (hy : F64.Fin64 y) (he : F64.val y = val x * val c + val x) (h0 : 2 ^ (-149 : ℤ) ≤ |F64.val y|)
    (h1 : |F64.val y| ≤ 1) (h : IsRound m v (F64.rndM m y)) :
    IsRound m v (tinyF m c x) := by
  have hmax : (1 : ℝ) ≤ maxR := by rw [maxR, posMax_eq]; norm_num
  have g : ∀ s : ℤ, |s| = 1 → ∀ m, Model.roundAt fmt ((s : ℝ) * 2 ^ (-149 : ℤ)) m = s * 2 ^ (-149 : ℤ) :=
    fun s hs m => Model.roundAt_of_genericFormat fmt
      ((onGrid_iff _).2 (onGrid_of_int_le s (-149) (by rw [hs]; norm_num) le_rfl)) m
  obtain ⟨r1, r2⟩ := Model.cast_finite_roundAt fmt_ieee m hy (h1.trans hmax)
  have hr : val (F64.rndM m y) = Model.roundAt fmt (F64.val y) m := by
    unfold F64.rndM val
    exact (ExecFloat.Binary.toReal_ofModel _).trans r2
  obtain ⟨t1, t2⟩ := FastM.fmaM32_spec m hx hc hx (by
    rw [← he]; exact h1.trans (by norm_num))
  rw [← he, ← hr] at t2
  have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := by positivity
  have hne : val (F64.rndM m y) ≠ 0 := by
    rw [hr]
    rcases le_total 0 (F64.val y) with hs | hs
    · rw [abs_of_nonneg hs] at h0
      have := Model.roundAt_mono fmt h0 m
      have e := g 1 (by norm_num) m
      rw [Int.cast_one, one_mul] at e
      rw [e] at this
      linarith only [this, hp]
    · rw [abs_of_nonpos hs] at h0
      have := Model.roundAt_mono fmt (le_neg_of_le_neg h0) m
      have e := g (-1) (by norm_num) m
      rw [Int.cast_neg, Int.cast_one, neg_one_mul] at e
      rw [e] at this
      linarith only [this, hp]
  have hf : Fin32 (F64.rndM m y) := (congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans r1
  have hlt : |val (F64.rndM m y)| < maxR := by
    have e : ∀ s : ℤ, |s| = 1 → Model.roundAt fmt (s : ℝ) m = s := fun s hs =>
      Model.roundAt_of_genericFormat fmt (by
        have := (onGrid_iff _).2 (onGrid_of_int_le s 0 (by rw [hs]; norm_num) (by norm_num))
        rwa [zpow_zero, mul_one] at this) m
    obtain ⟨a, b⟩ := abs_le.1 h1
    have i := Model.roundAt_mono fmt a m
    have j := Model.roundAt_mono fmt b m
    have e1 := e 1 (by norm_num)
    have e2 := e (-1) (by norm_num)
    push_cast at e1 e2
    rw [e2] at i
    rw [e1] at j
    rw [hr]
    exact (abs_le.2 ⟨i, j⟩).trans_lt (by rw [maxR, posMax_eq]; norm_num)
  have hm0 : (0 : ℝ) < maxR := by linarith only [hmax]
  -- the rounding of `v` is that of `y`, below 1, so it does not overflow
  have hb : |Model.roundAt fmt v m| ≤ maxR := by
    by_contra hc
    unfold IsRound at h
    rw [ite_eq_right hc] at h
    split_ifs at h
    · rw [h.2, abs_of_pos hm0] at hlt; exact lt_irrefl _ hlt
    · rw [h] at hf; exact absurd hf (by decide)
    · rw [h.2, abs_neg, abs_of_pos hm0] at hlt; exact lt_irrefl _ hlt
    · rw [h] at hf; exact absurd hf (by decide)
  unfold IsRound at h ⊢
  rw [ite_eq_left hb] at h ⊢
  refine ⟨t1, t2.trans h.2.1, fun h' => absurd (h.2.1.trans h') hne⟩

/-- `x·c` for a binary32 `|x| < 1` and a short binary64 `c = C·2^e`, `|c| ≤ 2`, is exact. -/
theorem mul_short_exact (m : Mode) {x : Binary32} (hx : Fin32 x) {c : Binary64} {C e : ℤ}
    (hc : F64.Fin64 c) (hcv : F64.val c = (C : ℝ) * 2 ^ e) (hC : |C| ≤ 2 ^ 28 + 1) (he : -28 ≤ e)
    (h2 : |F64.val c| ≤ 2) (hsmall : |val x| < 1) :
    F64.Fin64 (F64.mul64M m (F64.extM m x) c) ∧
      F64.val (F64.mul64M m (F64.extM m x) c) = val x * F64.val c := by
  obtain ⟨hef, hev⟩ := F64.extM_spec m hx
  rw [← hev]
  refine F64.mulM_exact m hef hc ?_ ?_
  · rw [hev, abs_mul]
    have : |val x| * |F64.val c| ≤ 1 * 2 :=
      mul_le_mul hsmall.le h2 (abs_nonneg _) (by norm_num)
    refine this.trans ((by norm_num : (1 : ℝ) * 2 = 2 ^ (1 : ℤ)).le.trans ?_)
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · obtain ⟨M, e', hMe, hM, he'⟩ := onGrid_val hx
    rw [hev, hcv, hMe]
    refine ⟨M * C, e' + e, ?_, ?_, by omega⟩
    · push_cast; rw [zpow_add₀ (by norm_num)]; ring
    · rw [abs_mul]
      calc |M| * |C| ≤ (2 ^ 24 - 1) * (2 ^ 28 + 1) :=
            mul_le_mul (by omega) hC (abs_nonneg _) (by norm_num)
        _ < 2 ^ 53 := by norm_num

end Mathri.F32
