/-
The argument of the binary32 `log1p` kernels in any rounding mode (`argM`): with `X` the binary64
value of `x`, `u = X` for `x ≥ 0` and `u = -X/(1 + X)` for `x < 0`, so that
`|log(1 + x)| = log(1 + u)` (`log1p(-a) = -log(1 + a/(1 - a))`). For `2^-13 ≤ |x|`, `-1 < x`,
`log(1 + u)` is within `3·2^-52` of `|log(1 + x)|`, relatively (`argM_spec`): `-X` is exact, and
`1 + X` and the quotient round once each.
-/
module

public import Mathri.Asinh.F32.AnyMode.Arg
import Mathri.Asinh.F32.Red
import Mathri.F64.ModeDiv
import Mathri.F32.Sign
import Mathri.F32.Cmp
import Mathri.F32.Directed

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.Asinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- The argument of `L`: `X` for a clear sign bit of `ux`, `-X/(1 + X)` otherwise. -/
noncomputable def argM (m : Mode) (ux : BitVec 32) : Binary64 :=
  let X := extM m (ExecFloat.Binary.ofNatBits ux.toNat)
  if ux.toNat < (0x80000000#32).toNat then X
  else ExecFloat.Binary.div (-X) (add64M m (f64w wOne) X) m

local notation "vM" => (1 / 2 ^ 52 + 1 / 2 ^ 500 : ℝ)

/-- The word of `x` is that of `x`. -/
theorem ofNatBits_wordOf (x : Binary32) : (ExecFloat.Binary.ofNatBits (wordOf x).toNat : Binary32) = x := by
  rw [F32.wordOf_toNat, ExecFloat.Binary.ofNatBits_toNatBits]

/-- **The negative argument in any mode**: for `2^-13 ≤ a < 1` with `X = -a`,
`u = -X/(1 + X)` has `log(1 + u)` within `3·2^-52` of `-log(1 - a)`, relatively. -/
theorem negArgM_spec (m : Mode) {X : Binary64} (hX : Fin64 X) (h0 : val X ≤ -(1 / 2 ^ 13))
    (hD : 1 / 2 ^ 24 ≤ 1 + val X) :
    Fin64 (ExecFloat.Binary.div (-X) (add64M m (f64w wOne) X) m) ∧
    1 / 2 ^ 13 ≤ val (ExecFloat.Binary.div (-X) (add64M m (f64w wOne) X) m) ∧
    val (ExecFloat.Binary.div (-X) (add64M m (f64w wOne) X) m) ≤ 2 ^ 130 ∧
    |Real.log (1 + val (ExecFloat.Binary.div (-X) (add64M m (f64w wOne) X) m)) -
        -Real.log (1 + val X)| ≤ 3 / 2 ^ 52 * (-Real.log (1 + val X)) := by
  have hv0 := vM_nonneg
  have hv := vM_le
  obtain ⟨f1, v1⟩ := wOne_spec
  set A := -val X with hA
  set D := 1 + val X with hDd
  have hDp : 0 < D := lt_of_lt_of_le (by norm_num) hD
  obtain ⟨fd, vd⟩ := addM_spec m f1 hX (by
    rw [v1, show (1 : ℝ) + val X = D from rfl, abs_of_pos hDp]; linarith only [h0, bigM, q300.2.1])
  have hd : |val (add64M m (f64w wOne) X) - D| ≤ 1 * vM * D := by
    simp only [add64M]
    rw [vd, v1]
    have := rnM_rel' m (z := D) (le_trans (by norm_num) hD)
    rw [abs_of_pos hDp] at this; linarith only [this]
  set d := add64M m (f64w wOne) X with hdd
  replace fd : Fin64 d := fd
  have fn := F64.neg_fin hX
  have vn := F64.val_neg hX
  have hA0 : 0 ≤ A := by linarith only [h0]
  have hn : |val (-X) - A| ≤ 0 * vM * A := by rw [vn]; simp [hA]
  have hq := div_step (k' := 101 / 100) hA0 hDp hv0 hv (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hd
  have hQl : 1 / 2 ^ 13 * (1 + 1 / 2 ^ 14) ≤ A / D := by
    rw [le_div_iff₀ hDp]; nlinarith only [h0, hDd, hA]
  have hQu : A / D ≤ 2 ^ 24 := by
    rw [div_le_iff₀ hDp]; nlinarith only [hD, hA]
  obtain ⟨q1, q2⟩ := rel_bounds (by linarith only [hQl]) hv0 hv (by norm_num) hq
  obtain ⟨d1, -⟩ := rel_bounds hDp.le hv0 hv (by norm_num) hd
  obtain ⟨fw, vw⟩ := divM_spec m fn fd (by linarith only [d1, hDp]) (by
    rw [abs_of_nonneg (by linarith only [q1, hQl])]
    linarith only [q2, hQu, bigM, q300.2.1])
  have hw : |val (ExecFloat.Binary.div (-X) d m) - A / D| ≤ 202 / 100 * vM * (A / D) := by
    rw [vw]
    exact rn_step (by linarith only [hQl]) hv0 hv (by norm_num) (by norm_num) hq
      (rnM_rel' m (by linarith only [q1, hQl]))
  obtain ⟨w1, w2⟩ := rel_bounds (by linarith only [hQl]) hv0 hv (by norm_num) hw
  refine ⟨fw, ?_, by linarith only [w2, hQu], ?_⟩
  · have := abs_le.1 hw
    nlinarith only [this.1, hQl]
  have hl := log_step (by linarith only [hQl]) (by positivity) (by norm_num) hw
  have hid : 1 + A / D = 1 / D := by
    rw [eq_div_iff hDp.ne', add_mul, div_mul_cancel₀ _ hDp.ne', hA, hDd]; ring
  rw [hid, one_div, Real.log_inv] at hl
  have hL : 0 ≤ -Real.log D := by
    rw [neg_nonneg]; exact Real.log_nonpos hDp.le (by linarith only [h0, hDd])
  have hk : 202 / 100 * vM * (1 + 2 * (202 / 100 * vM)) ≤ 3 / 2 ^ 52 := by norm_num
  exact hl.trans (mul_le_mul_of_nonneg_right hk hL)

/-- A binary32 above `-1` is at least `-1 + 2^-24`. -/
theorem gt_neg_one {x : Binary32} (hx : F32.Fin32 x) (h1 : -1 < F32.val x) :
    -1 + 1 / 2 ^ 24 ≤ F32.val x := by
  rcases le_or_gt 0 (F32.val x) with hp | hn
  · linarith only [hp]
  have ha : |F32.val x| < 1 := by rw [abs_of_neg hn]; linarith only [h1]
  have w1 : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num
  have w1m : F32.wordAbs32 0x3f7fffff = 1 - 1 / 2 ^ 24 := by unfold F32.wordAbs32; norm_num
  have hm := F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)
  rw [w1] at hm
  have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 := by
    by_contra hc
    rcases Nat.lt_or_ge 0x3f800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with k | k
    · have := hm.2.2 k; linarith only [this, ha]
    · have := hm.2.1 (by omega); linarith only [this, ha]
  have := F32.word_lt_le32 hx (c := 0x3f800000) (by norm_num) hlt
  rw [show (0x3f800000 : ℕ) - 1 = 0x3f7fffff from rfl, w1m, abs_of_neg hn] at this
  linarith only [this]

/-- **The argument in any mode**, for `2^-13 ≤ |x|` and `-1 < x`. -/
theorem argM_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (ht : 1 / 2 ^ 13 ≤ |F32.val x|)
    (h1 : -1 < F32.val x) :
    Fin64 (argM m (wordOf x)) ∧ 1 / 2 ^ 13 ≤ val (argM m (wordOf x)) ∧
      val (argM m (wordOf x)) ≤ 2 ^ 130 ∧
      |Real.log (1 + val (argM m (wordOf x))) - (|Real.log (1 + F32.val x)|)| ≤
        3 / 2 ^ 52 * |Real.log (1 + F32.val x)| := by
  obtain ⟨fX, vX⟩ := extM_spec m hx
  obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
  have hw : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := F32.wordOf_toNat x
  unfold argM
  simp only [hw, ExecFloat.Binary.ofNatBits_toNatBits, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
  split_ifs with hc
  · have hp := hs0 hc
    rw [abs_of_nonneg hp] at ht
    have hL : 0 ≤ Real.log (1 + F32.val x) := Real.log_nonneg (by linarith only [hp])
    rw [vX, abs_of_nonneg hL, sub_self, abs_zero]
    refine ⟨fX, ht, ?_, by positivity⟩
    have := F32.abs_val_le_max hx
    have h2 : F32.maxR ≤ 2 ^ 130 := by rw [F32.maxR, F32.posMax_eq]; norm_num
    linarith only [this, h2, le_abs_self (F32.val x)]
  · have hn := hs1 (by omega)
    rw [abs_of_nonpos hn] at ht
    have hg := gt_neg_one hx h1
    have hL : Real.log (1 + F32.val x) ≤ 0 := Real.log_nonpos (by linarith only [hg])
      (by linarith only [hn])
    rw [abs_of_nonpos hL]
    have := negArgM_spec m fX (by rw [vX]; linarith only [ht]) (by rw [vX]; linarith only [hg])
    rw [vX] at this
    exact this

end Mathri.Log1p
