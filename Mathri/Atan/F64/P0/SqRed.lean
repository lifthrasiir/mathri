/-
The reductions of the binary64 `asin_p0` and `acos_p0` on binary64 values, shared by both:

* below `1/2`, `w = RN(a²)` in `[0, 1/4]` and `zh = RN(√w)` in `[0, 1]` (`sq_wA`);
* from `1/2` up, `w = (1 - a)·(1/2)` exactly, at least `2^-54` (`sq_wB`), then `zh = RN(√w)` in
  `[0, 1/2]` and `q = RN(1/w)` with the tail's bounds (`sq_zhq`);
* the words `1/2`, `±2` and `0`, products by `±2` (`sq_mul2`), the last rounding (`sq_final`).
-/
module

public import Mathri.Atan.F64.P0.SqCore
public import Mathri.Atan.F64.P0.SqTail
public import Mathri.Atan.F64.SpecWord
import Mathri.F64.Sqrt
import Mathri.F64.Split
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Sinh Mathri.NoFma

set_option exponentiation.threshold 2000

theorem sq_half : Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2 := by
  have := of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

theorem sq_two : Fin64 (d64 wTwo64) ∧ val (d64 wTwo64) = 2 := by
  have := of_decodes (w := wTwo64) (q := 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

theorem sq_mtwo : Fin64 (d64 wMTwo64) ∧ val (d64 wMTwo64) = -2 := by
  have := of_decodes (w := wMTwo64) (q := -2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

theorem sq_onGrid_q (n : ℤ) (k : ℕ) (hn : |n| < 2 ^ 53) (hk : k ≤ 1074) :
    OnGrid ((n : ℝ) / 2 ^ k) := by
  have := onGrid_of_int n (-(k : ℤ)) hn (by omega)
  rwa [zpow_neg, zpow_natCast, ← div_eq_mul_inv] at this

/-- A product by `±2`, `|c| = 2`, is exact. -/
theorem sq_mul2 {z c : Binary64} (fz : Fin64 z) (fc : Fin64 c) (hz : |val z| ≤ 1)
    (hc : val c = 2 ∨ val c = -2) : Fin64 (z * c) ∧ val (z * c) = val z * val c := by
  have hb : |val z * val c| ≤ 2 := by
    rw [abs_mul]; rcases hc with h | h <;> rw [h] <;> norm_num <;> linarith only [hz]
  obtain ⟨f, e⟩ := mul_ok fz fc (hb.trans (by norm_num))
  refine ⟨f, ?_⟩
  rw [e]
  apply roundAt_of_onGrid
  rcases hc with h | h <;> rw [h]
  · rw [mul_comm]; exact onGrid_two_mul (onGrid_val fz)
  · rw [show val z * -2 = -(2 * val z) by ring]; exact onGrid_neg (onGrid_two_mul (onGrid_val fz))

/-- **Below `1/2`**: `w = RN(a²)` and `zh = RN(√w)`. -/
theorem sq_wA {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) (h1 : val a < 1 / 2) :
    Fin64 (a * a) ∧ 0 ≤ val (a * a) ∧ val (a * a) ≤ 1 / 4 ∧
      |val (a * a) - val a * val a| ≤ 1 / 9007199254740992 * |val a * val a| + 1 / 2 ^ 200 ∧
      Fin64 (ExecFloat.Binary.sqrt (a * a)) ∧ |val (ExecFloat.Binary.sqrt (a * a))| ≤ 1 := by
  have ha : |val a| ≤ 1 / 2 := by rw [abs_of_nonneg h0]; exact h1.le
  obtain ⟨f, e⟩ := mul_ok fa fa ((pm ha ha).trans (by norm_num))
  have hw0 : 0 ≤ val (a * a) := by rw [e]; exact rn_ge onGrid_zero (mul_self_nonneg _)
  have hw1 : val (a * a) ≤ 1 / 4 := by
    have g : OnGrid (1 / 4) := by
      have := onGrid_pow 2 (by norm_num); norm_num at this ⊢; exact this
    rw [e]; exact rn_le g (by nlinarith only [h0, h1])
  refine ⟨f, hw0, hw1, by rw [e]; exact weaken_η (roundAt_err _), sqrt_fin f hw0, ?_⟩
  rw [sqrt_val f hw0]
  have hs : √(val (a * a)) ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [hw1])
  rw [abs_of_nonneg (rn_ge onGrid_zero (Real.sqrt_nonneg _))]
  exact rn_le onGrid_one hs

/-- **From `1/2` up**: `w = (1 - a)/2` exactly. -/
theorem sq_wB {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    Fin64 ((d64 wOne64 - a) * d64 wHalf64) ∧
      val ((d64 wOne64 - a) * d64 wHalf64) = (1 - val a) / 2 ∧ 1 / 2 ^ 54 ≤ (1 - val a) / 2 := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨fh, vh⟩ := sq_half
  obtain ⟨fs, es⟩ := sub_sterb f1 fa (by rw [v1]; linarith only [h0]) (by rw [v1]; linarith only [h1])
    (by rw [v1]; norm_num)
  rw [v1] at es
  -- `a` is a multiple of `2^-53` below `1`
  have ma := isMul_half (onGrid_val fa) (by rw [abs_of_pos (by linarith only [h0])]; exact h0)
  have m1 : IsMul (-53) (1 - val a) := (IsMul.one (by norm_num)).sub ma
  have hd : 1 / 2 ^ 53 ≤ 1 - val a := by
    obtain ⟨n, hn⟩ := m1
    have hp : (0 : ℝ) < 2 ^ (-53 : ℤ) := zpow_pos (by norm_num) _
    have e53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    rw [hn, e53]
    have : (0 : ℝ) < n := by
      have := sub_pos.2 h1
      rw [hn] at this
      exact pos_of_mul_pos_left this hp.le
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by exact_mod_cast this)
    nlinarith only [this]
  have hb : |val (d64 wOne64 - a) * val (d64 wHalf64)| ≤ 1 := by
    rw [es, vh, abs_of_nonneg (by linarith only [h1])]; linarith only [h0]
  obtain ⟨f, e⟩ := mul_ok fs fh (hb.trans (by norm_num))
  refine ⟨f, ?_, by linarith only [hd]⟩
  rw [e, es, vh]
  have hg : OnGrid ((1 - val a) * (1 / 2)) := by
    obtain ⟨n, hn⟩ := m1
    refine onGrid_isMul (K := -54) (by norm_num) ⟨n, ?_⟩ (B := 1 / 4) ?_ (by norm_num)
    · rw [hn, show (2 : ℝ) ^ (-54 : ℤ) = 2 ^ (-53 : ℤ) * (1 / 2) by norm_num]; ring
    · rw [abs_of_nonneg (by linarith only [h1])]; linarith only [h0]
  rw [roundAt_of_onGrid hg]; ring

/-- **From `1/2` up**: `zh = RN(√w)` and `q = RN(1/w)`, with the tail's bounds. -/
theorem sq_zhq {w : Binary64} (fw : Fin64 w) (h0 : 1 / 2 ^ 54 ≤ val w) (h1 : val w ≤ 1 / 4) :
    Fin64 (ExecFloat.Binary.sqrt w) ∧ Fin64 (d64 wOne64 / w) ∧
      0 ≤ val (ExecFloat.Binary.sqrt w) ∧ val (ExecFloat.Binary.sqrt w) ≤ 1 / 2 ∧
      |val (ExecFloat.Binary.sqrt w) - √(val w)| ≤ 1 / 9007199254740992 * √(val w) + 1 / 2 ^ 200 ∧
      |val (d64 wOne64 / w) - 1 / val w| ≤ 1 / 9007199254740992 * |1 / val w| + 1 / 2 ^ 200 ∧
      |val (d64 wOne64 / w)| ≤ 2 ^ 60 ∧
      |val (ExecFloat.Binary.sqrt w) * val (d64 wOne64 / w)| ≤ 2 ^ 30 ∧
      |(val w - val (ExecFloat.Binary.sqrt w) * val (ExecFloat.Binary.sqrt w)) *
        (val (ExecFloat.Binary.sqrt w) * val (d64 wOne64 / w))| ≤ 1 / 2 ^ 50 := by
  have hw0 : 0 ≤ val w := by linarith only [h0]
  have hwp : 0 < val w := by linarith only [h0]
  obtain ⟨f1, v1⟩ := wOne64_spec
  have fz := sqrt_fin fw hw0
  have vz := sqrt_val fw hw0
  have ez : |val (ExecFloat.Binary.sqrt w) - √(val w)| ≤
      1 / 9007199254740992 * √(val w) + 1 / 2 ^ 200 := by
    have := weaken_η (roundAt_err (√(val w)))
    rwa [abs_of_nonneg (Real.sqrt_nonneg _), ← vz] at this
  have hz0 : 0 ≤ val (ExecFloat.Binary.sqrt w) := by
    rw [vz]; exact rn_ge onGrid_zero (Real.sqrt_nonneg _)
  have hz1 : val (ExecFloat.Binary.sqrt w) ≤ 1 / 2 := by
    rw [vz]
    have g : OnGrid (1 / 2) := by
      have := onGrid_pow 1 (by norm_num); norm_num at this ⊢; exact this
    refine rn_le g ?_
    rw [show (1 : ℝ) / 2 = √(1 / 4) by
      rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h1
  have hq : |val (d64 wOne64) / val w| ≤ 2 ^ 54 := by
    rw [v1, abs_of_pos (by positivity), div_le_iff₀ hwp]
    linarith only [h0]
  obtain ⟨fq, vq⟩ := div_ok f1 fw hwp.ne' (hq.trans (by norm_num))
  rw [v1] at vq hq
  have eq : |val (d64 wOne64 / w) - 1 / val w| ≤
      1 / 9007199254740992 * |1 / val w| + 1 / 2 ^ 200 := by
    rw [vq]; exact weaken_η (roundAt_err _)
  have hq1 : |val (d64 wOne64 / w)| ≤ 2 ^ 60 := by
    have := abs_le_of_sub eq
    have h2 : 1 / 9007199254740992 * |1 / val w| ≤ 1 / 9007199254740992 * 2 ^ 54 :=
      mul_le_mul_of_nonneg_left hq (by norm_num)
    linarith only [this, hq, h2]
  obtain ⟨b1, b2⟩ := sqB_bounds h0 h1 hz0 hz1 ez eq
  exact ⟨fz, fq, hz0, hz1, ez, eq, hq1, b1, b2⟩

/-- **The last rounding**: within half an ulp before it, within an ulp after. -/
theorem sq_final {y : Binary64} {v f B : ℝ} (hv : val y = Model.roundAt fmt v) (h : |v - f| ≤ B)
    (hB : B ≤ ulp f / 2) : |val y - f| ≤ ulp f := by
  rw [hv]; exact faithful (h.trans hB)

end Mathri.Atan
