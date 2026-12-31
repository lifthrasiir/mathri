/-
The binary64 `erf⁻¹`, `erfc⁻¹` and `√2·erfc⁻¹ (2x)` on the table (`erfR`, `erfcR`, `ndtrR`), on the normal
arguments of the domain: within `3.25·2^-53` relatively, before the product by `√2`.
-/
module

public import Mathri.Special.Erfinv.F64.Row.Ker
import Mathri.Special.Erfinv.F64.Row.Data
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Ovf
import Mathri.Special.Erfinv.F64.Tail
import Mathri.Special.Erfcinv.F64.P2.Gen

@[expose] public section

namespace Mathri.Special.Erfinv.F64.Row

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

set_option exponentiation.threshold 2000

variable {T H : List (BitVec 64)}

/-! ## The arguments of the kernel -/

/-- `erf⁻¹ x`: `u = 1 - |x|`. -/
noncomputable def erfR (nf : Bool) (T H : List (BitVec 64)) (x : Binary64) : Binary64 :=
  kerF nf T H (f64w wOne64 - d64 (absW x).toNat) x

/-- The smaller of `x` and `2 - x`. -/
def side (x : Binary64) : Binary64 :=
  if (bits64 x).toNat < 0x3ff0000000000000 then x else f64w 0x4000000000000000 - x

/-- `erfc⁻¹ x`. -/
noncomputable def erfcR (nf : Bool) (T H : List (BitVec 64)) (x : Binary64) : Binary64 :=
  kerF nf T H (side x) (f64w wOne64 - x)

/-- `-erfc⁻¹ X`, `X = 2x`. -/
noncomputable def ndtrR (nf : Bool) (T H : List (BitVec 64)) (X : Binary64) : Binary64 :=
  kerF nf T H (side X) (X - f64w wOne64)

/-! ## Their values -/

private theorem one_val : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩
private theorem two_val : Fin64 (f64w 0x4000000000000000) ∧ val (f64w 0x4000000000000000) = 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩
private theorem big : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num

private theorem half_grid : OnGrid (1 / 2 : ℝ) := ⟨1, -1, by norm_num, by norm_num, by norm_num⟩

/-- A difference from `1/2` on stays there. -/
private theorem sub_half {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : 1 / 2 ≤ val a - val b)
    (h4 : val a - val b ≤ 4) : Fin64 (a - b) ∧ 1 / 2 ≤ val (a - b) := by
  have f := sub_fin fa fb (by rw [abs_of_pos (by linarith only [h])]; exact h4.trans big)
  refine ⟨f, ?_⟩
  rw [sub_val f, ← roundAt_of_onGrid half_grid]
  exact Model.roundAt_mono fmt h

/-- A binary64 from `1/2` on is an integer or `2^-53` away from it. -/
private theorem gap {x : ℝ} (g : OnGrid x) (h : 1 / 2 ≤ |x|) (k : ℤ) (hk : (k : ℝ) - x ≠ 0) :
    1 / 2 ^ 53 ≤ |(k : ℝ) - x| := by
  obtain ⟨n, hn⟩ := exists_int_of_le g (-1) (by norm_num; linarith only [h])
  have e : (k : ℝ) - x = ((k * 2 ^ 53 - n : ℤ) : ℝ) * (1 / 2 ^ 53) := by rw [hn]; push_cast; norm_num; ring
  rw [e] at hk ⊢
  have h1 : (k * 2 ^ 53 - n : ℤ) ≠ 0 := by rintro h; rw [h] at hk; simp at hk
  have h2 : (1 : ℝ) ≤ |((k * 2 ^ 53 - n : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h1
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 53)]
  exact le_mul_of_one_le_left (by positivity) h2

private theorem min_le : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 53 := by
  rw [show (1 : ℝ) / 2 ^ 53 = 2 ^ (-53 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `1 - x` is exact from `1/2` to `2`. -/
private theorem one_sub_grid {x : ℝ} (g : OnGrid x) (h : 1 / 2 ≤ x) (h2 : x < 2) : OnGrid (1 - x) := by
  obtain ⟨n, hn⟩ := exists_int_of_le g (-1) (by rw [abs_of_pos (by linarith only [h])]; norm_num; linarith only [h])
  have e : 1 - x = ((2 ^ 53 - n : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by rw [hn]; push_cast; norm_num; ring
  refine ⟨2 ^ 53 - n, -53, e, ?_, by norm_num⟩
  have h3 : |((2 ^ 53 - n : ℤ) : ℝ)| < 2 ^ 53 := by
    have e' : ((2 ^ 53 - n : ℤ) : ℝ) = (1 - x) * 2 ^ 53 := by rw [e]; push_cast; norm_num; ring
    rw [e', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 53)]
    have : |1 - x| < 1 := abs_lt.2 ⟨by linarith only [h2], by linarith only [h]⟩
    linarith only [this]
  rw [← Int.cast_abs] at h3
  exact_mod_cast h3

/-- `|val|` of the word of `|x|`. -/
private theorem abs_val {x : Binary64} (fx : Fin64 x) (h : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (d64 (absW x).toNat) ∧ val (d64 (absW x).toNat) = |val x| := by
  obtain ⟨fa, -, va, vx⟩ := sp64_abs fx h
  exact ⟨fa, by rw [va, vx]⟩

/-! ## `erf⁻¹` -/

theorem erfR_spec (hT : Rows T H) (nf : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 130 ≤ |val x|)
    (h1 : |val x| < 1) :
    Fin64 (erfR nf T H x) ∧ |val (erfR nf T H x) - erfInv (val x)| ≤ 13 / 4 * u * |erfInv (val x)| := by
  obtain ⟨fo, vo⟩ := one_val
  have hw : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra k
    have := (word_cmp fx (c := 2 ^ 52) le_rfl).1 (by omega)
    rw [show wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) by unfold wordAbs; norm_num] at this
    have e : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 130 := by
      rw [show (1 : ℝ) / 2 ^ 130 = 2 ^ (-130 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact absurd (this.trans_le (e.trans h0)) (lt_irrefl _)
  obtain ⟨fa, va⟩ := abs_val fx hw
  unfold erfR
  rcases le_or_gt |val x| (1 / 2) with h | h
  · obtain ⟨fd, hd⟩ := sub_half fo fa (by rw [vo, va]; linarith only [h]) (by
      rw [vo, va]; linarith only [abs_nonneg (val x)])
    obtain ⟨f, e⟩ := ker_cen hT nf fd hd fx h (.inr h0)
    exact ⟨f, e.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (abs_nonneg _))⟩
  · obtain ⟨fd, vd⟩ := Erfcinv.F64.P2.Gen.sub_ok (w := wOne64) (k := 1) (by decide +kernel) fa
      (by rw [va]; exact h.le) (by rw [va, abs_of_pos (by push_cast; linarith only [h1])]; push_cast; linarith only [h])
    push_cast at vd
    rw [va] at vd
    have hz : val x ≠ 0 := abs_pos.1 (by linarith only [h])
    have hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 - |val x| := by
      have g := gap (onGrid_val fa) (by rw [va, abs_abs]; exact h.le) 1 (by rw [va]; push_cast; linarith only [h1])
      rw [va] at g; push_cast at g
      rw [abs_of_pos (by linarith only [h1])] at g
      exact min_le.trans g
    obtain ⟨f, e⟩ := ker_tail hT nf fd (by rw [vd]; exact hlo) (by rw [vd]; linarith only [h]) fx hz
    rw [vd, show erfcInv (1 - |val x|) = erfInv |val x| by unfold erfcInv; rw [sub_sub_cancel]] at e
    have hs : (if val x < 0 then (-1 : ℝ) else 1) * erfInv |val x| = erfInv (val x) := by
      split_ifs with k
      · rw [abs_of_neg k, erfInv_neg h1]; ring
      · rw [abs_of_nonneg (not_lt.1 k), one_mul]
    have hp : 0 ≤ erfInv |val x| := (mul_nonneg (by norm_num) (abs_nonneg _)).trans
      (mul_le_erfInv (abs_nonneg _) h1)
    rw [hs] at e
    refine ⟨f, e.trans (le_of_eq ?_)⟩
    rw [← hs, abs_mul, abs_of_nonneg hp]; split_ifs <;> simp

/-! ## `erfc⁻¹` -/

/-- From `z` near `σ·(1 - v)` and the smaller tail. -/
private theorem cker (hT : Rows T H) (nf : Bool) {v z : Binary64} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (fv : Fin64 v)
    (h0 : 2 ^ (-1022 : ℤ) ≤ val v) (h2 : val v < 2) (fz : Fin64 z) (hz : 1 / 2 ≤ val v → val z = σ * (1 - val v))
    (hz' : val v < 1 / 2 → 0 < σ * val z) :
    Fin64 (kerF nf T H (side v) z) ∧
      |val (kerF nf T H (side v) z) - σ * erfcInv (val v)| ≤ 13 / 4 * u * |erfcInv (val v)| := by
  have hp : 0 < val v := lt_of_lt_of_le (two_zpow_pos _) h0
  obtain ⟨ft, vt⟩ := two_val
  have hw := word_lt fv hp (c := 0x3ff0000000000000) (v := 1) (by norm_num) (by unfold wordAbs; norm_num)
  have pos : ∀ w : ℝ, 0 < w → w < 1 / 2 → 0 ≤ erfcInv w := fun w h h' => by
    unfold erfcInv
    exact (mul_nonneg (by norm_num) (by linarith only [h'])).trans
      (mul_le_erfInv (y := 1 - w) (by linarith only [h']) (by linarith only [h]))
  rcases lt_or_ge (val v) (1 / 2) with h | h
  · have hs : side v = v := by unfold side; rw [ite_eq_left (hw.2 (by linarith only [h]))]
    have k := hz' h
    have hz0 : val z ≠ 0 := by rintro e; rw [e, mul_zero] at k; exact lt_irrefl _ k
    have hsg : (if val z < 0 then (-1 : ℝ) else 1) = σ := by
      rcases hσ with rfl | rfl
      · rw [ite_eq_right (by linarith only [k])]
      · rw [ite_eq_left (by linarith only [k])]
    obtain ⟨f, e⟩ := ker_tail hT nf fv h0 h fz hz0
    rw [hs, abs_of_nonneg (pos _ hp h)]
    rw [hsg] at e
    exact ⟨f, e⟩
  have hz := hz h
  rcases le_or_gt (val v) (3 / 2) with h3 | h3
  · have hc : Fin64 (side v) ∧ 1 / 2 ≤ val (side v) := by
      unfold side; split_ifs with k
      · exact ⟨fv, h⟩
      · exact sub_half ft fv (by rw [vt]; linarith only [h3]) (by rw [vt]; linarith only [h])
    have hz1 : |val z| ≤ 1 / 2 := by
      rw [hz, abs_le]; rcases hσ with rfl | rfl <;> constructor <;> linarith only [h, h3]
    have hz0 : val z = 0 ∨ 1 / 2 ^ 130 ≤ |val z| := by
      by_cases k : 1 - val v = 0
      · left; rw [hz, k, mul_zero]
      · right
        have g := gap (onGrid_val fv) (by rwa [abs_of_pos hp]) 1 (by push_cast; exact k)
        push_cast at g
        rw [hz, abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul]
        exact le_trans (by norm_num) g
    obtain ⟨f, e⟩ := ker_cen hT nf hc.1 hc.2 fz hz1 hz0
    have he : erfInv (val z) = σ * erfcInv (val v) := by
      rw [hz]; unfold erfcInv
      rcases hσ with rfl | rfl
      · rw [one_mul, one_mul]
      · rw [neg_one_mul, erfInv_neg (abs_lt.2 ⟨by linarith only [h3], by linarith only [h]⟩), neg_one_mul]
    rw [he] at e
    refine ⟨f, e.trans ?_⟩
    rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (abs_nonneg _)
  · obtain ⟨fs, vs⟩ := Erfcinv.F64.P2.Gen.sub_ok (w := 0x4000000000000000) (k := 2) (by decide +kernel) fv h
      (by rw [abs_of_pos (by push_cast; linarith only [h2])]; push_cast; linarith only [h3])
    push_cast at vs
    have hs : side v = f64w 0x4000000000000000 - v := by
      unfold side; rw [ite_eq_right (fun k => by linarith only [hw.1 k, h3])]
    have hz0 : val z ≠ 0 := by
      rw [hz]; rcases hσ with rfl | rfl <;> intro k <;> linarith only [k, h3]
    have hsg : (if val z < 0 then (-1 : ℝ) else 1) = -σ := by
      rw [hz]
      rcases hσ with rfl | rfl
      · rw [ite_eq_left (by linarith only [h3])]
      · rw [ite_eq_right (by linarith only [h3]), neg_neg]
    have hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 - val v := by
      have g := gap (onGrid_val fv) (by rwa [abs_of_pos hp]) 2 (by push_cast; linarith only [h2])
      push_cast at g
      rw [abs_of_pos (by linarith only [h2])] at g
      exact min_le.trans g
    obtain ⟨f, e⟩ := ker_tail hT nf (hs ▸ fs) (by rw [hs, vs]; exact hlo) (by rw [hs, vs]; linarith only [h3]) fz hz0
    have hv : val (side v) = 2 - val v := by rw [hs, vs]
    have h5 := erfcInv_two_sub hp h2
    have hq := pos (2 - val v) (by linarith only [h2]) (by linarith only [h3])
    rw [hsg, hv, h5, neg_mul_neg] at e
    refine ⟨f, e.trans (le_of_eq ?_)⟩
    rw [h5] at hq
    rw [abs_of_nonpos (by linarith only [hq])]

theorem erfcR_spec (hT : Rows T H) (nf : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 2 ^ (-1022 : ℤ) ≤ val x)
    (h2 : val x < 2) :
    Fin64 (erfcR nf T H x) ∧ |val (erfcR nf T H x) - erfcInv (val x)| ≤ 13 / 4 * u * |erfcInv (val x)| := by
  obtain ⟨fo, vo⟩ := one_val
  have hp : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) h0
  have fz : Fin64 (f64w wOne64 - x) := sub_fin fo fx (by
    rw [vo, abs_le]; constructor <;> linarith only [hp, h2, big])
  have := cker hT nf (z := f64w wOne64 - x) (σ := 1) (.inl rfl) fx h0 h2 fz (fun h => by
    rw [one_mul, sub_exact fz (by rw [vo]; exact one_sub_grid (onGrid_val fx) h h2), vo]) (fun h => by
    rw [one_mul]
    exact lt_of_lt_of_le (by norm_num) (sub_half fo fx (by rw [vo]; linarith only [h]) (by rw [vo]; linarith only [hp])).2)
  rwa [one_mul] at this

theorem ndtrR_spec (hT : Rows T H) (nf : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 2 ^ (-1022 : ℤ) ≤ val x)
    (h2 : val x < 2) :
    Fin64 (ndtrR nf T H x) ∧ |val (ndtrR nf T H x) - -erfcInv (val x)| ≤ 13 / 4 * u * |erfcInv (val x)| := by
  obtain ⟨fo, vo⟩ := one_val
  have hp : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) h0
  have fz : Fin64 (x - f64w wOne64) := sub_fin fx fo (by
    rw [vo, abs_le]; constructor <;> linarith only [hp, h2, big])
  have := cker hT nf (z := x - f64w wOne64) (σ := -1) (.inr rfl) fx h0 h2 fz (fun h => by
    have g := onGrid_neg (one_sub_grid (onGrid_val fx) h h2)
    rw [neg_sub] at g
    rw [sub_exact fz (by rw [vo]; exact g), vo]; ring) (fun h => by
    have : val (x - f64w wOne64) ≤ -(1 / 2) := by
      rw [sub_val fz, vo, ← roundAt_of_onGrid (onGrid_neg half_grid)]
      exact Model.roundAt_mono fmt (by linarith only [h])
    linarith only [this])
  rwa [neg_one_mul] at this

end Mathri.Special.Erfinv.F64.Row
