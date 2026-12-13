/-
Ziv's test of the binary64 `asinh_cr`'s fast path on binary64 numbers (`asZiv_spec`): when the two
ends are the same binary64, it is `RN(ℓ)`. See `Mathri.Asinh.F64.CR.FastZiv`.
-/
module

public import Mathri.Asinh.F64.CR.FastZiv
import Mathri.Log2.F64.CR.Spec

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- **Ziv's test**: for a normal `X > 0` and `c` with `log X + c` within `2^-68·ℓ` of
`ℓ ∈ [2^-28, 750]` and `|c| ≤ 2^-20·ℓ`, if the two ends agree, they are `RN(ℓ)`. -/
theorem asZiv_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ ℓ) (hℓ1 : ℓ ≤ 750)
    (hc1 : |val c| ≤ ℓ / 2 ^ 20) (hc2 : |Real.log (val X) + val c - ℓ| ≤ ℓ / 2 ^ 68)
    (heq : (asZiv W X c).1 = (asZiv W X c).2) :
    Fin64 (asZiv W X c).1 ∧ val (asZiv W X c).1 = Model.roundAt fmt ℓ := by
  obtain ⟨g1, g2, k1, k2, k3⟩ := lnKer_spec hI fX hlo
  have hy1 := abs_logb2_normal fX hlo
  obtain ⟨fH, -⟩ := lnw64_spec
  obtain ⟨fE, vE⟩ := e63_spec
  have hη := η_tiny
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  set y := Real.logb 2 (val X) with hyd
  have hlog : Real.log (val X) = y * Real.log 2 := Mathri.Real.log_eq_logb2 _
  rw [hlog] at hc2
  -- `ℓ' = y·log 2` against `ℓ`
  have hll : |y * Real.log 2 - ℓ| ≤ ℓ / 2 ^ 19 := by
    have := abs_sub (y * Real.log 2 + val c - ℓ) (val c)
    rw [show y * Real.log 2 + val c - ℓ - val c = y * Real.log 2 - ℓ by ring] at this
    have : ℓ / 2 ^ 68 + ℓ / 2 ^ 20 ≤ ℓ / 2 ^ 19 := by
      have := hℓ0.le; ring_nf; nlinarith only [this]
    linarith only [‹|y * Real.log 2 - ℓ| ≤ _›, hc2, hc1, this]
  obtain ⟨l1, l2⟩ := abs_le.1 hll
  have hyl : 0 < y * Real.log 2 := by
    have : ℓ / 2 ^ 19 < ℓ := by have := hℓ0; linarith only [this, (by positivity : 0 < ℓ / 2 ^ 19),
      (show ℓ / 2 ^ 19 * 2 ^ 19 = ℓ by field_simp)]
    linarith only [l1, this]
  have hy0 : 0 < y := pos_of_mul_pos_left hyl Mathri.Real.log2_pos.le
  have hy : 1 / 2 ^ 54 ≤ |y| := by
    rcases k3 with h | h
    · exact absurd h hy0.ne'
    · exact h
  obtain ⟨f1, f2, s1, s2, s3⟩ := lnTail g1 k1 k2 hy hy1
  rw [abs_of_pos hyl] at s1 s2 s3
  set h := (l64Ker W X (d64 w1024)).1 with hh
  set l := (l64Ker W X (d64 w1024)).2 with hl
  set rh := val (lnHead h).1
  set A := val l * val (d64 wLnH)
  set t := val (lnHead h).2
  set ℓ' := y * Real.log 2 with hℓ'
  have hℓ'1 : ℓ' ≤ ℓ + ℓ / 2 ^ 19 := by linarith only [l2]
  -- crude bounds for finiteness
  have brh : |rh| ≤ 800 := by
    have h1 := abs_add_le (rh + A + t - ℓ') (-(A + t) + ℓ')
    rw [show rh + A + t - ℓ' + (-(A + t) + ℓ') = rh by ring] at h1
    have h2 := abs_add_le (-(A + t)) ℓ'
    have h3 := abs_add_le A t
    rw [abs_neg, abs_of_pos hyl] at h2
    linarith only [h1, h2, h3, s1, s2, s3, hℓ1, hℓ'1, hyl, hℓ0]
  have bt : |t| ≤ 1 := by linarith only [s3, hℓ1, hℓ'1, hℓ0]
  have bA : |A| ≤ 1 := by linarith only [s2, hℓ1, hℓ'1, hℓ0]
  have bc : |val c| ≤ 1 := by linarith only [hc1, hℓ1, hℓ0]
  -- `m = RN(t + c)`
  have fm : Fin64 ((lnHead h).2 + c) := add_fin f2 fc (big1023 (by
    have := abs_add_le t (val c); linarith only [this, bt, bc]))
  have em := roundAt_err (t + val c)
  rw [← add_val fm, hu] at em
  set m := val ((lnHead h).2 + c) with hmd
  have bm0 : |m - (t + val c)| ≤ ℓ / 2 ^ 72 := by
    have k := abs_add_le t (val c)
    have : 1 / 2 ^ 53 * |t + val c| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 50 * ℓ' + ℓ / 2 ^ 20) :=
      mul_le_mul_of_nonneg_left (by linarith only [k, s3, hc1]) (by norm_num)
    have hη' : η ≤ 1 / 2 ^ 900 * ℓ := by
      have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / 2 ^ 28) := by norm_num
      nlinarith only [this, hη, hℓ]
    linarith only [em, this, hη', hℓ'1, hℓ0]
  have hS : |rh + A + m - ℓ| ≤ 46 / 2 ^ 69 * ℓ := by
    have e : rh + A + m - ℓ = (rh + A + t - ℓ') + (m - (t + val c)) + (ℓ' + val c - ℓ) := by ring
    rw [e]
    have := abs_add_three (rh + A + t - ℓ') (m - (t + val c)) (ℓ' + val c - ℓ)
    have k : 43 / 2 ^ 69 * ℓ' ≤ 43 / 2 ^ 69 * (ℓ + ℓ / 2 ^ 19) :=
      mul_le_mul_of_nonneg_left hℓ'1 (by norm_num)
    linarith only [this, s1, bm0, hc2, k, hℓ0]
  have hA : |A| ≤ 102 / 100 / 2 ^ 12 * ℓ := by
    have k : 101 / 100 / 2 ^ 12 * ℓ' ≤ 101 / 100 / 2 ^ 12 * (ℓ + ℓ / 2 ^ 19) :=
      mul_le_mul_of_nonneg_left hℓ'1 (by norm_num)
    linarith only [s2, k, hℓ0]
  have ht : |m| ≤ 1 / 2 ^ 19 * ℓ := by
    have k1 := abs_sub_abs_le_abs_sub m (t + val c)
    have k2 := abs_add_le t (val c)
    have k : 1 / 2 ^ 50 * ℓ' ≤ 1 / 2 ^ 50 * (ℓ + ℓ / 2 ^ 19) :=
      mul_le_mul_of_nonneg_left hℓ'1 (by norm_num)
    linarith only [k1, k2, bm0, s3, hc1, k, hℓ0]
  have bm : |m| ≤ 1 := by linarith only [ht, hℓ1, hℓ0]
  -- `e`, the two ends
  have fe : Fin64 ((lnHead h).1 * d64 wE63) := mul_fin f1 fE (big1023 (by
    rw [vE, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 63)]; linarith only [brh]))
  have ee := roundAt_err (rh * (1 / 2 ^ 63))
  rw [← vE, ← mul_val fe, vE, hu] at ee
  set e := val ((lnHead h).1 * d64 wE63)
  have be : |e| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub e (rh * (1 / 2 ^ 63))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 63)] at this ee
    linarith only [this, ee, brh, hη]
  have fm1 : Fin64 ((lnHead h).2 + c - (lnHead h).1 * d64 wE63) := sub_fin fm fe (big1023 (by
    have := abs_sub m e; linarith only [this, bm, be]))
  have fm2 : Fin64 ((lnHead h).2 + c + (lnHead h).1 * d64 wE63) := add_fin fm fe (big1023 (by
    have := abs_add_le m e; linarith only [this, bm, be]))
  have em1 := roundAt_err (m - e)
  have em2 := roundAt_err (m + e)
  rw [← sub_val fm1, hu] at em1
  rw [← add_val fm2, hu] at em2
  set m1 := val ((lnHead h).2 + c - (lnHead h).1 * d64 wE63)
  set m2 := val ((lnHead h).2 + c + (lnHead h).1 * d64 wE63)
  have bm1 : |m1| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub m1 (m - e); have := abs_sub m e
    linarith only [‹|m1| - |m - e| ≤ _›, this, em1, bm, be, hη]
  have bm2 : |m2| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub m2 (m + e); have := abs_add_le m e
    linarith only [‹|m2| - |m + e| ≤ _›, this, em2, bm, be, hη]
  have fd1 : Fin64 (ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + c - (lnHead h).1 * d64 wE63)) :=
    fma_fin g2 fH fm1 (big1023 (by have := abs_add_le A m1; linarith only [this, bA, bm1]))
  have fd2 : Fin64 (ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + c + (lnHead h).1 * d64 wE63)) :=
    fma_fin g2 fH fm2 (big1023 (by have := abs_add_le A m2; linarith only [this, bA, bm2]))
  have ed1 := roundAt_err (A + m1)
  have ed2 := roundAt_err (A + m2)
  rw [← fma_val fd1, hu] at ed1
  rw [← fma_val fd2, hu] at ed2
  set d1 := val (ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + c - (lnHead h).1 * d64 wE63))
  set d2 := val (ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + c + (lnHead h).1 * d64 wE63))
  have bd1 : |d1| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub d1 (A + m1); have := abs_add_le A m1
    linarith only [‹|d1| - |A + m1| ≤ _›, this, ed1, bA, bm1, hη]
  have bd2 : |d2| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub d2 (A + m2); have := abs_add_le A m2
    linarith only [‹|d2| - |A + m2| ≤ _›, this, ed2, bA, bm2, hη]
  have k1 : Fin64 ((lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH)
      ((lnHead h).2 + c - (lnHead h).1 * d64 wE63)) := add_fin f1 fd1 (big1023 (by
    have := abs_add_le rh d1; linarith only [this, brh, bd1]))
  have k2 : Fin64 ((lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH)
      ((lnHead h).2 + c + (lnHead h).1 * d64 wE63)) := add_fin f1 fd2 (big1023 (by
    have := abs_add_le rh d2; linarith only [this, brh, bd2]))
  obtain ⟨c1, c2⟩ := as_ziv_real hS hA ht (le_trans (by norm_num) hℓ) ee em1 ed1 em2 ed2 hη
  have v1 := add_val k1
  have v2 := add_val k2
  have heq' : (lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + c - (lnHead h).1 * d64 wE63) =
      (lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + c + (lnHead h).1 * d64 wE63) := heq
  show Fin64 ((lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH)
      ((lnHead h).2 + c - (lnHead h).1 * d64 wE63)) ∧ _
  refine ⟨k1, ?_⟩
  have r1 := Model.roundAt_mono fmt c1
  have r2 := Model.roundAt_mono fmt c2
  rw [← v1] at r1; rw [← v2, ← heq'] at r2
  exact le_antisymm r1 r2

end Mathri.Asinh
