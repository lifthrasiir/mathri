/-
Ziv's test of the binary64 `asinh_cr` (`Mathri.Asinh.asZiv`, and without FMA `asnZiv`) for a
negative target `ℓ ≤ -2^-28` (`asZivNeg_spec`, `asnZivNeg_spec`, `asZivNNeg_spec`): `log X + c`
for `X < 1`, as `log1p_cr` meets it on `-1 < x ≤ -2^-26`. The proofs are those of
`Mathri.Asinh.asZiv_spec` and `asnZiv_spec` with every quantity negated: the bound `e` of the
test is then negative, and the ends `lb`, `ub` swap.
-/
module

public import Mathri.Asinh.F64.CR.NoFma.Ziv
import Mathri.Asinh.F64.CR.FastZivF
import Mathri.Asinh.F64.Kernel
import Mathri.Log2.F64.CR.Spec

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log Mathri.Asinh Mathri.NoFma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **Ziv's test for `ℓ < 0`**: for a normal `X > 0` and `c` with `log X + c` within `2^-68·|ℓ|` of
`ℓ ∈ [-750, -2^-28]` and `|c| ≤ 2^-20·|ℓ|`, if the two ends agree, they are `RN(ℓ)`. -/
theorem asZivNeg_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ -ℓ) (hℓ1 : -ℓ ≤ 750)
    (hc1 : |val c| ≤ -ℓ / 2 ^ 20) (hc2 : |Real.log (val X) + val c - ℓ| ≤ -ℓ / 2 ^ 68)
    (heq : (asZiv W X c).1 = (asZiv W X c).2) :
    Fin64 (asZiv W X c).1 ∧ val (asZiv W X c).1 = Model.roundAt fmt ℓ := by
  obtain ⟨g1, g2, k1, k2, k3⟩ := lnKer_spec hI fX hlo
  have hy1 := abs_logb2_normal fX hlo
  obtain ⟨fH, -⟩ := lnw64_spec
  obtain ⟨fE, vE⟩ := e63_spec
  have hη := η_tiny
  have hu : u = 1 / 2 ^ 53 := by norm_num
  set Q := -ℓ with hQd
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hℓ
  set y := Real.logb 2 (val X) with hyd
  have hlog : Real.log (val X) = y * Real.log 2 := Mathri.Real.log_eq_logb2 _
  rw [hlog] at hc2
  -- `y·log 2` against `ℓ`
  have hll : |y * Real.log 2 - ℓ| ≤ Q / 2 ^ 19 := by
    have := abs_sub (y * Real.log 2 + val c - ℓ) (val c)
    rw [show y * Real.log 2 + val c - ℓ - val c = y * Real.log 2 - ℓ by ring] at this
    have : Q / 2 ^ 68 + Q / 2 ^ 20 ≤ Q / 2 ^ 19 := by
      have := hQ0.le; ring_nf; nlinarith only [this]
    linarith only [‹|y * Real.log 2 - ℓ| ≤ _›, hc2, hc1, this]
  obtain ⟨l1, l2⟩ := abs_le.1 hll
  have hyl : y * Real.log 2 < 0 := by
    have : Q / 2 ^ 19 < Q := by
      have := hQ0; linarith only [this, (by positivity : 0 < Q / 2 ^ 19),
        (show Q / 2 ^ 19 * 2 ^ 19 = Q by field_simp)]
    linarith only [l2, this, hQd]
  have hy0 : y < 0 := by
    by_contra h
    have := mul_nonneg (not_lt.1 h) Mathri.Real.log2_pos.le
    linarith only [this, hyl]
  have hy : 1 / 2 ^ 54 ≤ |y| := by
    rcases k3 with h | h
    · exact absurd h hy0.ne
    · exact h
  obtain ⟨f1, f2, s1, s2, s3⟩ := lnTail g1 k1 k2 hy hy1
  rw [abs_of_neg hyl] at s1 s2 s3
  set h := (l64Ker W X (d64 w1024)).1 with hh
  set l := (l64Ker W X (d64 w1024)).2 with hl
  set rh := val (lnHead h).1
  set A := val l * val (d64 wLnH)
  set t := val (lnHead h).2
  set ℓ' := -(y * Real.log 2) with hℓ'
  have hℓ'1 : ℓ' ≤ Q + Q / 2 ^ 19 := by linarith only [l1, hQd]
  have hℓ'0 : 0 < ℓ' := by linarith only [hyl]
  -- crude bounds for finiteness
  have brh : |rh| ≤ 800 := by
    have h1 := abs_add_le (rh + A + t - y * Real.log 2) (-(A + t) + y * Real.log 2)
    rw [show rh + A + t - y * Real.log 2 + (-(A + t) + y * Real.log 2) = rh by ring] at h1
    have h2 := abs_add_le (-(A + t)) (y * Real.log 2)
    have h3 := abs_add_le A t
    rw [abs_neg, abs_of_neg hyl] at h2
    linarith only [h1, h2, h3, s1, s2, s3, hℓ1, hℓ'1, hℓ'0, hQ0]
  have bt : |t| ≤ 1 := by linarith only [s3, hℓ1, hℓ'1, hQ0]
  have bA : |A| ≤ 1 := by linarith only [s2, hℓ1, hℓ'1, hQ0]
  have bc : |val c| ≤ 1 := by linarith only [hc1, hℓ1, hQ0]
  -- `m = RN(t + c)`
  have fm : Fin64 ((lnHead h).2 + c) := add_fin f2 fc (big1023 (by
    have := abs_add_le t (val c); linarith only [this, bt, bc]))
  have em := roundAt_err (t + val c)
  rw [← add_val fm, hu] at em
  set m := val ((lnHead h).2 + c) with hmd
  have bm0 : |m - (t + val c)| ≤ Q / 2 ^ 72 := by
    have k := abs_add_le t (val c)
    have : 1 / 2 ^ 53 * |t + val c| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 50 * ℓ' + Q / 2 ^ 20) :=
      mul_le_mul_of_nonneg_left (by linarith only [k, s3, hc1]) (by norm_num)
    have hη' : η ≤ 1 / 2 ^ 900 * Q := by
      have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / 2 ^ 28) := by norm_num
      nlinarith only [this, hη, hℓ]
    linarith only [em, this, hη', hℓ'1, hQ0]
  have hS : |rh + A + m - ℓ| ≤ 46 / 2 ^ 69 * Q := by
    have e : rh + A + m - ℓ =
        (rh + A + t - y * Real.log 2) + (m - (t + val c)) + (y * Real.log 2 + val c - ℓ) := by ring
    rw [e]
    have := abs_add_three (rh + A + t - y * Real.log 2) (m - (t + val c)) (y * Real.log 2 + val c - ℓ)
    have k : 43 / 2 ^ 69 * ℓ' ≤ 43 / 2 ^ 69 * (Q + Q / 2 ^ 19) :=
      mul_le_mul_of_nonneg_left hℓ'1 (by norm_num)
    linarith only [this, s1, bm0, hc2, k, hQ0]
  have hA : |A| ≤ 102 / 100 / 2 ^ 12 * Q := by
    have k : 101 / 100 / 2 ^ 12 * ℓ' ≤ 101 / 100 / 2 ^ 12 * (Q + Q / 2 ^ 19) :=
      mul_le_mul_of_nonneg_left hℓ'1 (by norm_num)
    linarith only [s2, k, hQ0]
  have ht : |m| ≤ 1 / 2 ^ 19 * Q := by
    have k1 := abs_sub_abs_le_abs_sub m (t + val c)
    have k2 := abs_add_le t (val c)
    have k : 1 / 2 ^ 50 * ℓ' ≤ 1 / 2 ^ 50 * (Q + Q / 2 ^ 19) :=
      mul_le_mul_of_nonneg_left hℓ'1 (by norm_num)
    linarith only [k1, k2, bm0, s3, hc1, k, hQ0]
  have bm : |m| ≤ 1 := by linarith only [ht, hℓ1, hQ0]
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
  -- the real test on the negated quantities
  have nS : |-rh + -A + -m - Q| ≤ 46 / 2 ^ 69 * Q := by
    rw [show -rh + -A + -m - Q = -(rh + A + m - ℓ) by rw [hQd]; ring, abs_neg]; exact hS
  have nA : |-A| ≤ 102 / 100 / 2 ^ 12 * Q := by rw [abs_neg]; exact hA
  have nt : |-m| ≤ 1 / 2 ^ 19 * Q := by rw [abs_neg]; exact ht
  have ne : |-e - -rh * (1 / 2 ^ 63)| ≤ 1 / 2 ^ 53 * |-rh * (1 / 2 ^ 63)| + η := by
    rw [show -e - -rh * (1 / 2 ^ 63) = -(e - rh * (1 / 2 ^ 63)) by ring, abs_neg,
      show -rh * (1 / 2 ^ 63) = -(rh * (1 / 2 ^ 63)) by ring, abs_neg]; exact ee
  have nm1 : |-m1 - (-m - -e)| ≤ 1 / 2 ^ 53 * |-m - -e| + η := by
    rw [show -m1 - (-m - -e) = -(m1 - (m - e)) by ring, abs_neg,
      show -m - -e = -(m - e) by ring, abs_neg]; exact em1
  have nm2 : |-m2 - (-m + -e)| ≤ 1 / 2 ^ 53 * |-m + -e| + η := by
    rw [show -m2 - (-m + -e) = -(m2 - (m + e)) by ring, abs_neg,
      show -m + -e = -(m + e) by ring, abs_neg]; exact em2
  have nd1 : |-d1 - (-A + -m1)| ≤ 1 / 2 ^ 53 * |-A + -m1| + η := by
    rw [show -d1 - (-A + -m1) = -(d1 - (A + m1)) by ring, abs_neg,
      show -A + -m1 = -(A + m1) by ring, abs_neg]; exact ed1
  have nd2 : |-d2 - (-A + -m2)| ≤ 1 / 2 ^ 53 * |-A + -m2| + η := by
    rw [show -d2 - (-A + -m2) = -(d2 - (A + m2)) by ring, abs_neg,
      show -A + -m2 = -(A + m2) by ring, abs_neg]; exact ed2
  obtain ⟨c1, c2⟩ := as_ziv_real nS nA nt (le_trans (by norm_num) hℓ) ne nm1 nd1 nm2 nd2 hη
  have c1' : ℓ ≤ rh + d1 := by linarith only [c1, hQd]
  have c2' : rh + d2 ≤ ℓ := by linarith only [c2, hQd]
  have v1 := add_val k1
  have v2 := add_val k2
  have heq' : (lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + c - (lnHead h).1 * d64 wE63) =
      (lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH) ((lnHead h).2 + c + (lnHead h).1 * d64 wE63) := heq
  show Fin64 ((lnHead h).1 + ExecFloat.Binary.fma l (d64 wLnH)
      ((lnHead h).2 + c - (lnHead h).1 * d64 wE63)) ∧ _
  refine ⟨k1, ?_⟩
  have r1 := Model.roundAt_mono fmt c1'
  have r2 := Model.roundAt_mono fmt c2'
  rw [← v1] at r1; rw [← v2, ← heq'] at r2
  exact le_antisymm r2 r1

/-! ## Without FMA -/

set_option maxHeartbeats 1000000 in
/-- **Ziv's rounding test with a negative width** `e ≤ 0` that covers the error `δ` of `h + l` and
the roundings of `l ∓ e` (`Mathri.Sinh.ziv_e` with the ends swapped). -/
theorem ziv_e_neg {h l e : Binary64} {y δ : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fe : Fin64 e)
    (hy : |val h + val l - y| ≤ δ) (he0 : val e ≤ 0) (he1 : -1 ≤ val e) (hl : |val l| ≤ 2 ^ 34)
    (hH : |val h| ≤ 2 ^ 41) (hm : δ + (|val l| - val e) / 2 ^ 53 + 1 / 2 ^ 200 ≤ -val e)
    (heq : val (h + (l - e)) = val (h + (l + e))) :
    Fin64 (h + (l - e)) ∧ val (h + (l - e)) = Model.roundAt fmt y := by
  have hu := u_val
  have hη := η_le
  set H := val h with hHd
  set L := val l with hLd
  set ev := val e with hev
  obtain ⟨hyb1, hyb2⟩ := abs_le.1 hy
  have f1 : Fin64 (l - e) := sub_fin fl fe (Mathri.Sinh.le_2_1023' (by
    have := abs_sub L ev; rw [abs_of_nonpos he0] at this; linarith only [this, hl, he1]))
  have f2 : Fin64 (l + e) := add_fin fl fe (Mathri.Sinh.le_2_1023' (by
    have := abs_add_le L ev; rw [abs_of_nonpos he0] at this; linarith only [this, hl, he1]))
  have e1 : |val (l - e) - (L - ev)| ≤ u * |L - ev| + η := by
    rw [sub_val f1]; exact roundAt_err _
  have e2 : |val (l + e) - (L + ev)| ≤ u * |L + ev| + η := by
    rw [add_val f2]; exact roundAt_err _
  rw [hu] at e1 e2
  have a1 := abs_sub L ev
  have a2 := abs_add_le L ev
  rw [abs_of_nonpos he0] at a1 a2
  have b1 : |val (l - e)| ≤ 2 ^ 36 := by
    have := abs_sub_abs_le_abs_sub (val (l - e)) (L - ev)
    linarith only [this, e1, a1, hl, he1, hη]
  have b2 : |val (l + e)| ≤ 2 ^ 36 := by
    have := abs_sub_abs_le_abs_sub (val (l + e)) (L + ev)
    linarith only [this, e2, a2, hl, he1, hη]
  have g1 : Fin64 (h + (l - e)) := add_fin fh f1 (Mathri.Sinh.le_2_1023' (by
    have := abs_add_le H (val (l - e)); linarith only [this, b1, hH]))
  have g2 : Fin64 (h + (l + e)) := add_fin fh f2 (Mathri.Sinh.le_2_1023' (by
    have := abs_add_le H (val (l + e)); linarith only [this, b2, hH]))
  refine ⟨g1, ?_⟩
  obtain ⟨h1b1, h1b2⟩ := abs_le.1 e1
  obtain ⟨h2b1, h2b2⟩ := abs_le.1 e2
  have c1 : y ≤ H + val (l - e) := by
    linarith only [h1b1, a1, hyb1, hm, hη, he0, abs_nonneg (L - ev)]
  have c2 : H + val (l + e) ≤ y := by
    linarith only [h2b2, a2, hyb2, hm, hη, he0, abs_nonneg (L + ev)]
  have m1 := Model.roundAt_mono fmt c1
  have m2 := Model.roundAt_mono fmt c2
  rw [← add_val g1] at m1
  rw [← add_val g2, ← heq] at m2
  exact le_antisymm m2 m1

/-- **The width covers the error**, on real numbers: `rh + d` within `117·2^-69·L` of `L = y·Λ`,
`L + c` within `2^-68·ℓ` of `ℓ`, `m = RN(d + c)` and `e = RN(rh·2^-61)`. -/
private theorem asn_cover_pos {ℓ y Λ L rh d c m e E : ℝ} (hΛ : 6931 / 10000 < Λ) (hy : 0 ≤ y)
    (hL : L = y * Λ) (hℓ : 1 / 2 ^ 28 ≤ ℓ) (hℓ1 : ℓ ≤ 750)
    (hs : |rh + d - L| ≤ (37 / 2 ^ 69 + 1 / 2 ^ 12 / 2 ^ 51 + 1 / 2 ^ 65) * L)
    (hd : |d| ≤ 1 / 2 ^ 12 * y) (hcl : |L + c - ℓ| ≤ ℓ / 2 ^ 68) (hc : |c| ≤ ℓ / 2 ^ 20)
    (hm : |m - (d + c)| ≤ 1 / 2 ^ 53 * |d + c| + E)
    (he : |e - rh * (1 / 2 ^ 61)| ≤ 1 / 2 ^ 53 * |rh * (1 / 2 ^ 61)| + E)
    (hE : E ≤ 1 / 2 ^ 1000) :
    0 ≤ e ∧ e ≤ 1 ∧ |m| ≤ 2 ^ 34 ∧ |rh| ≤ 2 ^ 41 ∧
      |rh + m - ℓ| + (|m| + e) / 2 ^ 53 + 1 / 2 ^ 200 ≤ e := by
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by norm_num) hℓ
  have hyL : 6931 / 10000 * y ≤ L := by rw [hL]; nlinarith only [hΛ, hy]
  clear hL hΛ
  have hEℓ : E ≤ ℓ / 2 ^ 900 := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 28 / 2 ^ 900 := by norm_num
    linarith only [hE, this, hℓ]
  -- `L` against `ℓ`
  obtain ⟨l1, l2⟩ := abs_le.1 hcl
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  have hL1 : L ≤ ℓ + ℓ / 2 ^ 19 := by linarith only [l2, c1, hℓ0]
  have hL2 : ℓ - ℓ / 2 ^ 19 ≤ L := by linarith only [l1, c2, hℓ0]
  have hyb : y ≤ 14428 / 10000 * L := by linarith only [hyL, hy]
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  -- `rh`
  have hrh1 : rh ≤ ℓ + ℓ / 2 ^ 10 := by linarith only [s2, d1, hyb, hL1, hℓ0]
  have hrh2 : ℓ - ℓ / 2 ^ 10 ≤ rh := by linarith only [s1, d2, hyb, hL2, hL1, hℓ0]
  have hrh0 : 0 < rh := by linarith only [hrh2, hℓ0]
  rw [abs_of_pos (by positivity : 0 < rh * (1 / 2 ^ 61))] at he
  obtain ⟨e1, e2⟩ := abs_le.1 he
  -- `m`
  have bdc : |d + c| ≤ 14470 / 10000 / 2 ^ 12 * ℓ := by
    have := abs_add_le d c; linarith only [this, hd, hyb, hL1, hc, hℓ0]
  have em : |m - (d + c)| ≤ 2 / 2 ^ 65 * ℓ := by
    have := mul_le_mul_of_nonneg_left bdc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [hm, this, hEℓ, hℓ0]
  have bm : |m| ≤ 1448 / 1000 / 2 ^ 12 * ℓ := by
    have := abs_sub_abs_le_abs_sub m (d + c); linarith only [this, em, bdc, hℓ0]
  -- the error of `rh + m`
  have hS : |rh + m - ℓ| ≤ 143 / 2 ^ 69 * ℓ := by
    have e : rh + m - ℓ = (rh + d - L) + (m - (d + c)) + (L + c - ℓ) := by ring
    rw [e]
    have k := abs_add_three (rh + d - L) (m - (d + c)) (L + c - ℓ)
    have em' : |m - (d + c)| ≤ 1 / 2 ^ 53 * (14470 / 10000 / 2 ^ 12 * ℓ) + ℓ / 2 ^ 900 := by
      have := mul_le_mul_of_nonneg_left bdc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      linarith only [hm, this, hEℓ]
    linarith only [k, hs, em', hcl, hL1, hℓ0]
  refine ⟨by linarith only [e1, hrh2, hEℓ, hℓ0, hℓ1], by linarith only [e2, hrh1, hℓ1, hE],
    by linarith only [bm, hℓ1, hℓ0], by rw [abs_of_pos hrh0]; linarith only [hrh1, hℓ1], ?_⟩
  have he1 : e ≤ ℓ / 2 ^ 59 := by linarith only [e2, hrh1, hEℓ, hℓ0]
  have hm53 : (|m| + e) / 2 ^ 53 ≤ 24 / 2 ^ 69 * ℓ := by
    have : |m| + e ≤ 1448 / 1000 / 2 ^ 12 * ℓ + ℓ / 2 ^ 59 := by linarith only [bm, he1]
    have k : (|m| + e) / 2 ^ 53 ≤ (1448 / 1000 / 2 ^ 12 * ℓ + ℓ / 2 ^ 59) / 2 ^ 53 :=
      div_le_div_of_nonneg_right this (by norm_num)
    linarith only [k, hℓ0]
  have h200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 69 * ℓ := by
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 69 * (1 / 2 ^ 28) := by norm_num
    linarith only [this, hℓ]
  linarith only [hS, hm53, h200, e1, hrh2, hEℓ, hℓ0]

/-- `asn_cover_pos` on the negated quantities, for `ℓ < 0`. -/
private theorem asn_cover_neg {ℓ y Λ L rh d c m e E : ℝ} (hΛ : 6931 / 10000 < Λ) (hy : y ≤ 0)
    (hL : L = y * Λ) (hℓ : 1 / 2 ^ 28 ≤ -ℓ) (hℓ1 : -ℓ ≤ 750)
    (hs : |rh + d - L| ≤ (37 / 2 ^ 69 + 1 / 2 ^ 12 / 2 ^ 51 + 1 / 2 ^ 65) * -L)
    (hd : |d| ≤ 1 / 2 ^ 12 * -y) (hcl : |L + c - ℓ| ≤ -ℓ / 2 ^ 68) (hc : |c| ≤ -ℓ / 2 ^ 20)
    (hm : |m - (d + c)| ≤ 1 / 2 ^ 53 * |d + c| + E)
    (he : |e - rh * (1 / 2 ^ 61)| ≤ 1 / 2 ^ 53 * |rh * (1 / 2 ^ 61)| + E)
    (hE : E ≤ 1 / 2 ^ 1000) :
    e ≤ 0 ∧ -1 ≤ e ∧ |m| ≤ 2 ^ 34 ∧ |rh| ≤ 2 ^ 41 ∧
      |rh + m - ℓ| + (|m| - e) / 2 ^ 53 + 1 / 2 ^ 200 ≤ -e := by
  have k := asn_cover_pos (ℓ := -ℓ) (y := -y) (L := -L) (rh := -rh) (d := -d) (c := -c) (m := -m)
    (e := -e) hΛ (by linarith only [hy]) (by rw [hL]; ring) hℓ hℓ1
    (by rw [show -rh + -d - -L = -(rh + d - L) by ring, abs_neg]; exact hs)
    (by rw [abs_neg]; exact hd)
    (by rw [show -L + -c - -ℓ = -(L + c - ℓ) by ring, abs_neg]; exact hcl)
    (by rw [abs_neg]; exact hc)
    (by rw [show -m - (-d + -c) = -(m - (d + c)) by ring, abs_neg,
          show -d + -c = -(d + c) by ring, abs_neg]; exact hm)
    (by rw [show -e - -rh * (1 / 2 ^ 61) = -(e - rh * (1 / 2 ^ 61)) by ring, abs_neg,
          show -rh * (1 / 2 ^ 61) = -(rh * (1 / 2 ^ 61)) by ring, abs_neg]; exact he) hE
  obtain ⟨c0, c1, cm, cH, cv⟩ := k
  rw [abs_neg] at cm cH
  rw [show -rh + -m - -ℓ = -(rh + m - ℓ) by ring, abs_neg, abs_neg] at cv
  refine ⟨by linarith only [c0], by linarith only [c1], cm, cH, ?_⟩
  linarith only [cv]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **Ziv's test without FMA for `ℓ < 0`** (as `asZivNeg_spec`). -/
theorem asnZivNeg_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ -ℓ) (hℓ1 : -ℓ ≤ 750)
    (hc1 : |val c| ≤ -ℓ / 2 ^ 20) (hc2 : |Real.log (val X) + val c - ℓ| ≤ -ℓ / 2 ^ 68)
    (heq : (asnZiv W X c).1 = (asnZiv W X c).2) :
    Fin64 (asnZiv W X c).1 ∧ val (asnZiv W X c).1 = Model.roundAt fmt ℓ := by
  obtain ⟨g1, g2, k1, k2, k3⟩ := lnKerD_spec hI fX hlo
  have hy1 := abs_logb2_normal fX hlo
  obtain ⟨fE, vE⟩ := Mathri.Sinh.wE61_spec
  have hη := η_tiny
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hQ0 : 0 < -ℓ := lt_of_lt_of_le (by positivity) hℓ
  set y := Real.logb 2 (val X) with hyd
  have hlog : Real.log (val X) = y * Real.log 2 := Mathri.Real.log_eq_logb2 _
  rw [hlog] at hc2
  have hΛ := Mathri.Real.log2_gt
  have hΛ0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  -- `y < 0`
  have hyl : y * Real.log 2 < 0 := by
    obtain ⟨-, l2⟩ := abs_le.1 hc2
    obtain ⟨c1, -⟩ := abs_le.1 hc1
    have : -ℓ / 2 ^ 68 + -ℓ / 2 ^ 20 < -ℓ := by
      have : -ℓ / 2 ^ 68 + -ℓ / 2 ^ 20 = -ℓ * (1 / 2 ^ 68 + 1 / 2 ^ 20) := by ring
      rw [this]; nlinarith only [hQ0]
    linarith only [l2, c1, this]
  have hy0 : y < 0 := by
    by_contra h
    have := mul_nonneg (not_lt.1 h) hΛ0.le
    linarith only [this, hyl]
  have hy : 1 / 2 ^ 54 ≤ |y| := by
    rcases k3 with h | h
    · exact absurd h hy0.ne
    · exact h
  obtain ⟨frh, fd, hs, hd, brh⟩ := lnHeadD_spec g1 g2 k1 k2 hy hy1
  rw [abs_of_neg hyl] at hs
  rw [abs_of_neg hy0] at hd
  set q := lnHeadD (l64dKer W X (d64 w1024)).1 (l64dKer W X (d64 w1024)).2 with hq
  -- `m = RN(d + c)`
  have bc : |val c| ≤ 1 := by
    have : -ℓ / 2 ^ 20 ≤ 1 := by linarith only [hℓ1]
    linarith only [hc1, this]
  have bd : |val q.2| ≤ 1 := by
    have : 1 / 2 ^ 12 * -y ≤ 1 := by
      have := (abs_le.1 hy1).1; linarith only [this]
    linarith only [hd, this]
  have fm : Fin64 (q.2 + c) := add_fin fd fc (Mathri.Sinh.le_2_1023' (by
    have := abs_add_le (val q.2) (val c); linarith only [this, bd, bc]))
  have em := roundAt_err (val q.2 + val c)
  rw [← add_val fm, hu] at em
  -- `e = RN(rh·2^-61)`
  have fe : Fin64 (q.1 * d64 Mathri.Sinh.wE61) := mul_fin frh fE (Mathri.Sinh.le_2_1023' (by
    rw [vE, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 61)]; linarith only [brh]))
  have ee := roundAt_err (val q.1 * (1 / 2 ^ 61))
  rw [← vE, ← mul_val fe, vE, hu] at ee
  obtain ⟨c0, c1, cm, cH, cv⟩ := asn_cover_neg hΛ hy0.le rfl hℓ hℓ1 hs hd hc2 hc1 em ee hη
  exact ziv_e_neg frh fm fe le_rfl c0 c1 cm cH cv (congrArg val heq)

/-- **Ziv's test for `ℓ < 0`, with FMA or without.** -/
theorem asZivNNeg_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X c : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (fc : Fin64 c) {ℓ : ℝ} (hℓ : 1 / 2 ^ 28 ≤ -ℓ) (hℓ1 : -ℓ ≤ 750)
    (hc1 : |val c| ≤ -ℓ / 2 ^ 20) (hc2 : |Real.log (val X) + val c - ℓ| ≤ -ℓ / 2 ^ 68)
    (heq : (asZivN nf W X c).1 = (asZivN nf W X c).2) :
    Fin64 (asZivN nf W X c).1 ∧ val (asZivN nf W X c).1 = Model.roundAt fmt ℓ := by
  cases nf
  · exact asZivNeg_spec hI fX hlo fc hℓ hℓ1 hc1 hc2 heq
  · exact asnZivNeg_spec hI fX hlo fc hℓ hℓ1 hc1 hc2 heq

end Mathri.Log1p
