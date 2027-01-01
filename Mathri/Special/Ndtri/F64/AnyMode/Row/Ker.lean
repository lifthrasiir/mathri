/-
The kernel `Mathri.Special.Ndtri.F64.AnyMode.Row.kerFM` in every rounding mode: within `5.23·2^-53` relatively of
`erf⁻¹ z` near zero and of `±erfc⁻¹ u` in the tails.
-/
module

public import Mathri.Special.Ndtri.F64.AnyMode.Row.Cell
public import Mathri.Special.Erfinv.F64.Row.Ker
import all Mathri.Special.Erfinv.F64.Row.Ker
import Mathri.Special.Erfinv.F64.Tail
import Mathri.F64.Near
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Ndtri.F64.AnyMode.Row

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv Mathri.Special.Erfinv.F64.Row FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Special.Erfinv.F64.Row.Data (T H)

set_option exponentiation.threshold 2000

private theorem hu' : (u : ℝ) = 1 / 2 ^ 53 := by rw [u_eq]; norm_num

/-- **Near zero.** -/
theorem kerM_cen (m : Mode) {x z : Binary64} (fx : Fin64 x) (hx : 1 / 2 ≤ val x) (fz : Fin64 z)
    (h : |val z| ≤ 1 / 2) (h0 : 1 / 2 ^ 130 ≤ |val z|) :
    Fin64 (kerFM m T H x z) ∧
      |val (kerFM m T H x z) - erfInv (val z)| ≤ 523 / 100 * u * |erfInv (val z)| := by
  have ht : isTail x = false := by
    rw [← Bool.not_eq_true, isTail_iff fx (by linarith only [hx])]; linarith only [hx]
  obtain ⟨j, hj, hi, hX, ft, et, hX'⟩ := cenM_cell m fz h
  have hz : val z ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) h0)
  obtain ⟨hG, hrow⟩ := rowM_c hj hz h hX
  obtain ⟨fr, er⟩ := hrow m _ ft hX' (et.trans (by norm_num))
  have hi' : (cenW m z >>> 45 &&& 63#64) + 168#64 = BitVec.ofNat 64 (168 + j) := by
    rw [hi, add_comm, ← BitVec.ofNat_add]
  unfold kerFM
  simp only [ht, Bool.false_eq_true, ite_false, hi']
  generalize rowFM m T H (BitVec.ofNat 64 (168 + j)) (cenTM m z) = R at *
  have hF : val z * (erfInv (val z) / val z) = erfInv (val z) := mul_div_cancel₀ _ hz
  have hlo : 7 / 8 * |val z| ≤ |erfInv (val z)| := erfInv_ge (by linarith only [h])
  have hhi : |erfInv (val z)| ≤ 1 := erfInv_abs_lt h
  have e1 : |val z * val R - erfInv (val z)| ≤ 3224 / 1000 * u * |erfInv (val z)| := by
    have := mul_le_mul_of_nonneg_left er (abs_nonneg (val z))
    rw [← abs_mul, mul_sub, hF] at this
    refine this.trans (le_of_eq ?_)
    rw [← abs_of_pos hG, mul_left_comm, ← abs_mul, hF]
  rw [hu'] at e1
  have e2 := abs_sub_abs_le_abs_sub (val z * val R) (erfInv (val z))
  obtain ⟨hf, e3⟩ := mulM_err m fz fr (le_big20 (by linarith only [e1, e2, hhi]))
  refine ⟨hf, ?_⟩
  rw [hu'] at e3
  have e4 := abs_sub_le (val (mul64M m z R)) (val z * val R) (erfInv (val z))
  have hη := η_tiny
  have hη' : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 53 * (7 / 8 * (1 / 2 ^ 130))) := by norm_num
  rw [hu']
  linarith only [e1, e2, e3, e4, hη, hη', hlo, h0]

/-- `±1` times the row. -/
private theorem kerM_row (m : Mode) {x z : Binary64} (fz : Fin64 z) (hz : val z ≠ 0) (ht : isTail x = true) {i : ℕ}
    {r : ℚ} {d X Y : ℝ} (hi : qWM m x >>> 49 = BitVec.ofNat 64 (7992 + (16 + i)))
    (hY : RowAtM T H i r d (4251 / 1000) X Y)
    (ft : Fin64 (qTM m x)) (h1 : |val (qTM m x)| ≤ r) (h2 : |val (qTM m x) - X| ≤ d) (hh : Y ≤ 100) :
    Fin64 (kerFM m T H x z) ∧
      |val (kerFM m T H x z) - (if val z < 0 then -1 else 1) * Y| ≤ 4251 / 1000 * u * Y := by
  obtain ⟨hY0, hrow⟩ := hY
  obtain ⟨fr, er⟩ := hrow m _ ft h1 h2
  obtain ⟨fs, vs⟩ := sgn_val fz hz
  have hi' : qWM m x >>> 49 - 8008#64 = BitVec.ofNat 64 i := by
    rw [hi, show 7992 + (16 + i) = 8008 + i by omega, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  unfold kerFM
  simp only [ht, ite_true, hi']
  set R := rowFM m T H (BitVec.ofNat 64 i) (qTM m x)
  set σ : ℝ := if val z < 0 then -1 else 1 with hσ
  have hR : |val R| ≤ 2 ^ 20 := by
    have := abs_sub_abs_le_abs_sub (val R) Y
    rw [abs_of_pos hY0] at this
    rw [hu'] at er
    linarith only [this, er, hh, hY0]
  have g : OnGrid (σ * val R) := by
    rw [hσ]; split_ifs
    · rw [neg_one_mul]; exact onGrid_neg (onGrid_val fr)
    · rw [one_mul]; exact onGrid_val fr
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  obtain ⟨hf, hv⟩ := mulM_exact m fs fr (by rw [vs, abs_mul, hσ1, one_mul]; exact le_big20 hR) (by rw [vs]; exact g)
  refine ⟨hf, ?_⟩
  change val (mul64M m _ R) = _ at hv
  rw [hv, vs, ← mul_sub, abs_mul, hσ1, one_mul]
  exact er

private theorem rq_eq' (i : ℕ) : ((rq i : ℚ) : ℝ) = 2 ^ (i / 8) / 2 ^ 28 := by unfold rq; push_cast; ring
private theorem rr_eq' (i : ℕ) : ((rr i : ℚ) : ℝ) = rq i * (1 + 1 / 2 ^ 20) := by unfold rr; push_cast; ring
private theorem cq_eq' (i : ℕ) : ((cq i : ℚ) : ℝ) = 2 ^ (i / 8) / 2 ^ 24 * (1 + (2 * ((i % 8 : ℕ) : ℝ) + 1) / 16) := by
  unfold cq; push_cast; ring
private theorem rq_le_cq (i : ℕ) : 16 * ((rq i : ℚ) : ℝ) ≤ cq i := by
  rw [rq_eq', cq_eq', show (16 : ℝ) * (2 ^ (i / 8) / 2 ^ 28) = 2 ^ (i / 8) / 2 ^ 24 * 1 by ring]
  exact mul_le_mul_of_nonneg_left (by
    have : (0 : ℝ) ≤ (i % 8 : ℕ) := Nat.cast_nonneg _
    linarith only [this]) (by positivity)

/-- From `q = u`; the subtraction is exact. -/
private theorem kerM_u (m : Mode) {x z : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 22 ≤ val x)
    (h1 : val x < 1 / 2) (fz : Fin64 z) (hz : val z ≠ 0) (hh : erfcInv (val x) ≤ 100) :
    Fin64 (kerFM m T H x z) ∧ |val (kerFM m T H x z) - (if val z < 0 then -1 else 1) * erfcInv (val x)| ≤
      4251 / 1000 * u * erfcInv (val x) := by
  have hp : 0 < val x := lt_of_lt_of_le (by positivity) h0
  have hs : tiny x = false := by rw [← Bool.not_eq_true, tiny_iff fx hp]; linarith only [h0]
  obtain ⟨i', hi, hiW, b1, b2, hq, fc, vc⟩ := tail_cell fx (by linarith only [h0]) (by linarith only [h1])
  have hi0 : 16 ≤ i' := by
    by_contra k
    have : (2 : ℝ) ^ (i' / 8) ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [this, b2, h0]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi0
  have hi' : i < 168 := by
    by_contra k
    have : (2 : ℝ) ^ 23 ≤ 2 ^ ((16 + i) / 8) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [this, b1, h1]
  have hr0 : (0 : ℝ) < rq (16 + i) := by rw [rq_eq']; positivity
  have hrc := rq_le_cq (16 + i)
  have hqW : qWM m x = bits64 x := by unfold qWM; rw [hs]; rfl
  have hqT : qTM m x = sub64M m x (midW (bits64 x)) := by unfold qTM; rw [hs]; rfl
  generalize midW (bits64 x) = c at *
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have hq1 : |val x - cq (16 + i)| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [q1, q2, h1, hp, hrc, hr0]
  obtain ⟨hfd, hv⟩ := subM_exact m fx fc (by rw [vc]; exact le_big20 (hq1.trans (by norm_num)))
    (grid_sub fx fc (by rw [vc]; linarith only [q1, hrc, hr0]) (by rw [vc]; linarith only [q2, hrc, hr0]))
  rw [vc] at hv
  have hX : |val x - cq (16 + i)| ≤ rr (16 + i) := by rw [rr_eq']; linarith only [hq, hr0]
  have hrow := rowM_u hi' hX
  rw [add_sub_cancel] at hrow
  refine kerM_row m fz hz ((isTail_iff fx hp).2 h1) (by rw [hqW, hiW]) hrow (hqT ▸ hfd) ?_ ?_ hh
  · rw [hqT]; exact (le_of_eq (congrArg abs hv)).trans hX
  · rw [hqT]
    change |val (ExecFloat.Binary.sub x c m) - _| ≤ _
    rw [hv, sub_self, abs_zero]; unfold dU; push_cast; rw [rr_eq']; positivity

/-- From `q = -ln u`. -/
private theorem kerM_s (m : Mode) {x z : Binary64} (fx : Fin64 x) (h0 : 2 ^ (-1022 : ℤ) ≤ val x)
    (h1 : val x < 1 / 2 ^ 22) (fz : Fin64 z) (hz : val z ≠ 0) (hh : erfcInv (val x) ≤ 100) :
    Fin64 (kerFM m T H x z) ∧ |val (kerFM m T H x z) - (if val z < 0 then -1 else 1) * erfcInv (val x)| ≤
      4251 / 1000 * u * erfcInv (val x) := by
  have hp : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) h0
  have hs : tiny x = true := (tiny_iff fx hp).2 h1
  obtain ⟨fh, fl, hl, s0, s1, he⟩ := lnM_pair m fx h0 h1
  have hexp : Real.exp (- -Real.log (val x)) = val x := by rw [neg_neg, Real.exp_log hp]
  have hqW : qWM m x = bits64 (add64M m (lnHM m x) (lnLM m x)) := by unfold qWM; rw [hs]; rfl
  have hqT : qTM m x =
      add64M m (sub64M m (lnHM m x) (midW (bits64 (add64M m (lnHM m x) (lnLM m x))))) (lnLM m x) := by
    unfold qTM; rw [hs]; rfl
  generalize -Real.log (val x) = S at *
  generalize lnHM m x = h at *
  generalize lnLM m x = l at *
  have hη := η_tiny
  have hη' : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 80 := by norm_num
  have b1 : |val h + val l| ≤ 710 := by
    have := abs_sub_abs_le_abs_sub (val h + val l) S
    rw [abs_of_nonneg (by linarith only [s0] : 0 ≤ S)] at this; linarith only [this, he, s1]
  obtain ⟨fq, q1⟩ := addM_err m fh fl (le_big20 (b1.trans (by norm_num)))
  change Fin64 (add64M m h l) at fq
  change |val (add64M m h l) - _| ≤ _ at q1
  have q2 : |val (add64M m h l) - S| ≤ 1 / 2 ^ 40 := by
    have := abs_sub_le (val (add64M m h l)) (val h + val l) S
    have q1' := q1
    rw [hu'] at q1'
    linarith only [this, q1', he, b1, s1, hη, hη']
  obtain ⟨g1, g2⟩ := abs_le.1 q2
  obtain ⟨i', hi, hiW, c1, c2, hq, fc, vc⟩ := tail_cell fq (by linarith only [g1, s0]) (by linarith only [g2, s1])
  have hq0 := hq
  rw [rq_eq'] at hq0
  obtain ⟨d1, d2⟩ := abs_le.1 hq0
  rw [cq_eq'] at d1 d2
  have hi0 : 223 ≤ i' := by
    by_contra k
    rcases Nat.lt_or_ge (i' / 8) 27 with k' | k'
    · have : (2 : ℝ) ^ (i' / 8) ≤ 2 ^ 26 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [this, c2, g1, s0]
    · have e1 : i' / 8 = 27 := by omega
      have e2 : ((i' % 8 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (by omega : i' % 8 ≤ 6)
      rw [e1] at d2
      linarith only [d2, e2, g1, s0]
  have hi1 : i' < 268 := by
    by_contra k
    rcases Nat.lt_or_ge 33 (i' / 8) with k' | k'
    · have : (2 : ℝ) ^ 34 ≤ 2 ^ (i' / 8) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [this, c1, g2, s1]
    · have e1 : i' / 8 = 33 := by omega
      have e2 : (4 : ℝ) ≤ ((i' % 8 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ i' % 8)
      rw [e1] at d1
      linarith only [d1, e2, g2, s1]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 16 ≤ i')
  have r0 : (1 : ℝ) / 2 ≤ rq (16 + i) := by
    rw [rq_eq']
    have : (2 : ℝ) ^ 27 ≤ 2 ^ ((16 + i) / 8) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [this]
  have r1 : ((rq (16 + i) : ℚ) : ℝ) ≤ 100 := by
    rw [rq_eq']
    have : (2 : ℝ) ^ ((16 + i) / 8) ≤ 2 ^ 33 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [this]
  obtain ⟨hX, ft, t1, t2⟩ := lnM_arg m fh fl fc vc hl (by linarith only [s0]) s1 he r0 r1 (rq_le_cq _) q1 hq
  rw [← rr_eq'] at hX t1 t2
  have hrow := rowM_s (i := i) (by omega) (by omega) hX
  rw [add_sub_cancel, hexp] at hrow
  refine kerM_row m fz hz ((isTail_iff fx hp).2 (by linarith only [h1])) (by rw [hqW, hiW]) hrow (hqT ▸ ft)
    (hqT ▸ t1) ?_ hh
  rw [hqT]; unfold dS; push_cast; exact t2

/-- **The tails.** -/
theorem kerM_tail (m : Mode) {x z : Binary64} (fx : Fin64 x) (h0 : 2 ^ (-1022 : ℤ) ≤ val x)
    (h1 : val x < 1 / 2) (fz : Fin64 z) (hz : val z ≠ 0) :
    Fin64 (kerFM m T H x z) ∧ |val (kerFM m T H x z) - (if val z < 0 then -1 else 1) * erfcInv (val x)| ≤
      4251 / 1000 * u * erfcInv (val x) := by
  have hp : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) h0
  have hh : erfcInv (val x) ≤ 100 :=
    (le_abs_self _).trans ((erfcInv_abs_le fx hp (by linarith only [h1])).trans (by norm_num))
  rcases lt_or_ge (val x) (1 / 2 ^ 22) with h | h
  · exact kerM_s m fx h0 h fz hz hh
  · exact kerM_u m fx h h1 fz hz hh

end Mathri.Special.Ndtri.F64.AnyMode.Row
