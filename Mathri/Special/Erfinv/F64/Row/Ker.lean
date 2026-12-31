/-
The binary64 kernel of `erf⁻¹` (`Mathri.Special.Erfinv.F64.Row.kerF`) on a checked table: within `2.8·2^-53`
relatively of `erf⁻¹ z` for `|z| ≤ 1/2` (`ker_cen`), and within `3.25·2^-53` of `±erfc⁻¹ u` for a normal
`u < 1/2` (`ker_tail`).
-/
module

public import Mathri.Special.Erfinv.F64.Row.Table
import Mathri.Log.F64.AnyMode.NoFma.Spec
import Mathri.Log.F64.AnyMode.NoFma.Inst
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.Special.Erfinv.F64.Tail

@[expose] public section

namespace Mathri.Special.Erfinv.F64.Row

open Mathri.F64 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

set_option exponentiation.threshold 2000

variable {T H : List (BitVec 64)}

private theorem hu : (u : ℝ) = 1 / 2 ^ 53 := by rw [u_eq]; norm_num

private theorem η_small : η ≤ 1 / 2 ^ 300 := by
  rw [show (1 : ℝ) / 2 ^ 300 = 2 ^ (-300 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem le_big {x : ℝ} (h : x ≤ 2 ^ 20) : x ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  rw [show (2 : ℝ) ^ 20 = 2 ^ (20 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- The word of a positive `u` against that of `c`. -/
theorem word_lt {x : Binary64} (fx : Fin64 x) (h : 0 < val x) {c : ℕ} {v : ℝ} (hc : 2 ^ 52 ≤ c)
    (hv : wordAbs c = v) : (bits64 x).toNat < c ↔ val x < v := by
  obtain ⟨a, b, d⟩ := word_cmp fx hc
  have hp : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra k; linarith only [(val_word_sign x fx).2.1 (by omega), h]
  rw [Nat.mod_eq_of_lt hp, abs_of_pos h, hv] at a b d
  rw [show (bits64 x).toNat = ExecFloat.Binary.toNatBits x from sp64_bits x]
  refine ⟨a, fun k => ?_⟩
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) c with l | l | l
  · exact l
  · linarith only [b l, k]
  · linarith only [d l, k]

theorem isTail_iff {x : Binary64} (fx : Fin64 x) (h : 0 < val x) : isTail x = true ↔ val x < 1 / 2 := by
  unfold isTail
  rw [decide_eq_true_eq]
  exact word_lt fx h (by norm_num) (by unfold wordAbs; norm_num)

private theorem tiny_iff {x : Binary64} (fx : Fin64 x) (h : 0 < val x) : tiny x = true ↔ val x < 1 / 2 ^ 22 := by
  unfold tiny
  rw [decide_eq_true_eq]
  exact word_lt fx h (by norm_num) (by unfold wordAbs; norm_num)

/-! ## Near zero -/

theorem ker_cen (hT : Rows T H) (nf : Bool) {x z : Binary64} (fx : Fin64 x) (hx : 1 / 2 ≤ val x) (fz : Fin64 z)
    (h : |val z| ≤ 1 / 2) (h0 : val z = 0 ∨ 1 / 2 ^ 130 ≤ |val z|) :
    Fin64 (kerF nf T H x z) ∧ |val (kerF nf T H x z) - erfInv (val z)| ≤ 28 / 10 * u * |erfInv (val z)| := by
  have ht : isTail x = false := by
    rw [← Bool.not_eq_true, isTail_iff fx (by linarith only [hx])]; linarith only [hx]
  obtain ⟨j, hj, hi, hX, ft, et, hX'⟩ := cen_cell fz h
  have hrc : ((rc : ℚ) : ℝ) = 1 / 2 ^ 8 * (1 + 1 / 2 ^ 20) := by unfold rc; push_cast; ring
  have hdC : ((dC : ℚ) : ℝ) = 10 / 2 ^ 58 := by unfold dC; push_cast; ring
  -- a point other than 0
  obtain ⟨w, hw0, hw, hwX, hwd, hwz⟩ : ∃ w : ℝ, w ≠ 0 ∧ |w| ≤ 1 / 2 ∧ |w ^ 2 - (j : ℝ) / 128| ≤ (rc : ℝ) ∧
      |val (cenT z) - (w ^ 2 - (j : ℝ) / 128)| ≤ (dC : ℝ) ∧ (val z ≠ 0 → w = val z) := by
    by_cases hz : val z = 0
    · have hj0 : j = 0 := by
        rw [hz, hrc] at hX
        have a1 := (abs_le.1 hX).1
        have a2 : (j : ℝ) < 1 := by linarith only [a1]
        have : j < 1 := by exact_mod_cast a2
        omega
      subst hj0
      refine ⟨1 / 2 ^ 100, by positivity, by rw [abs_of_pos (by positivity)]; norm_num, ?_, ?_, fun k => absurd hz k⟩
      · rw [hrc, abs_of_nonneg (by norm_num)]; norm_num
      · rw [hz] at et
        have := abs_sub_le (val (cenT z)) (0 ^ 2 - ((0 : ℕ) : ℝ) / 128) ((1 / 2 ^ 100) ^ 2 - ((0 : ℕ) : ℝ) / 128)
        have e : |(0 : ℝ) ^ 2 - ((0 : ℕ) : ℝ) / 128 - ((1 / 2 ^ 100) ^ 2 - ((0 : ℕ) : ℝ) / 128)| ≤ 1 / 2 ^ 58 := by
          rw [abs_sub_comm, abs_of_nonneg (by norm_num)]; norm_num
        rw [hdC]; linarith only [this, et, e]
    · exact ⟨val z, hz, h, hX, et.trans (by rw [hdC]; norm_num), fun _ => rfl⟩
  obtain ⟨hG, hrow⟩ := hT.c j hj w hw0 hw hwX
  obtain ⟨fr, er⟩ := hrow nf _ ft hX' hwd
  have hi' : (bits64 (z * z + f64w wB) &&& 63#64) + 168#64 = BitVec.ofNat 64 (168 + j) := by
    rw [hi, add_comm, ← BitVec.ofNat_add]
  unfold kerF
  simp only [ht, Bool.false_eq_true, ite_false, hi']
  generalize rowF nf T H (BitVec.ofNat 64 (168 + j)) (cenT z) = R at *
  push_cast at er
  rcases h0 with hz | h0
  · have hp : val z * val R = 0 := by rw [hz, zero_mul]
    have hf := mul_fin fz fr (by rw [hp, abs_zero]; positivity)
    refine ⟨hf, ?_⟩
    rw [mul_exact hf (by rw [hp]; exact onGrid_zero), hp, hz, erfInv_zero]; simp
  have hz : val z ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) h0)
  obtain rfl := hwz hz
  have hF : val z * (erfInv (val z) / val z) = erfInv (val z) := mul_div_cancel₀ _ hz
  have hlo : 7 / 8 * |val z| ≤ |erfInv (val z)| := erfInv_ge (by linarith only [h])
  have hhi : |erfInv (val z)| ≤ 1 := erfInv_abs_lt h
  have e1 : |val z * val R - erfInv (val z)| ≤ 7 / 4 * u * |erfInv (val z)| := by
    have := mul_le_mul_of_nonneg_left er (abs_nonneg (val z))
    rw [← abs_mul, mul_sub, hF] at this
    refine this.trans (le_of_eq ?_)
    rw [← abs_of_pos hG, mul_left_comm, ← abs_mul, hF]
  rw [hu] at e1
  have e2 := abs_sub_abs_le_abs_sub (val z * val R) (erfInv (val z))
  have hf := mul_fin fz fr (le_big (by linarith only [e1, e2, hhi]))
  refine ⟨hf, ?_⟩
  have e3 := roundAt_err (val z * val R)
  rw [← mul_val hf, hu] at e3
  have e4 := abs_sub_le (val (z * R)) (val z * val R) (erfInv (val z))
  have hη := η_small
  have hη' : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 53 * (7 / 8 * (1 / 2 ^ 130))) := by norm_num
  rw [hu]
  linarith only [e1, e2, e3, e4, hη, hη', hlo, h0]

/-! ## The tails -/

/-- `±1` times the row. -/
private theorem ker_row (nf : Bool) {x z : Binary64} (fz : Fin64 z) (hz : val z ≠ 0) (ht : isTail x = true) {i : ℕ}
    {r d : ℚ} {X Y : ℝ} (hi : qW x >>> 49 = BitVec.ofNat 64 (7992 + (16 + i))) (hY : RowAt T H i r d (13 / 4) X Y)
    (ft : Fin64 (qT x)) (h1 : |val (qT x)| ≤ r) (h2 : |val (qT x) - X| ≤ d) (hh : Y ≤ 100) :
    Fin64 (kerF nf T H x z) ∧
      |val (kerF nf T H x z) - (if val z < 0 then -1 else 1) * Y| ≤ 13 / 4 * u * Y := by
  obtain ⟨hY0, hrow⟩ := hY
  obtain ⟨fr, er⟩ := hrow nf _ ft h1 h2
  obtain ⟨fs, vs⟩ := sgn_val fz hz
  have hi' : qW x >>> 49 - 8008#64 = BitVec.ofNat 64 i := by
    rw [hi, show 7992 + (16 + i) = 8008 + i by omega, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  unfold kerF
  simp only [ht, ite_true, hi']
  set R := rowF nf T H (BitVec.ofNat 64 i) (qT x)
  set σ : ℝ := if val z < 0 then -1 else 1 with hσ
  push_cast at er
  have hR : |val R| ≤ 2 ^ 20 := by
    have := abs_sub_abs_le_abs_sub (val R) Y
    rw [abs_of_pos hY0] at this
    rw [hu] at er
    linarith only [this, er, hh, hY0]
  have g : OnGrid (σ * val R) := by
    rw [hσ]; split_ifs
    · rw [neg_one_mul]; exact onGrid_neg (onGrid_val fr)
    · rw [one_mul]; exact onGrid_val fr
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  have hf := mul_fin fs fr (by rw [vs, abs_mul, hσ1, one_mul]; exact le_big hR)
  refine ⟨hf, ?_⟩
  rw [mul_exact hf (by rw [vs]; exact g), vs, ← mul_sub, abs_mul, hσ1, one_mul]
  exact er

private theorem rq_eq (i : ℕ) : ((rq i : ℚ) : ℝ) = 2 ^ (i / 8) / 2 ^ 28 := by unfold rq; push_cast; ring
private theorem rr_eq (i : ℕ) : ((rr i : ℚ) : ℝ) = rq i * (1 + 1 / 2 ^ 20) := by unfold rr; push_cast; ring

/-- From `q = u`. -/
private theorem ker_u (hT : Rows T H) (nf : Bool) {x z : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 22 ≤ val x)
    (h1 : val x < 1 / 2) (fz : Fin64 z) (hz : val z ≠ 0) (hh : erfcInv (val x) ≤ 100) :
    Fin64 (kerF nf T H x z) ∧ |val (kerF nf T H x z) - (if val z < 0 then -1 else 1) * erfcInv (val x)| ≤
      13 / 4 * u * erfcInv (val x) := by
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
  have hr0 : (1 : ℝ) / 2 ^ 28 ≤ rq (16 + i) := by
    rw [rq_eq]; exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
  have hqW : qW x = bits64 x := by unfold qW; rw [hs]; rfl
  have hqT : qT x = x - midW (bits64 x) := by unfold qT; rw [hs]; rfl
  generalize midW (bits64 x) = c at *
  have hq1 : |val x - cq (16 + i)| ≤ 1 := by
    have a := abs_le.1 hq
    rw [rq_eq] at hq
    linarith only [hq, b1, h1]
  have hfd : Fin64 (x - c) := sub_fin fx fc (by rw [vc]; exact le_big (hq1.trans (by norm_num)))
  have he := sub_val hfd ▸ roundAt_err (val x - val c)
  rw [vc, hu] at he
  have hη := η_small
  have hη' : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 80 * (1 / 2 ^ 28) := by norm_num
  have hX : |val x - cq (16 + i)| ≤ rr (16 + i) := by rw [rr_eq]; linarith only [hq, hr0]
  have hrow := hT.u i hi' _ hX
  rw [add_sub_cancel] at hrow
  have hd : |val (x - c) - (val x - cq (16 + i))| ≤ dU (16 + i) := by
    unfold dU; push_cast; rw [rr_eq]
    linarith only [he, hq, hη, hη', hr0]
  refine ker_row nf fz hz ((isTail_iff fx hp).2 h1) (by rw [hqW, hiW]) hrow (hqT ▸ hfd) ?_ (hqT ▸ hd) hh
  rw [hqT]
  have := abs_sub_abs_le_abs_sub (val (x - c)) (val x - cq (16 + i))
  unfold dU at hd; push_cast at hd; rw [rr_eq] at hd ⊢
  linarith only [this, hd, hq, hr0]

/-- The pair `-ln u`. -/
private theorem ln_pair {x : Binary64} (fx : Fin64 x) (h0 : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x < 1 / 2 ^ 22) :
    Fin64 (lnH x) ∧ Fin64 (lnL x) ∧ |val (lnL x)| ≤ 1 ∧ 152 / 10 ≤ -Real.log (val x) ∧ -Real.log (val x) ≤ 709 ∧
      |val (lnH x) + val (lnL x) - -Real.log (val x)| ≤ 1 / 2 ^ 54 * -Real.log (val x) := by
  have hp : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) h0
  have h3 : val x ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
  obtain ⟨E, hV⟩ := lna_end .nearest Mathri.Log.F64.CR.FastData.poly Mathri.Log.F64.AnyMode.NoFma.Inst.hcE
    (lna_front .nearest Mathri.Log.F64.AnyMode.NoFma.Inst.hP (e := true) (fun _ => rfl) fx h0 h3).1
  have hV := hV (by push_cast; norm_num)
  rw [div_one] at hV
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have a1 : 152 / 10 ≤ -Real.log (val x) := by
    have := Real.log_le_log hp h1.le
    rw [one_div, Real.log_inv, Real.log_pow] at this
    push_cast at this; linarith only [this, l1]
  have a2 : -Real.log (val x) ≤ 709 := by
    have := Real.log_le_log (two_zpow_pos _) h0
    rw [Real.log_zpow] at this
    push_cast at this; linarith only [this, l2]
  have fh := E.fh
  have fl := E.fl
  have hl := E.hl
  change Fin64 (lnaH .nearest true LP LN x) at fh
  change Fin64 (lnaL .nearest true LP LN x) at fl
  change |val (lnaL .nearest true LP LN x)| ≤ 1 at hl
  change |val (lnaH .nearest true LP LN x) + val (lnaL .nearest true LP LN x) - _| ≤ _ at hV
  refine ⟨neg_fin fh, neg_fin fl, ?_, a1, a2, ?_⟩
  · unfold lnL; rw [val_neg fl, abs_neg]; exact hl
  · unfold lnH lnL
    rw [val_neg fh, val_neg fl]
    rw [abs_of_neg (by linarith only [a1] : Real.log (val x) < 0)] at hV
    rw [show ∀ a b c : ℝ, -a + -b - -c = -(a + b - c) by intros; ring, abs_neg]
    exact hV.trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [a1]))

/-- The argument of a row of `-ln u`: the subtraction of the middle `c`, then the addition of `l`. -/
private theorem ln_arg {h l c : Binary64} {S C R : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fc : Fin64 c) (vc : val c = C)
    (hl : |val l| ≤ 1) (hS0 : 0 ≤ S) (hS : S ≤ 709) (he : |val h + val l - S| ≤ 1 / 2 ^ 54 * S) (hR0 : 1 / 2 ≤ R)
    (hR : R ≤ 100) (fq : Fin64 (h + l)) (hq : |val (h + l) - C| ≤ R) :
    |S - C| ≤ R * (1 + 1 / 2 ^ 20) ∧ Fin64 (h - c + l) ∧ |val (h - c + l)| ≤ R * (1 + 1 / 2 ^ 20) ∧
      |val (h - c + l) - (S - C)| ≤ (C + R * (1 + 1 / 2 ^ 20)) / 2 ^ 54 +
        (2 * (R * (1 + 1 / 2 ^ 20)) + 3 / 2) / 2 ^ 53 := by
  have hη := η_small
  have hη' : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 80 := by norm_num
  have q1 := add_val fq ▸ roundAt_err (val h + val l)
  rw [hu] at q1
  have b1 : |val h + val l| ≤ 710 := by
    have := abs_sub_abs_le_abs_sub (val h + val l) S
    rw [abs_of_nonneg hS0] at this; linarith only [this, he, hS]
  have b2 : |val h + val l - C| ≤ R + 1 / 2 ^ 42 := by
    have := abs_sub_le (val h + val l) (val (h + l)) C
    rw [abs_sub_comm (val h + val l) (val (h + l))] at this
    linarith only [this, q1, b1, hq, hη, hη']
  have b3 : |val h - C| ≤ R + 1 + 1 / 2 ^ 42 := by
    have := abs_sub (val h + val l - C) (val l)
    rw [show val h + val l - C - val l = val h - C by ring] at this
    linarith only [this, b2, hl]
  have fa : Fin64 (h - c) := sub_fin fh fc (by rw [vc]; exact le_big (by linarith only [b3, hR]))
  have ea := sub_val fa ▸ roundAt_err (val h - val c)
  rw [vc, hu] at ea
  have ea' : |val (h - c) - (val h - C)| ≤ (R + 11 / 10) / 2 ^ 53 := by linarith only [ea, b3, hη, hη']
  have b4 : |val (h - c) + val l| ≤ R + 1 / 2 ^ 41 := by
    have := abs_add_le (val (h - c) - (val h - C)) (val h + val l - C)
    rw [show val (h - c) - (val h - C) + (val h + val l - C) = val (h - c) + val l by ring] at this
    linarith only [this, ea', b2, hR]
  have ft : Fin64 (h - c + l) := add_fin fa fl (le_big (by linarith only [b4, hR]))
  have et := add_val ft ▸ roundAt_err (val (h - c) + val l)
  rw [hu] at et
  have g1 : |val (h - c + l) - (val h + val l - C)| ≤ (2 * R + 12 / 10) / 2 ^ 53 := by
    have := abs_add_le (val (h - c + l) - (val (h - c) + val l)) (val (h - c) - (val h - C))
    rw [show val (h - c + l) - (val (h - c) + val l) + (val (h - c) - (val h - C)) =
      val (h - c + l) - (val h + val l - C) by ring] at this
    linarith only [this, et, ea', b4, hη, hη']
  have g2 : |S - C| ≤ R + 1 / 2 ^ 41 := by
    have := abs_sub_le S (val h + val l) C
    rw [abs_sub_comm S (val h + val l)] at this
    linarith only [this, he, hS, b2]
  have g3 : S ≤ C + R + 1 / 2 ^ 41 := by have := (abs_le.1 g2).2; linarith only [this]
  refine ⟨by linarith only [g2, hR0], ft, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (h - c + l)) (val h + val l - C)
    linarith only [this, g1, b2, hR0, hR]
  · have := abs_add_le (val (h - c + l) - (val h + val l - C)) (val h + val l - S)
    rw [show val (h - c + l) - (val h + val l - C) + (val h + val l - S) = val (h - c + l) - (S - C) by ring] at this
    linarith only [this, g1, he, g3, hR0]

/-- From `q = -ln u`. -/
private theorem ker_s (hT : Rows T H) (nf : Bool) {x z : Binary64} (fx : Fin64 x) (h0 : 2 ^ (-1022 : ℤ) ≤ val x)
    (h1 : val x < 1 / 2 ^ 22) (fz : Fin64 z) (hz : val z ≠ 0) (hh : erfcInv (val x) ≤ 100) :
    Fin64 (kerF nf T H x z) ∧ |val (kerF nf T H x z) - (if val z < 0 then -1 else 1) * erfcInv (val x)| ≤
      13 / 4 * u * erfcInv (val x) := by
  have hp : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) h0
  have hs : tiny x = true := (tiny_iff fx hp).2 h1
  obtain ⟨fh, fl, hl, s0, s1, he⟩ := ln_pair fx h0 h1
  have hexp : Real.exp (- -Real.log (val x)) = val x := by rw [neg_neg, Real.exp_log hp]
  have hqW : qW x = bits64 (lnH x + lnL x) := by unfold qW; rw [hs]; rfl
  have hqT : qT x = lnH x - midW (bits64 (lnH x + lnL x)) + lnL x := by unfold qT; rw [hs]; rfl
  generalize -Real.log (val x) = S at *
  generalize lnH x = h at *
  generalize lnL x = l at *
  have hη := η_small
  have hη' : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 80 := by norm_num
  have b1 : |val h + val l| ≤ 710 := by
    have := abs_sub_abs_le_abs_sub (val h + val l) S
    rw [abs_of_nonneg (by linarith only [s0] : 0 ≤ S)] at this; linarith only [this, he, s1]
  have fq : Fin64 (h + l) := add_fin fh fl (le_big (b1.trans (by norm_num)))
  have q1 := add_val fq ▸ roundAt_err (val h + val l)
  rw [hu] at q1
  have q2 : |val (h + l) - S| ≤ 1 / 2 ^ 40 := by
    have := abs_sub_le (val (h + l)) (val h + val l) S
    linarith only [this, q1, he, b1, s1, hη, hη']
  obtain ⟨g1, g2⟩ := abs_le.1 q2
  obtain ⟨i', hi, hiW, c1, c2, hq, fc, vc⟩ := tail_cell fq (by linarith only [g1, s0]) (by linarith only [g2, s1])
  have hq0 := hq
  rw [rq_eq] at hq0
  obtain ⟨d1, d2⟩ := abs_le.1 hq0
  have hcq : ((cq i' : ℚ) : ℝ) = 2 ^ (i' / 8) / 2 ^ 24 * (1 + (2 * ((i' % 8 : ℕ) : ℝ) + 1) / 16) := by
    unfold cq; push_cast; ring
  rw [hcq] at d1 d2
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
    rw [rq_eq]
    have : (2 : ℝ) ^ 27 ≤ 2 ^ ((16 + i) / 8) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [this]
  have r1 : ((rq (16 + i) : ℚ) : ℝ) ≤ 100 := by
    rw [rq_eq]
    have : (2 : ℝ) ^ ((16 + i) / 8) ≤ 2 ^ 33 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [this]
  obtain ⟨hX, ft, t1, t2⟩ := ln_arg fh fl fc vc hl (by linarith only [s0]) s1 he r0 r1 fq hq
  rw [← rr_eq] at hX t1 t2
  have hrow := hT.s i (by omega) (by omega) _ hX
  rw [add_sub_cancel, hexp] at hrow
  refine ker_row nf fz hz ((isTail_iff fx hp).2 (by linarith only [h1])) (by rw [hqW, hiW]) hrow (hqT ▸ ft) (hqT ▸ t1) ?_ hh
  rw [hqT]; unfold dS; push_cast; exact t2

/-- **The tails.** -/
theorem ker_tail (hT : Rows T H) (nf : Bool) {x z : Binary64} (fx : Fin64 x) (h0 : 2 ^ (-1022 : ℤ) ≤ val x)
    (h1 : val x < 1 / 2) (fz : Fin64 z) (hz : val z ≠ 0) :
    Fin64 (kerF nf T H x z) ∧ |val (kerF nf T H x z) - (if val z < 0 then -1 else 1) * erfcInv (val x)| ≤
      13 / 4 * u * erfcInv (val x) := by
  have hp : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) h0
  have hh : erfcInv (val x) ≤ 100 :=
    (le_abs_self _).trans ((erfcInv_abs_le fx hp (by linarith only [h1])).trans (by norm_num))
  rcases lt_or_ge (val x) (1 / 2 ^ 22) with h | h
  · exact ker_s hT nf fx h0 h fz hz hh
  · exact ker_u hT nf fx h h1 fz hz hh

end Mathri.Special.Erfinv.F64.Row
