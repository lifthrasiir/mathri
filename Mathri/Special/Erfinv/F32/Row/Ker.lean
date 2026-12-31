/-
The binary32 kernel of `erf⁻¹` (`Mathri.Special.Erfinv.F32.Row.kerF`) on a checked table: within `2^-39.99`
relatively of `erf⁻¹ z` near zero (`ker_cen`) and of `±erfc⁻¹ U` in the tails, from `q = U` (`ker_u`) or from a
`q` near `-ln U` (`ker_s`).
-/
module

public import Mathri.Special.Erfinv.F32.Row.Table
import Mathri.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.Special.Erfinv.F64.Tail

@[expose] public section

namespace Mathri.Special.Erfinv.F32.Row

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- A rounded product of a constant and a result, away from the subnormals. -/
theorem mul_near {c a : Binary64} {C A ε : ℝ} (fc : Fin64 c) (fa : Fin64 a) (hc : |val c - C| ≤ 1 / 2 ^ 52 * |C|)
    (ha : |val a - A| ≤ ε * |A|) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2 ^ 38) (hl : 1 / 2 ^ 200 ≤ |C * A|)
    (hh : |C * A| ≤ 2 ^ 20) :
    Fin64 (c * a) ∧ |val (c * a) - C * A| ≤ (ε + 1 / 2 ^ 50) * |C * A| := by
  have hη : η ≤ 1 / 2 ^ 60 * (1 / 2 ^ 200) := by
    have : η = 2 ^ (-1075 : ℤ) := rfl
    rw [this, show (1 : ℝ) / 2 ^ 60 * (1 / 2 ^ 200) = 2 ^ (-260 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hC := abs_nonneg C
  have hA := abs_nonneg A
  rw [abs_mul] at hl hh ⊢
  have p0 : 0 ≤ |C| * |A| := mul_nonneg hC hA
  have hεP : ε * (|C| * |A|) ≤ 1 / 2 ^ 38 * (|C| * |A|) := mul_le_mul_of_nonneg_right h1 p0
  have hεP0 : 0 ≤ ε * (|C| * |A|) := mul_nonneg h0 p0
  have hd : |val c * val a - C * A| ≤ (ε + 1 / 2 ^ 52 * (1 + ε)) * (|C| * |A|) := by
    have e : val c * val a - C * A = C * (val a - A) + (val c - C) * val a := by ring
    have ha' : |val a| ≤ (1 + ε) * |A| := by
      have := abs_sub_abs_le_abs_sub (val a) A; linarith only [this, ha]
    have a1 : |C * (val a - A)| ≤ |C| * (ε * |A|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha hC
    have a2 : |(val c - C) * val a| ≤ 1 / 2 ^ 52 * |C| * ((1 + ε) * |A|) := by
      rw [abs_mul]; exact mul_le_mul hc ha' (abs_nonneg _) (by positivity)
    rw [e]
    have := abs_add_le (C * (val a - A)) ((val c - C) * val a)
    linarith only [this, a1, a2]
  have hd' : |val c * val a - C * A| ≤ (ε + 1 / 2 ^ 51) * (|C| * |A|) := by
    refine hd.trans ?_
    linarith only [hεP, p0]
  have hV : |val c * val a| ≤ 2 * (|C| * |A|) := by
    have := abs_sub_abs_le_abs_sub (val c * val a) (C * A)
    rw [abs_mul C A] at this
    linarith only [this, hd', hεP, p0]
  have hf : Fin64 (c * a) := mul_fin fc fa (hV.trans ((by linarith only [hh] : _ ≤ (2 : ℝ) ^ 21).trans (by
    rw [show (2 : ℝ) ^ 21 = 2 ^ (21 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  refine ⟨hf, ?_⟩
  have he := roundAt_err (val c * val a)
  rw [← mul_val hf, u_eq] at he
  have := abs_sub_le (val (c * a)) (val c * val a) (C * A)
  linarith only [this, he, hV, hd', hη, hl, p0]

/-! ## The kernel -/

variable {T : List (BitVec 64)}

/-- **Near zero.** -/
theorem ker_cen (hT : Rows T) (nf : Bool) (q : Binary64) {z : Binary64} (fz : Fin64 z) (h : |val z| ≤ 1 / 2)
    (h0 : 1 / 2 ^ 130 ≤ |val z|) :
    Fin64 (kerF nf T q z) ∧
      |val (kerF nf T q z) - erfInv (val z)| ≤ (1 / 2 ^ 40 + 1 / 2 ^ 50) * |erfInv (val z)| := by
  have hz : val z ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) h0)
  have hc : cenP z = true := by
    unfold cenP
    rw [decide_eq_true_eq, sp64_absW]
    by_contra hge
    have := (word_cmp fz (c := 0x3fe0000000000000) (by norm_num)).2.2 (by omega)
    have e : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
    rw [e] at this; linarith only [this, h]
  obtain ⟨j, hj, hi', hX, ft, et, -⟩ := cen_cell fz h
  have hi : cenI z = BitVec.ofNat 64 (184 + j) := by
    unfold cenI; rw [hi', ← BitVec.ofNat_add, add_comm]
  have hrc : ((rc : ℚ) : ℝ) = 1 / 2 ^ 8 * (1 + 1 / 2 ^ 20) := by unfold rc; push_cast; ring
  have hR : Rel (cenT z) (val z ^ 2 - (j : ℝ) / 128) rc (1 / 2 ^ 44) :=
    ⟨ft, hX, et.trans (by rw [hrc]; norm_num)⟩
  obtain ⟨hG, hrow⟩ := hT.c j hj (val z) hz h hX
  obtain ⟨fr, er⟩ := hrow nf _ hR
  have hF : val z * (erfInv (val z) / val z) = erfInv (val z) := mul_div_cancel₀ _ hz
  have hlo : 7 / 8 * |val z| ≤ |erfInv (val z)| := erfInv_ge (by linarith only [h])
  have hhi : |erfInv (val z)| ≤ 2 ^ 20 :=
    (erfInv_abs_le fz (by linarith only [h])).trans (by norm_num)
  unfold kerF
  simp only [hc, ite_true, hi]
  have := mul_near fz fr (C := val z) (A := erfInv (val z) / val z) (ε := 1 / 2 ^ 40)
    (by rw [sub_self, abs_zero]; positivity) (by rw [abs_of_pos hG]; exact er) (by positivity) (by norm_num)
    (by rw [hF]; linarith only [hlo, h0]) (by rw [hF]; exact hhi)
  rwa [hF] at this

/-- A tail, from its row. -/
private theorem ker_tail (nf : Bool) {q z : Binary64} (fz : Fin64 z) (h : 1 / 2 < |val z|) {i : ℕ}
    {r X Y : ℝ} (hi : tailI q = BitVec.ofNat 64 i) (hY : RowAt T i r X Y) (hR : Rel (tailT q) X r (1 / 2 ^ 44))
    (hl : 1 / 2 ^ 200 ≤ Y) (hh : Y ≤ 2 ^ 20) :
    Fin64 (kerF nf T q z) ∧ |val (kerF nf T q z) - (if val z < 0 then -1 else 1) * Y| ≤ (1 / 2 ^ 40 + 1 / 2 ^ 50) * Y := by
  have hz : val z ≠ 0 := abs_pos.1 (lt_trans (by norm_num) h)
  have hc : cenP z = false := by
    unfold cenP
    rw [decide_eq_false_iff_not, sp64_absW]
    intro hlt
    obtain ⟨c1, c2, -⟩ := word_cmp fz (c := 0x3fe0000000000000) (by norm_num)
    have e : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
    rw [e] at c1 c2
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits z % 2 ^ 63) 0x3fe0000000000000 with k | k
    · linarith only [c1 k, h]
    · linarith only [c2 (by omega), h]
  obtain ⟨hY0, hrow⟩ := hY
  obtain ⟨fr, er⟩ := hrow nf _ hR
  obtain ⟨fs, vs⟩ := sgn_val fz hz
  unfold kerF
  simp only [hc, Bool.false_eq_true, ite_false, hi]
  set σ : ℝ := if val z < 0 then -1 else 1 with hσ
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  have hm : |σ * Y| = Y := by rw [abs_mul, hσ1, one_mul, abs_of_pos hY0]
  have := mul_near fs fr (C := σ) (A := Y) (ε := 1 / 2 ^ 40) (by rw [vs, sub_self, abs_zero]; positivity)
    (by rw [abs_of_pos hY0]; exact er) (by positivity) (by norm_num) (by rw [hm]; exact hl) (by rw [hm]; exact hh)
  rwa [hm] at this

private theorem tailI_of {q : Binary64} {i : ℕ} (h : bits64 q >>> 49 = BitVec.ofNat 64 (7992 + i)) :
    tailI q = BitVec.ofNat 64 i := by
  unfold tailI; rw [h, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]

/-- `t = q - c` near `X`. -/
private theorem tail_rel {q c : Binary64} {i : ℕ} {S : ℝ} (fq : Fin64 q) (fc : Fin64 c) (hc : val c = cq i)
    (hq : |val q - cq i| ≤ rq i) (hi : i < 272) (h : |val q - S| ≤ 320 / 2 ^ 53 * rq i) :
    |S - cq i| ≤ rr i ∧ Rel (q - c) (S - cq i) (rr i) (1 / 2 ^ 44) := by
  have hrq : ((rq i : ℚ) : ℝ) = 2 ^ (i / 8) / 2 ^ 28 := by unfold rq; push_cast; ring
  have hrr : ((rr i : ℚ) : ℝ) = rq i * (1 + 1 / 2 ^ 20) := by unfold rr; push_cast; ring
  have hr0 : (1 : ℝ) / 2 ^ 28 ≤ rq i := by
    rw [hrq]; exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
  have hr1 : ((rq i : ℚ) : ℝ) ≤ 2 ^ 6 := by
    rw [hrq, div_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hfd : Fin64 (q - c) := sub_fin fq fc (by
    rw [hc]; exact ((hq.trans hr1).trans (by norm_num)).trans two64_le)
  have he := weaken_η (sub_val hfd ▸ roundAt_err (val q - val c))
  rw [hc] at he
  have a1 := abs_sub_le S (val q) (cq i)
  rw [abs_sub_comm S (val q)] at a1
  have hX : |S - cq i| ≤ rr i := by rw [hrr]; linarith only [a1, h, hq, hr0]
  refine ⟨hX, hfd, hX, ?_⟩
  have a2 := abs_sub_le (val (q - c)) (val q - cq i) (S - cq i)
  rw [sub_sub_sub_cancel_right] at a2
  rw [hrr]
  linarith only [a2, he, h, hq, hr0]

/-- **A tail from `U`.** -/
theorem ker_u (hT : Rows T) (nf : Bool) {q z : Binary64} (fz : Fin64 z) (h : 1 / 2 < |val z|) (fq : Fin64 q)
    (h0 : 1 / 2 ^ 24 ≤ val q) (h1 : val q < 1 / 2) (hl : 1 / 2 ^ 200 ≤ erfcInv (val q)) (hh : erfcInv (val q) ≤ 2 ^ 20) :
    Fin64 (kerF nf T q z) ∧ |val (kerF nf T q z) - (if val z < 0 then -1 else 1) * erfcInv (val q)| ≤
      (1 / 2 ^ 40 + 1 / 2 ^ 50) * erfcInv (val q) := by
  obtain ⟨i, hi, hiW, b1, b2, hq, fc, vc⟩ := tail_cell fq h0 (by linarith only [h1])
  have hi' : i < 184 := by
    by_contra k
    have : (2 : ℝ) ^ 23 ≤ 2 ^ (i / 8) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [this, b1, h1]
  have hr0 : (0 : ℝ) ≤ rq i := (abs_nonneg _).trans hq
  obtain ⟨hX, hR⟩ := tail_rel fq fc vc hq hi (S := val q) (by rw [sub_self, abs_zero]; positivity)
  have hrow := hT.u i hi' _ hX
  rw [add_sub_cancel] at hrow
  exact ker_tail nf fz h (tailI_of hiW) hrow hR hl hh

/-- **A tail from `q ≈ S = -ln U`.** -/
theorem ker_s (hT : Rows T) (nf : Bool) {q z : Binary64} (fz : Fin64 z) (h : 1 / 2 < |val z|) (fq : Fin64 q)
    {S : ℝ} (hS : |val q - S| ≤ 9 / 2 ^ 53 * S) (h0 : 161 / 10 ≤ S) (h1 : S ≤ 110)
    (hl : 1 / 2 ^ 200 ≤ erfcInv (Real.exp (-S))) (hh : erfcInv (Real.exp (-S)) ≤ 2 ^ 20) :
    Fin64 (kerF nf T q z) ∧ |val (kerF nf T q z) - (if val z < 0 then -1 else 1) * erfcInv (Real.exp (-S))| ≤
      (1 / 2 ^ 40 + 1 / 2 ^ 50) * erfcInv (Real.exp (-S)) := by
  obtain ⟨g1, g2⟩ := abs_le.1 hS
  have q0 : 16 ≤ val q := by linarith only [g1, h0]
  have q1 : val q ≤ 111 := by linarith only [g2, h1]
  obtain ⟨i, hi, hiW, b1, b2, hq, fc, vc⟩ := tail_cell fq (by linarith only [q0]) (by linarith only [q1])
  have hrq : ((rq i : ℚ) : ℝ) = 2 ^ (i / 8) / 2 ^ 28 := by unfold rq; push_cast; ring
  have hi0 : 224 ≤ i := by
    by_contra k
    have : (2 : ℝ) ^ (i / 8) ≤ 2 ^ 27 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [this, b2, q0]
  have hi1 : i < 246 := by
    by_contra k
    obtain ⟨d1, d2⟩ := abs_le.1 hq
    have e1 : i / 8 = 30 := by
      by_contra k'
      have : (2 : ℝ) ^ 31 ≤ 2 ^ (i / 8) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [this, b1, q1]
    have e2 : (6 : ℝ) ≤ ((i % 8 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ i % 8)
    have hcq : ((cq i : ℚ) : ℝ) = 64 * (1 + (2 * ((i % 8 : ℕ) : ℝ) + 1) / 16) := by
      unfold cq; rw [e1]; push_cast; ring
    rw [hrq, e1] at d1
    rw [hcq] at d1
    linarith only [d1, e2, q1]
  have hSq : S ≤ 33 * rq i := by rw [hrq]; linarith only [g1, b2, h0]
  obtain ⟨hX, hR⟩ := tail_rel fq fc vc hq hi (S := S) (hS.trans (by linarith only [hSq, (abs_nonneg _).trans hq]))
  have hrow := hT.s i hi0 hi1 _ hX
  rw [add_sub_cancel] at hrow
  exact ker_tail nf fz h (tailI_of hiW) hrow hR hl hh

end Mathri.Special.Erfinv.F32.Row
