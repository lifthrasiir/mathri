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
import Mathri.F64.Near
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Ovf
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

/-- Clearing the 49 low bits. -/
private theorem and_hi (x : BitVec 64) : (x &&& 0xfffe000000000000#64).toNat = x.toNat / 2 ^ 49 * 2 ^ 49 := by
  have h1 : (x &&& 0xfffe000000000000#64) + (x &&& 0x1ffffffffffff#64) = x := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    · rw [← BitVec.and_or_distrib_left, show (0xfffe000000000000#64 ||| 0x1ffffffffffff#64) = BitVec.allOnes 64 by decide,
        BitVec.and_allOnes]
    · rw [BitVec.and_assoc, ← BitVec.and_assoc 0xfffe000000000000#64, BitVec.and_comm 0xfffe000000000000#64 x,
        BitVec.and_assoc x, show (0xfffe000000000000#64 &&& 0x1ffffffffffff#64) = 0#64 by decide, BitVec.and_zero,
        BitVec.and_zero]
  have h2 : (x &&& 0x1ffffffffffff#64).toNat = x.toNat % 2 ^ 49 := by
    rw [BitVec.toNat_and, show (0x1ffffffffffff#64).toNat = 2 ^ 49 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h3 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_add, h2] at h3
  have a := (x &&& 0xfffe000000000000#64).isLt
  have b := x.isLt
  have c : (x &&& 0xfffe000000000000#64).toNat ≤ x.toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_left
  omega

/-- The row of `q`: `q` lies in its cell, whose middle the program subtracts. -/
theorem tail_cell {q : Binary64} (fq : Fin64 q) (h0 : 1 / 2 ^ 24 ≤ val q) (h1 : val q < 128) :
    ∃ i : ℕ, i < 248 ∧ tailI q = BitVec.ofNat 64 i ∧ (2 : ℝ) ^ (i / 8) / 2 ^ 24 ≤ val q ∧
      val q < 2 * (2 ^ (i / 8) / 2 ^ 24) ∧ |val q - cq i| ≤ rq i ∧
      ∃ c : Binary64, tailT q = q - c ∧ Fin64 c ∧ val c = cq i := by
  have hpos : 0 < val q := lt_of_lt_of_le (by positivity) h0
  have habs : |val q| = val q := abs_of_pos hpos
  set W := ExecFloat.Binary.toNatBits q with hW
  have hlt := toNatBits_lt64 q
  have hsg : W < 2 ^ 63 := by
    by_contra hge
    have := (val_word_sign q fq).2.1 (by omega)
    linarith only [this, hpos]
  have hmod : W % 2 ^ 63 = W := Nat.mod_eq_of_lt hsg
  have w0 : 0x3e70000000000000 ≤ W := by
    by_contra hge
    have := (word_cmp fq (c := 0x3e70000000000000) (by norm_num)).1 (by rw [hmod]; omega)
    have e : wordAbs 0x3e70000000000000 = 1 / 2 ^ 24 := by unfold wordAbs; norm_num
    rw [e, habs] at this; linarith only [this, h0]
  have w1 : W < 0x4060000000000000 := by
    by_contra hge
    have := word_ge fq (c := 0x4060000000000000) (by norm_num) (by rw [hmod]; exact hge)
    have e : wordAbs 0x4060000000000000 = 128 := by unfold wordAbs; norm_num
    rw [e, habs] at this; linarith only [this, h1]
  have hv := val_word fq (by rw [hmod]; omega)
  rw [hmod, ite_eq_left hsg, one_mul] at hv
  have hbw : (bits64 q).toNat = W := sp64_bits q
  obtain ⟨i, hi⟩ : ∃ i, i = W / 2 ^ 49 - 7992 := ⟨_, rfl⟩
  have hi8 : W / 2 ^ 52 = 999 + i / 8 := by omega
  obtain ⟨F, hF⟩ : ∃ F, F = W % 2 ^ 52 := ⟨_, rfl⟩
  have hF1 : i % 8 * 2 ^ 49 ≤ F := by omega
  have hF2 : F < (i % 8 + 1) * 2 ^ 49 := by omega
  have hq : val q = 2 ^ (i / 8) / 2 ^ 24 * ((2 ^ 52 + (F : ℝ)) / 2 ^ 52) := by
    rw [hv]; unfold wordAbs
    rw [hi8, ← hF]
    have : ((999 + i / 8 : ℕ) : ℤ) - 1075 = ((i / 8 : ℕ) : ℤ) - 76 := by push_cast; ring
    rw [this, zpow_sub₀ (by norm_num), zpow_natCast]
    push_cast
    field_simp
    norm_num
  have hP : (0 : ℝ) < 2 ^ (i / 8) / 2 ^ 24 := by positivity
  have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  have hF3 : (F : ℝ) < 2 ^ 52 := by
    have : F < 2 ^ 52 := by omega
    exact_mod_cast this
  have hF1' : ((i % 8 : ℕ) : ℝ) * 2 ^ 49 ≤ F := by exact_mod_cast hF1
  have hF2' : (F : ℝ) ≤ (((i % 8 : ℕ) : ℝ) + 1) * 2 ^ 49 := by exact_mod_cast hF2.le
  refine ⟨i, by omega, ?_, ?_, ?_, ?_, _, rfl, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    unfold tailI
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, hbw, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rw [hq]; exact le_mul_of_one_le_right hP.le (by rw [le_div_iff₀ (by positivity)]; linarith only [hF0])
  · rw [hq, mul_comm 2]
    exact mul_lt_mul_of_pos_left (by rw [div_lt_iff₀ (by positivity)]; linarith only [hF3]) hP
  · have e : val q - cq i = 2 ^ (i / 8) / 2 ^ 24 * ((2 ^ 52 + (F : ℝ)) / 2 ^ 52 - (1 + (2 * ((i % 8 : ℕ) : ℝ) + 1) / 16)) := by
      rw [hq]; unfold cq; push_cast; ring
    have e2 : ((rq i : ℚ) : ℝ) = 2 ^ (i / 8) / 2 ^ 24 * (1 / 16) := by unfold rq; push_cast; ring
    rw [e, e2, abs_mul, abs_of_pos hP]
    refine mul_le_mul_of_nonneg_left ?_ hP.le
    rw [abs_le]
    constructor
    · linarith only [hF1']
    · linarith only [hF2']
  · have hw : ((bits64 q &&& 0xfffe000000000000#64) ||| 0x1000000000000#64).toNat =
        (if false = true then 2 ^ 63 else 0) + (999 + i / 8) * 2 ^ 52 + (i % 8 * 2 ^ 49 + 2 ^ 48) := by
      rw [BitVec.toNat_or, and_hi, hbw, show (0x1000000000000#64).toNat = 2 ^ 48 from rfl, ← Nat.shiftLeft_eq,
        ← Nat.shiftLeft_add_eq_or_of_lt (by norm_num), Nat.shiftLeft_eq, ite_eq_right (by simp)]
      omega
    unfold d64
    rw [hw]
    obtain ⟨f, v⟩ := val_ofNatBits_normal false (999 + i / 8) (i % 8 * 2 ^ 49 + 2 ^ 48) (by omega) (by omega) (by omega)
    refine ⟨f, v.trans ?_⟩
    have : ((999 + i / 8 : ℕ) : ℤ) - 1075 = ((i / 8 : ℕ) : ℤ) - 76 := by push_cast; ring
    rw [this, zpow_sub₀ (by norm_num), zpow_natCast, ite_eq_right (by simp)]
    unfold cq
    push_cast
    ring

/-- The row of `z²`: the magic number rounds it to `j/128`. -/
theorem cen_cell {z : Binary64} (fz : Fin64 z) (h : |val z| ≤ 1 / 2) :
    ∃ j : ℕ, j ≤ 32 ∧ cenI z = BitVec.ofNat 64 (184 + j) ∧ |val z ^ 2 - (j : ℝ) / 128| ≤ (rc : ℝ) ∧
      Rel (cenT z) (val z ^ 2 - (j : ℝ) / 128) rc (1 / 2 ^ 44) := by
  obtain ⟨fB, vB⟩ := of_decodes (w := wB) (q := 3 / 2 * 2 ^ 45) (by decide +kernel)
  obtain ⟨fq, eq, -⟩ := rn_mul fz fz h h (by norm_num)
  have hzz : |val z * val z| ≤ 1 / 4 := by have := pm h h; linarith only [this]
  have eq := weaken_η eq
  have hs0 : 0 ≤ val z * val z := mul_self_nonneg _
  rw [abs_of_nonneg hs0] at eq hzz
  -- `z*z ≥ 0`
  have hq0 : 0 ≤ val (z * z) := by
    rw [mul_val fq]
    exact roundAt_nonneg hs0
  set Q := val (z * z) with hQ
  obtain ⟨q1, q2⟩ := abs_le.1 eq
  have hQ1 : Q ≤ 1 / 4 + 1 / 2 ^ 50 := by linarith only [q2, hzz]
  have vB' : val (f64w wB) = 3 / 2 * 2 ^ 45 := by rw [vB]; push_cast; ring
  -- the sum
  have fs : Fin64 (z * z + f64w wB) := add_fin fq fB (by
    rw [vB']
    have : |val (z * z) + 3 / 2 * 2 ^ 45| ≤ 2 ^ 64 := by
      rw [abs_of_nonneg (by linarith only [hq0])]; linarith only [hQ1]
    exact this.trans two64_le)
  have es : |val (z * z + f64w wB) - (Q + 3 / 2 * 2 ^ 45)| ≤ 1 / 256 := by
    have := rnd_half (z := Q + 3 / 2 * 2 ^ 45) 46 (by norm_num) (by
      rw [abs_of_nonneg (by linarith only [hq0])]; norm_num; linarith only [hQ1])
    rw [add_val fs, vB']
    exact this.trans (by norm_num)
  set S := val (z * z + f64w wB) with hS
  obtain ⟨e1, e2⟩ := abs_le.1 es
  have hSp : 0 < S := by linarith only [e1, hq0]
  -- its word
  set W := ExecFloat.Binary.toNatBits (z * z + f64w wB) with hW
  have hlt := toNatBits_lt64 (z * z + f64w wB)
  have hsg : W < 2 ^ 63 := by
    by_contra hge
    have := (val_word_sign _ fs).2.1 (by omega)
    linarith only [this, hSp]
  have hmod : W % 2 ^ 63 = W := Nat.mod_eq_of_lt hsg
  have w0 : 0x42c0000000000000 ≤ W := by
    by_contra hge
    have := (word_cmp fs (c := 0x42c0000000000000) (by norm_num)).1 (by rw [hmod]; omega)
    have e : wordAbs 0x42c0000000000000 = 2 ^ 45 := by unfold wordAbs; norm_num
    rw [e, abs_of_pos hSp] at this; linarith only [this, e1, hq0]
  have w1 : W < 0x42d0000000000000 := by
    by_contra hge
    have := word_ge fs (c := 0x42d0000000000000) (by norm_num) (by rw [hmod]; exact hge)
    have e : wordAbs 0x42d0000000000000 = 2 ^ 46 := by unfold wordAbs; norm_num
    rw [e, abs_of_pos hSp] at this; linarith only [this, e2, hQ1]
  have hv := val_word fs (by rw [hmod]; omega)
  rw [hmod, ite_eq_left hsg, one_mul] at hv
  obtain ⟨F, hF⟩ : ∃ F, F = W % 2 ^ 52 := ⟨_, rfl⟩
  have hSF : S = (2 ^ 52 + (F : ℝ)) / 128 := by
    refine hv.trans ?_
    unfold wordAbs
    rw [show W / 2 ^ 52 = 1068 by omega, ← hF]
    push_cast; norm_num; ring
  have hF51 : 2 ^ 51 ≤ F := by
    have : (2 ^ 51 : ℝ) < F + 1 := by linarith only [hSF, e1, hq0]
    have : 2 ^ 51 < F + 1 := by exact_mod_cast this
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hF51
  have hSj : S = 3 / 2 * 2 ^ 45 + (j : ℝ) / 128 := by rw [hSF, hj]; push_cast; ring
  have hj32 : j ≤ 32 := by
    have : (j : ℝ) < 33 := by linarith only [hSj, e2, hQ1]
    have : j < 33 := by exact_mod_cast this
    omega
  have hjQ : |Q - (j : ℝ) / 128| ≤ 1 / 256 := by
    rw [abs_sub_comm]; rw [hSj] at es
    refine le_of_eq_of_le ?_ es
    congr 1; ring
  -- the difference
  have fd : Fin64 (z * z + f64w wB - f64w wB) := sub_fin fs fB (by
    rw [vB', ← hS, hSj, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    have : (j : ℝ) ≤ 32 := by exact_mod_cast hj32
    exact (by linarith only [this] : (j : ℝ) / 128 ≤ 2 ^ 64).trans two64_le)
  have vd : val (z * z + f64w wB - f64w wB) = (j : ℝ) / 128 := by
    rw [sub_val fd, vB', ← hS, hSj, add_sub_cancel_left]
    apply roundAt_of_onGrid
    refine ⟨j, -7, by norm_num; ring, ?_, by norm_num⟩
    rw [Nat.abs_cast]; exact_mod_cast (by omega : j < 2 ^ 53)
  have hj1 : |(j : ℝ) / 128| ≤ 1 := by
    have : (j : ℝ) ≤ 32 := by exact_mod_cast hj32
    rw [abs_of_nonneg (by positivity)]; linarith only [this]
  obtain ⟨ft, et, -⟩ := rn_sub fq fd (A := 1) (B := 1) (by rw [← hQ, abs_of_nonneg hq0]; linarith only [hQ1])
    (by rw [vd]; exact hj1) (by norm_num)
  have et := weaken_η et
  rw [vd, ← hQ] at et
  have hX : |val z ^ 2 - (j : ℝ) / 128| ≤ 1 / 256 + 1 / 2 ^ 54 := by
    have := abs_sub_le (val z ^ 2) Q ((j : ℝ) / 128)
    have h3 : |val z ^ 2 - Q| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 200 := by
      rw [abs_sub_comm, pow_two]; linarith only [eq, hzz]
    linarith only [this, h3, hjQ]
  have hrc : ((rc : ℚ) : ℝ) = 1 / 2 ^ 8 * (1 + 1 / 2 ^ 20) := by unfold rc; push_cast; ring
  refine ⟨j, hj32, ?_, ?_, ft, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    unfold cenI
    rw [BitVec.toNat_add, BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      sp64_bits, ← hW, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rw [hrc]; exact hX.trans (by norm_num)
  · rw [hrc]; exact hX.trans (by norm_num)
  · rw [hrc]
    have := abs_sub_le (val (cenT z)) (Q - (j : ℝ) / 128) (val z ^ 2 - (j : ℝ) / 128)
    have h3 : |Q - (j : ℝ) / 128 - (val z ^ 2 - (j : ℝ) / 128)| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 200 := by
      rw [sub_sub_sub_cancel_right, pow_two]; linarith only [eq, hzz]
    have h4 : |val (cenT z) - (Q - (j : ℝ) / 128)| ≤ 1 / 9007199254740992 * |Q - (j : ℝ) / 128| + 1 / 2 ^ 200 := et
    linarith only [this, h3, h4, hjQ]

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
  obtain ⟨j, hj, hi, hX, hR⟩ := cen_cell fz h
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

/-- `±1`, the sign of `z`. -/
private theorem sgn_val {z : Binary64} (fz : Fin64 z) (hz : val z ≠ 0) :
    Fin64 (d64 (0x3ff0000000000000#64 ||| (bits64 z &&& wSgn64)).toNat) ∧
      val (d64 (0x3ff0000000000000#64 ||| (bits64 z &&& wSgn64)).toNat) = if val z < 0 then -1 else 1 := by
  obtain ⟨s1, s2, -, -⟩ := val_word_sign z fz
  have hm : bits64 z &&& wSgn64 = if ExecFloat.Binary.toNatBits z < 2 ^ 63 then 0#64 else 0x8000000000000000#64 :=
    sp64_sign_mask _ (toNatBits_lt64 z)
  rw [hm]
  by_cases h : ExecFloat.Binary.toNatBits z < 2 ^ 63
  · rw [ite_eq_left h, ite_eq_right (not_lt.2 (s1 h))]
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨f, v.trans (by norm_num)⟩
  · rw [ite_eq_right h, ite_eq_left (lt_of_le_of_ne (s2 (not_lt.1 h)) hz)]
    obtain ⟨f, v⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
    exact ⟨f, v.trans (by norm_num)⟩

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

/-- `t = q - c` near `X`. -/
private theorem tail_rel {q c : Binary64} {i : ℕ} {S : ℝ} (fq : Fin64 q) (fc : Fin64 c) (hc : val c = cq i)
    (hq : |val q - cq i| ≤ rq i) (hi : i < 248) (h : |val q - S| ≤ 320 / 2 ^ 53 * rq i) :
    |S - cq i| ≤ rr i ∧ Rel (q - c) (S - cq i) (rr i) (1 / 2 ^ 44) := by
  have hrq : ((rq i : ℚ) : ℝ) = 2 ^ (i / 8) / 2 ^ 28 := by unfold rq; push_cast; ring
  have hrr : ((rr i : ℚ) : ℝ) = rq i * (1 + 1 / 2 ^ 20) := by unfold rr; push_cast; ring
  have hr0 : (1 : ℝ) / 2 ^ 28 ≤ rq i := by
    rw [hrq]; exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
  have hr1 : ((rq i : ℚ) : ℝ) ≤ 2 ^ 3 := by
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
  obtain ⟨i, hi, hiI, b1, b2, hq, c, hct, fc, vc⟩ := tail_cell fq h0 (by linarith only [h1])
  have hi' : i < 184 := by
    by_contra k
    have : (2 : ℝ) ^ 23 ≤ 2 ^ (i / 8) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [this, b1, h1]
  have hr0 : (0 : ℝ) ≤ rq i := (abs_nonneg _).trans hq
  obtain ⟨hX, hR⟩ := tail_rel fq fc vc hq hi (S := val q) (by rw [sub_self, abs_zero]; positivity)
  have hrow := hT.u i hi' _ hX
  rw [add_sub_cancel] at hrow
  exact ker_tail nf fz h hiI hrow (hct ▸ hR) hl hh

/-- **A tail from `q ≈ S = -ln U`.** -/
theorem ker_s (hT : Rows T) (nf : Bool) {q z : Binary64} (fz : Fin64 z) (h : 1 / 2 < |val z|) (fq : Fin64 q)
    {S : ℝ} (hS : |val q - S| ≤ 9 / 2 ^ 53 * S) (h0 : 161 / 10 ≤ S) (h1 : S ≤ 110)
    (hl : 1 / 2 ^ 200 ≤ erfcInv (Real.exp (-S))) (hh : erfcInv (Real.exp (-S)) ≤ 2 ^ 20) :
    Fin64 (kerF nf T q z) ∧ |val (kerF nf T q z) - (if val z < 0 then -1 else 1) * erfcInv (Real.exp (-S))| ≤
      (1 / 2 ^ 40 + 1 / 2 ^ 50) * erfcInv (Real.exp (-S)) := by
  obtain ⟨g1, g2⟩ := abs_le.1 hS
  have q0 : 16 ≤ val q := by linarith only [g1, h0]
  have q1 : val q ≤ 111 := by linarith only [g2, h1]
  obtain ⟨i, hi, hiI, b1, b2, hq, c, hct, fc, vc⟩ := tail_cell fq (by linarith only [q0]) (by linarith only [q1])
  have hrq : ((rq i : ℚ) : ℝ) = 2 ^ (i / 8) / 2 ^ 28 := by unfold rq; push_cast; ring
  have hi0 : 224 ≤ i := by
    by_contra k
    have : (2 : ℝ) ^ (i / 8) ≤ 2 ^ 27 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [this, b2, q0]
  have hi1 : i < 246 := by
    by_contra k
    obtain ⟨d1, d2⟩ := abs_le.1 hq
    have e1 : i / 8 = 30 := by omega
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
  exact ker_tail nf fz h hiI hrow (hct ▸ hR) hl hh

end Mathri.Special.Erfinv.F32.Row
