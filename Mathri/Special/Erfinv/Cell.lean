/-
The cells of the kernels of `erf⁻¹` (`Mathri.Special.Erfinv.F32.Row.Fn`, `Mathri.Special.Erfinv.F64.Row.Fn`):

* `|z| ≤ 1/2`: `z²` next to a multiple `j/128`, that adding `wB` leaves in the low bits (`cen_cell`);
* of a tail `q`, 8 to a binade, from the first bits of its word (`tail_cell`). The cell `i` has the middle
  `cq i` and the half-width `rq i`; `i = 0` starts at `2^-24`.
-/
module

public import Mathri.F64.Word
import Mathri.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Near
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Ovf
import Mathri.Special.Erfinv.F64.Tail

@[expose] public section

namespace Mathri.Special.Erfinv

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1.5·2^45`: added to `z²`, it leaves `128·z²`, rounded, in the low bits. -/
abbrev wB : ℕ := 0x42c8000000000000

/-- `z²` less its multiple of `1/128`. -/
def cenT (z : Binary64) : Binary64 := z * z - (z * z + f64w wB - f64w wB)
/-- The middle of the cell of a tail with the word `w`. -/
def midW (w : BitVec 64) : Binary64 := d64 ((w &&& 0xfffe000000000000#64) ||| 0x1000000000000#64).toNat
/-- `q` less the middle of its cell. -/
def tailT (q : Binary64) : Binary64 := q - midW (bits64 q)

/-- The coefficient `k` of the row that starts at the word `r`. -/
def coefW (T : List (BitVec 64)) (r : BitVec 32) (k : ℕ) : Binary64 :=
  d64 (T.getD ((r + BitVec.ofNat 32 k).toNat % T.length) 0).toNat

/-- The middle of the cell `i`. -/
def cq (i : ℕ) : ℚ := 2 ^ (i / 8) / 2 ^ 24 * (1 + (2 * (i % 8 : ℕ) + 1) / 16)
/-- Its half-width. -/
def rq (i : ℕ) : ℚ := 2 ^ (i / 8) / 2 ^ 28
/-- The radius of the checks, a little more. -/
def rr (i : ℕ) : ℚ := rq i * (1 + 1 / 2 ^ 20)
/-- That of the rows of `z²`. -/
def rc : ℚ := 1 / 2 ^ 8 * (1 + 1 / 2 ^ 20)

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
theorem tail_cell {q : Binary64} (fq : Fin64 q) (h0 : 1 / 2 ^ 24 ≤ val q) (h1 : val q < 1024) :
    ∃ i : ℕ, i < 272 ∧ bits64 q >>> 49 = BitVec.ofNat 64 (7992 + i) ∧ (2 : ℝ) ^ (i / 8) / 2 ^ 24 ≤ val q ∧
      val q < 2 * (2 ^ (i / 8) / 2 ^ 24) ∧ |val q - cq i| ≤ rq i ∧
      Fin64 (midW (bits64 q)) ∧ val (midW (bits64 q)) = cq i := by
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
  have w1 : W < 0x4090000000000000 := by
    by_contra hge
    have := word_ge fq (c := 0x4090000000000000) (by norm_num) (by rw [hmod]; exact hge)
    have e : wordAbs 0x4090000000000000 = 1024 := by unfold wordAbs; norm_num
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
  refine ⟨i, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hbw, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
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
    unfold midW d64
    rw [hw]
    obtain ⟨f, v⟩ := val_ofNatBits_normal false (999 + i / 8) (i % 8 * 2 ^ 49 + 2 ^ 48) (by omega) (by omega) (by omega)
    refine ⟨f, v.trans ?_⟩
    have : ((999 + i / 8 : ℕ) : ℤ) - 1075 = ((i / 8 : ℕ) : ℤ) - 76 := by push_cast; ring
    rw [this, zpow_sub₀ (by norm_num), zpow_natCast, ite_eq_right (by simp)]
    unfold cq
    push_cast
    ring

/-- The word of a sum with `wB`: its low bits hold the multiple of `1/128` that the sum is above `wB`. -/
theorem magic_word {s : Binary64} (fs : Fin64 s) (h0 : 3 / 2 * 2 ^ 45 - 1 / 256 ≤ val s)
    (h1 : val s < 3 / 2 * 2 ^ 45 + 33 / 128) :
    ∃ j : ℕ, j ≤ 32 ∧ val s = 3 / 2 * 2 ^ 45 + (j : ℝ) / 128 ∧ bits64 s &&& 63#64 = BitVec.ofNat 64 j := by
  have hSp : 0 < val s := lt_of_lt_of_le (by norm_num) h0
  set S := val s with hS
  set W := ExecFloat.Binary.toNatBits s with hW
  have hlt := toNatBits_lt64 s
  have hsg : W < 2 ^ 63 := by
    by_contra hge
    have := (val_word_sign _ fs).2.1 (by omega)
    linarith only [this, hSp, hS]
  have hmod : W % 2 ^ 63 = W := Nat.mod_eq_of_lt hsg
  have w0 : 0x42c0000000000000 ≤ W := by
    by_contra hge
    have := (word_cmp fs (c := 0x42c0000000000000) (by norm_num)).1 (by rw [hmod]; omega)
    have e : wordAbs 0x42c0000000000000 = 2 ^ 45 := by unfold wordAbs; norm_num
    rw [e, ← hS, abs_of_pos hSp] at this
    linarith only [this, h0, (by norm_num : (2 : ℝ) ^ 45 ≤ 3 / 2 * 2 ^ 45 - 1 / 256)]
  have w1 : W < 0x42d0000000000000 := by
    by_contra hge
    have := word_ge fs (c := 0x42d0000000000000) (by norm_num) (by rw [hmod]; exact hge)
    have e : wordAbs 0x42d0000000000000 = 2 ^ 46 := by unfold wordAbs; norm_num
    rw [e, ← hS, abs_of_pos hSp] at this
    linarith only [this, h1, (by norm_num : (3 : ℝ) / 2 * 2 ^ 45 + 33 / 128 ≤ 2 ^ 46)]
  have hv := val_word fs (by rw [hmod]; omega)
  rw [hmod, ite_eq_left hsg, one_mul] at hv
  obtain ⟨F, hF⟩ : ∃ F, F = W % 2 ^ 52 := ⟨_, rfl⟩
  have hSF : S = (2 ^ 52 + (F : ℝ)) / 128 := by
    refine hv.trans ?_
    unfold wordAbs
    rw [show W / 2 ^ 52 = 1068 by omega, ← hF]
    push_cast; norm_num; ring
  have hF51 : 2 ^ 51 ≤ F := by
    have : (2 ^ 51 : ℝ) < F + 1 := by linarith only [hSF, h0]
    have : 2 ^ 51 < F + 1 := by exact_mod_cast this
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hF51
  have hSj : S = 3 / 2 * 2 ^ 45 + (j : ℝ) / 128 := by rw [hSF, hj]; push_cast; ring
  have hj32 : j ≤ 32 := by
    have : (j : ℝ) < 33 := by linarith only [hSj, h1]
    have : j < 33 := by exact_mod_cast this
    omega
  refine ⟨j, hj32, hSj, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    sp64_bits, ← hW, BitVec.toNat_ofNat]
  omega

/-- The row of `z²`: the magic number rounds it to `j/128`. -/
theorem cen_cell {z : Binary64} (fz : Fin64 z) (h : |val z| ≤ 1 / 2) :
    ∃ j : ℕ, j ≤ 32 ∧ bits64 (z * z + f64w wB) &&& 63#64 = BitVec.ofNat 64 j ∧
      |val z ^ 2 - (j : ℝ) / 128| ≤ (rc : ℝ) ∧ Fin64 (cenT z) ∧
      |val (cenT z) - (val z ^ 2 - (j : ℝ) / 128)| ≤ 9 / 2 ^ 58 ∧ |val (cenT z)| ≤ (rc : ℝ) := by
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
  obtain ⟨j, hj32, hSj, hjw⟩ := magic_word fs (by linarith only [e1, hq0, hS])
    (by linarith only [e2, hQ1, hS])
  rw [← hS] at hSj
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
  have hd : |val (cenT z) - (val z ^ 2 - (j : ℝ) / 128)| ≤ 9 / 2 ^ 58 := by
    have := abs_sub_le (val (cenT z)) (Q - (j : ℝ) / 128) (val z ^ 2 - (j : ℝ) / 128)
    have h3 : |Q - (j : ℝ) / 128 - (val z ^ 2 - (j : ℝ) / 128)| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 200 := by
      rw [sub_sub_sub_cancel_right, pow_two]; linarith only [eq, hzz]
    have h4 : |val (cenT z) - (Q - (j : ℝ) / 128)| ≤ 1 / 9007199254740992 * |Q - (j : ℝ) / 128| + 1 / 2 ^ 200 := et
    linarith only [this, h3, h4, hjQ]
  refine ⟨j, hj32, hjw, ?_, ft, hd, ?_⟩
  · rw [hrc]; exact hX.trans (by norm_num)
  · have := abs_sub_abs_le_abs_sub (val (cenT z)) (val z ^ 2 - (j : ℝ) / 128)
    rw [hrc]; linarith only [this, hd, hX]

/-- `±1`, the sign of `z`. -/
theorem sgn_val {z : Binary64} (fz : Fin64 z) (hz : val z ≠ 0) :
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

end Mathri.Special.Erfinv
