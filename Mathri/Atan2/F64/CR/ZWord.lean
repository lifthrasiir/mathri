/-
The words of the two-stage binary64 `atan2` and `atan2pi`: from finite nonzero operands in the first
stage's range (`Mathri.Atan2.z2In`) to the arguments of the kernel, their row, quadrant constant and
sign (`z2_arg`), given what the function's tables hold (`Z2Inst`).
-/
module

public import Mathri.Atan2.F64.CR.ZKerF
public import Mathri.Atan2.F64.CR.ZTab
public import Mathri.Real.Atan2
import Mathri.Atan2.F64.Word
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.SignBit
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-! ## The quadrants, on real numbers -/

/-- The sign of the angle: `nx`, `ny` for `x < 0`, `y < 0`, `gt` for `|x| < |y|`. -/
def z2σ (nx ny gt : Bool) : ℝ := if (nx ^^ ny ^^ gt) = true then -1 else 1

/-- The constant of the quadrant and octant. -/
noncomputable def z2Cs (κ : ℝ) (nx ny gt : Bool) : ℝ :=
  (if ny = true then -1 else 1) * (κ * (if gt = true then Real.pi / 2 else if nx = true then Real.pi else 0))

theorem z2_quad {κ y x : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hy : y ≠ 0) (hx : x ≠ 0) {nx ny gt : Bool}
    (hnx : nx = true ↔ x < 0) (hny : ny = true ↔ y < 0) (hgt : gt = true ↔ |x| < |y|) :
    κ * atan2R y x = z2Cs κ nx ny gt + z2σ nx ny gt *
        (κ * Real.arctan ((if gt = true then |x| else |y|) / (if gt = true then |y| else |x|))) ∧
      κ * Real.arctan ((if gt = true then |x| else |y|) / (if gt = true then |y| else |x|)) ≤
        |κ * atan2R y x| ∧
      (z2Cs κ nx ny gt = 0 ∨ 3 / 4 * κ ≤ |κ * atan2R y x|) ∧ |κ * atan2R y x| ≤ 4 := by
  have hX := abs_pos.2 hx
  have hY := abs_pos.2 hy
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have e0 : atan2R y x = (if ny = true then -1 else 1) *
      (if nx = true then Real.pi - Real.arctan (|y| / |x|) else Real.arctan (|y| / |x|)) := by
    rw [Mathri.Real.atan2R_abs hy hx]
    have h1 : (0 < y) ↔ ¬ ny = true := by
      rw [hny, not_lt]; exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm hy)⟩
    have h2 : (0 < x) ↔ ¬ nx = true := by
      rw [hnx, not_lt]; exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm hx)⟩
    simp only [h1, h2, ite_not]
  have hA : ∃ A : ℝ, 0 ≤ A ∧ A ≤ Real.pi / 4 ∧
      Real.arctan ((if gt = true then |x| else |y|) / (if gt = true then |y| else |x|)) = A ∧
      Real.arctan (|y| / |x|) = if gt = true then Real.pi / 2 - A else A := by
    refine ⟨_, Real.arctan_nonneg.2 (by split_ifs <;> positivity),
      Mathri.Real.arctan_le_pi_div_four ?_, rfl, ?_⟩
    · split_ifs with h
      · rw [div_le_one hY]; exact (hgt.1 h).le
      · rw [div_le_one hX]; exact not_lt.1 fun h' => h (hgt.2 h')
    · split_ifs with h
      · rw [Mathri.Real.arctan_eq_pi_div_two_sub_inv (div_pos hY hX), one_div_div]
      · rfl
  obtain ⟨A, hA0, hA1, eA, eB⟩ := hA
  rw [eA, e0, eB]
  obtain ⟨M, hM, m1, m2, m3⟩ : ∃ M : ℝ, M = (if nx = true then Real.pi -
      (if gt = true then Real.pi / 2 - A else A) else if gt = true then Real.pi / 2 - A else A) ∧
      A ≤ M ∧ (z2Cs κ nx ny gt = 0 ∨ 3 / 4 ≤ M) ∧ M ≤ 4 := by
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · split_ifs <;> linarith only [hA0, hA1, p1, p2]
    · cases nx <;> cases gt <;> simp only [ite_true, ite_false, Bool.false_eq_true]
      · left; simp [z2Cs]
      all_goals right; linarith only [hA0, hA1, p1, p2]
    · split_ifs <;> linarith only [hA0, hA1, p1, p2]
  have hM0 : 0 ≤ κ * M := mul_nonneg hκ0 (hA0.trans m1)
  have ha : |κ * ((if ny = true then -1 else 1) * M)| = κ * M := by
    rw [show κ * ((if ny = true then -1 else 1) * M) = (if ny = true then -1 else 1) * (κ * M) by ring,
      abs_mul, abs_of_nonneg hM0]
    cases ny <;> simp
  rw [← hM, ha]
  refine ⟨?_, mul_le_mul_of_nonneg_left m1 hκ0, m2.imp id fun h => ?_, ?_⟩
  · rw [hM]; unfold z2Cs z2σ
    cases nx <;> cases ny <;> cases gt <;> simp <;> ring
  · have := mul_le_mul_of_nonneg_left h hκ0; linarith only [this]
  · have := mul_le_mul_of_nonneg_right hκ1 (hA0.trans m1); linarith only [this, m3]

/-! ## The tables -/

/-- The index of the constants. -/
def z2q (nx ny gt : Bool) : ℕ :=
  (if gt = true then 1 else 0) + (if nx = true then 2 else 0) + (if ny = true then 4 else 0)

/-- What a function's tables hold, for the angles over `1/κ`. -/
structure Z2Inst (W : Z2W) (κ : ℝ) : Prop where
  κ0 : 3 / 10 ≤ κ
  κ1 : κ ≤ 1
  len : W.T.length = 1024
  row : ∀ j, j < 256 → Z2Row W.T κ j
  lenC : W.wC.length = 8
  lenCl : W.wCl.length = 8
  con : ∀ nx ny gt : Bool, Z2C κ (d64 (W.wC.getD (z2q nx ny gt) 0).toNat)
    (d64 (W.wCl.getD (z2q nx ny gt) 0).toNat) (z2Cs κ nx ny gt)

/-! ## The words -/

local notation "SG" => (0x8000000000000000#64)

private theorem z2_and_sg (u : BitVec 64) : u &&& SG = if decide (2 ^ 63 ≤ u.toNat) = true then SG else 0 := by
  by_cases h : 2 ^ 63 ≤ u.toNat
  · rw [ite_eq_left (decide_eq_true h)]
    exact and_sign_ge u (by rw [BitVec.lt_def]; exact not_lt.2 h)
  · rw [ite_eq_right (by simpa using h)]
    exact and_sign_lt u (by rw [BitVec.lt_def]; exact not_le.1 h)

private theorem z2_shr63 (u : BitVec 64) : u >>> 63 = if decide (2 ^ 63 ≤ u.toNat) = true then 1 else 0 := by
  have := u.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases h : 2 ^ 63 ≤ u.toNat
  · rw [ite_eq_left (decide_eq_true h)]; show _ = 1; omega
  · rw [ite_eq_right (by simpa using h)]; show _ = 0; omega

private theorem z2_xor_and (a b c : BitVec 64) : (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem z2_sg (ux uy g : BitVec 64) {gt : Bool} (hg : g = if gt = true then 1 else 0) :
    z2Sg ux uy g = if (decide (2 ^ 63 ≤ ux.toNat) ^^ decide (2 ^ 63 ≤ uy.toNat) ^^ gt) = true
      then SG else 0 := by
  unfold z2Sg
  rw [z2_xor_and, z2_xor_and, z2_and_sg ux, z2_and_sg uy, hg]
  cases decide (2 ^ 63 ≤ ux.toNat) <;> cases decide (2 ^ 63 ≤ uy.toNat) <;> cases gt <;> rfl

private theorem z2_qi (ux uy g : BitVec 64) {gt : Bool} (hg : g = if gt = true then 1 else 0) :
    ((z2Qi ux uy g).setWidth 32).toNat % 8 =
      z2q (decide (2 ^ 63 ≤ ux.toNat)) (decide (2 ^ 63 ≤ uy.toNat)) gt := by
  unfold z2Qi
  rw [z2_shr63 ux, z2_shr63 uy, hg]
  cases decide (2 ^ 63 ≤ ux.toNat) <;> cases decide (2 ^ 63 ≤ uy.toNat) <;> cases gt <;> rfl

/-- The sign folded into a word. -/
private theorem z2_flip {a : Binary64} (fa : Fin64 a) (s : Bool) :
    Fin64 (d64 (bits64 a ^^^ (if s = true then SG else 0)).toNat) ∧
      val (d64 (bits64 a ^^^ (if s = true then SG else 0)).toNat) = (if s = true then -1 else 1) * val a := by
  cases s
  · have e : d64 (bits64 a ^^^ (if false = true then SG else 0)).toNat = a := by
      show d64 (bits64 a ^^^ 0#64).toNat = a
      rw [BitVec.xor_zero, sp64_bits]
      exact ExecFloat.Binary.ofNatBits_toNatBits a
    rw [e]; exact ⟨fa, by simp⟩
  · have e : d64 (bits64 a ^^^ (if true = true then SG else 0)).toNat = -a := sp64_xor_neg a
    rw [e]; exact ⟨neg_fin fa, by rw [val_neg fa]; simp⟩

/-- The sign folded into a word of a table. -/
private theorem z2_flipW {w : BitVec 64} (fw : Fin64 (d64 w.toNat)) (s : Bool) :
    Fin64 (d64 (w ^^^ (if s = true then SG else 0)).toNat) ∧
      val (d64 (w ^^^ (if s = true then SG else 0)).toNat) = (if s = true then -1 else 1) * val (d64 w.toNat) := by
  have := z2_flip fw s
  rwa [show bits64 (d64 w.toNat) = w by
    apply BitVec.eq_of_toNat_eq; rw [sp64_bits]; exact toNatBits_ofNatBits_lt _ w.isLt] at this

/-! ## The index -/

theorem z2_LW {w : BitVec 64} (hw : w.toNat < 2 ^ 63) : (z2LW w).toNat = z2Lg w.toNat := by
  unfold z2LW z2Lg z2At
  have e : ((w >>> 45).setWidth 32).toNat % z2Corr.length = w.toNat / 2 ^ 45 % 128 := by
    rw [show z2Corr.length = 128 from rfl, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := z2Corr_le (w.toNat / 2 ^ 45 % 128) (Nat.mod_lt _ (by norm_num))
  omega

private theorem z2_lg_lt {w : ℕ} (hw : w < 2 ^ 63) : z2Lg w < 2 ^ 22 := by
  have := z2Corr_le (w / 2 ^ 45 % 128) (Nat.mod_lt _ (by norm_num))
  unfold z2Lg; omega

private theorem z2_JW {d : BitVec 64} {n : ℕ} (hn : n < 2 ^ 22)
    (hd : d.toNat = n ∨ n = 0 ∧ 2 ^ 64 - 6 ≤ d.toNat) :
    (z2JW d).toNat = 4 * min ((n + 16) / 32) 225 := by
  have e : ((d + 16#64) >>> 5).toNat = (n + 16) / 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold z2JW
  dsimp only
  rw [e, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (225#64).toNat = 225 from rfl]
  by_cases h : (n + 16) / 32 < 225
  · rw [ite_eq_left (decide_eq_true h), e]; omega
  · rw [ite_eq_right (by simpa using h), show (225#64).toNat = 225 from rfl]; omega

/-- **The row** of the magnitudes `lo ≤ hi`. -/
private theorem z2_Idx {lo hi : BitVec 64} (h1 : lo.toNat < 2 ^ 63) (h2 : hi.toNat < 2 ^ 63)
    (h : wordAbs lo.toNat ≤ wordAbs hi.toNat) :
    (z2Idx lo hi).toNat = 4 * min ((z2D lo.toNat hi.toNat + 16) / 32) 225 := by
  have m := z2_lg_le h
  have l1 := z2_lg_lt h1
  have l2 := z2_lg_lt h2
  have k1 := z2_LW h1
  have k2 := z2_LW h2
  unfold z2Idx
  refine z2_JW (n := z2D lo.toNat hi.toNat) (by unfold z2D; omega) ?_
  rw [BitVec.toNat_sub, k1, k2]
  unfold z2D
  omega

/-- The distance of the logarithms, from that of the words. -/
private theorem z2_D_le {lo hi : ℕ} (h : hi ≤ lo + 55 * 2 ^ 52) : z2D lo hi ≤ 57343 := by
  have := z2Corr_le (hi / 2 ^ 45 % 128) (Nat.mod_lt _ (by norm_num))
  unfold z2D z2Lg; omega

private theorem z2_At {T : List (BitVec 64)} (hT : T.length = 1024) {i : BitVec 64} {n : ℕ}
    (hi : i.toNat = n) (hn : n < 1024) : z2At T i = T.getD n 0 := by
  unfold z2At
  rw [hT, BitVec.toNat_setWidth, hi]
  congr 1; omega

private theorem z2_gt {wx wy : BitVec 64} (hx : wx.toNat < 2 ^ 63) (hy : wy.toNat < 2 ^ 63) :
    (wx - wy) >>> 63 = if decide (wx.toNat < wy.toNat) = true then 1 else 0 := by
  rw [z2_shr63]
  have : 2 ^ 63 ≤ (wx - wy).toNat ↔ wx.toNat < wy.toNat := by rw [BitVec.toNat_sub]; omega
  rw [decide_eq_decide.2 this]

/-! ## The arguments of the kernel -/

/-- What the operands' words give. -/
private theorem z2_word {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0)
    (h : ((absW x) - 0x2000000000000000#64).toNat < 0x4000000000000000) :
    2 ^ 52 ≤ (absW x).toNat ∧ (absW x).toNat < 0x7ff0000000000000 ∧ Fin64 (d64 (absW x).toNat) ∧
      val (d64 (absW x).toNat) = |val x| ∧ |val x| = wordAbs (absW x).toNat ∧
      1 / 2 ^ 600 ≤ |val x| ∧ |val x| ≤ 2 ^ 600 ∧
      (decide (2 ^ 63 ≤ (bits64 x).toNat) = true ↔ val x < 0) := by
  have hw := sp64_absW x
  rw [BitVec.toNat_sub, hw] at h
  simp only [BitVec.toNat_ofNat] at h
  have hlt := w64_fin hx
  obtain ⟨fa, -, va⟩ := w64_abs hx
  have hv := (w64_val_normal (w := ExecFloat.Binary.toNatBits x % 2 ^ 63) (by omega) hlt)
  rw [va] at hv
  rw [hw, va]
  obtain ⟨b1, b2⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits x % 2 ^ 63)
  refine ⟨by omega, hlt, fa, rfl, hv, ?_, ?_, ?_⟩
  · rw [hv]; refine le_trans ?_ b1
    rw [show (1 : ℝ) / 2 ^ 600 = 2 ^ (-600 : ℤ) by rw [zpow_neg]; norm_cast; rw [one_div]]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · rw [hv]; refine b2.le.trans ?_
    rw [show (2 : ℝ) ^ 600 = 2 ^ (600 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
    rw [decide_eq_true_iff, sp64_bits]
    constructor
    · intro h; exact lt_of_le_of_ne (s1 h) h0
    · intro h; by_contra hc; exact absurd (s0 (not_le.1 hc)) (not_le.2 h)

/-- **The arguments**: in the first stage's range the kernel gets those of `κ·atan2(y, x)`. -/
theorem z2_arg {W : Z2W} {κ : ℝ} (hI : Z2Inst W κ) {y x : Binary64} (hy : Fin64 y) (hx : Fin64 x)
    (hy0 : val y ≠ 0) (hx0 : val x ≠ 0) (hin : z2In y x) :
    ∃ (σ Cs : ℝ) (t h l c cl as bs a b : Binary64),
      Z2Arg κ σ Cs (κ * atan2R (val y) (val x)) t h l c cl as bs a b ∧
        ∀ K, z2SL W K y x = K t h l c cl as bs a b := by
  obtain ⟨h1, h1', h2⟩ := hin
  obtain ⟨x1, x2, fX, vX, wX, xlo, xhi, xs⟩ := z2_word hx hx0 h1
  obtain ⟨y1, y2, fY, vY, wY, ylo, yhi, ys⟩ := z2_word hy hy0 h1'
  have x63 : (absW x).toNat < 2 ^ 63 := by omega
  have y63 : (absW y).toNat < 2 ^ 63 := by omega
  have hg := z2_gt x63 y63
  have hwlt : (absW x).toNat < (absW y).toNat ↔ |val x| < |val y| := by
    constructor
    · intro h; have := w64_lt h y2; rwa [vX, vY] at this
    · intro h; by_contra hc
      rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with hc | hc
      · have := w64_lt hc x2; rw [vX, vY] at this; exact absurd this (not_lt.2 h.le)
      · rw [wX, wY, hc] at h; exact absurd h (lt_irrefl _)
  set gt := decide ((absW x).toNat < (absW y).toNat) with hgt
  have hgt' : gt = true ↔ |val x| < |val y| := by rw [hgt, decide_eq_true_iff]; exact hwlt
  set nx := decide (2 ^ 63 ≤ (bits64 x).toNat) with hnx
  set ny := decide (2 ^ 63 ≤ (bits64 y).toNat) with hny
  obtain ⟨q1, q2, q3, q4⟩ := z2_quad (by linarith only [hI.κ0]) hI.κ1 hy0 hx0 xs ys hgt'
  have hsg := z2_sg (bits64 x) (bits64 y) _ hg
  have hqi := z2_qi (bits64 x) (bits64 y) _ hg
  have hX := abs_pos.2 hx0
  have hY := abs_pos.2 hy0
  -- the smaller and the larger
  have elo : flatLo y x = if gt = true then absW x else absW y := by
    unfold flatLo; rw [hgt]; simp only [decide_eq_true_eq]
  have ehi : flatHi y x = if gt = true then absW y else absW x := by
    unfold flatHi; rw [hgt]; simp only [decide_eq_true_eq]
  obtain ⟨a, ha⟩ : ∃ a, a = d64 (flatLo y x).toNat := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = d64 (flatHi y x).toNat := ⟨_, rfl⟩
  have fa : Fin64 a := by rw [ha, elo]; split_ifs <;> assumption
  have fb : Fin64 b := by rw [hb, ehi]; split_ifs <;> assumption
  have va : val a = if gt = true then |val x| else |val y| := by rw [ha, elo]; split_ifs <;> assumption
  have vb : val b = if gt = true then |val y| else |val x| := by rw [hb, ehi]; split_ifs <;> assumption
  have a0 : 0 < val a := by rw [va]; split_ifs <;> assumption
  have ab : val a ≤ val b := by
    rw [va, vb]; split_ifs with h
    · exact (hgt'.1 h).le
    · exact not_lt.1 fun h' => h (hgt'.2 h')
  have b0 : 1 / 2 ^ 600 ≤ val b := by rw [vb]; split_ifs <;> assumption
  have b1 : val b ≤ 2 ^ 600 := by rw [vb]; split_ifs <;> assumption
  -- the quotient and the row
  have ea : val a = wordAbs (flatLo y x).toNat := by rw [va, elo]; split_ifs <;> assumption
  have eb : val b = wordAbs (flatHi y x).toNat := by rw [vb, ehi]; split_ifs <;> assumption
  have hab : wordAbs (flatLo y x).toNat ≤ wordAbs (flatHi y x).toNat := by rw [← ea, ← eb]; exact ab
  have hD := z2_D_le h2
  have hq0 : 1 / 2 ^ 60 ≤ val a / val b := by
    rw [ea, eb]; exact z2_low hab rfl (by omega)
  have hJ := z2_Idx (by rw [elo]; split_ifs <;> assumption) (by rw [ehi]; split_ifs <;> assumption) hab
  set j := min ((z2D (flatLo y x).toNat (flatHi y x).toNat + 16) / 32) 225 with hj
  have hj1 : j ≤ 225 := min_le_right _ _
  obtain ⟨ft, fh, fl, t, h, l, vt, vh, vl, hg24, hr⟩ := hI.row j (by omega)
  obtain ⟨fh', vh'⟩ := z2_flipW fh (nx ^^ ny ^^ gt)
  obtain ⟨fl', vl'⟩ := z2_flipW fl (nx ^^ ny ^^ gt)
  obtain ⟨fas, vas⟩ := z2_flip fa (nx ^^ ny ^^ gt)
  obtain ⟨fbs, vbs⟩ := z2_flip fb (nx ^^ ny ^^ gt)
  rw [vh] at vh'
  rw [vl] at vl'
  change _ = z2σ nx ny gt * _ at vh' vl' vas vbs
  have hσ : z2σ nx ny gt = 1 ∨ z2σ nx ny gt = -1 := by unfold z2σ; split_ifs <;> simp
  have hσa : ∀ v, |z2σ nx ny gt * v| = |v| := fun v => by rcases hσ with h | h <;> rw [h] <;> simp
  rw [← va, ← vb] at q1 q2
  refine ⟨z2σ nx ny gt, z2Cs κ nx ny gt, _, _, _, _, _, _, _, a, b,
    { hσ := hσ, ft := ft, fh := fh', fl := fl', fas := fas, fbs := fbs, fa := fa, fb := fb, va := vas,
      vb := vbs, a0 := a0, ab := ab, b0 := b0, b1 := b1, q0 := hq0, gt := by rw [vt]; exact hg24, at_ := ?_, hC := hI.con nx ny gt,
      hf := q1, hAF := q2, hCF := q3, hF1 := q4 }, fun K => ?_⟩
  · rw [vt, vh', vl']
    rcases hr with ⟨hj2, t0, t1, r1, r2, r3, r4, r5⟩ | ⟨hj2, t0, r1, r2⟩
    · right
      refine ⟨z2_t_lo t0 hj2 r1, t1, ?_, ?_, ?_⟩
      · rw [ea, eb]; exact z2_near hab (by omega) t0 r1 r2
      · rw [show z2σ nx ny gt * h + z2σ nx ny gt * l - z2σ nx ny gt * (κ * Real.arctan t) =
          z2σ nx ny gt * (h + l - κ * Real.arctan t) by ring, hσa]
        exact r5
      · rw [hσa, hσa, abs_of_pos r3]; exact r4
    · left
      refine ⟨t0, by rw [r1, mul_zero], by rw [r2, mul_zero], ?_⟩
      rw [ea, eb]; exact z2_far hab rfl (by omega)
  · unfold z2SL z2Body
    dsimp only
    have i1 : (z2Idx (flatLo y x) (flatHi y x) + 1#64).toNat = 4 * j + 1 := by
      rw [BitVec.toNat_add, hJ, show (1#64).toNat = 1 from rfl]; omega
    have i2 : (z2Idx (flatLo y x) (flatHi y x) + 2#64).toNat = 4 * j + 2 := by
      rw [BitVec.toNat_add, hJ, show (2#64).toNat = 2 from rfl]; omega
    rw [hsg, ← ha, ← hb, show flatLo y x ^^^ _ = bits64 a ^^^ _ by rw [ha, bits_d64],
      show flatHi y x ^^^ _ = bits64 b ^^^ _ by rw [hb, bits_d64],
      z2_At hI.len hJ (by omega), z2_At hI.len i1 (by omega),
      z2_At hI.len i2 (by omega)]
    unfold z2At
    rw [hI.lenC, hI.lenCl, hqi]

/-- The constant of the other sign, on words with the sign bit set. -/
theorem Z2C.neg {κ Cs : ℝ} {w wl : ℕ} (h : Z2C κ (d64 w) (d64 wl) Cs) (hw : w < 2 ^ 63)
    (hl : wl < 2 ^ 63) : Z2C κ (d64 (w + 2 ^ 63)) (d64 (wl + 2 ^ 63)) (-Cs) := by
  have e : ∀ v : ℕ, v < 2 ^ 63 → d64 (v + 2 ^ 63) = -(d64 v) := fun v hv => by
    rw [← sp64_xor_neg]
    have := toNat_xor_sign64 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (d64 v)))
    rw [this, toNatBits_ofNatBits_lt v (by omega), BitVec.toNat_ofNat,
      show (v % 2 ^ 64 + 2 ^ 63) % 2 ^ 64 = v + 2 ^ 63 by omega]
  rw [e w hw, e wl hl]
  obtain ⟨f, fl, h⟩ := h
  refine ⟨neg_fin f, neg_fin fl, ?_⟩
  rw [val_neg f, val_neg fl]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨by rw [h1, neg_zero], by rw [h2, neg_zero], by rw [h3, neg_zero]⟩
  · refine Or.inr ⟨?_, by rwa [abs_neg], by rwa [abs_neg], by rwa [abs_neg]⟩
    rw [show -val (d64 w) + -val (d64 wl) - -Cs = -(val (d64 w) + val (d64 wl) - Cs) by ring, abs_neg]
    exact h1

end Mathri.Atan2
