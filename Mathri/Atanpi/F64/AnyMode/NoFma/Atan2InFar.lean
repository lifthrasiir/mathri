/-
Both ends of atan2pi for well-separated nonzero arguments, next to a half-turn or
a quarter-turn. The directed rounding proof already knows on which side of the
boundary the angle lies. Compute the adjacent words once for the two ends.
-/
module

public import Mathri.Atanpi.F64.AnyMode.Atan2Fn
public import Mathri.Atanpi.Atan2Spec
public import Mathri.Atanpi.F64.AnyMode.Cell
public import Mathri.Atan2.F64.AnyMode.NoFma.Deep
import all Mathri.Atanpi.F64.AnyMode.Atan2Spec
import Mathri.Atan2.F64.AnyMode.Spec
import Mathri.F64.Scale
import Mathri.F64.Special
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.NoFma
open Mathri.IR Mathri.F64 Mathri.Atan2.F64.AnyMode Mathri.Atanpi Mathri.Atanpi.F64.AnyMode
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The lower word in magnitude, with the sign of `y`. The upper magnitude is one word higher. -/
def farLow (sw neg : Bool) (sy : BitVec 64) : BitVec 64 :=
  (if sw then if neg then 0x3fe0000000000000#64 else 0x3fdfffffffffffff#64
    else if neg then 0x3fefffffffffffff#64 else 0#64) ^^^ sy

def farPair (sw neg : Bool) (sy : BitVec 64) : Binary64 × Binary64 :=
  let lo := farLow sw neg sy
  let hi := lo + 1
  (ExecFloat.Binary.ofNatBits (if sy.toNat < 1 then lo else hi).toNat,
   ExecFloat.Binary.ofNatBits (if sy.toNat < 1 then hi else lo).toNat)

noncomputable def farEnds (y x : Binary64) : Binary64 × Binary64 :=
  farPair (aoSw y x) (aoNeg x) (bits64 y &&& 0x8000000000000000#64)

/-- For each quadrant and octant these are the two roundings of the signed tiny step. -/
private theorem far_rounds (y x : Binary64) (hf : a2FarC y x = true) :
    farEnds y x = (a2Far .down y x, a2Far .up y x) ∧
    ExecFloat.Binary.toNatBits (a2Far .down y x) % 2 ^ 63 ≠ 0 ∧
    ExecFloat.Binary.toNatBits (a2Far .up y x) % 2 ^ 63 ≠ 0 := by
  unfold farEnds a2Far bits64
  rw [sp64_sign_mask _ (toNatBits_lt64 y)]
  have h := (Bool.or_eq_true _ _).mp (Bool.and_eq_true _ _ |>.mp hf).1
  cases hs : aoSw y x <;> cases hn : aoNeg x <;> simp only [hs, hn] at h
  · simp at h
  all_goals split <;> decide +kernel

private theorem eq_round {m : Mode} {a b : Binary64} {v : ℝ}
    (h : |Model.roundAt fmt v m| ≤ maxR) (ra : IsRound m v a) (rb : IsRound m v b)
    (b0 : ExecFloat.Binary.toNatBits b % 2 ^ 63 ≠ 0) : a = b := by
  unfold IsRound at ra rb
  rw [ite_eq_left h] at ra rb
  have e := ra.2.1.trans rb.2.1.symm
  have nz := val_ne_zero_of_word rb.1 b0
  have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel a)
    (y := ExecFloat.Binary.toModel b) e (fun h' => nz (e.symm.trans h'))
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, ← ExecFloat.Binary.ofNatBits_toNatBits b]
  change ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toModel a).bits.toNat = _
  rw [this]; rfl

/-- Compare the two directed roundings to the certified ends of the ordinary program. -/
theorem farEnds_eq {y x lo hi : Binary64} (ox : aoOk x = true) (oy : aoOk y = true)
    (hf : a2FarC y x = true) (h : EnclX lo hi (atan2piR (val y) (val x))) :
    farEnds y x = (lo, hi) := by
  obtain ⟨r, nlo, nhi⟩ := far_rounds y x hf
  obtain ⟨rd, bd⟩ := a2_far (m := .down) (.inl rfl) ox oy hf
  have ru := (a2_far (m := .up) (.inr (.inl rfl)) ox oy hf).1
  set v := atan2piR (val y) (val x)
  have small (m : Mode) : |Model.roundAt fmt v m| ≤ maxR := by
    have g : OnGrid 2 := by simpa using onGrid_int 2 (by norm_num)
    have gm : OnGrid (-2) := onGrid_neg g
    have h2 : (2 : ℝ) ≤ maxR := by rw [maxR, posMax_eq]; norm_num
    exact (abs_le.2 (roundAtM_between m gm g (abs_le.1 bd).1 (abs_le.1 bd).2)).trans h2
  have v0 : v ≠ 0 := by
    unfold IsRound at rd
    rw [ite_eq_left (small .down)] at rd
    intro e
    exact val_ne_zero_of_word rd.1 nlo (rd.2.1.trans (by rw [e]; exact Model.roundAt_zero fmt .down))
  have l := eq_round (small .down) (sel_spec (.inl rfl) h v0) rd nlo
  have u := eq_round (small .up) (sel_spec (.inr (.inl rfl)) h v0) ru nhi
  exact r.trans (Prod.ext l.symm u.symm)


/-- Compare the absolute word difference to `61 * 2^52` by one unsigned range test.
The sign bit of `ux | (wx - wy)` means `x < 0` or `|x| < |y|` for ordinary inputs. -/
def inShortcut (y x : Binary64) : Bool :=
  let wx := absW x
  let wy := absW y
  let gap := decide ((0x07a0000000000000#64).toNat < (wx - wy + 0x03d0000000000000#64).toNat)
  let side := decide ((0x7fffffffffffffff#64).toNat < (bits64 x ||| (wx - wy)).toNat)
  let okX := decide ((wx - 1#64).toNat < (0x7fefffffffffffff#64).toNat)
  let okY := decide ((wy - 1#64).toNat < (0x7fefffffffffffff#64).toNat)
  gap && ((okX && okY) && (side || decide ((wy + 0x4350000000000000#64).toNat < wx.toNat)))

private theorem low63 (x : Binary64) : (absW x).toNat < 2 ^ 63 := by
  rw [sp64_absW]
  exact Nat.mod_lt _ (by norm_num)

private theorem side_iff (x y : Binary64) :
    (0x7fffffffffffffff#64).toNat < (bits64 x ||| (absW x - absW y)).toNat ↔
    aoSw y x = true ∨ aoNeg x = true := by
  have top (w : BitVec 64) : (0x7fffffffffffffff#64).toNat < w.toNat ↔ w.msb = true := by
    rw [BitVec.msb_eq_decide, decide_eq_true_eq]
    rfl
  rw [top, BitVec.msb_or, Bool.or_eq_true, ← top, ← top]
  simp only [aoSw, aoNeg, decide_eq_true_eq]
  rw [show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]
  have hx := low63 x
  have hy := low63 y
  by_cases h : absW x < absW y
  · rw [BitVec.toNat_sub_of_lt h]
    rw [BitVec.lt_def] at h
    omega
  · rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (not_lt.mp (by simpa [BitVec.lt_def] using h)))]
    rw [BitVec.lt_def] at h
    omega

private theorem gap_words (x y : Binary64) :
    (0x07a0000000000000#64).toNat < (absW x - absW y + 0x03d0000000000000#64).toNat ↔
    (absW x).toNat + 0x03d0000000000000 < (absW y).toNat ∨
    (absW y).toNat + 0x03d0000000000000 < (absW x).toNat := by
  have hx := low63 x
  have hy := low63 y
  have k : (0x03d0000000000000#64).toNat = 0x03d0000000000000 := rfl
  have a := BitVec.toNat_add_of_lt (x := absW x) (y := 0x03d0000000000000#64) (by omega)
  rw [show (0x07a0000000000000#64).toNat = 0x07a0000000000000 from rfl]
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-(absW y)),
    ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
  by_cases h : (absW x + 0x03d0000000000000#64).toNat < (absW y).toNat
  · rw [BitVec.toNat_sub_of_lt (BitVec.lt_def.2 h)]
    omega
  · rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (not_lt.mp h))]
    omega

private theorem gap_iff (x y : Binary64) :
    (0x07a0000000000000#64).toNat < (absW x - absW y + 0x03d0000000000000#64).toNat ↔
    wA2Gap.toNat < (aoWd y x - aoWn y x).toNat := by
  rw [gap_words]
  rw [show wA2Gap.toNat = 0x03d0000000000000 from rfl]
  unfold aoWd aoWn aoSw
  simp only [decide_eq_true_eq]
  split
  · rename_i h
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 h.le)]
    omega
  · rename_i h
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (not_lt.mp h))]
    omega

private theorem ok_iff (x : Binary64) : aoOk x = true ↔
    0 < (absW x).toNat ∧ (absW x).toNat < 0x7ff0000000000000 := by
  unfold aoOk
  rw [decide_eq_true_eq]
  have one : (1#64).toNat = 1 := rfl
  rw [show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff from rfl]
  by_cases h : (absW x).toNat < (1#64).toNat
  · rw [BitVec.toNat_sub_of_lt (BitVec.lt_def.2 h)]
    omega
  · rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (not_lt.mp h))]
    omega

/-- The first octant case next to zero must pass the same range test. -/
private theorem inTiny_iff (x y : Binary64) :
    nfTny y x = true ↔
    (0x07a0000000000000#64).toNat < (absW x - absW y + 0x03d0000000000000#64).toNat ∧
    (aoOk x = true ∧ aoOk y = true) ∧ ¬ (aoSw y x = true ∨ aoNeg x = true) ∧
    (absW y + 0x4350000000000000#64).toNat < (absW x).toNat := by
  have hy := low63 y
  have k : (0x4350000000000000#64).toNat = 0x4350000000000000 := rfl
  have e : (bits64 x).toNat < 2 ^ 63 → (bits64 x).toNat = (absW x).toNat := by
    rw [sp64_bits, sp64_absW]
    exact fun h => (Nat.mod_eq_of_lt h).symm
  change (decide ((bits64 x).toNat < (0x7ff0000000000000#64).toNat) &&
    (decide ((0#64).toNat < (absW y).toNat) &&
      decide ((absW y + 0x4350000000000000#64).toNat < (bits64 x).toNat))) = true ↔ _
  rw [gap_words, ok_iff, ok_iff, BitVec.toNat_add_of_lt (x := absW y)
    (y := 0x4350000000000000#64) (by omega)]
  simp only [aoSw, aoNeg, Bool.and_eq_true, decide_eq_true_eq]
  rw [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, show (0#64).toNat = 0 from rfl]
  by_cases h : (bits64 x).toNat < 2 ^ 63
  · have := e h
    omega
  · omega

theorem inShortcut_iff (x y : Binary64) : inShortcut y x = true ↔
    nfTny y x = true ∨ (aoOk x = true ∧ aoOk y = true ∧ a2FarC y x = true) := by
  rw [inTiny_iff]
  simp only [inShortcut, aoOk, a2FarC, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    side_iff, gap_iff]
  constructor
  · rintro ⟨hg, ⟨hx, hy⟩, hs⟩
    by_cases h : aoSw y x = true ∨ aoNeg x = true
    · exact .inr ⟨hx, hy, h, hg⟩
    · exact .inl ⟨hg, ⟨hx, hy⟩, h, hs.resolve_left h⟩
  · rintro (⟨hg, ho, -, ht⟩ | ⟨hx, hy, hs, hg⟩)
    · exact ⟨hg, ho, .inr ht⟩
    · exact ⟨hg, ⟨hx, hy⟩, .inl hs⟩

theorem inTiny_ends {x y : Binary64} (h : nfTny y x = true) :
    farEnds y x = (d64 (nfTnyLoW y).toNat, d64 (nfTnyHiW y).toNat) := by
  obtain ⟨hs, hn⟩ := not_or.mp ((inTiny_iff x y).mp h).2.2.1
  unfold farEnds nfTnyLoW nfTnyHiW
  rw [Bool.eq_false_iff.mpr hs, Bool.eq_false_iff.mpr hn, sp64_bits]
  unfold bits64
  rw [sp64_sign_mask _ (toNatBits_lt64 y)]
  rw [show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  split <;> rfl

end Mathri.Atanpi.F64.AnyMode.NoFma
