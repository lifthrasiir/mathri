/-
The shell of `pownf` (`Mathri.Pow.pownfG`) keeps its promises around any core: the special values
of Annex F (`pownfG_ends`), and on finite `x ≠ 0`, `1` at `n = 0`, else the core's magnitude word
with the sign of `x^n` (`pownfG_dom`).
-/
import Mathri.Pow.F32.Shell

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (word_not_nan word_inf word_fin word_zero word_nonzero fin_of_magword
  inf_of_magword nan_not_fin)

set_option exponentiation.threshold 2000

/-! ## The exponent's word -/

theorem nneg_iff (n : BitVec 64) : 0x7fffffffffffffff < n.toNat ↔ n.toInt < 0 := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := n.isLt
  split_ifs with h <;> omega

theorem odd_dec (n : BitVec 64) :
    decide ((n &&& 1#64) = 1#64) = decide (n.toInt % 2 = 1) := by
  apply decide_eq_decide.2
  have h1 : (n &&& 1#64).toNat = n.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : n.toInt % 2 = (n.toNat % 2 : ℕ) := by
    rw [BitVec.toInt_eq_toNat_cond]
    split_ifs <;> omega
  rw [← BitVec.toNat_inj, h1, h2, show (1#64).toNat = 1 from rfl]
  omega

theorem n_ne_dec (n : BitVec 64) (h : n ≠ 0) : decide (n = 0#64) = false := by simpa using h

/-! ## The shell in numbers -/

section
variable (mag : BitVec 32 → Binary64 → BitVec 32)

/-- `pownfG` with every test on numbers. -/
def pownfN (x : Binary32) (n : BitVec 64) : Binary32 :=
  let B := ExecFloat.Binary.toNatBits x
  let ax := wordOf x &&& 0x7fffffff#32
  if decide (n = 0#64) then ExecFloat.Binary.ofNatBits 0x3f800000
  else if decide (0x7f800000 < B % 2 ^ 31) then ExecFloat.Binary.ofNatBits 0x7fc00000
  else
    let nneg := decide (n.toInt < 0)
    let odd := decide (n.toInt % 2 = 1)
    if decide (B % 2 ^ 31 < 1) then
      (if nneg then (if odd then ExecFloat.Binary.ofNatBits (if B < 2 ^ 31 then 0x7f800000 else 0xff800000)
          else ExecFloat.Binary.ofNatBits 0x7f800000)
        else (if odd then x else ExecFloat.Binary.ofNatBits 0))
    else if decide (B % 2 ^ 31 = 0x7f800000) then
      (if nneg then (if odd then ExecFloat.Binary.ofNatBits (if B < 2 ^ 31 then 0 else 0x80000000)
          else ExecFloat.Binary.ofNatBits 0)
        else (if odd then x else ExecFloat.Binary.ofNatBits 0x7f800000))
    else ofW32 (mag ax (cvt64F n) ||| (if odd then wordOf x &&& 0x80000000#32 else 0#32))

theorem sx_word (x : Binary32) :
    ofW32 (wordOf x &&& 0x80000000#32) =
      ExecFloat.Binary.ofNatBits (if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0 else 0x80000000) := by
  show ExecFloat.Binary.ofNatBits (wordOf x &&& 0x80000000#32).toNat = _
  rw [sx_toNat]
  split_ifs <;> rfl

theorem pownfG_eq (x : Binary32) (n : BitVec 64) : pownfG mag x n = pownfN mag x n := by
  have hB : ExecFloat.Binary.toNatBits x % 4294967296 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (F32.bits32_lt' x)
  have hn : decide (9223372036854775807 < n.toNat) = decide (n.toInt < 0) :=
    decide_eq_decide.2 (nneg_iff n)
  unfold pownfG pownfN
  simp only [ax_toNat, odd_dec, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    bv32_eq_dec _ _ (by norm_num : 0x7f800000 < 2 ^ 32), sx_inf, sx_word]
  simp only [ofW32_ofNat _ (by norm_num : 0x3f800000 < 2 ^ 32), ofW32_ofNat _ (by norm_num : 0x7fc00000 < 2 ^ 32),
    ofW32_ofNat _ (by norm_num : 0x7f800000 < 2 ^ 32), ofW32_ofNat _ (by norm_num : 0 < 2 ^ 32), hn]

/-! ## The special values -/

theorem pownfN_zero (x : Binary32) : pownfN mag x 0 = ExecFloat.Binary.ofNatBits 0x3f800000 := by
  simp only [pownfN]; rfl

theorem pownfN_nan {x : Binary32} {n : BitVec 64} (hx : ExecFloat.Binary.isNaN x = true) (hn : n ≠ 0) :
    ExecFloat.Binary.isNaN (pownfN mag x n) = true := by
  have : 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    by_contra hc
    rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h | h
    · exact nan_not_fin hx (fin_of_magword h)
    · rw [(inf_of_magword h).2] at hx; exact Bool.noConfusion hx
  simp only [pownfN, n_ne_dec n hn, this, decide_true, Bool.false_eq_true, ite_false, ite_true]
  decide

open Classical in
theorem pownfN_xzero {x : Binary32} {n : BitVec 64} (hxf : F32.Fin32 x) (hx0 : F32.val x = 0) (hn : n ≠ 0) :
    pownfN mag x n = if n.toInt < 0 then
        (if n.toInt % 2 = 1 then ExecFloat.Binary.ofNatBits
          (if PNeg ExecFloat.Binary.toNatBits pw32 x then 0x7f800000 + 0x80000000 else 0x7f800000)
          else ExecFloat.Binary.ofNatBits 0x7f800000)
      else (if n.toInt % 2 = 1 then x else ExecFloat.Binary.ofNatBits 0) := by
  have hX := word_zero hxf hx0
  simp only [pownfN, n_ne_dec n hn, hX, show ¬ 0x7f800000 < 0 by norm_num, show 0 < 1 by norm_num,
    decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
  have hB := F32.bits32_lt' x
  by_cases h1 : n.toInt < 0 <;> by_cases h2 : n.toInt % 2 = 1 <;>
    simp only [h1, h2, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · rw [ite_eq_left hs, ite_eq_right (by unfold PNeg pw32; simp only []; omega)]
  · rw [ite_eq_right hs, ite_eq_left (by unfold PNeg pw32; simp only []; omega)]

open Classical in
theorem pownfN_xinf {x : Binary32} {n : BitVec 64} (hxf : ExecFloat.Binary.isFinite x = false)
    (hxn : ExecFloat.Binary.isNaN x = false) (hn : n ≠ 0) :
    pownfN mag x n = if 0 < n.toInt then
        (if n.toInt % 2 = 1 then x else ExecFloat.Binary.ofNatBits 0x7f800000)
      else (if n.toInt % 2 = 1 then ExecFloat.Binary.ofNatBits
          (if PNeg ExecFloat.Binary.toNatBits pw32 x then 0 + 0x80000000 else 0)
          else ExecFloat.Binary.ofNatBits 0) := by
  have hX := word_inf hxf hxn
  have hn' : n.toInt ≠ 0 := by
    intro h; apply hn; exact BitVec.eq_of_toInt_eq (by rw [h]; rfl)
  simp only [pownfN, n_ne_dec n hn, hX, show ¬ 0x7f800000 < 0x7f800000 by norm_num,
    show ¬ 0x7f800000 < 1 by norm_num, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
  have hB := F32.bits32_lt' x
  by_cases h1 : n.toInt < 0
  · have h1' : ¬ 0 < n.toInt := by omega
    by_cases h2 : n.toInt % 2 = 1 <;>
      simp only [h1, h1', h2, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [ite_eq_left hs, ite_eq_right (by unfold PNeg pw32; simp only []; omega)]
    · rw [ite_eq_right hs, ite_eq_left (by unfold PNeg pw32; simp only []; omega)]
  · have h1' : 0 < n.toInt := by omega
    by_cases h2 : n.toInt % 2 = 1 <;>
      simp only [h1, h1', h2, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]

/-- **The special values of `pownf`**, around any core. -/
theorem pownfG_ends : PownEnds32 (pownfG mag) := by
  unfold PownEnds32 PownEnds
  simp only [pownfG_eq]
  refine ⟨fun x => pownfN_zero mag x, fun x n hx hn => pownfN_nan mag hx hn, ?_, ?_⟩
  · rintro x n ⟨hxf, hx0⟩ hn
    convert pownfN_xzero mag hxf hx0 hn using 6 <;> simp only [pw32, PSg]
  · rintro x n ⟨hxf, hxn⟩ hn
    convert pownfN_xinf mag hxf hxn hn using 6 <;> simp only [pw32, PSg]

/-! ## The domain -/

open Classical in
/-- The sign of `x^n`: `-|x|^n` for `x < 0` and an odd `n`. -/
theorem zpow_sign {x : ℝ} (hx : x ≠ 0) (n : ℤ) :
    x ^ n = (if x < 0 ∧ n % 2 = 1 then -1 else 1) * |x| ^ n := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ x = -a := ⟨-x, by linarith, by ring⟩
    rw [abs_neg, abs_of_pos ha]
    rcases Int.even_or_odd n with he | ho
    · rw [ite_eq_right (fun h => by obtain ⟨j, hj⟩ := he; omega), one_mul, he.neg_zpow]
    · rw [ite_eq_left ⟨hn, by obtain ⟨j, hj⟩ := ho; omega⟩, ho.neg_zpow]
      ring
  · rw [ite_eq_right (fun h => absurd h.1 (not_lt.2 hp.le)), one_mul, abs_of_pos hp]

open Classical in
/-- **The shell on finite `x ≠ 0`**, for a property `Q` that holds of `1` and the core's words and
passes to the negation. -/
theorem pownfG_dom (Q : Binary32 → ℝ → Prop) (hQ1 : Q (ExecFloat.Binary.ofNatBits 0x3f800000) 1)
    (hQneg : ∀ m r, m.toNat < 2 ^ 31 → Q (ofW32 m) r → Q (ofW32 (m ||| 0x80000000#32)) (-r))
    {n : BitVec 64}
    (hmag : n ≠ 0 → ∀ ax, F32.Fin32 (ofW32 ax) → 0 < F32.val (ofW32 ax) →
        (mag ax (cvt64F n)).toNat < 2 ^ 31 ∧ Q (ofW32 (mag ax (cvt64F n))) (F32.val (ofW32 ax) ^ n.toInt))
    {x : Binary32} (hxf : F32.Fin32 x) (hx0 : F32.val x ≠ 0) : Q (pownfG mag x n) (F32.val x ^ n.toInt) := by
  rw [pownfG_eq]
  by_cases hn : n = 0
  · subst hn
    rw [pownfN_zero, show (BitVec.toInt (0 : BitVec 64)) = 0 from rfl, zpow_zero]
    exact hQ1
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx0
  have hXn : ¬ 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
  have hX0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 1 := by omega
  have hXi : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 := by omega
  have hax := ofW32_ax x
  have haf : F32.Fin32 (ofW32 (wordOf x &&& 0x7fffffff#32)) := by rw [hax]; exact F32.abs_fin hxf
  have hav : F32.val (ofW32 (wordOf x &&& 0x7fffffff#32)) = |F32.val x| := by
    rw [hax]; exact F32.val_abs hxf
  obtain ⟨hm, hQ⟩ := hmag hn _ haf (by rw [hav]; exact abs_pos.2 hx0)
  rw [hav] at hQ
  rw [zpow_sign hx0]
  simp only [pownfN, n_ne_dec n hn, hXn, hX0, hXi, decide_false, Bool.false_eq_true, ite_false]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hxp : ¬ F32.val x < 0 := fun h => by have := neg_word hxf h; omega
    have hsx : wordOf x &&& 0x80000000#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [sx_toNat, ite_eq_left hs]; rfl
    rw [show (if F32.val x < 0 ∧ n.toInt % 2 = 1 then (-1 : ℝ) else 1) = 1 from
        ite_eq_right_iff.2 (fun h => absurd h.1 hxp), one_mul, hsx]
    simp only [ite_self, BitVec.or_zero]
    exact hQ
  · have hxn : F32.val x < 0 := lt_of_le_of_ne ((F32.val_word_sign x hxf).2.1 (by omega)) hx0
    have hsx : wordOf x &&& 0x80000000#32 = 0x80000000#32 := by
      apply BitVec.eq_of_toNat_eq; rw [sx_toNat, ite_eq_right hs]; rfl
    rw [hsx]
    by_cases ho : n.toInt % 2 = 1
    · rw [show (if F32.val x < 0 ∧ n.toInt % 2 = 1 then (-1 : ℝ) else 1) = -1 from
        ite_eq_left_iff.2 (fun h => absurd ⟨hxn, ho⟩ h), neg_one_mul]
      simp only [ho, decide_true, ite_true]
      exact hQneg _ _ hm hQ
    · rw [show (if F32.val x < 0 ∧ n.toInt % 2 = 1 then (-1 : ℝ) else 1) = 1 from
        ite_eq_right_iff.2 (fun h => absurd h.2 ho), one_mul]
      simp only [ho, decide_false, Bool.false_eq_true, ite_false, BitVec.or_zero]
      exact hQ

end

end Mathri.Pow
