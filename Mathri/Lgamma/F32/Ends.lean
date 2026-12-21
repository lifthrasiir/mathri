/-
The ends of the binary32 `lgamma` (`Mathri.Lgamma.endsF`): the finite non-poles other than `1`
and `2` keep their result (`endsF_reg`), NaN gives NaN, `±0`, `±∞` and the negative integers
`+∞`, `1` and `2` `+0`; and the words of `1` and `2` (`word_one`, `word_two`).
-/
module

public import Mathri.Lgamma.F32.Model
public import Mathri.Lgamma.Spec
import Mathri.Tgamma.F32.Ends
import Mathri.Pow.F32.Word
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats
open Mathri.Tgamma (negInt nzero32)
open Mathri.F32 (inf32 ninf32 zero32)

/-- A finite binary32 of the value of a positive normal word `c` has the word `c`. -/
private theorem word_eq {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (hv : F32.val x = F32.wordAbs32 c) : ExecFloat.Binary.toNatBits x = c := by
  have hp : 0 < F32.wordAbs32 c := by
    have := (F32.wordAbs32_bounds c).1; exact lt_of_lt_of_le (zpow_pos (by norm_num) _) this
  have hxp : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    obtain ⟨-, hs2, -, -⟩ := F32.val_word_sign x hx
    by_contra h; push Not at h; have := hs2 h; linarith only [this, hv, hp]
  have hc' := F32.word_cmp32 hx hc
  rw [hv, abs_of_pos hp] at hc'
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) c with h | h | h
  · exact absurd (hc'.1 h) (lt_irrefl _)
  · rw [← h, Nat.mod_eq_of_lt hxp]
  · exact absurd (hc'.2.2 h) (lt_irrefl _)

/-- The binary32 `1` and `2` have the words `0x3f800000` and `0x40000000`. -/
theorem word_one {x : Binary32} (hx : F32.Fin32 x) (hv : F32.val x = 1) :
    ExecFloat.Binary.toNatBits x = 0x3f800000 :=
  word_eq hx (by norm_num) (by rw [hv]; unfold F32.wordAbs32; norm_num)

theorem word_two {x : Binary32} (hx : F32.Fin32 x) (hv : F32.val x = 2) :
    ExecFloat.Binary.toNatBits x = 0x40000000 :=
  word_eq hx (by norm_num) (by rw [hv]; unfold F32.wordAbs32; norm_num)

/-- The value of a binary32 from its word. -/
private theorem val_of_word {x : Binary32} {w : ℕ} (h : ExecFloat.Binary.toNatBits x = w) :
    F32.val x = F32.val (ExecFloat.Binary.ofNatBits w : Binary32) := by
  rw [← h, ExecFloat.Binary.ofNatBits_toNatBits]

/-- **The specials' tests fail** at the finite non-poles other than `1` and `2`: below `+∞`, not
`±0`, no negative integer, neither `1` nor `2`. -/
theorem reg_conds {x : Binary32} (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ))
    (h1 : F32.val x ≠ 1) (h2 : F32.val x ≠ 2) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x7f800000#32).toNat ∧
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) ≠ 0#32 ∧
      negInt (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = false ∧
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ≠ 0x3f800000#32 ∧
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ≠ 0x40000000#32 := by
  have hw := F32.bits32_lt x
  have h0 : F32.val x ≠ 0 := fun h => hreg 0 (by rw [h]; simp)
  obtain ⟨-, -, -, hs4⟩ := F32.val_word_sign x hx
  have ha := F32.word_abs_toNat _ hw
  have hlt : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat := by
    rw [ha]; have := F32.fin_ax hx; rwa [F32.ax_toNat] at this
  have hz : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) ≠ 0#32 := by
    intro h; have := congrArg BitVec.toNat h; rw [ha] at this
    exact h0 (hs4 this)
  have hn : negInt (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = false := by
    have := Mathri.Tgamma.endsF_reg hx hreg ninf32
    unfold Mathri.Tgamma.endsF at this
    rw [ite_eq_left hlt, ite_eq_right hz] at this
    cases hk : negInt (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    · rfl
    · rw [hk, ite_eq_left rfl] at this
      exact absurd this (by decide)
  have hw1 : ∀ w : ℕ, w < 2 ^ 32 → F32.val x ≠ F32.val (ExecFloat.Binary.ofNatBits w : Binary32) →
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ≠ BitVec.ofNat 32 w := by
    intro w hw' hne heq
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hw'] at this
    exact hne (val_of_word this)
  have v1 : F32.val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = 1 := by
    have := (F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)).2; exact_mod_cast this
  have v2 : F32.val (ExecFloat.Binary.ofNatBits 0x40000000 : Binary32) = 2 := by
    have := (F32.of_decodes (w := 0x40000000) (q := 2) (by decide +kernel)).2; exact_mod_cast this
  exact ⟨hlt, hz, hn, hw1 0x3f800000 (by norm_num) (by rw [v1]; exact h1),
    hw1 0x40000000 (by norm_num) (by rw [v2]; exact h2)⟩

/-- `endsF` passes the result of the finite non-poles other than `1` and `2`. -/
theorem endsF_reg {x : Binary32} (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ))
    (h1 : F32.val x ≠ 1) (h2 : F32.val x ≠ 2) (r : Binary32) :
    endsF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) r = r := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := reg_conds hx hreg h1 h2
  unfold endsF
  rw [ite_eq_left c1, ite_eq_right c2, ite_eq_right (by rw [c3]; decide), ite_eq_right c4,
    ite_eq_right c5]

/-- NaN gives NaN. -/
theorem endsF_nan {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) (r : Binary32) :
    ExecFloat.Binary.isNaN (endsF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) r) = true := by
  have hw := F32.bits32_lt x
  have hn := F32.nan_ax hx
  rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
  have ha := F32.word_abs_toNat _ hw
  unfold endsF
  rw [ha, ite_eq_right (by rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega),
    ite_eq_right (by
      intro h; have := congrArg BitVec.toNat h
      rw [ha, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at this; omega)]
  decide

/-- `±0`, `±∞` give `+∞`; `1` and `2` give `+0`. -/
theorem endsF_const :
    (∀ r, endsF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits zero32)) r = inf32) ∧
    (∀ r, endsF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits nzero32)) r = inf32) ∧
    (∀ r, endsF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits inf32)) r = inf32) ∧
    (∀ r, endsF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits ninf32)) r = inf32) ∧
    (∀ r, endsF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits one32)) r = zero32) ∧
    (∀ r, endsF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits two32)) r = zero32) := by
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_⟩
  · unfold endsF zero32 inf32; simp +decide only [ite_true, ite_false]
  · unfold endsF nzero32 inf32; simp +decide only [ite_true, ite_false]
  · unfold endsF inf32; simp +decide only [ite_true, ite_false]
  · unfold endsF ninf32 inf32; simp +decide only [ite_true, ite_false]
  · unfold endsF one32 zero32 negInt; simp +decide only [ite_true, ite_false]
  · unfold endsF two32 zero32 negInt; simp +decide only [ite_true, ite_false]

/-- **The specials' tests at the negative integers**: below `+∞`, not `±0`, a negative integer. -/
theorem pole_conds {x : Binary32} (hx : F32.Fin32 x) {n : ℕ} (hn : 0 < n)
    (hv : F32.val x = -(n : ℝ)) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x7f800000#32).toNat ∧
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) ≠ 0#32 ∧
      negInt (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = true := by
  have hw := F32.bits32_lt x
  have ha := F32.word_abs_toNat _ hw
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : F32.val x ≠ 0 := by rw [hv]; linarith only [hn']
  obtain ⟨-, -, -, hs4⟩ := F32.val_word_sign x hx
  obtain ⟨hs, hi⟩ := Mathri.Tgamma.pole_word hx hn hv
  refine ⟨by rw [ha]; have := F32.fin_ax hx; rwa [F32.ax_toNat] at this, ?_, ?_⟩
  · intro h; have := congrArg BitVec.toNat h; rw [ha] at this
    exact h0 (hs4 this)
  · unfold negInt
    rw [ite_eq_left (by rw [show (0x7fffffff#32).toNat = 0x7fffffff from rfl]; omega)]
    exact hi

/-- The negative integers give `+∞`. -/
theorem endsF_pole {x : Binary32} (hx : F32.Fin32 x) {n : ℕ} (hn : 0 < n)
    (hv : F32.val x = -(n : ℝ)) (r : Binary32) :
    endsF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) r = inf32 := by
  obtain ⟨c1, c2, c3⟩ := pole_conds hx hn hv
  unfold endsF
  rw [ite_eq_left c1, ite_eq_right c2, ite_eq_left c3]
  rfl

end Mathri.Lgamma
