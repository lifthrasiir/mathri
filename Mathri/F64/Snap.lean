/-
A last rounding to binary32 that is faithful in every mode (`snap_faithful`): `rnd(snapd(y))` for a binary64 `y` within
`2^-26` of `v`, relative.

The conversion of `y` itself is not: in round-down, a `y` just below a binary32 `g ≤ v` gives the binary32 before `g`,
more than an ulp from `v`. `snapd` puts the word of `y` on the nearest multiple of `2^29`, and the word of every
binary32 is a multiple of `2^29`: a `g` between `y` and `v` is so close to `y` that `snapd y` is `g`. So no binary32
lies strictly between `snapd y` and `v`, and both roundings are one of the two neighbours of `v`.
-/
module

public import Mathri.IR.PrimNear
public import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F32.Cmp
import Mathri.F32.CellIn
import Mathri.F32.Directed
import Mathri.F32.RoundUlp

@[expose] public section

namespace Mathri.F64

open Mathri.IR Mathri.IR.Prim FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

/-- The word in binary64 of the magnitude of a normal binary32, from its word there. -/
private def up (w : ℕ) : ℕ := w * 2 ^ 29 + 896 * 2 ^ 52

private theorem wordAbs_parts (q r : ℕ) (hr : r < 2 ^ 52) :
    wordAbs (q * 2 ^ 52 + r) = (2 ^ 52 + r) * (2 : ℝ) ^ ((q : ℤ) - 1075) := by
  unfold wordAbs
  rw [show (q * 2 ^ 52 + r) / 2 ^ 52 = q by omega, show (q * 2 ^ 52 + r) % 2 ^ 52 = r by omega]
  push_cast; ring

set_option maxRecDepth 4000 in
private theorem up_facts {w : ℕ} (hw : 2 ^ 23 ≤ w) : wordAbs (up w) = F32.wordAbs32 w ∧
    (1 + 1 / 2 ^ 25) * wordAbs (up w) ≤ wordAbs (up w + 268435456) ∧
    wordAbs (up w - 268435456) ≤ (1 - 1 / 2 ^ 25) * wordAbs (up w) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 ^ 23 ∧ w = q * 2 ^ 23 + r := ⟨w / 2 ^ 23, w % 2 ^ 23, by omega, by omega⟩
  have hq : 1 ≤ q := by omega
  have e : up (q * 2 ^ 23 + r) = (q + 896) * 2 ^ 52 + r * 2 ^ 29 := by unfold up; ring
  have hr2 : (r : ℝ) < 2 ^ 23 := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hp : (0 : ℝ) < 2 ^ (((q + 896 : ℕ) : ℤ) - 1075) := by positivity
  have v := wordAbs_parts (q + 896) (r * 2 ^ 29) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [e, v, F32.wordAbs32, show (q * 2 ^ 23 + r) / 2 ^ 23 = q by omega, show (q * 2 ^ 23 + r) % 2 ^ 23 = r by omega]
    have h : (2 : ℝ) ^ ((q : ℤ) - 150) = 2 ^ (29 : ℤ) * 2 ^ (((q + 896 : ℕ) : ℤ) - 1075) := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring
    rw [h]; push_cast; norm_num; ring
  · rw [e, v, add_assoc, wordAbs_parts (q + 896) (r * 2 ^ 29 + 268435456) (by omega), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    push_cast
    linarith only [hr2, hr0]
  · rw [e, v]
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · rw [show (q + 896) * 2 ^ 52 + 0 * 2 ^ 29 - 268435456 = (q + 895) * 2 ^ 52 + (2 ^ 52 - 268435456) by omega,
        wordAbs_parts (q + 895) (2 ^ 52 - 268435456) (by norm_num)]
      have h : (2 : ℝ) ^ (((q + 896 : ℕ) : ℤ) - 1075) = 2 * 2 ^ (((q + 895 : ℕ) : ℤ) - 1075) := by
        rw [← zpow_one_add₀ two_ne_zero]; congr 1; push_cast; ring
      rw [h]
      have hp' : (0 : ℝ) < 2 ^ (((q + 895 : ℕ) : ℤ) - 1075) := by positivity
      rw [show (1 - 1 / 2 ^ 25 : ℝ) * ((2 ^ 52 + ((0 * 2 ^ 29 : ℕ) : ℝ)) * (2 * 2 ^ (((q + 895 : ℕ) : ℤ) - 1075))) =
        ((1 - 1 / 2 ^ 25) * (2 ^ 52 * 2)) * 2 ^ (((q + 895 : ℕ) : ℤ) - 1075) by push_cast; ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) hp'.le
    · rw [show (q + 896) * 2 ^ 52 + r * 2 ^ 29 - 268435456 = (q + 896) * 2 ^ 52 + (r * 2 ^ 29 - 268435456) by omega,
        wordAbs_parts (q + 896) (r * 2 ^ 29 - 268435456) (by omega), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hp.le
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith only [hr2, hr0]

/-- `snapd` on the word. -/
private theorem snap_word {y : Binary64} (hy : Fin64 y) (h1 : 1 / 2 ^ 100 ≤ |val y|) (h2 : |val y| ≤ 2 ^ 41) :
    Fin64 (snapdS y) ∧ 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits (snapdS y) % 2 ^ 63 = (ExecFloat.Binary.toNatBits y % 2 ^ 63 + 268435456) / 536870912 * 536870912 ∧
      (val (snapdS y) < 0 ↔ val y < 0) ∧ |val (snapdS y)| < 2 ^ 42 := by
  have hw := toNatBits_lt64 y
  have hlo : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 := by
    by_contra h
    have a := abs_val_lt_of_word (x := y) (by omega)
    have b : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 100 := by
      rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [a, b, h1]
  have hhi : ExecFloat.Binary.toNatBits y % 2 ^ 63 ≤ 0x4280000000000000 := by
    by_contra h
    have a := (word_cmp hy (c := 0x4280000000000000) (by norm_num)).2.2 (by omega)
    have b : wordAbs 0x4280000000000000 = 2 ^ 41 := by norm_num [wordAbs]
    linarith only [a, b, h2]
  have e : (((wordD y + 0x10000000#64) >>> 29) <<< 29).toNat = (ExecFloat.Binary.toNatBits y + 268435456) / 536870912 * 536870912 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, wordD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show (0x10000000#64).toNat = 268435456 from rfl]
    omega
  have ew : ExecFloat.Binary.toNatBits (snapdS y) = (ExecFloat.Binary.toNatBits y + 268435456) / 536870912 * 536870912 := by
    unfold snapdS doubleW
    rw [toNatBits_ofNatBits64 _ (BitVec.isLt _), e]
  have hf : Fin64 (snapdS y) := (fin_iff_word64 _).2 (by rw [ew]; omega)
  have hm : ExecFloat.Binary.toNatBits (snapdS y) % 2 ^ 63 = (ExecFloat.Binary.toNatBits y % 2 ^ 63 + 268435456) / 536870912 * 536870912 := by
    rw [ew]; omega
  have h4 : |val (snapdS y)| < 2 ^ 42 := by
    have a := (word_cmp hf (c := 0x4290000000000000) (by norm_num)).1 (by rw [hm]; omega)
    exact a.trans_eq (by norm_num [wordAbs])
  refine ⟨hf, hlo, hm, ?_, h4⟩
  have s1 := sign_word hy hlo
  have s2 := sign_word hf (by rw [hm]; omega)
  rw [ew] at s2
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits y) (2 ^ 63) with h | h
  · exact ⟨fun h' => absurd (s2.1 (by omega)) (not_lt.2 h'.le), fun h' => absurd (s1.1 h) (not_lt.2 h'.le)⟩
  · exact ⟨fun _ => s1.2 h, fun _ => s2.2 (by omega)⟩

/-- A binary32 `g` close to `y`, or between `y` and `snapd y`, is `snapd y`; on magnitudes. -/
private theorem snap_hit {y : Binary64} (hy : Fin64 y) (h1 : 1 / 2 ^ 100 ≤ |val y|) (h2 : |val y| ≤ 2 ^ 41)
    {w : ℕ} (hw : 2 ^ 23 ≤ w)
    (h : |(|val y| - F32.wordAbs32 w)| < 1 / 2 ^ 25 * F32.wordAbs32 w ∨
      (|val y| ≤ F32.wordAbs32 w ∧ F32.wordAbs32 w ≤ |val (snapdS y)|) ∨
      (|val (snapdS y)| ≤ F32.wordAbs32 w ∧ F32.wordAbs32 w ≤ |val y|)) : |val (snapdS y)| = F32.wordAbs32 w := by
  obtain ⟨fz, hlo, hm, -, -⟩ := snap_word hy h1 h2
  obtain ⟨u0, u1, u2⟩ := up_facts hw
  rw [← u0] at h ⊢
  have hc : 2 ^ 52 ≤ up w := by unfold up; omega
  have hd : up w % 536870912 = 0 := by unfold up; omega
  refine (word_cmp fz hc).2.1 ?_
  rw [hm]
  have lt_of : ∀ {x : Binary64}, Fin64 x → ∀ {c : ℕ}, 2 ^ 52 ≤ c → |val x| < wordAbs c →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < c := fun hx c hc' hv => by
    by_contra hn
    rcases Nat.eq_or_lt_of_not_lt hn with e | e
    · linarith only [hv, (word_cmp hx hc').2.1 e]
    · linarith only [hv, (word_cmp hx hc').2.2 e]
  have gt_of : ∀ {x : Binary64}, Fin64 x → ∀ {c : ℕ}, 2 ^ 52 ≤ c → wordAbs c < |val x| →
      c < ExecFloat.Binary.toNatBits x % 2 ^ 63 := fun hx c hc' hv => by
    by_contra hn
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits _ % 2 ^ 63) c with e | e
    · linarith only [hv, (word_cmp hx hc').1 e]
    · linarith only [hv, (word_cmp hx hc').2.1 (by omega)]
  have le_of : ∀ {x : Binary64}, Fin64 x → |val x| ≤ wordAbs (up w) → ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ up w :=
    fun hx hv => by
      by_contra hn; linarith only [hv, (word_cmp hx hc).2.2 (by omega)]
  have ge_of : ∀ {x : Binary64}, Fin64 x → wordAbs (up w) ≤ |val x| → up w ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    fun hx hv => by
      by_contra hn; linarith only [hv, (word_cmp hx hc).1 (by omega)]
  rcases h with h | ⟨a, b⟩ | ⟨a, b⟩
  · obtain ⟨a, b⟩ := abs_lt.1 h
    have c1 := lt_of hy (c := up w + 268435456) (by omega) (by linarith only [b, u1])
    have c2 := gt_of hy (c := up w - 268435456) (by unfold up; omega) (by linarith only [a, u2])
    omega
  · have c1 := le_of hy a
    have c2 := ge_of fz b
    rw [hm] at c2
    omega
  · have c1 := le_of fz a
    have c2 := ge_of hy b
    rw [hm] at c1
    omega

private theorem rd_le (z : ℝ) : Model.roundAt F32.fmt z .down ≤ z :=
  (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf F32.fmt) z).2.1

private theorem le_ru (z : ℝ) : z ≤ Model.roundAt F32.fmt z .up :=
  (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf F32.fmt) z).2.1

/-- **The rounding**, in any mode: within an ulp of every `v` that `y` is within `2^-26·|v|` of. -/
theorem snap_faithful (m : Mode) {y : Binary64} (hy : Fin64 y) {v : ℝ} (h0 : 1 / 2 ^ 90 ≤ |v|) (h1 : |v| ≤ 2 ^ 40)
    (he : |val y - v| ≤ 1 / 2 ^ 26 * |v|) :
    F32.Fin32 (rndM m (snapdS y)) ∧ |F32.val (rndM m (snapdS y)) - v| ≤ F32.ulp v := by
  have hv0 : 0 < |v| := lt_of_lt_of_le (by norm_num) h0
  have a1 := abs_sub_abs_le_abs_sub (val y) v
  have a2 := abs_sub_abs_le_abs_sub v (val y)
  rw [abs_sub_comm] at a2
  have b1 : 1 / 2 ^ 100 ≤ |val y| := by linarith only [a2, he, h0]
  have b2 : |val y| ≤ 2 ^ 41 := by linarith only [a1, he, h1]
  obtain ⟨fz, -, -, hsg, h4⟩ := snap_word hy b1 b2
  -- no binary32 strictly between `snapd y` and `v`, on magnitudes
  have key : ∀ g : ℝ, F32.OnGrid g → 3 / 4 * |v| ≤ |g| → |g| ≤ 2 ^ 42 →
      ¬ (|val (snapdS y)| < |g| ∧ |g| ≤ |v|) ∧ ¬ (|v| ≤ |g| ∧ |g| < |val (snapdS y)|) := by
    intro g hg hg0 hg1
    obtain ⟨b, fb, vb⟩ := F32.exists_of_grid hg (hg1.trans (by rw [F32.maxR, F32.posMax_eq]; norm_num))
    have hb : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits b % 2 ^ 31 := by
      by_contra hn
      have c := (F32.word_cmp32 fb (c := 2 ^ 23) le_rfl).1 (by omega)
      have d : F32.wordAbs32 (2 ^ 23) ≤ 1 / 2 ^ 120 := by norm_num [F32.wordAbs32]
      rw [vb] at c
      have c' := c.trans_le d
      linarith only [c', hg0, h0]
    have eg : |g| = F32.wordAbs32 (ExecFloat.Binary.toNatBits b % 2 ^ 31) := by
      rw [← vb]; exact (F32.word_cmp32 fb hb).2.1 rfl
    rw [eg] at hg0 ⊢
    have hit := snap_hit hy b1 b2 hb
    generalize F32.wordAbs32 (ExecFloat.Binary.toNatBits b % 2 ^ 31) = G at *
    constructor
    · rintro ⟨p, q⟩
      rcases lt_or_ge (|val y|) G with r | r
      · refine absurd (hit (.inl ?_)) p.ne
        rw [abs_lt]; constructor <;> linarith only [r, q, a2, he, hg0, hv0]
      · exact absurd (hit (.inr (.inr ⟨p.le, r⟩))) p.ne
    · rintro ⟨p, q⟩
      rcases lt_or_ge G (|val y|) with r | r
      · refine absurd (hit (.inl ?_)) q.ne'
        rw [abs_lt]; constructor <;> linarith only [r, p, a1, he, hg0, hv0]
      · exact absurd (hit (.inr (.inl ⟨r, q.le⟩))) q.ne'
  have onM : ∀ {x : ℝ}, F32.OnGrid x → Model.roundAt F32.fmt x m = x := fun h =>
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 h) m
  have grM : ∀ m', F32.OnGrid (Model.roundAt F32.fmt v m') := fun m' =>
    (F32.onGrid_iff _).1 (Model.genericFormat_roundAt F32.fmt v m')
  -- the two neighbours of `v`
  have l1 : Model.roundAt F32.fmt v .down ≤ v := rd_le v
  have l2 : v ≤ Model.roundAt F32.fmt v .up := le_ru v
  have e1 := F32.roundAt_err_ulp .down v
  have e2 := F32.roundAt_err_ulp .up v
  have hu : F32.ulp v ≤ |v| / 4 := by
    obtain ⟨E, p1, p2⟩ := exists_mem_Ico_zpow hv0 one_lt_two
    have hE : (-90 : ℤ) < E + 1 := by
      rw [← zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))]
      exact lt_of_le_of_lt (le_trans (by norm_num) h0) p2
    refine (F32.ulp_le_pow (abs_pos.1 hv0) p2 (by omega)).trans ?_
    rw [zpow_sub₀ two_ne_zero, div_le_iff₀ (by positivity)]
    refine p1.trans ?_
    norm_num
    linarith only [hv0]
  have g1 := grM .down
  have g2 := grM .up
  generalize Model.roundAt F32.fmt v .down = lo at *
  generalize Model.roundAt F32.fmt v .up = hi at *
  obtain ⟨u1, -⟩ := abs_le.1 e1
  obtain ⟨-, u2⟩ := abs_le.1 e2
  obtain ⟨fr, vr⟩ := F32.rndM_roundAt m fz (h4.le.trans (by rw [F32.posMax_eq]; norm_num))
  refine ⟨fr, ?_⟩
  rw [vr]
  obtain ⟨s1, s2⟩ := abs_le.1 (he.trans (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 26 ≤ 1 / 4) hv0.le))
  have hz : lo ≤ val (snapdS y) ∧ val (snapdS y) ≤ hi := by
    rcases lt_or_gt_of_ne (abs_pos.1 hv0) with hn | hp
    · rw [abs_of_neg hn] at s2 hu h1 key
      have hzn : val (snapdS y) < 0 := hsg.2 (by linarith only [s2, hn])
      rw [abs_of_neg hzn] at key
      have hi0 : hi < 0 := by linarith only [u2, hu, hn]
      have lo0 : lo < 0 := by linarith only [l1, hn]
      have k1 := key lo g1 (by rw [abs_of_neg lo0]; linarith only [l1, hn]) (by rw [abs_of_neg lo0]; linarith only [u1, hu, h1])
      have k2 := key hi g2 (by rw [abs_of_neg hi0]; linarith only [u2, hu, hn]) (by rw [abs_of_neg hi0]; linarith only [l2, h1])
      rw [abs_of_neg lo0] at k1; rw [abs_of_neg hi0] at k2
      constructor
      · by_contra h; exact k1.2 ⟨by linarith only [l1], by linarith only [not_le.1 h]⟩
      · by_contra h; exact k2.1 ⟨by linarith only [not_le.1 h], by linarith only [l2]⟩
    · rw [abs_of_pos hp] at s1 hu h1 key
      have hzn : 0 ≤ val (snapdS y) := not_lt.1 fun h => by linarith only [hsg.1 h, s1, hp]
      rw [abs_of_nonneg hzn] at key
      have hi0 : 0 < hi := by linarith only [l2, hp]
      have lo0 : 0 < lo := by linarith only [u1, hu, hp]
      have k1 := key lo g1 (by rw [abs_of_pos lo0]; linarith only [u1, hu, hp]) (by rw [abs_of_pos lo0]; linarith only [l1, h1])
      have k2 := key hi g2 (by rw [abs_of_pos hi0]; linarith only [l2, hp]) (by rw [abs_of_pos hi0]; linarith only [u2, hu, h1])
      rw [abs_of_pos lo0] at k1; rw [abs_of_pos hi0] at k2
      constructor
      · by_contra h; exact k1.1 ⟨not_le.1 h, l1⟩
      · by_contra h; exact k2.2 ⟨l2, not_le.1 h⟩
  have r1 := Model.roundAt_mono F32.fmt hz.1 m
  have r2 := Model.roundAt_mono F32.fmt hz.2 m
  rw [onM g1] at r1
  rw [onM g2] at r2
  rw [abs_le]; constructor <;> linarith only [r1, r2, u1, u2]

end Mathri.F64
