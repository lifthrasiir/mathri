/-
The tiny paths of the binary64 `sinh_in`, `cosh_in` and `tanh_in`, `|x| < 2^-26`, with no axiom:

    sinh: endsSF(x, bits x)     x < sinh x < x⁺ for x > 0: `RN(sinh x) = x` (`sinh x - x ≈ x³/6`)
    tanh: endsSF(x, bits(-x))   x⁻ < tanh x < x for x > 0: `RN(tanh x) = x` below `2^-27`; on
                                `[2^-27, 2^-26)` `x - tanh x < x³/2 < 2^-79`, the step below `x`
    cosh: endsSF(1, bits |x|)   1 < cosh x < 1 + 2^-53 < 1⁺ off zero

At `±0` the step word has a zero magnitude and the ends are `[x, x]` (`[1, 1]` for `cosh`).
-/
module

public import Mathri.F64.EndsS
public import Mathri.F64.EndsZ
public import Mathri.F64.Directed
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Interval
import Mathri.F64.Word
import Mathri.Real.Sinh
import Mathri.Real.Tanh
import Mathri.Real.HypTiny
import Mathri.Atan.F64.CR.FastSpecRound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathri.Exp.F64.IN.Tiny

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-! ## Ends from a strict bracket -/

/-- **Strict ends from a bracket**: no binary64 lies strictly between `c` and `v`, nor at `v`. -/
private theorem endsOK_of_between {c : Binary64} {e : BitVec 64} {v : ℝ} (fc : Fin64 c)
    (hc0 : val c ≠ 0) (hv : v ≠ val c)
    (hb : ∀ z : Binary64, Fin64 z → (val c < val z → v < val z) ∧ (val z < val c → val z < v))
    (se : SignW e (v - val c)) : EndsOK c e v := by
  refine ⟨fc, hc0, fun z hz => ⟨fun h => ((hb z hz).1 h).le, fun h => ((hb z hz).2 h).le⟩, se,
    fun w hw hwv => ?_⟩
  rcases lt_trichotomy (val c) (val w) with h | h | h
  · exact absurd hwv (ne_of_gt ((hb w hw).1 h))
  · exact hv (by rw [← hwv, h])
  · exact absurd hwv (ne_of_lt ((hb w hw).2 h))

/-- The ends at a zero step word. -/
private theorem enclX_zero {c : Binary64} (fc : Fin64 c) {e : BitVec 64}
    (h0 : e &&& 0x7fffffffffffffff#64 = 0) :
    EnclX (endsSF c e).1 (endsSF c e).2 (val c) := by
  rw [endsSF_zero_mag c h0]
  exact ⟨encl_self fc, fun h => absurd rfl h, fun h _ h0 => absurd h (by rw [h0]; exact lt_irrefl 0),
    fun h _ h0 => absurd h (by rw [h0]; exact lt_irrefl 0)⟩

/-- The magnitude word of `x` is zero at `±0`. -/
theorem mag_zero {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [and_mask, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num),
    show (0 : BitVec 64).toNat = 0 from rfl]
  by_contra hc
  exact (val_word_sign x hx).2.2.1 hc h0

/-! ## `sinh` -/

/-- `0 ≤ sinh a - a ≤ (3/4)·a·2^-54` for `0 ≤ a < 2^-26`. -/
private theorem sinh_sub_small {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1 / 2 ^ 26) :
    |Real.sinh a - a| ≤ 3 / 4 * (a / 2 ^ 54) := by
  have e := abs_le.1 (Mathri.Real.sinh_taylor9 h0 (by linarith only [h1]))
  have ha2 : a ^ 2 ≤ 1 / 2 ^ 52 := by nlinarith only [h0, h1]
  have hs : a ≤ Real.sinh a := by
    rcases h0.lt_or_eq with h | h
    · exact (Real.self_lt_sinh_iff.2 h).le
    · rw [← h, Real.sinh_zero]
  have p3 : a ^ 3 ≤ a / 2 ^ 52 := by
    have : a ^ 3 = a * a ^ 2 := by ring
    rw [this]; nlinarith only [h0, ha2]
  have p5 : a ^ 5 ≤ a ^ 3 := by
    have : a ^ 5 = a ^ 3 * a ^ 2 := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) (by linarith only [ha2])
  have p7 : a ^ 7 ≤ a ^ 3 := by
    have : a ^ 7 = a ^ 5 * a ^ 2 := by ring
    rw [this]; exact (mul_le_of_le_one_right (by positivity) (by linarith only [ha2])).trans p5
  have p9 : a ^ 9 ≤ a ^ 3 := by
    have : a ^ 9 = a ^ 7 * a ^ 2 := by ring
    rw [this]; exact (mul_le_of_le_one_right (by positivity) (by linarith only [ha2])).trans p7
  have p11 : a ^ 11 ≤ a ^ 3 := by
    have : a ^ 11 = a ^ 9 * a ^ 2 := by ring
    rw [this]; exact (mul_le_of_le_one_right (by positivity) (by linarith only [ha2])).trans p9
  have p5' : a ^ 5 ≤ a / 2 ^ 104 := by
    have : a ^ 5 = a ^ 3 * a ^ 2 := by ring
    rw [this]
    calc a ^ 3 * a ^ 2 ≤ a / 2 ^ 52 * (1 / 2 ^ 52) :=
          mul_le_mul p3 ha2 (by positivity) (by positivity)
      _ = a / 2 ^ 104 := by ring
  rw [abs_of_nonneg (by linarith only [hs])]
  linarith only [e.2, p3, p5', p7, p9, p11, p5, h0]

/-- **The tiny path of `sinh`**: `endsSF(x, bits x)` encloses `sinh x` strictly for
`|x| < 2^-26`. -/
theorem sinh_tiny_encl {x : Binary64} (hx : Fin64 x) (h : |val x| < 1 / 2 ^ 26) :
    EnclX (endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).1
      (endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).2 (Real.sinh (val x)) := by
  by_cases h0 : val x = 0
  · rw [h0, Real.sinh_zero, ← h0]
    exact enclX_zero hx (mag_zero hx h0)
  refine enclX_ends ?_
  have hd : |Real.sinh (val x) - val x| ≤ 3 / 4 * (|val x| / 2 ^ 54) := by
    have e : |Real.sinh (val x) - val x| = abs (Real.sinh |val x| - |val x|) := by
      rcases le_or_gt 0 (val x) with hp | hn
      · rw [abs_of_nonneg hp]
      · rw [abs_of_neg hn, Real.sinh_neg, show -Real.sinh (val x) - -val x = -(Real.sinh (val x) - val x)
          by ring, abs_neg]
    rw [e]
    exact sinh_sub_small (abs_nonneg _) h
  have hrn := Mathri.Atan.fk_rn_tiny (onGrid_val hx) h0 hd
  have hn : Nearest x (Real.sinh (val x)) := nearest_of_rn hrn.symm
  have hne : Real.sinh (val x) - val x ≠ 0 := by
    rcases lt_or_gt_of_ne h0 with hn | hp
    · exact ne_of_lt (sub_neg.2 (Real.sinh_lt_self_iff.2 hn))
    · exact ne_of_gt (sub_pos.2 (Real.self_lt_sinh_iff.2 hp))
  refine endsOK_of_near hx h0 hn (by rw [sub_self, abs_zero]; exact abs_pos.2 hne) ?_
  refine signW_of_val hx h0 (fun hp => ?_) (fun hn => ?_)
  · exact sub_pos.2 (Real.self_lt_sinh_iff.2 hp)
  · exact sub_neg.2 (Real.sinh_lt_self_iff.2 hn)

/-! ## `tanh` -/

/-- `x - x·2^-53 < tanh x < x` for `0 < x < 2^-26`. -/
private theorem tanh_tiny_br {a : ℝ} (h0 : 0 < a) (h1 : a < 1 / 2 ^ 26) :
    a - a / 2 ^ 53 < Real.tanh a ∧ Real.tanh a < a ∧ |Real.tanh a - a| ≤ a ^ 3 / 2 := by
  have e := Mathri.Sinh.tanh_tiny_nonneg h0.le (by linarith only [h1])
  have ht := (Mathri.Real.tanh_tiny_pos h0 (by linarith only [h1])).2
  have ha2 : a ^ 2 < 1 / 2 ^ 52 := by nlinarith only [h0, h1]
  have p3 : a ^ 3 < a / 2 ^ 52 := by
    have : a ^ 3 = a * a ^ 2 := by ring
    rw [this]; nlinarith only [h0, ha2]
  have := (abs_le.1 e).1
  exact ⟨by linarith only [this, p3], ht, e⟩

/-- A binary64 from `2^-27` up is a multiple of `2^-79`. -/
private theorem grid79 {z : Binary64} (hz : Fin64 z) (h : 1 / 2 ^ 27 ≤ val z) :
    ∃ n : ℤ, val z = n / 2 ^ 79 := by
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hz) (-27)
    (by rw [abs_of_pos (by linarith only [h] : (0 : ℝ) < val z)]; norm_num; linarith only [h])
  exact ⟨n, by rw [hn]; norm_num; ring⟩

/-- A binary64 from `2^-28` up is a multiple of `2^-80`. -/
private theorem grid80 {z : Binary64} (hz : Fin64 z) (h : 1 / 2 ^ 28 ≤ val z) :
    ∃ n : ℤ, val z = n / 2 ^ 80 := by
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hz) (-28)
    (by rw [abs_of_pos (by linarith only [h] : (0 : ℝ) < val z)]; norm_num; linarith only [h])
  exact ⟨n, by rw [hn]; norm_num; ring⟩

/-- Below a binary64 `x ∈ [2^-27, 2^-26)`, a binary64 is at most `x - 2^-79`, or below `2^-27`
and then at most `2^-27 - 2^-80`. -/
private theorem below27 {x z : Binary64} (hx : Fin64 x) (hz : Fin64 z) (h1 : 1 / 2 ^ 27 ≤ val x)
    (hzx : val z < val x) : val z ≤ val x - 1 / 2 ^ 79 ∨ val z ≤ 1 / 2 ^ 27 - 1 / 2 ^ 80 := by
  obtain ⟨nx, hnx⟩ := grid79 hx h1
  by_cases hz27 : 1 / 2 ^ 27 ≤ val z
  · left
    obtain ⟨nz, hnz⟩ := grid79 hz hz27
    rw [hnx, hnz] at hzx ⊢
    have : (nz : ℝ) < nx := by
      have := (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2 ^ 79)).1 hzx; exact this
    have : nz + 1 ≤ nx := by exact_mod_cast this
    have : (nz : ℝ) + 1 ≤ nx := by exact_mod_cast this
    rw [div_sub_div_same, div_le_div_iff_of_pos_right (by norm_num)]
    linarith only [this]
  · right
    by_cases hz28 : 1 / 2 ^ 28 ≤ val z
    · obtain ⟨nz, hnz⟩ := grid80 hz hz28
      rw [hnz] at hz27 ⊢
      have : (nz : ℝ) < 2 ^ 53 := by
        have : (nz : ℝ) / 2 ^ 80 < 2 ^ 53 / 2 ^ 80 := by
          rw [show (2 : ℝ) ^ 53 / 2 ^ 80 = 1 / 2 ^ 27 by norm_num]; linarith only [hz27]
        exact (div_lt_div_iff_of_pos_right (by norm_num)).1 this
      have : nz + 1 ≤ 2 ^ 53 := by exact_mod_cast this
      have : (nz : ℝ) + 1 ≤ 2 ^ 53 := by exact_mod_cast this
      rw [show (1 : ℝ) / 2 ^ 27 - 1 / 2 ^ 80 = (2 ^ 53 - 1) / 2 ^ 80 by norm_num,
        div_le_div_iff_of_pos_right (by norm_num)]
      linarith only [this]
    · linarith only [hz28]

/-- **No binary64 between `x` and `tanh x`**, nor at `tanh x`, for `x ∈ [2^-27, 2^-26)`. -/
private theorem tanh_between27 {x : Binary64} (hx : Fin64 x) (h1 : 1 / 2 ^ 27 ≤ val x)
    (h2 : val x < 1 / 2 ^ 26) (z : Binary64) (hz : Fin64 z) :
    (val x < val z → Real.tanh (val x) < val z) ∧ (val z < val x → val z < Real.tanh (val x)) := by
  obtain ⟨b1, b2, b3⟩ := tanh_tiny_br (lt_of_lt_of_le (by norm_num) h1) h2
  refine ⟨fun h => b2.trans h, fun h => ?_⟩
  have hx0 : 0 < val x := lt_of_lt_of_le (by norm_num) h1
  have hx2 : val x ^ 2 < 1 / 2 ^ 52 := by nlinarith only [hx0, h2]
  have hx3 : val x ^ 3 < val x / 2 ^ 52 := by
    have : val x ^ 3 = val x * val x ^ 2 := by ring
    rw [this]; nlinarith only [hx0, hx2]
  have bl := (abs_le.1 b3).1
  have hx79 : val x / 2 ^ 52 ≤ 1 / 2 ^ 78 := by linarith only [h2]
  rcases below27 hx hz h1 h with hb | hb
  · linarith only [hb, bl, hx3, hx79]
  · linarith only [hb, b1, h1]

/-- **The tiny path of `tanh`**: `endsSF(x, bits(-x))` encloses `tanh x` strictly for
`|x| < 2^-26`. -/
theorem tanh_tiny_encl {x : Binary64} (hx : Fin64 x) (h : |val x| < 1 / 2 ^ 26) :
    EnclX (endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-x)))).1
      (endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-x)))).2 (Real.tanh (val x)) := by
  have fn := neg_fin hx
  have vn := val_neg hx
  by_cases h0 : val x = 0
  · rw [h0, Real.tanh_zero, ← h0]
    refine enclX_zero hx (mag_zero fn (by rw [vn, h0, neg_zero]))
  refine enclX_ends ?_
  have hpos : 0 < val x → Real.tanh (val x) < val x := fun hp =>
    (tanh_tiny_br hp (by rwa [abs_of_pos hp] at h)).2.1
  have hneg : val x < 0 → val x < Real.tanh (val x) := fun hn => by
    have := (tanh_tiny_br (neg_pos.2 hn) (by rwa [abs_of_neg hn] at h)).2.1
    rw [Real.tanh_neg] at this; linarith only [this]
  have hne : Real.tanh (val x) - val x ≠ 0 := by
    rcases lt_or_gt_of_ne h0 with hn | hp
    · linarith only [hneg hn]
    · linarith only [hpos hp]
  have se : SignW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-x))) (Real.tanh (val x) - val x) := by
    refine signW_of_val fn (by rw [vn]; exact neg_ne_zero.2 h0) (fun hp => ?_) (fun hn => ?_)
    · rw [vn] at hp; linarith only [hneg (neg_pos.1 hp)]
    · rw [vn] at hn; linarith only [hpos (neg_neg_iff_pos.1 hn)]
  by_cases h27 : |val x| ≤ 1 / 2 ^ 27
  · -- `RN(tanh x) = x`
    have hd : |Real.tanh (val x) - val x| ≤ 3 / 4 * (|val x| / 2 ^ 54) := by
      have ha0 : 0 < |val x| := abs_pos.2 h0
      have e : |Real.tanh (val x) - val x| = abs (Real.tanh |val x| - |val x|) := by
        rcases le_or_gt 0 (val x) with hp | hn
        · rw [abs_of_nonneg hp]
        · rw [abs_of_neg hn, Real.tanh_neg, show -Real.tanh (val x) - -val x =
            -(Real.tanh (val x) - val x) by ring, abs_neg]
      rw [e]
      have b3 := (tanh_tiny_br ha0 h).2.2
      have ha2 : |val x| ^ 2 ≤ 1 / 2 ^ 54 := by nlinarith only [ha0, h27]
      have : |val x| ^ 3 = |val x| * |val x| ^ 2 := by ring
      have : |val x| ^ 3 ≤ |val x| / 2 ^ 54 := by nlinarith only [ha0, ha2, this]
      linarith only [b3, this, ha0]
    have hrn := Mathri.Atan.fk_rn_tiny (onGrid_val hx) h0 hd
    exact endsOK_of_near hx h0 (nearest_of_rn hrn.symm)
      (by rw [sub_self, abs_zero]; exact abs_pos.2 hne) se
  · -- `[2^-27, 2^-26)`: the step below `x`
    rw [not_le] at h27
    refine endsOK_of_between hx h0 (fun e => hne (by rw [e, sub_self])) (fun z hz => ?_) se
    rcases lt_or_gt_of_ne h0 with hn | hp
    · rw [abs_of_neg hn] at h h27
      have b := tanh_between27 fn (by rw [vn]; linarith only [h27]) (by rw [vn]; exact h) (-z)
        (neg_fin hz)
      rw [vn, val_neg hz, Real.tanh_neg] at b
      exact ⟨fun hzx => by linarith only [b.2 (by linarith only [hzx])],
        fun hzx => by linarith only [b.1 (by linarith only [hzx])]⟩
    · rw [abs_of_pos hp] at h h27
      exact tanh_between27 hx h27.le h z hz

/-! ## `cosh` -/

/-- `cosh t < 1 + 2^-52` for `|t| < 2^-26`. -/
private theorem cosh_lt_succ {t : ℝ} (h : |t| < 1 / 2 ^ 26) : Real.cosh t < 1 + 1 / 2 ^ 52 := by
  have h1 := Real.cosh_le_exp_half_sq t
  have ht2 : t ^ 2 < 1 / 2 ^ 52 := by
    rw [← sq_abs]; nlinarith only [h, abs_nonneg t]
  have ht0 : 0 ≤ t ^ 2 / 2 := by positivity
  have e := Real.abs_exp_sub_one_sub_id_le (x := t ^ 2 / 2)
    (by rw [abs_of_nonneg ht0]; linarith only [ht2])
  have e' := (abs_le.1 e).2
  have hq : (t ^ 2 / 2) ^ 2 ≤ 1 / 2 ^ 106 := by
    have : t ^ 2 / 2 ≤ 1 / 2 ^ 53 := by linarith only [ht2]
    calc (t ^ 2 / 2) ^ 2 ≤ (1 / 2 ^ 53) ^ 2 := pow_le_pow_left₀ ht0 this 2
      _ = 1 / 2 ^ 106 := by norm_num
  linarith only [h1, e', hq, ht2]

/-- **The tiny path of `cosh`**: `endsSF(1, bits |x|)` encloses `cosh x` strictly for
`|x| < 2^-26`. -/
theorem cosh_tiny_encl {x : Binary64} (hx : Fin64 x) (h : |val x| < 1 / 2 ^ 26) :
    EnclX (endsSF (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)).1
      (endsSF (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)).2
      (Real.cosh (val x)) := by
  have o1 := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  have f1 : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) := o1.1
  have v1 : val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := by
    rw [o1.2]; norm_num
  by_cases h0 : val x = 0
  · rw [h0, Real.cosh_zero, ← v1]
    refine enclX_zero f1 ?_
    have := mag_zero hx h0
    rw [BitVec.and_assoc, show (0x7fffffffffffffff#64 &&& 0x7fffffffffffffff#64) =
      0x7fffffffffffffff#64 from rfl]
    exact this
  refine enclX_ends ?_
  have hc1 := Real.one_lt_cosh.2 h0
  have hc2 := cosh_lt_succ h
  -- the word of `|x|`
  have ea : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      ExecFloat.Binary.abs x := (abs_eq_word x).symm
  have fa : Fin64 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) := by
    rw [ea]; exact abs_fin hx
  have va : val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      |val x| := by rw [ea]; exact val_abs hx
  have wa : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 := by
    rw [ea, toNatBits_abs64]
    apply BitVec.eq_of_toNat_eq
    rw [and_mask, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
    omega
  have se := signW_of_val (r := Real.cosh (val x) - val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64))
    fa (by rw [va]; exact abs_ne_zero.2 h0) (fun _ => by rw [v1]; linarith only [hc1])
    (fun hn => by rw [va] at hn; exact absurd hn (not_lt.2 (abs_nonneg _)))
  rw [wa] at se
  refine endsOK_of_between f1 (by rw [v1]; norm_num) (by rw [v1]; exact ne_of_gt hc1)
    (fun z hz => ⟨fun hz1 => ?_, fun hz1 => ?_⟩) se
  · rw [v1] at hz1; linarith only [Mathri.Exp.above_one hz hz1, hc2]
  · rw [v1] at hz1; linarith only [hz1, hc1]

end Mathri.Sinh
