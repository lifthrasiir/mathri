/-
The pieces of `atanpi_in`'s enclosures (`Mathri/Atanpi/F64/IN/Spec.lean`):

* `atanpi_strict`: from `4·2^-1074` up and off `±1`, an enclosure of `atanpi x` is strict, by the
  axiom `Mathri.TMD.atanpi_in_tmd` below `2^60` and by `atanpi_big` above;
* `tiny_ends`: below `4·2^-1074`, `atanpi x` lies strictly between `0` and `±2^-1074`, and the ends
  from `c = ±2^-1074` and the sign word of `-c` enclose it;
* `half_encl`, `half_encl_neg`: from `2^54` up, `atanpi x` lies strictly between `1/2 - 2^-54` and
  `1/2`;
* `ap_in_sel`: `atan_in`'s selection (`Mathri.Atan.arc64InSel`) on a pair of `ZivIn62`.
-/
module

public import Mathri.Atanpi.Spec
public import Mathri.Atanpi.F64.MulZ
public import Mathri.Atan.F64.IN.Fn
public import Mathri.F64.EndsZ
import Mathri.Atanpi.F64.IN.TMD
import Mathri.Atanpi.F64.TinySpec
import Mathri.Atanpi.F64.AccSpec
import Mathri.Atan.F64.CR.AccSpecErr
import Mathri.Log2.F64.IN.Fast
import Mathri.F64.EndsX
import Mathri.F64.Bits
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real

set_option exponentiation.threshold 2000

/-! ## Real bounds -/

theorem atanpiR_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ atanpiR t :=
  div_nonneg (arctan_nonneg.2 h) pi_pos.le

theorem abs_atanpiR (t : ℝ) : |atanpiR t| = atanpiR |t| := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (atanpiR_nonneg h)]
  · have e : atanpiR t = -atanpiR (-t) := by unfold atanpiR; rw [arctan_neg, neg_div, neg_neg]
    rw [abs_of_neg h, e, abs_neg, abs_of_nonneg (atanpiR_nonneg (by linarith only [h]))]

/-- Below `3·2^-1074`: `atanpi t` strictly between `0` and `2^-1074`. -/
theorem atanpi_lt_tiny {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 3 * 2 ^ (-1074 : ℤ)) :
    0 < atanpiR t ∧ atanpiR t < 2 ^ (-1074 : ℤ) := by
  have hT : (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 := by rw [zpow_neg]; norm_num
  rw [hT] at h1 ⊢
  have hb := abs_le.1 (atanpi_tiny t h0 (lt_of_le_of_lt h1 (by norm_num)))
  have hp := pi_gt_d2
  set a := t / π with ha
  have ha0 : 0 < a := div_pos h0 pi_pos
  have hta : a * π = t := by rw [ha]; field_simp
  have h3 : a * 3.14 < a * π := mul_lt_mul_of_pos_left hp ha0
  unfold atanpiR
  constructor
  · linarith only [hb.1, ha0]
  · linarith only [hb.2, h3, hta, h1, ha0]

/-- From `4·2^-1074` up: `atanpi t ≥ 2^-1074`. -/
theorem atanpi_ge_tiny {t : ℝ} (h : 4 * 2 ^ (-1074 : ℤ) ≤ t) : 2 ^ (-1074 : ℤ) ≤ atanpiR t := by
  have hT : (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 := by rw [zpow_neg]; norm_num
  rw [hT] at h ⊢
  have hp := pi_lt_d2
  have hp0 := pi_pos
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) h
  unfold atanpiR
  rw [le_div_iff₀ hp0]
  by_cases hs : t < 1 / 2 ^ 60
  · have hb := abs_le.1 (atanpi_tiny t ht0 hs)
    set a := t / π with ha
    have hta : a * π = t := by rw [ha]; field_simp
    have e : arctan t / π * π = arctan t := by field_simp
    have h1 : arctan t / π ≥ a - a / 2 ^ 121 := by linarith only [hb.1]
    have h2 : (a - a / 2 ^ 121) * π ≤ arctan t / π * π := mul_le_mul_of_nonneg_right h1 hp0.le
    have h3 : 1 / 2 ^ 1074 * π < 3.15 / 2 ^ 1074 := by linarith only [hp]
    rw [e] at h2
    nlinarith only [h2, hta, h, h3, hp0]
  · have h1 := atan_lb60 (not_lt.1 hs)
    nlinarith only [h1, hp]

/-- **From `2^54` up**: `atanpi t` strictly between `1/2 - 2^-54` and `1/2`. -/
theorem atanpi_big {t : ℝ} (ht : 2 ^ 54 ≤ t) : 1 / 2 - 1 / 2 ^ 54 < atanpiR t ∧ atanpiR t < 1 / 2 := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have e := arctan_inv_of_pos ht0
  have hi0 : 0 < arctan t⁻¹ := arctan_pos.2 (inv_pos.2 ht0)
  have hi1 : arctan t⁻¹ ≤ 1 / 2 ^ 54 := by
    have h1 : arctan t⁻¹ ≤ t⁻¹ := by
      have := Mathri.Real.abs_arctan_le t⁻¹
      rw [abs_of_pos hi0, abs_of_pos (inv_pos.2 ht0)] at this; exact this
    have h2 : t⁻¹ ≤ 1 / 2 ^ 54 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) ht
    linarith only [h1, h2]
  have hp := pi_pos
  have hp3 := pi_gt_three
  have hv : atanpiR t = 1 / 2 - arctan t⁻¹ / π := by
    unfold atanpiR; rw [e]; field_simp; ring
  have h1 : arctan t⁻¹ / π < 1 / 2 ^ 54 := by
    rw [div_lt_iff₀ hp]; nlinarith only [hi0, hi1, hp3]
  have h2 : 0 < arctan t⁻¹ / π := div_pos hi0 hp
  rw [hv]; constructor <;> linarith only [h1, h2]

/-! ## Strict enclosures -/

/-- Strictly between `1/2 - 2^-54` and `1/2`, no binary64. -/
theorem half_ne {v : ℝ} (h1 : 1 / 2 - 1 / 2 ^ 54 < v) (h2 : v < 1 / 2) :
    ∀ z : Binary64, Fin64 z → val z ≠ v := by
  refine ne_of_gap (a := (9007199254740991 : ℤ) * 2 ^ (-54 : ℤ)) (E := -2)
    (onGrid_of_int _ _ (by norm_num) (by norm_num)) (by rw [zpow_neg, zpow_neg]; norm_num) ?_ ?_
  · rw [zpow_neg]; norm_num; linarith only [h1]
  · rw [zpow_neg, show (-2 : ℤ) - 52 = -54 by norm_num, zpow_neg]; norm_num; linarith only [h2]

/-- **An enclosure of `atanpi x` is strict** from `4·2^-1074` up and off `±1`. -/
theorem atanpi_strict {lo hi : Binary64} {x : Binary64} (hx : Fin64 x)
    (hE : Encl lo hi (atanpiR (val x))) (h1 : |val x| ≠ 1) (h4 : 4 * 2 ^ (-1074 : ℤ) ≤ |val x|) :
    EnclX lo hi (atanpiR (val x)) := by
  have hp : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  have h0 : val x ≠ 0 := fun e => by rw [e, abs_zero] at h4; linarith only [h4, hp]
  refine enclX_of_ne hE ?_ (by rw [abs_atanpiR]; exact atanpi_ge_tiny h4)
  by_cases hb : |val x| < 2 ^ 60
  · intro z hz e
    have := Mathri.TMD.atanpi_in_tmd x hx h0 h1 hb z hz
    unfold atanpiR at e
    rw [e, sub_self, abs_zero] at this
    exact absurd this (not_lt.2 (by positivity))
  · obtain ⟨b1, b2⟩ := atanpi_big (le_trans (by norm_num) (not_lt.1 hb))
    rcases le_or_gt 0 (val x) with hs | hs
    · rw [abs_of_nonneg hs] at b1 b2; exact half_ne b1 b2
    · rw [abs_of_neg hs] at b1 b2
      have := ne_neg (half_ne b1 b2)
      rwa [show atanpiR (-val x) = -atanpiR (val x) by
        unfold atanpiR; rw [arctan_neg, neg_div], neg_neg] at this

set_option maxRecDepth 8000 in
/-- **Below `2^-1074`**: the ends from `c = ±2^-1074` (the sign of `v`) and the sign word of `-c`
enclose `v ≠ 0` strictly. -/
theorem tiny_ends {c : Binary64} {v : ℝ} (fc : Fin64 c)
    (hcv : (0 < v ∧ val c = 2 ^ (-1074 : ℤ)) ∨ (v < 0 ∧ val c = -2 ^ (-1074 : ℤ)))
    (hv : |v| < 2 ^ (-1074 : ℤ)) :
    EnclX (endsSF c (bits64 (-c))).1 (endsSF c (bits64 (-c))).2 v := by
  have hp : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  have hv0 : v ≠ 0 := by rcases hcv with ⟨h, -⟩ | ⟨h, -⟩ <;> [exact h.ne'; exact h.ne]
  -- a binary64 below `2^-1074` in magnitude is zero
  have hz : ∀ z : Binary64, Fin64 z → |val z| < 2 ^ (-1074 : ℤ) → val z = 0 := fun z hz h => by
    by_contra h0
    exact absurd h (not_lt.2 (abs_ge_of_grid (onGrid_val hz) h0))
  have hab := abs_lt.1 hv
  have vn := val_neg fc
  refine enclX_ends ⟨fc, ?_, fun z fz => ?_, ?_, fun z fz e => ?_⟩
  · rcases hcv with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> [exact hp.ne'; exact neg_ne_zero.2 hp.ne']
  · rcases hcv with ⟨h0, hc⟩ | ⟨h0, hc⟩ <;> rw [hc] <;> constructor
    · intro h; linarith only [h, hab.2]
    · intro h
      by_contra hn
      have := hz z fz (abs_lt.2 ⟨by linarith only [hn, h0, hp], h⟩)
      linarith only [this, hn, h0]
    · intro h
      by_contra hn
      have := hz z fz (abs_lt.2 ⟨h, by linarith only [hn, h0, hp]⟩)
      linarith only [this, hn, h0]
    · intro h; linarith only [h, hab.1]
  · refine signW_of_val (neg_fin fc) (by rw [vn]; exact neg_ne_zero.2 (by
      rcases hcv with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> [exact hp.ne'; exact neg_ne_zero.2 hp.ne']))
      (fun h => ?_) (fun h => ?_)
    · rcases hcv with ⟨-, hc⟩ | ⟨-, hc⟩ <;> simp only [vn, hc] at h ⊢
      · linarith only [h, hp]
      · linarith only [hab.1]
    · rcases hcv with ⟨-, hc⟩ | ⟨-, hc⟩ <;> simp only [vn, hc] at h ⊢
      · linarith only [hab.2]
      · linarith only [h, hp]
  · have := hz z fz (by rw [e]; exact hv)
    exact hv0 (e ▸ this)

/-- A positive `c` and its successor `n` enclose every `v` between them. -/
private theorem encl_succ {c n : Binary64} (fc : Fin64 c) (c0 : 0 < val c)
    (hn : n = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1)) (fn : Fin64 n) {v : ℝ}
    (h1 : val c ≤ v) (h2 : v ≤ val n) : Encl c n v := by
  obtain ⟨-, hnext⟩ := next_spec fc c0
  refine ⟨.inr ⟨fc, h1⟩, .inr ⟨fn, h2⟩, fun z fz hl hg => ?_⟩
  rcases hl with hl | ⟨-, hl⟩
  · exact ninf_not_fin (hl ▸ fc)
  rcases hg with hg | ⟨-, hg⟩
  · exact pinf_not_fin (hg ▸ fn)
  have := (hnext z fz hl).2
  rw [← hn] at this
  exact absurd hg (not_lt.2 this)

/-- `1/2 - 2^-54 ≤ v ≤ 1/2`: `v` between them. -/
theorem half_encl {v : ℝ} (h1 : 1 / 2 - 1 / 2 ^ 54 ≤ v) (h2 : v ≤ 1 / 2) :
    Encl (ExecFloat.Binary.ofNatBits 0x3fdfffffffffffff) (ExecFloat.Binary.ofNatBits 0x3fe0000000000000) v := by
  have a := of_decodes (w := 0x3fdfffffffffffff) (q := 1 / 2 - 1 / 2 ^ 54) (by decide +kernel)
  have b := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  refine encl_succ a.1 (by rw [a.2]; norm_num) ?_ b.1 (by rw [a.2]; push_cast; exact h1)
    (by rw [b.2]; push_cast; exact h2)
  rw [toNatBits_ofNatBits_lt _ (by norm_num)]

/-- The negated ends, around `v` when `-v` lies in `[1/2 - 2^-54, 1/2]`. -/
theorem half_encl_neg {v : ℝ} (h1 : 1 / 2 - 1 / 2 ^ 54 ≤ -v) (h2 : -v ≤ 1 / 2) :
    Encl (ExecFloat.Binary.ofNatBits 0xbfe0000000000000) (ExecFloat.Binary.ofNatBits 0xbfdfffffffffffff) v :=
  encl_neg_word (a := 0x3fdfffffffffffff) (b := 0x3fe0000000000000) (by norm_num) (by norm_num)
    (half_encl h1 h2)

/-! ## The selection -/

/-- `ZivIn62` holds of the pair with the sign of `x` on both words, around `±Y`. -/
theorem zivIn62_sgn {k : Binary64 × Binary64} {Y : ℝ} (hz : ZivIn62 k Y) (x : Binary64) :
    ZivIn62 (arcSgnPair k x) (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then Y else -Y) := by
  obtain ⟨f1, f2, h3, h4, h5, h6⟩ := hz
  unfold arcSgnPair
  rw [sp64_sgn, sp64_sgn]
  split_ifs
  · exact ⟨f1, f2, h3, h4, h5, h6⟩
  · refine ⟨neg_fin f1, neg_fin f2, ?_, ?_, ?_, ?_⟩
    · rw [val_neg f1, val_neg f2,
        show -val k.1 + -val k.2 - -Y = -(val k.1 + val k.2 - Y) by ring, abs_neg, abs_neg]
      exact h3
    · rw [val_neg f2, abs_neg, abs_neg]; exact h4
    · rw [abs_neg]; exact h5
    · rw [abs_neg]; exact h6

/-- **The selection encloses `Y`**: from `ZivIn62 k Y` and an accurate path's result `ca` whose
ends enclose `Y`. -/
theorem ap_in_sel {k : Binary64 × Binary64} {Y : ℝ} (hz : ZivIn62 k Y) (hY : 1 / 2 ^ 55 ≤ |Y|)
    (hY1 : |Y| ≤ 1100) {ca : Binary64}
    (hca : Encl (endsSF ca (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ca))).1
      (endsSF ca (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ca))).2 Y) :
    Encl (endsSF (arc64InSel k ca).1 (arc64InSel k ca).2).1
      (endsSF (arc64InSel k ca).1 (arc64InSel k ca).2).2 Y := by
  obtain ⟨fh, fl, hk, hl, -, -⟩ := hz
  by_cases ht : Mathri.Exp2.absF (k.1 + k.2) * d64 Mathri.Exp2.wE62 <
      Mathri.Exp2.absF (k.1 - (k.1 + k.2) + k.2)
  · rw [show arc64InSel k ca = (k.1 + k.2,
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (k.1 - (k.1 + k.2) + k.2))) from ite_eq_left ht]
    exact Mathri.Log2.l64InFast_encl fh fl (K := 37 / 2 ^ 68) (by norm_num) hk
      (le_trans hl (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) hY hY1 ht
  · rw [show arc64InSel k ca = Mathri.Log2.withBits ca from ite_eq_right ht]
    exact hca

end Mathri.Atanpi
