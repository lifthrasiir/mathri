/-
The ending `Mathri.F64.nudgeDD` is faithful: `nudge_faithful` for a sum in which the nudge is taken in anywhere,
`nudgeDD_faithful` for a double-double.
-/
module

public import Mathri.F64.Nudge
import Mathri.F64.ModeDD
import Mathri.F64.Err
import all Mathri.F64.TinyStep

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics Mathri.IR

set_option exponentiation.threshold 2000

/-- A rounding is within an ulp. -/
theorem roundAtM_ulp (m : Mode) (z : ℝ) : |Model.roundAt fmt z m - z| ≤ ulp z := by
  rw [Model.roundAt_eq_round]
  exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ z

/-- **The ending**: a sum `h + L` in the mode, `L` the low part with a quarter of the nudge, is within an ulp of
`v` if the sum without the nudge is within `0.48·2^-54·|v|` of it. -/
theorem nudge_faithful {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {h L : Binary64} {v : ℝ}
    (fh : Fin64 h) (fL : Fin64 L) (h0 : 2 ^ (-900 : ℤ) ≤ |val h|) (h1 : |val h| ≤ 2 ^ (900 : ℤ))
    (hv : |val h - v| ≤ |v| / 100)
    (hL : |val h + val L - val (nudgeN m h) / 4 - v| ≤ 48 / 100 / 2 ^ 54 * |v|) :
    Fin64 (ExecFloat.Binary.add h L m) ∧ |val (ExecFloat.Binary.add h L m) - v| ≤ ulp v := by
  obtain ⟨-, n1, n2⟩ := nudgeN_spec hm fh h0 h1
  have uv := ulp_ge v
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at uv
  have a1 : 99 / 100 * |v| ≤ |val h| := by
    have := abs_sub_abs_le_abs_sub v (val h)
    rw [abs_sub_comm] at this; linarith only [this, hv]
  have a2 : |val h| ≤ 101 / 100 * |v| := by
    have := abs_le_of_sub hv; linarith only [this]
  have hh : 0 < |val h| := (two_zpow_pos _).trans_le h0
  have hv0 : 0 < |v| := by linarith only [a2, hh]
  have big : 4 * (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  -- `w = h + L` is beyond `v` in the direction of the nudge, by less than `2^-53·|v|`
  obtain ⟨w, hw⟩ : ∃ w, w = val h + val L := ⟨_, rfl⟩
  rw [← hw] at hL
  have L1 := abs_le.1 hL
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → nudgeDir m (val h) = σ →
      0 ≤ σ * (w - v) ∧ σ * (w - v) ≤ 1 / 2 ^ 53 * |v| := by
    intro σ hσ e
    rw [e] at n1 n2
    rcases hσ with rfl | rfl <;> constructor <;> linarith only [L1.1, L1.2, n1, n2, a1, a2, hv0]
  have hs : nudgeDir m (val h) = 1 ∨ nudgeDir m (val h) = -1 := by
    unfold nudgeDir; split <;> [simp; simp; (split_ifs <;> simp)]
  obtain ⟨k1, k2⟩ := key _ hs rfl
  have szw : |w| ≤ 2 ^ (1023 : ℤ) := by
    have b1 : |w - v| ≤ 1 / 2 ^ 53 * |v| := by
      rcases hs with e | e <;> rw [e] at k1 k2 <;> rw [abs_le] <;> constructor <;>
        linarith only [k1, k2, hv0]
    have b2 := abs_le_of_sub b1
    generalize (2 : ℝ) ^ (900 : ℤ) = T at *
    generalize (2 : ℝ) ^ (1023 : ℤ) = V at *
    linarith only [b2, a1, h1, big, hv0]
  obtain ⟨f, e⟩ := addM_spec m fh fL (by rw [← hw]; exact szw)
  rw [← hw] at e
  refine ⟨f, ?_⟩
  rw [e]
  have rv := abs_le.1 (roundAtM_ulp m v)
  -- down and up
  have dn : 0 ≤ w - v → w - v ≤ 1 / 2 ^ 53 * |v| →
      |Model.roundAt fmt v .down - v| ≤ ulp v → |Model.roundAt fmt w .down - v| ≤ ulp v := by
    intro t1 t2 t3
    have p := (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) w).2.1
    change Model.roundAt fmt w .down ≤ w at p
    have q := Model.roundAt_mono fmt (show v ≤ w by linarith only [t1]) .down
    have t4 := abs_le.1 t3
    rw [abs_le]; constructor <;> linarith only [p, q, t2, t4.1, uv]
  have up : w - v ≤ 0 → -(1 / 2 ^ 53 * |v|) ≤ w - v →
      |Model.roundAt fmt v .up - v| ≤ ulp v → |Model.roundAt fmt w .up - v| ≤ ulp v := by
    intro t1 t2 t3
    have p := (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) w).2.1
    change w ≤ Model.roundAt fmt w .up at p
    have q := Model.roundAt_mono fmt (show w ≤ v by linarith only [t1]) .up
    have t4 := abs_le.1 t3
    rw [abs_le]; constructor <;> linarith only [p, q, t2, t4.2, uv]
  rcases hm with rfl | rfl | rfl
  · unfold nudgeDir at k1 k2
    rw [one_mul] at k1 k2
    exact dn k1 k2 (roundAtM_ulp _ _)
  · unfold nudgeDir at k1 k2
    exact up (by linarith only [k1]) (by linarith only [k2]) (roundAtM_ulp _ _)
  · unfold nudgeDir at k1 k2
    dsimp only at k1 k2
    have sg : |val h - v| ≤ |v| / 100 := hv
    have sg' := abs_le.1 sg
    rcases le_total 0 (val h) with hp | hp
    · rw [ite_eq_left hp, one_mul] at k1 k2
      have v0 : 0 ≤ v := by
        by_contra hc
        rw [abs_of_neg (not_le.1 hc)] at sg' hv0; linarith only [sg'.1, sg'.2, hp, hv0]
      rw [rz_down (by linarith only [k1, v0])]
      exact dn k1 k2 (roundAtM_ulp _ _)
    · have hn : val h < 0 := lt_of_le_of_ne hp (abs_pos.1 hh)
      rw [ite_eq_right (not_le.2 hn)] at k1 k2
      have v0 : v ≤ 0 := by
        by_contra hc
        rw [abs_of_pos (not_le.1 hc)] at sg' hv0; linarith only [sg'.1, sg'.2, hp, hv0]
      rw [rz_up (by linarith only [k1, v0])]
      exact up (by linarith only [k1]) (by linarith only [k2]) (roundAtM_ulp _ _)

/-- **`nudgeDD` is faithful** for `h + l` within `2^-60·|v|` of `v`. -/
theorem nudgeDD_faithful {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {h l : Binary64} {v : ℝ}
    (fh : Fin64 h) (fl : Fin64 l) (h0 : 2 ^ (-900 : ℤ) ≤ |val h|) (h1 : |val h| ≤ 2 ^ (900 : ℤ))
    (hl : |val l| ≤ |v| / 2 ^ 10) (hv : |val h + val l - v| ≤ |v| / 2 ^ 60) :
    Fin64 (nudgeDD m h l) ∧ |val (nudgeDD m h l) - v| ≤ ulp v := by
  obtain ⟨fn, n1, n2⟩ := nudgeN_spec hm fh h0 h1
  obtain ⟨fq, vq⟩ : Fin64 (ExecFloat.Binary.ofNatBits wQuarter : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wQuarter : Binary64) = 1 / 4 := by
    have := of_decodes (w := wQuarter) (q := 1 / 4) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; push_cast; ring⟩
  have hh : 0 < |val h| := (two_zpow_pos _).trans_le h0
  have v0 := abs_nonneg v
  have hv' : |val h - v| ≤ |v| / 100 := by
    have := abs_sub (val h + val l - v) (val l)
    rw [show val h + val l - v - val l = val h - v by ring] at this
    linarith only [this, hl, hv, v0]
  have a2 : |val h| ≤ 101 / 100 * |v| := by
    have := abs_le_of_sub hv'; linarith only [this]
  have a1 : |v| ≤ 2 * |val h| := by
    have := abs_sub_abs_le_abs_sub v (val h)
    rw [abs_sub_comm] at this; linarith only [this, hv', v0]
  have aN : |val (nudgeN m h)| ≤ |v| / 2 ^ 51 := by
    have hs : nudgeDir m (val h) = 1 ∨ nudgeDir m (val h) = -1 := by
      unfold nudgeDir; split <;> [simp; simp; (split_ifs <;> simp)]
    rcases hs with e | e <;> rw [e] at n1 n2 <;> rw [abs_le] <;> constructor <;>
      linarith only [n1, n2, a2, hh]
  unfold nudgeDD
  have sz : |val (nudgeN m h) * (1 / 4) + val l| ≤ |v| / 2 ^ 9 := by
    have := abs_add_le (val (nudgeN m h) * (1 / 4)) (val l)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this
    linarith only [this, aN, hl, v0]
  obtain ⟨fL, eL⟩ := fmaM_val m fn fq fl (by
    rw [vq]
    have big : 4 * (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    generalize (2 : ℝ) ^ (900 : ℤ) = T at *
    generalize (2 : ℝ) ^ (1023 : ℤ) = V at *
    linarith only [sz, a1, h1, big, hh])
  rw [vq] at eL
  have e := roundAtM_err m (val (nudgeN m h) * (1 / 4) + val l)
  rw [← eL, u_eq] at e
  have hη : 2 * η ≤ |v| / 2 ^ 70 := by
    have : 2 * η ≤ 2 ^ (-900 : ℤ) / 2 ^ 71 := by unfold η; norm_num
    have := this.trans (div_le_div_of_nonneg_right h0 (by norm_num))
    linarith only [this, a2, v0]
  refine nudge_faithful hm fh fL h0 h1 hv' ?_
  generalize val (ExecFloat.Binary.fma (nudgeN m h) (ExecFloat.Binary.ofNatBits wQuarter) l m) = L at *
  have e' : |L - (val (nudgeN m h) * (1 / 4) + val l)| ≤ |v| / 2 ^ 59 := by
    linarith only [e, sz, hη, v0]
  rw [show val h + L - val (nudgeN m h) / 4 - v =
    (L - (val (nudgeN m h) * (1 / 4) + val l)) + (val h + val l - v) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [e', hv, v0]

end Mathri.F64
