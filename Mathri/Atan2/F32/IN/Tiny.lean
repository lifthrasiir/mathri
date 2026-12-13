/-
The tiny branch of `atan2f_in`: for `x > 0` and `0 < Q = y/x < 2^-26`, the ends from `p`, the
binary64 below `q0 = RN64(Q)` (`Mathri.F32.tailF`), enclose `atan Q` strictly (`tinyIn_enclX`).

* `val_far`: a binary32 other than `Q` is at least `2^-49·Q` from it: it is an odd multiple of a
  power of two, a midpoint of a finer grid (`Mathri.Atan2.mid_far`).
* So no binary32 lies in `[Q·(1 - 2^-50), Q)` (`no_gap`), where both `p` and `atan Q` lie
  (`pred_near`): the ends around `p` are those around `atan Q`, which is no binary32. When `Q` is a
  binary32 they are `[Q⁻, Q]`.
* Below `2^-150`, `RN32(p)` is `+0` and the ends are `[+0, 2^-149]` (`tailF_zero`).
-/
module

import Mathri.Atan2.F32.Tiny
public import Mathri.F32.EndsX
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- **A binary32 other than a quotient `Q` of binary32 values is at least `2^-49·Q` from it.** -/
private theorem val_far {a b : ℝ} (ha : F32.OnGrid a) (hb : F32.OnGrid b) (ha0 : 0 < a) (hb0 : 0 < b)
    {z : ℝ} (hz : F32.OnGrid z) (hne : z ≠ a / b) : a / b / 2 ^ 49 ≤ |z - a / b| := by
  set Q := a / b with hQd
  have hQ0 : 0 < Q := div_pos ha0 hb0
  by_cases hz2 : z ≤ Q / 2
  · rw [abs_of_neg (by linarith only [hz2, hQ0])]
    have : Q / 2 ^ 49 ≤ Q / 2 := div_le_div_of_nonneg_left hQ0.le (by norm_num) (by norm_num)
    linarith only [this, hz2]
  push Not at hz2
  have hzp : 0 < z := lt_trans (by positivity) hz2
  obtain ⟨m, e, rfl, hm, he⟩ := hz
  have hm0 : 0 < m := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg (show (m : ℝ) ≤ 0 by exact_mod_cast h)
      (F32.two_zpow_pos e).le
    linarith only [this, hzp]
  have hm24 : m < 2 ^ 24 := (abs_lt.1 hm).2
  -- `m = 2^t·(2k + 1)`
  obtain ⟨t, o, ho, hmo⟩ := Nat.exists_eq_two_pow_mul_odd (n := m.toNat) (by omega)
  obtain ⟨k, hk⟩ := ho
  have hz' : (m : ℝ) * 2 ^ e = (2 * (k : ℤ) + 1) * 2 ^ ((t : ℤ) + e + 1 - 1) := by
    have hmr : (m : ℝ) = 2 ^ t * (2 * k + 1) := by
      have : (m : ℤ) = ((2 ^ t * o : ℕ) : ℤ) := by rw [← hmo]; omega
      rw [this, hk]; push_cast; ring
    rw [hmr, show (t : ℤ) + e + 1 - 1 = (t : ℤ) + e by ring, zpow_add₀ (by norm_num), zpow_natCast]
    push_cast; ring
  have hf := mid_far ha hb ha0 hb0 k ((t : ℤ) + e + 1) (by rw [← hz']; exact Ne.symm hne)
  rw [← hz', abs_sub_comm] at hf
  refine le_trans (le_min (div_le_div_of_nonneg_left hQ0.le (by norm_num) (by norm_num)) ?_) hf
  -- `2^(t + e) ≥ 2^e > z/2^24 > Q/2^25`
  have h1 : (2 : ℝ) ^ e ≤ 2 ^ ((t : ℤ) + e + 1 - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2 : (m : ℝ) * 2 ^ e < 2 ^ 24 * 2 ^ e :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hm24) (F32.two_zpow_pos e)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h1, h2, hz2, hQ0]

/-- **No binary32 in `[Q·(1 - 2^-50), Q)`.** -/
private theorem no_gap {a b : ℝ} (ha : F32.OnGrid a) (hb : F32.OnGrid b) (ha0 : 0 < a) (hb0 : 0 < b)
    {z : ℝ} (hz : F32.OnGrid z) : z < a / b * (1 - 1 / 2 ^ 50) ∨ a / b ≤ z := by
  have hQ0 : 0 < a / b := div_pos ha0 hb0
  by_cases he : z = a / b
  · exact .inr he.ge
  have h := val_far ha hb ha0 hb0 hz he
  rcases le_or_gt (a / b) z with h1 | h1
  · exact .inr h1
  · left
    rw [abs_of_neg (by linarith only [h1])] at h
    linarith only [h, hQ0]

/-- **`p` and `atan Q`**: both in `[Q·(1 - 2^-50), Q)`, `p` the binary64 below `q0 = RN64(Q)`. -/
private theorem pred_near {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hQ : a / b < 1 / 2 ^ 26)
    (hQlo : (2 : ℝ) ^ (-300 : ℤ) ≤ a / b) {q : Binary64} (hf : Fin64 q)
    (hqv : val q = Model.roundAt fmt (a / b)) :
    Fin64 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits q - 1) : Binary64) ∧
      a / b * (1 - 1 / 2 ^ 50) ≤
        val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits q - 1) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits q - 1) : Binary64) < a / b ∧
      a / b * (1 - 1 / 2 ^ 50) ≤ Real.arctan (a / b) ∧ Real.arctan (a / b) < a / b := by
  set Q := a / b with hQd
  have hQ0 : 0 < Q := div_pos ha0 hb0
  have hqe : |val q - Q| ≤ u * Q + η := by
    rw [hqv]; have := roundAt_err Q; rwa [abs_of_pos hQ0] at this
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ Q / 2 ^ 700 := by
    have : η ≤ (2 : ℝ) ^ (-300 : ℤ) / 2 ^ 700 := by norm_num
    exact this.trans (div_le_div_of_nonneg_right hQlo (by positivity))
  have hq1 := (abs_le.1 hqe).1
  have hq2 := (abs_le.1 hqe).2
  rw [hu] at hq1 hq2
  have hqlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ val q := by
    have : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-300 : ℤ) / 2 := by
      rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hh : Q / 2 ≤ val q := by
      have : Q / 2 ^ 700 ≤ Q / 4 := div_le_div_of_nonneg_left hQ0.le (by norm_num) (by norm_num)
      linarith only [hq1, hη, this, hQ0]
    exact this.trans ((div_le_div_of_nonneg_right hQlo (by norm_num)).trans hh)
  obtain ⟨hpf, hp1, hp2⟩ := pred_spec hf hqlo
  have hq0 : 0 < val q := lt_of_lt_of_le (F64.two_zpow_pos _) hqlo
  have hQ2 : Q ^ 2 ≤ 1 / 2 ^ 52 := by
    have := pow_le_pow_left₀ hQ0.le hQ.le 2; norm_num at this ⊢; linarith only [this]
  refine ⟨hpf, by nlinarith only [hp1, hq1, hη, hQ0], by nlinarith only [hp2, hq2, hη, hQ0], ?_,
    Real.arctan_lt_self hQ0⟩
  -- `atan Q ≥ Q/(1 + Q²) ≥ Q·(1 - Q²)`
  have h := Mathri.Real.div_one_add_sq_le_arctan hQ0.le
  have : Q * (1 - 1 / 2 ^ 50) ≤ Q / (1 + Q ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hQ2, hQ0]
  linarith only [this, h]

/-- Every positive binary32 is at least `2^-149`. -/
private theorem pos_ge149 {z : ℝ} (hz : F32.OnGrid z) (h0 : 0 < z) : (2 : ℝ) ^ (-149 : ℤ) ≤ z := by
  obtain ⟨A, α, rfl, hA0, -⟩ := grid_pos hz h0
  obtain ⟨m, e, he, -, he149⟩ := hz
  -- the exponent of the grid is at least `-149`: `A·2^α = m·2^e`
  have hm0 : 0 < m := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg (show (m : ℝ) ≤ 0 by exact_mod_cast h)
      (F32.two_zpow_pos e).le
    rw [← he] at this; linarith only [this, h0]
  rw [he]
  calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he149
    _ = 1 * 2 ^ e := (one_mul _).symm
    _ ≤ m * 2 ^ e := mul_le_mul_of_nonneg_right (by exact_mod_cast hm0) (F32.two_zpow_pos e).le

set_option maxRecDepth 8000 in
/-- **Below `2^-150`**: a positive `v` that rounds to binary32 zero has the ends `[+0, 2^-149]`. -/
private theorem tailF_zero {v : Binary64} (hv : Fin64 v) (h0 : 0 < val v) (hc : F32.Fin32 (rndF v))
    (hcv : F32.val (rndF v) = Model.roundAt F32.fmt (val v)) (hc0 : F32.val (rndF v) = 0) :
    F32.tailF v = (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 1, ()) := by
  have hws := rnd_bits_pos hv h0
  have hw0 : ExecFloat.Binary.toNatBits (rndF v) = 0 := by
    by_contra h
    exact (F32.val_word_sign _ hc).2.2.1 (by omega) hc0
  unfold F32.tailF
  dsimp only
  obtain ⟨fe, ve⟩ := F32.sub_rn_exact hv hc hcv
  obtain ⟨s0, -, sn⟩ := F32.signW_word fe
  rw [ve, hc0, sub_zero] at s0 sn
  set c := rndF v with hcd
  set we := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (v - F64.extF c)) with hwe
  obtain ⟨-, tp, -⟩ := F64.steps we _ (F64.and_mask we)
  have hz : ¬ we &&& 0x7fffffffffffffff#64 = 0 := fun h => by linarith only [s0 h, h0]
  have hlt : we < 0x8000000000000000#64 := by
    by_contra h; linarith only [sn hz h, h0]
  have hw := F32.bits32_lt c
  have hwc : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)).toNat = ExecFloat.Binary.toNatBits c := by
    rw [BitVec.toNat_ofNat]; omega
  obtain ⟨n0, -⟩ := F32.neg_steps (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)) 0 (.inl rfl)
  obtain ⟨p0, -⟩ := F32.neg_steps (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)) 1 (.inr rfl)
  rw [hwc] at n0 p0
  obtain ⟨d0, u1⟩ := tp hz hlt
  have e1 : (1 : BitVec 64).setWidth 32 = 1 := rfl
  have e0 : (0 : BitVec 64).setWidth 32 = 0 := rfl
  rw [u1, d0, e0, e1, n0 (by omega), p0 (by omega), sub_zero, hw0]
  rfl

set_option maxRecDepth 8000 in
/-- **The tiny branch of `atan2f_in`**: for positive binary32 values `a ≤ b` with `Q = a/b < 2^-26`,
`q0 = RN64(Q)`, the ends from the binary64 below `q0` enclose `atan Q` strictly. -/
theorem tinyIn_enclX {a b : ℝ} (ha : F32.OnGrid a) (hb : F32.OnGrid b) (ha0 : 0 < a) (hb0 : 0 < b)
    (hQ : a / b < 1 / 2 ^ 26) (hQlo : (2 : ℝ) ^ (-300 : ℤ) ≤ a / b) {q : Binary64} (hf : Fin64 q)
    (hqv : val q = Model.roundAt fmt (a / b)) :
    F32.EnclX (F32.tailF (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits q - 1))).1
      (F32.tailF (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits q - 1))).2.1
      (Real.arctan (a / b)) := by
  set Q := a / b with hQd
  have hQ0 : 0 < Q := div_pos ha0 hb0
  obtain ⟨hpf, hp1, hp2, hf1, hf2⟩ := pred_near ha0 hb0 hQ hQlo hf hqv
  set p : Binary64 := ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits q - 1) with hpd
  set f := Real.arctan Q with hfd
  have hp0 : 0 < val p := lt_of_lt_of_le (by nlinarith only [hQ0]) hp1
  have hf0 : 0 < f := lt_of_lt_of_le (by nlinarith only [hQ0]) hf1
  obtain ⟨hc, hcv⟩ := rnd_spec hpf (by
    rw [abs_of_pos hp0]; linarith only [hp2, hQ, show (1 : ℝ) / 2 ^ 26 ≤ 2 ^ (127 : ℤ) by norm_num])
  have gap := fun (z : Binary32) (hz : F32.Fin32 z) => no_gap ha hb ha0 hb0 (F32.onGrid_val hz)
  by_cases hc0 : F32.val (rndF p) = 0
  · -- `[+0, 2^-149]`: `Q < 2^-149`, as `RN32(p) = 0`
    rw [tailF_zero hpf hp0 hc hcv hc0]
    have hp150 : val p ≤ 2 ^ (-150 : ℤ) := by
      by_contra h; push Not at h
      exact F32.rn_ne_zero (by rwa [abs_of_pos hp0]) (hcv ▸ hc0)
    have hQ149 : Q < 2 ^ (-149 : ℤ) := by
      have e : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by
        rw [show (-149 : ℤ) = 1 + -150 by norm_num, zpow_add₀ (by norm_num)]; norm_num
      rw [e]; nlinarith only [hp1, hp150, hQ0]
    have f0 : F32.Fin32 (ExecFloat.Binary.ofNatBits 0 : Binary32) := F32.fin_of_word (by norm_num)
    have f1 : F32.Fin32 (ExecFloat.Binary.ofNatBits 1 : Binary32) := F32.fin_of_word (by norm_num)
    have v0 : F32.val (ExecFloat.Binary.ofNatBits 0 : Binary32) = 0 := by
      have := (F32.val_word_sign _ f0).2.2.2
      rw [F32.bits_lt32 0 (by norm_num)] at this; exact this (by norm_num)
    have v1 : F32.val (ExecFloat.Binary.ofNatBits 1 : Binary32) = 2 ^ (-149 : ℤ) := by
      rw [F32.val_eq_wordVal f1 (by rw [F32.bits_lt32 _ (by norm_num)]; norm_num),
        F32.bits_lt32 _ (by norm_num)]
      unfold F32.wordVal F32.wordAbs32
      norm_num
    have he : F32.Encl (ExecFloat.Binary.ofNatBits 0) (ExecFloat.Binary.ofNatBits 1) f := by
      refine ⟨.inr ⟨f0, by rw [v0]; exact hf0.le⟩, .inr ⟨f1, by rw [v1]; linarith only [hf2, hQ149]⟩,
        fun z hz hlo hhi => ?_⟩
      rcases hlo with hlo | ⟨-, hlo⟩
      · exact absurd (hlo ▸ f0) (by decide)
      rcases hhi with hhi | ⟨-, hhi⟩
      · exact absurd (hhi ▸ f1) (by decide)
      rw [v0] at hlo; rw [v1] at hhi
      exact absurd (pos_ge149 (F32.onGrid_val hz) hlo) (not_le.2 hhi)
    refine F32.enclX_of he (F32.encl_ne he (.inr ⟨f0, by rw [v0]; exact hf0⟩)
      (.inr ⟨f1, by rw [v1]; linarith only [hf2, hQ149]⟩)) (fun _ _ _ => by decide) (fun h => absurd h (not_lt.2 hf0.le))
  · -- the ends around `p` are those around `f`
    have hE := F32.tail_encl hpf hc hcv (.inr hc0) (f := val p) (b := 0) (by simp)
      (fun y _ hy => by rw [abs_nonpos_iff, sub_eq_zero] at hy; exact hy)
    obtain ⟨hl, hh, hb⟩ := hE
    have hlo : F32.LtR (F32.tailF p).1 f := by
      rcases hl with hl | ⟨fl, vl⟩
      · exact .inl hl
      · refine .inr ⟨fl, ?_⟩
        rcases gap _ fl with g | g
        · linarith only [g, hf1]
        · linarith only [g, vl, hp2]
    have hhi : F32.GtR (F32.tailF p).2.1 f := by
      rcases hh with hh | ⟨fh, vh⟩
      · exact .inl hh
      · refine .inr ⟨fh, ?_⟩
        rcases gap _ fh with g | g
        · linarith only [g, vh, hp1]
        · linarith only [g, hf2]
    have he : F32.Encl (F32.tailF p).1 (F32.tailF p).2.1 f := by
      refine ⟨?_, ?_, hb⟩
      · rcases hlo with h | ⟨fl, vl⟩
        · exact .inl h
        · exact .inr ⟨fl, vl.le⟩
      · rcases hhi with h | ⟨fh, vh⟩
        · exact .inl h
        · exact .inr ⟨fh, vh.le⟩
    have cpos : 0 < F32.val (rndF p) := by
      have := Model.roundAt_mono F32.fmt hp0.le
      rw [Model.roundAt_zero, ← hcv] at this
      exact lt_of_le_of_ne this (Ne.symm hc0)
    exact F32.enclX_of he (F32.encl_ne he hlo hhi) (fun _ _ _ => (F32.tail_sign hc).1 cpos)
      (fun h => absurd h (not_lt.2 hf0.le))

end Mathri.Atan2
