/-
Strict enclosures (`Mathri.F32.EnclX`) from the ends of a binary32 interval program.

* `enclX_of`: an enclosure of a value that is no binary32, with zero ends of its sign, is strict;
  `enclX_rn`: so is one of a value that rounds to nearest to another binary32.
* `tail_enclX`: the ends from a binary64 kernel value (`tailF`) enclose `f` strictly when no binary32
  at all lies within the kernel's bound `b` of `f` (the strict form of a table-maker's-dilemma axiom):
  then `f` is no binary32, and a zero end has the sign of `c = RN32(v)`, which is that of `f`
  (`tail_sign`).
-/
module

public import Mathri.F32.Ends
public import Mathri.F32.Directed

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 8000

/-- An enclosure of a value that is no binary32 is strict when its zero ends have its sign. -/
theorem enclX_of {lo hi : Binary32} {v : ℝ} (h : Encl lo hi v)
    (hn : ∀ z : Binary32, Fin32 z → val z ≠ v)
    (h0 : 0 < v → Fin32 lo → val lo = 0 → signBit lo = false)
    (h1 : v < 0 → Fin32 hi → val hi = 0 → signBit hi = true) : EnclX lo hi v :=
  ⟨h, fun _ => hn, h0, h1⟩

/-- **An enclosure of a value that rounds to nearest to another binary32 is strict**, when its zero
ends have its sign: a binary32 value rounds to itself. -/
theorem enclX_rn {lo hi c : Binary32} {v : ℝ} (h : Encl lo hi v)
    (hr : Model.roundAt fmt v = val c) (hne : v ≠ val c)
    (h0 : 0 < v → Fin32 lo → val lo = 0 → signBit lo = false)
    (h1 : v < 0 → Fin32 hi → val hi = 0 → signBit hi = true) : EnclX lo hi v :=
  enclX_of h (fun z hz e => hne (by rw [← hr, ← e, roundAt_of_onGrid (onGrid_val hz)])) h0 h1

/-- Strictly inside an enclosure, `v` is no binary32. -/
theorem encl_ne {lo hi : Binary32} {v : ℝ} (h : Encl lo hi v) (hl : LtR lo v) (hh : GtR hi v) :
    ∀ z : Binary32, Fin32 z → val z ≠ v := fun z hz e => h.2.2 z hz (e ▸ hl) (e ▸ hh)

/-- The least positive binary32, `2^-149`. -/
private theorem exists_tiny : ∃ z : Binary32, Fin32 z ∧ val z = 2 ^ (-149 : ℤ) := by
  have h1 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have h2 : (1 : ℝ) ≤ maxR := by
    rw [maxR, posMax_eq]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  have hg := onGrid_of_int 1 (-149) (by norm_num) le_rfl
  rw [Int.cast_one, one_mul] at hg
  obtain ⟨z, hz, hv⟩ := exists_of_grid hg
    (by rw [abs_of_pos (zpow_pos (by norm_num) _)]; exact h1.trans h2)
  exact ⟨z, hz, hv⟩

/-- An enclosure of `v > 2^-149` has no finite lower end of value zero: `2^-149` would lie strictly
between its ends. -/
private theorem lo_ne_zero {lo hi : Binary32} {v : ℝ} (h : Encl lo hi v) (hv : 2 ^ (-149 : ℤ) < v)
    (hl : Fin32 lo) : val lo ≠ 0 := by
  intro h0
  obtain ⟨z, hz, hzv⟩ := exists_tiny
  refine h.2.2 z hz (.inr ⟨hl, by rw [h0, hzv]; positivity⟩) ?_
  rcases h.2.1 with e | ⟨fh, vh⟩
  · exact .inl e
  · exact .inr ⟨fh, by rw [hzv]; linarith only [hv, vh]⟩

/-- **A strict enclosure of a value above `2^-149`**: an enclosure whose ends differ only around a
value that is no binary32. -/
theorem enclX_pos {lo hi : Binary32} {v : ℝ} (h : Encl lo hi v) (hv : 2 ^ (-149 : ℤ) < v)
    (hn : lo ≠ hi → ∀ z : Binary32, Fin32 z → val z ≠ v) : EnclX lo hi v :=
  ⟨h, hn, fun _ hl h0 => absurd h0 (lo_ne_zero h hv hl),
    fun hv' => absurd hv' (not_lt.2 (le_trans (by positivity) hv.le))⟩

/-- The greatest negative binary32, `-2^-149`. -/
private theorem exists_ntiny : ∃ z : Binary32, Fin32 z ∧ val z = -2 ^ (-149 : ℤ) := by
  obtain ⟨z, hz, hv⟩ := exists_tiny
  obtain ⟨w, hw, hwv⟩ := exists_of_grid (onGrid_neg (onGrid_val hz))
    (by rw [abs_neg]; exact abs_val_le_max hz)
  exact ⟨w, hw, by rw [hwv, hv]⟩

/-- An enclosure of `v < -2^-149` has no finite upper end of value zero. -/
private theorem hi_ne_zero {lo hi : Binary32} {v : ℝ} (h : Encl lo hi v) (hv : v < -2 ^ (-149 : ℤ))
    (hh : Fin32 hi) : val hi ≠ 0 := by
  intro h0
  obtain ⟨z, hz, hzv⟩ := exists_ntiny
  refine h.2.2 z hz ?_ (.inr ⟨hh, by rw [h0, hzv]; exact neg_neg_of_pos (by positivity)⟩)
  rcases h.1 with e | ⟨fl, vl⟩
  · exact .inl e
  · exact .inr ⟨fl, by rw [hzv]; linarith only [hv, vl]⟩

/-- **A strict enclosure of a value beyond `2^-149` in magnitude**: an enclosure whose ends differ
only around a value that is no binary32. -/
theorem enclX_abs {lo hi : Binary32} {v : ℝ} (h : Encl lo hi v) (hv : 2 ^ (-149 : ℤ) < |v|)
    (hn : lo ≠ hi → ∀ z : Binary32, Fin32 z → val z ≠ v) : EnclX lo hi v := by
  refine ⟨h, hn, fun hp hl h0 => absurd h0 (lo_ne_zero h (by rwa [abs_of_pos hp] at hv) hl),
    fun hn' hh h0 => absurd h0 (hi_ne_zero h ?_ hh)⟩
  rw [abs_of_neg hn'] at hv
  linarith only [hv]

/-- `[c, c]` encloses the value of `c` strictly. -/
theorem enclX_self {c : Binary32} (hc : Fin32 c) : EnclX c c (val c) :=
  ⟨encl_self hc, fun h => absurd rfl h, fun h _ h0 => absurd h (by rw [h0]; exact lt_irrefl 0),
    fun h _ h0 => absurd h (by rw [h0]; exact lt_irrefl 0)⟩

theorem signBit_word (n : ℕ) (hn : n < 2 ^ 32) :
    signBit (ExecFloat.Binary.ofNatBits n : Binary32) = decide (2 ^ 31 ≤ n) := by
  unfold signBit; rw [bits_lt32 n hn]

set_option maxRecDepth 8000 in
/-- **The zero ends of `tailF` have the sign of `c = RN32(v)`**: the lower end of a positive `c`
and the upper end of a negative one are words of that sign. -/
theorem tail_sign {v : Binary64} (hc : Fin32 (F64.rndF v)) :
    (0 < val (F64.rndF v) → signBit (tailF v).1 = false) ∧
      (val (F64.rndF v) < 0 → signBit (tailF v).2.1 = true) := by
  unfold tailF
  dsimp only
  set c := F64.rndF v with hcd
  set we := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (v - F64.extF c)) with hwe
  obtain ⟨t0, tp, tn⟩ := F64.steps we _ (F64.and_mask we)
  have hw := bits32_lt c
  have hwc : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)).toNat = ExecFloat.Binary.toNatBits c := by
    rw [BitVec.toNat_ofNat]; omega
  obtain ⟨n0, n1⟩ := neg_steps (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)) 0 (.inl rfl)
  obtain ⟨p0, p1⟩ := neg_steps (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)) 1 (.inr rfl)
  rw [hwc] at n0 n1 p0 p1
  have e1 : (1 : BitVec 64).setWidth 32 = 1 := rfl
  have e0 : (0 : BitVec 64).setWidth 32 = 0 := rfl
  refine ⟨fun cp => ?_, fun cn => ?_⟩
  · obtain ⟨w0, w1⟩ := word_pos hc cp
    have hs : ExecFloat.Binary.toNatBits c < 2 ^ 31 := by omega
    have hdn : ((((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63) + (we >>> 63)) >>> 1 = 0 ∨
        ((((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63) + (we >>> 63)) >>> 1 = 1 := by
      by_cases hz : we &&& 0x7fffffffffffffff#64 = 0
      · exact .inl (t0 hz).1
      by_cases hlt : we < 0x8000000000000000#64
      · exact .inl (tp hz hlt).1
      · exact .inr (tn hz hlt).1
    rcases hdn with hd | hd
    · rw [hd, e0, n0 hs, sub_zero, word32_eq]
      unfold signBit; simp only [decide_eq_false_iff_not]; omega
    · rw [hd, e1, p0 hs, word32_sub_one w0 hw, signBit_word _ (by omega)]
      simp only [decide_eq_false_iff_not]; omega
  · have ws := word_neg hc cn
    have wz : ExecFloat.Binary.toNatBits c % 2 ^ 31 ≠ 0 := by
      intro h; exact absurd ((val_word_sign c hc).2.2.2 h) (ne_of_lt cn)
    have hup : (((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63) -
          ((((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63) + (we >>> 63)) >>> 1 = 0 ∨
        (((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63) -
          ((((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63) + (we >>> 63)) >>> 1 = 1 := by
      by_cases hz : we &&& 0x7fffffffffffffff#64 = 0
      · exact .inl (t0 hz).2
      by_cases hlt : we < 0x8000000000000000#64
      · exact .inr (tp hz hlt).2
      · exact .inl (tn hz hlt).2
    rcases hup with hu | hu
    · rw [hu, e0, n1 ws, sub_zero, add_zero, word32_eq]
      unfold signBit; simp only [decide_eq_true_eq]; omega
    · rw [hu, e1, p1 ws, show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) + (0 - 1) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) - 1 by bv_omega,
        word32_sub_one (by omega) hw, signBit_word _ (by omega)]
      simp only [decide_eq_true_eq]; omega

/-- **The ends of `tailF` enclose `f` strictly** when the kernel value `v` lies within `b` of `f`
and no binary32 lies within `b` of `f`. -/
theorem tail_enclX {v : Binary64} {f b : ℝ} (hv : F64.Fin64 v) (hc : Fin32 (F64.rndF v))
    (hcv : val (F64.rndF v) = Model.roundAt fmt (F64.val v))
    (h0 : F64.val v = 0 ∨ val (F64.rndF v) ≠ 0) (hb : |F64.val v - f| ≤ b)
    (hs : ∀ y : Binary32, Fin32 y → b < |val y - f|) :
    EnclX (tailF v).1 (tailF v).2.1 f := by
  have hE := tail_encl hv hc hcv h0 hb (fun y hy hyb => absurd hyb (not_le.2 (hs y hy)))
  have hn : ∀ z : Binary32, Fin32 z → val z ≠ f := fun z hz e => by
    have := hs z hz; rw [e, sub_self, abs_zero] at this; linarith [abs_nonneg (F64.val v - f)]
  -- `c` has the sign of `f`
  have cs : (0 < f → 0 < val (F64.rndF v)) ∧ (f < 0 → val (F64.rndF v) < 0) := by
    have hcf := hs _ hc
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · by_contra hn'
      push Not at hn'
      -- `v ≤ 0` would put `c ≤ 0` within `b` of `f`... `c ≤ 0 < f`, `|c - f| > b ≥ |v - f|`
      have hv0 : 0 < F64.val v := by
        by_contra hv0; push Not at hv0
        obtain ⟨z, zf, zv⟩ := exists_zero
        have := hs z zf; rw [zv, zero_sub, abs_neg, abs_of_pos hf] at this
        have := (abs_le.1 hb).1; linarith
      have := Model.roundAt_mono fmt hv0.le; rw [Model.roundAt_zero, ← hcv] at this
      rcases h0 with h0 | h0
      · linarith
      · exact h0 (le_antisymm hn' this)
    · by_contra hn'
      push Not at hn'
      have hv0 : F64.val v < 0 := by
        by_contra hv0; push Not at hv0
        obtain ⟨z, zf, zv⟩ := exists_zero
        have := hs z zf; rw [zv, zero_sub, abs_neg, abs_of_neg hf] at this
        have := (abs_le.1 hb).2; linarith
      have := Model.roundAt_mono fmt hv0.le; rw [Model.roundAt_zero, ← hcv] at this
      rcases h0 with h0 | h0
      · linarith
      · exact h0 (le_antisymm this hn')
  obtain ⟨sl, sh⟩ := tail_sign (v := v) hc
  exact enclX_of hE hn (fun hf _ _ => sl (cs.1 hf)) (fun hf _ _ => sh (cs.2 hf))

end Mathri.F32
