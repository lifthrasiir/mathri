/-
The tiny paths of the binary32 interval versions, for any odd `F` with `F(x)` within `|x|³/2` of `x`
and strictly on one side of it for `0 < x < 2^-12`: the ends are `x` and its neighbour towards the
side of `F(x)`, strictly (`Mathri.F32.EnclX`), since no binary32 but `x` lies within `|x|³/2` of `x`
(`grid_gap`).

* `tinyBelowF` (`[x⁻, x]` for `x > 0`) when `|F(x)| < |x|`: `sin`, `atan`, `tanh`, `asinh`;
* `tinyAboveF` (`[x, x⁺]` for `x > 0`) when `|F(x)| > |x|`: `tan`, `asin`, `sinh`, `atanh`.
-/
module

public import Mathri.F32.InShellSpec
import Mathri.F32.Decode
import Mathri.F32.Word

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Two grid points `a ≠ b` with `0 < |b| < 2^-12` lie more than `|b|³/2` apart. -/
private theorem grid_gap {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) (hb0 : b ≠ 0) (hb1 : |b| < 1 / 4096)
    (hab : a ≠ b) : |b| ^ 3 / 2 < |a - b| := by
  by_contra hlt
  push Not at hlt
  obtain ⟨E, hE1, hE2⟩ := exists_binade hb0
  have hgE := two_zpow_pos E
  have hE1' : (2 : ℝ) ^ (E + 1) = 2 * 2 ^ E := by rw [zpow_add_one₀ (by norm_num)]; ring
  have hEm : (2 : ℝ) ^ (E - 1) = 2 ^ E / 2 := by rw [zpow_sub_one₀ (by norm_num)]; ring
  have hE24 : (2 : ℝ) ^ (E - 1 - 23) = 2 ^ E / 2 ^ 24 := by
    rw [show E - 1 - 23 = E - 24 by ring, zpow_sub₀ (by norm_num)]; norm_num
  have hx2 : |b| ^ 2 < 1 / 2 ^ 24 := by
    have : |b| ^ 2 < (1 / 4096) ^ 2 := pow_lt_pow_left₀ hb1 (abs_nonneg _) (by norm_num)
    linarith only [this, show ((1 : ℝ) / 4096) ^ 2 = 1 / 2 ^ 24 by norm_num]
  have hsmall : |b| ^ 3 / 2 < 2 ^ E / 2 ^ 24 := by
    rw [hE1'] at hE2
    have : |b| * |b| ^ 2 < (2 * 2 ^ E) * (1 / 2 ^ 24) :=
      mul_lt_mul'' hE2 hx2 (abs_nonneg _) (by positivity)
    have e : |b| ^ 3 = |b| * |b| ^ 2 := by ring
    have e2 : (2 * (2 : ℝ) ^ E) * (1 / 2 ^ 24) = 2 * (2 ^ E / 2 ^ 24) := by ring
    linarith only [this, e, e2]
  have h24 : (2 : ℝ) ^ E / 2 ^ 24 ≤ 2 ^ E / 2 := div_le_div_of_nonneg_left hgE.le (by norm_num) (by norm_num)
  refine hab (grid_eq_of_close ha hb (E - 1) ?_ ?_ ?_)
  · rw [hEm]
    have := abs_sub_abs_le_abs_sub b a
    rw [abs_sub_comm] at this
    linarith only [this, hE1, hlt, hsmall, h24]
  · rw [hEm]; linarith only [hE1, hgE]
  · rw [hE24]; linarith only [hlt, hsmall]

/-- The binary32 `1`. -/
theorem one32_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = 1 := by
  obtain ⟨f, v⟩ := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- The binary32 `-1`. -/
theorem mone32_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) = -1 := by
  obtain ⟨f, v⟩ := Mathri.F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- A value strictly between two binary32 numbers with none between them is no binary32. -/
private theorem between_ne {lo hi : Binary32} {f : ℝ} (hlo : F32.val lo < f) (hhi : f < F32.val hi)
    (hgap : ∀ z : Binary32, F32.Fin32 z → F32.val z < F32.val hi → F32.val z ≤ F32.val lo) :
    ∀ z : Binary32, F32.Fin32 z → F32.val z ≠ f := fun z hz e => by
  have := hgap z hz (e ▸ hhi); linarith

/-- The shape of an odd function near zero, below the identity. -/
def TinyBelow (F : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 / 4096 → t - t ^ 3 / 2 ≤ F t ∧ F t < t

/-- The shape of an odd function near zero, above the identity. -/
def TinyAbove (F : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 / 4096 → t < F t ∧ F t ≤ t + t ^ 3 / 2

/-- **`tinyBelowF` encloses `F` strictly below `2^-12`**, for an odd `F` below the identity. -/
theorem tinyBelow_enclX {F : ℝ → ℝ} (hodd : ∀ t, F (-t) = -F t) (hF : TinyBelow F)
    {x : Binary32} (hx : F32.Fin32 x) (ht : |F32.val x| < 1 / 4096) :
    F32.EnclX (tinyBelowF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (tinyBelowF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (F (F32.val x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨s1, s2, s3, s4⟩ := F32.val_word_sign x hx
  have hF0 : F 0 = 0 := by have := hodd 0; rw [neg_zero] at this; linarith
  unfold tinyBelowF
  rw [word_and_abs _ hw, word32_toNat x]
  by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
  · simp only [hz, show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]
    rw [s4 hz, hF0, ← s4 hz]
    exact F32.enclX_self hx
  have hz' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < (1#32).toNat := by
    rw [show (1#32).toNat = 1 from rfl]; omega
  have hx0 := s3 hz
  have hg := F32.onGrid_val hx
  have hpos : 0 < ExecFloat.Binary.toNatBits x := by omega
  have e1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat =
      ExecFloat.Binary.toNatBits x - 1 := F32.word32_sub_one hpos hw
  simp only [hz', ite_false, endsW_eq, word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits, e1]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hs' : ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_true]
    have xp : 0 < F32.val x := lt_of_le_of_ne (s1 hs) (Ne.symm hx0)
    rw [abs_of_pos xp] at ht
    obtain ⟨b1, b2⟩ := hF _ xp ht
    obtain ⟨fP, nP, lP, aP⟩ := F32.prev_spec (.inl ⟨hx, xp⟩)
    have hlo : F32.val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x - 1) : Binary32) <
        F (F32.val x) := by
      by_contra hle
      push Not at hle
      have hne := (lP hx).ne
      have := grid_gap (F32.onGrid_val fP) hg hx0 (by rwa [abs_of_pos xp]) hne
      rw [abs_of_pos xp, abs_of_neg (by linarith only [lP hx])] at this
      linarith only [this, hle, b1]
    have hE := F32.encl_prev hx xp b2.le hlo.le
    refine F32.enclX_of hE (between_ne hlo b2 fun z hz hzc => aP z hz (.inr hzc))
      (fun _ _ _ => ?_) (fun hn => absurd hn (by linarith only [hlo, nP]))
    rw [F32.signBit_word _ (by omega)]; simp only [decide_eq_false_iff_not]; omega
  · have hs' : ¬ ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_false]
    have xn : F32.val x < 0 := lt_of_le_of_ne (s2 (by omega)) hx0
    rw [abs_of_neg xn] at ht
    obtain ⟨b1, b2⟩ := hF _ (by linarith only [xn]) ht
    rw [hodd] at b1 b2
    obtain ⟨fN, lN, aN⟩ := F32.next_neg hx xn
    have hhi : F (F32.val x) <
        F32.val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x - 1) : Binary32) := by
      by_contra hle
      push Not at hle
      have := grid_gap (F32.onGrid_val fN) hg hx0 (by rwa [abs_of_neg xn]) lN.ne'
      rw [abs_of_neg xn, abs_of_pos (by linarith only [lN])] at this
      have e : (-F32.val x) ^ 3 = -F32.val x ^ 3 := by ring
      rw [e] at b1
      linarith only [this, hle, b1]
    have h1 : F32.val x ≤ F (F32.val x) := by linarith only [b2]
    have hE := F32.encl_up hx (.inr ⟨fN, lN⟩) (fun z hz hcz => ⟨fN, aN z hz hcz⟩) h1
      (fun z hz hcz => hhi.le.trans (aN z hz hcz))
    have hlt : F32.val x < F (F32.val x) := by linarith only [b2]
    refine F32.enclX_of hE (fun z hz e => ?_) (fun hp => absurd hp (by linarith only [hhi,
      (show F32.val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x - 1) : Binary32) ≤ 0
        from F32.val_word_sign _ fN |>.2.1 (by
          rw [F32.bits_lt32 _ (by omega)]; omega))])) (fun _ _ _ => ?_)
    · have := aN z hz (e ▸ hlt); linarith only [this, e, hhi]
    · rw [F32.signBit_word _ (by omega)]; simp only [decide_eq_true_eq]; omega

/-- **`tinyAboveF` encloses `F` strictly below `2^-12`**, for an odd `F` above the identity. -/
theorem tinyAbove_enclX {F : ℝ → ℝ} (hodd : ∀ t, F (-t) = -F t) (hF : TinyAbove F)
    {x : Binary32} (hx : F32.Fin32 x) (ht : |F32.val x| < 1 / 4096) :
    F32.EnclX (Mathri.F32.tinyAboveF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (Mathri.F32.tinyAboveF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (F (F32.val x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨s1, s2, s3, s4⟩ := F32.val_word_sign x hx
  have hF0 : F 0 = 0 := by have := hodd 0; rw [neg_zero] at this; linarith
  unfold Mathri.F32.tinyAboveF
  rw [word_and_abs _ hw, word32_toNat x]
  by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
  · simp only [hz, show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
      ExecFloat.Binary.ofNatBits_toNatBits]
    rw [s4 hz, hF0, ← s4 hz]
    exact F32.enclX_self hx
  have hz' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < (1#32).toNat := by
    rw [show (1#32).toNat = 1 from rfl]; omega
  have hx0 := s3 hz
  have hg := F32.onGrid_val hx
  have hfin1 : ExecFloat.Binary.toNatBits x + 1 < 2 ^ 32 := by
    have := (tiny_test hx).2 ht
    rw [word_and_abs _ hw, show (0x39800000#32).toNat = 0x39800000 from rfl] at this
    omega
  have e1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + 1#32).toNat =
      ExecFloat.Binary.toNatBits x + 1 := F32.word32_add_one hfin1
  simp only [hz', ite_false, endsW_eq, word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits, e1]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hs' : ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_true]
    have xp : 0 < F32.val x := lt_of_le_of_ne (s1 hs) (Ne.symm hx0)
    rw [abs_of_pos xp] at ht
    obtain ⟨b1, b2⟩ := hF _ xp ht
    obtain ⟨-, aN⟩ := F32.next_spec hx xp
    obtain ⟨o1, o2⟩ := one32_spec
    obtain ⟨fN, lN⟩ := aN _ o1 (by rw [o2]; linarith only [ht])
    have hcN : F32.val x < F32.val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x + 1) :
        Binary32) := by
      rcases (F32.next_spec hx xp).1 with h | ⟨-, h⟩
      · rw [h] at fN; exact absurd fN (by decide)
      · exact h
    have hhi : F (F32.val x) <
        F32.val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x + 1) : Binary32) := by
      by_contra hle
      push Not at hle
      have := grid_gap (F32.onGrid_val fN) hg hx0 (by rwa [abs_of_pos xp]) hcN.ne'
      rw [abs_of_pos xp, abs_of_pos (by linarith only [hcN])] at this
      linarith only [this, hle, b2]
    have hE := F32.encl_next hx xp b1.le hhi.le
    refine F32.enclX_of hE (fun z hz e => ?_) (fun _ _ h0 => absurd h0 (by linarith only [xp]))
      (fun hn => absurd hn (by linarith only [xp, b1]))
    rcases le_or_gt (F32.val z) (F32.val x) with h | h
    · linarith only [h, e, b1]
    · have := (aN z hz h).2; linarith only [this, e, hhi]
  · have hs' : ¬ ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat := hs
    simp only [hs', ite_false]
    have xn : F32.val x < 0 := lt_of_le_of_ne (s2 (by omega)) hx0
    rw [abs_of_neg xn] at ht
    obtain ⟨b1, b2⟩ := hF _ (by linarith only [xn]) ht
    rw [hodd] at b1 b2
    obtain ⟨-, aP⟩ := F32.prev_neg hx xn
    obtain ⟨m1, m2⟩ := mone32_spec
    obtain ⟨fP, -⟩ := aP _ m1 (by rw [m2]; linarith only [ht])
    have hPc : F32.val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x + 1) :
        Binary32) < F32.val x := by
      rcases (F32.prev_neg hx xn).1 with h | ⟨-, h⟩
      · rw [h] at fP; exact absurd fP (by decide)
      · exact h
    have hlo : F32.val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x + 1) : Binary32) <
        F (F32.val x) := by
      by_contra hle
      push Not at hle
      have := grid_gap (F32.onGrid_val fP) hg hx0 (by rwa [abs_of_neg xn]) hPc.ne
      rw [abs_of_neg xn, abs_of_neg (by linarith only [hPc])] at this
      have e : (-F32.val x) ^ 3 = -F32.val x ^ 3 := by ring
      rw [e] at b2
      linarith only [this, hle, b2]
    have h2 : F (F32.val x) ≤ F32.val x := by linarith only [b1]
    have hE := F32.encl_dn hx (.inr ⟨fP, hPc⟩) (fun z hz hzc => ⟨fP, (aP z hz hzc).2⟩) h2
      (fun z hz hzc => ((aP z hz hzc).2).trans hlo.le)
    refine F32.enclX_of hE (fun z hz e => ?_) (fun hp => absurd hp (by linarith only [xn, b1]))
      (fun _ _ h0 => absurd h0 (by linarith only [xn]))
    rcases le_or_gt (F32.val x) (F32.val z) with h | h
    · linarith only [h, e, b1]
    · have := (aP z hz h).2; linarith only [this, e, hlo]

end Mathri.F32
