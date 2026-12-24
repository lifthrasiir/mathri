/-
The ends of an enclosure as one magnitude word `m`:

    m = L                  [L, L + 1]   (the value strictly between the two)
    m = L + 2^63           [L, L]       (the value is that binary64)
    m = 0x7ff0000000000000 [largest finite, +∞]

(`InN64`), and its decoding (`decLo64`, `decHi64`, `dec_enclX64`): `lo` is the word without its top
bit, at most the largest finite, and `hi` the next word unless the top bit is set. Also the strict
enclosures the cores build: by a word and the next (`enclX_step64`, `inN_step`), a binary64 itself
(`inN_exact`), beyond the largest finite (`inN_top`), below the least subnormal (`inN_zero`), and
the word of the ends of `endsF` (`inN_of_endsF`).
-/
module

public import Mathri.F64.EndsX
public import Mathri.F64.Word
import Mathri.F64.Interval
import Mathri.F64.Sign
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

/-- The word of the largest finite binary64. -/
def wMaxF : ℕ := 0x7fefffffffffffff

/-- The magnitude word `m` gives the strict enclosure `[L, H]` of `v`. -/
def InN64 (m : ℕ) (v : ℝ) : Prop :=
  ∃ L H : ℕ, L ≤ wMaxF ∧
    ((H = L + 1 ∧ (m = L ∨ (L = wMaxF ∧ m = 0x7ff0000000000000))) ∨ (H = L ∧ m = L + 2 ^ 63)) ∧
    EnclX (ExecFloat.Binary.ofNatBits L) (ExecFloat.Binary.ofNatBits H) v

/-- The lower end of a word: its magnitude, at most the largest finite. -/
def decLo64 (m : BitVec 64) : BitVec 64 :=
  if decide ((m &&& 0x7fffffffffffffff#64).toNat < (0x7fefffffffffffff#64).toNat) then
    m &&& 0x7fffffffffffffff#64
  else 0x7fefffffffffffff#64

/-- The upper end: the next word, or the same when the top bit is set. -/
def decHi64 (m : BitVec 64) : BitVec 64 := decLo64 m + 1#64 - (m >>> 63)

theorem and_lo64 (m : BitVec 64) : (m &&& 0x7fffffffffffffff#64).toNat = m.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]
  exact Nat.and_two_pow_sub_one_eq_mod _ 63

theorem decLo64_le (m : BitVec 64) : (decLo64 m).toNat ≤ wMaxF := by
  unfold decLo64 wMaxF
  have e : (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff := rfl
  split_ifs with h
  · simp only [decide_eq_true_eq, e] at h; omega
  · rw [e]

theorem decLo64_lt (m : BitVec 64) : (decLo64 m).toNat < 2 ^ 63 := by
  have := decLo64_le m; unfold wMaxF at this; omega

/-- The upper end, in numbers. -/
theorem decHi64_toNat (m : BitVec 64) :
    (decHi64 m).toNat = (decLo64 m).toNat + 1 - m.toNat / 2 ^ 63 := by
  have h1 := decLo64_le m
  have h2 := m.isLt
  unfold wMaxF at h1
  unfold decHi64
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_ofNat]
  omega

theorem decHi64_lt (m : BitVec 64) : (decHi64 m).toNat < 2 ^ 63 := by
  have := decLo64_le m; unfold wMaxF at this; rw [decHi64_toNat]; omega

/-- **`[L, L + 1]` encloses `v` strictly** when `v` lies strictly between their values (or above `L`
= the largest finite). -/
theorem enclX_step64 {L : ℕ} (hL : L < 0x7ff0000000000000) {v : ℝ}
    (h1 : val (ExecFloat.Binary.ofNatBits L : Binary64) < v)
    (h2 : L + 1 = 0x7ff0000000000000 ∨ v < val (ExecFloat.Binary.ofNatBits (L + 1) : Binary64)) :
    EnclX (ExecFloat.Binary.ofNatBits L) (ExecFloat.Binary.ofNatBits (L + 1)) v := by
  set c : Binary64 := ExecFloat.Binary.ofNatBits (L + 1) with hcd
  have hcw : ExecFloat.Binary.toNatBits c = L + 1 := bits_lt64 _ (by omega)
  have hpw : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary64) =
      ExecFloat.Binary.ofNatBits L := by rw [hcw, Nat.add_sub_cancel]
  have fL : Fin64 (ExecFloat.Binary.ofNatBits L : Binary64) := fin_of_word hL
  have hL0 : 0 ≤ val (ExecFloat.Binary.ofNatBits L : Binary64) := by
    have := val_word_sign _ fL
    rw [bits_lt64 _ (by omega)] at this
    exact this.1 (by omega)
  have hc : (Fin64 c ∧ 0 < val c) ∨ c = pinf := by
    by_cases hL1 : L + 1 = 0x7ff0000000000000
    · right; rw [hcd, hL1]; rfl
    · rcases h2 with h2 | h2
      · exact absurd h2 hL1
      · exact .inl ⟨fin_of_word (by omega), by linarith⟩
  obtain ⟨fP, -, -, aP⟩ := prev_spec hc
  rw [hpw] at fP aP
  have hlt : c = pinf ∨ (Fin64 c ∧ v < val c) := by
    rcases h2 with h2 | h2
    · left; rw [hcd, h2]; rfl
    · rcases hc with ⟨fc, -⟩ | hc
      · exact .inr ⟨fc, h2⟩
      · exact .inl hc
  have hhi : c = pinf ∨ (Fin64 c ∧ v ≤ val c) := by
    rcases hlt with h | ⟨fc, h⟩
    · exact .inl h
    · exact .inr ⟨fc, h.le⟩
  refine ⟨⟨.inr ⟨fP, h1.le⟩, hhi, fun z hz hlo hhz => ?_⟩, fun _ z hz e => ?_, fun _ _ _ => ?_,
    fun hv _ _ => ?_⟩
  · rcases hlo with hlo | ⟨-, hlo⟩
    · exact absurd (hlo ▸ fP) (by decide)
    have := aP z hz (by
      rcases hhz with hhz | ⟨-, hhz⟩
      · exact .inl hhz
      · exact .inr hhz)
    linarith
  · have := aP z hz (by
      rcases hlt with h | ⟨-, h⟩
      · exact .inl h
      · exact .inr (e ▸ h))
    linarith
  · unfold signBit; rw [bits_lt64 _ (by omega)]; simp only [decide_eq_false_iff_not, not_le]; omega
  · linarith

/-- The decoded ends of a word that encloses `v`. -/
theorem dec_enclX64 {m : BitVec 64} {v : ℝ} (h : InN64 m.toNat v) :
    EnclX (ofW64 (decLo64 m)) (ofW64 (decHi64 m)) v := by
  obtain ⟨L, H, hL, hc, hE⟩ := h
  unfold wMaxF at hL hc
  have hA := and_lo64 m
  have e : (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff := rfl
  have hm := m.isLt
  have hlo : (decLo64 m).toNat = L := by
    unfold decLo64
    split_ifs with h
    · simp only [decide_eq_true_eq, hA, e] at h; rw [hA]; omega
    · simp only [decide_eq_true_eq, hA, e] at h; rw [e]; omega
  have hhi : (decHi64 m).toNat = H := by
    rw [decHi64_toNat, hlo]
    rcases hc with ⟨h1, h2 | ⟨h2, h3⟩⟩ | ⟨h1, h2⟩ <;> omega
  show EnclX (ExecFloat.Binary.ofNatBits (decLo64 m).toNat)
      (ExecFloat.Binary.ofNatBits (decHi64 m).toNat) v
  rw [hlo, hhi]; exact hE

/-! ## The ends the core builds -/

/-- `[L, L + 1]` for `v` strictly between their values. -/
theorem inN_step {L : ℕ} (hL : L < 0x7ff0000000000000) {v : ℝ}
    (h1 : val (ExecFloat.Binary.ofNatBits L : Binary64) < v)
    (h2 : L + 1 = 0x7ff0000000000000 ∨ v < val (ExecFloat.Binary.ofNatBits (L + 1) : Binary64)) :
    InN64 L v :=
  ⟨L, L + 1, by unfold wMaxF; omega, .inl ⟨rfl, .inl rfl⟩, enclX_step64 hL h1 h2⟩

/-- `[L, L]` for `v` the binary64 of the word `L`. -/
theorem inN_exact {L : ℕ} (hL : L < 0x7ff0000000000000) {v : ℝ}
    (hv : val (ExecFloat.Binary.ofNatBits L : Binary64) = v) : InN64 (L + 2 ^ 63) v :=
  ⟨L, L, by unfold wMaxF; omega, .inr ⟨rfl, rfl⟩, hv ▸ enclX_self (fin_of_word hL)⟩

set_option maxRecDepth 100000 in
/-- The largest finite value. -/
theorem val_wMaxF : Fin64 (ExecFloat.Binary.ofNatBits wMaxF : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wMaxF : Binary64) = 2 ^ 1024 - 2 ^ 971 := by
  have h := of_decodes (w := wMaxF) (q := 2 ^ 1024 - 2 ^ 971) (by decide +kernel)
  exact ⟨h.1, by rw [h.2]; push_cast; ring⟩

/-- `[largest finite, +∞]` for `v` beyond the largest finite value. -/
theorem inN_top {v : ℝ} (hv : 2 ^ 1024 - 2 ^ 971 < v) : InN64 0x7ff0000000000000 v := by
  obtain ⟨-, hM⟩ := val_wMaxF
  refine ⟨wMaxF, wMaxF + 1, le_rfl, .inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩, ?_⟩
  unfold wMaxF at hM ⊢
  exact enclX_step64 (by norm_num) (by rw [hM]; exact hv) (.inl rfl)

set_option maxRecDepth 100000 in
/-- The least positive binary64. -/
theorem val_w1 : Fin64 (ExecFloat.Binary.ofNatBits 1 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 1 : Binary64) = 2 ^ (-1074 : ℤ) := by
  have h := of_decodes (w := 1) (q := 1 / 2 ^ 1074) (by decide +kernel)
  exact ⟨h.1, by rw [h.2]; norm_num⟩

set_option maxRecDepth 100000 in
theorem val_w0 : Fin64 (ExecFloat.Binary.ofNatBits 0 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0 : Binary64) = 0 := by
  have h := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨h.1, by rw [h.2]; push_cast; rfl⟩

/-- `[+0, 2^-1074]` for `0 < v < 2^-1074`. -/
theorem inN_zero {v : ℝ} (h0 : 0 < v) (h1 : v < 2 ^ (-1074 : ℤ)) : InN64 0 v := by
  obtain ⟨-, v0⟩ := val_w0
  obtain ⟨-, v1⟩ := val_w1
  exact inN_step (L := 0) (by norm_num) (by rw [v0]; exact h0) (.inr (by rw [v1]; exact h1))

/-! ## The word -/

set_option maxRecDepth 8000 in
/-- **The ends as one word**: around a positive finite `c` and a nonzero sign word `e`, the ends of
`endsF` are the word of `c` less the sign bit of `e`, and the next. -/
theorem inN_of_endsF {c : Binary64} {e : BitVec 64} {v : ℝ} (fc : Fin64 c) (c0 : 0 < val c)
    (he : e.toNat % 2 ^ 63 ≠ 0) (h : EnclX (endsF c e).1 (endsF c e).2 v) :
    InN64 (word64 c - (e >>> 63)).toNat v := by
  obtain ⟨w0, w1⟩ := word_pos fc c0
  have hW : (word64 c).toNat = ExecFloat.Binary.toNatBits c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c)).toNat <
      (0x7ff0000000000000#64).toNat := by
    rw [show BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) = word64 c from rfl, hW]; exact w1
  unfold endsF at h
  rw [ite_eq_left hlt] at h
  obtain ⟨-, s2, s3⟩ := steps e (e &&& 0x7fffffffffffffff#64) (and_mask e)
  have ha : (e &&& 0x7fffffffffffffff#64) ≠ 0 := by
    intro h0; apply he; rw [← and_mask e, h0]; rfl
  have hsh : (e >>> 63).toNat = e.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have he64 := e.isLt
  by_cases hs : e < 0x8000000000000000#64
  · obtain ⟨d0, d1⟩ := s2 ha hs
    rw [d1, d0] at h
    have hs' : e.toNat < 2 ^ 63 := by rw [BitVec.lt_def] at hs; exact hs
    have hw : (word64 c - (e >>> 63)).toNat = ExecFloat.Binary.toNatBits c := by
      rw [BitVec.toNat_sub, hsh, hW]; omega
    rw [hw]
    have e1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) - (0 : BitVec 64)).toNat =
        ExecFloat.Binary.toNatBits c := by
      rw [show (0 : BitVec 64) = 0#64 from rfl, BitVec.sub_zero, BitVec.toNat_ofNat]; omega
    have e2 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) + (1 : BitVec 64)).toNat =
        ExecFloat.Binary.toNatBits c + 1 :=
      word_add_one (by omega)
    rw [e1, e2] at h
    exact ⟨_, _, by unfold wMaxF; omega, .inl ⟨rfl, .inl rfl⟩, h⟩
  · obtain ⟨d0, d1⟩ := s3 ha hs
    rw [d1, d0] at h
    have hs' : 2 ^ 63 ≤ e.toNat := by rw [BitVec.lt_def] at hs; push Not at hs; exact hs
    have hw : (word64 c - (e >>> 63)).toNat = ExecFloat.Binary.toNatBits c - 1 := by
      rw [BitVec.toNat_sub, hsh, hW]
      have : e.toNat / 2 ^ 63 = 1 := by omega
      rw [this]; omega
    rw [hw]
    have e1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) - (1 : BitVec 64)).toNat =
        ExecFloat.Binary.toNatBits c - 1 :=
      word_sub_one w0 (by omega)
    have e2 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) + (0 : BitVec 64)).toNat =
        ExecFloat.Binary.toNatBits c - 1 + 1 := by
      rw [show (0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat]; omega
    rw [e1, e2] at h
    exact ⟨_, _, by unfold wMaxF; omega, .inl ⟨rfl, .inl rfl⟩, h⟩

end Mathri.F64
