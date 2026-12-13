/-
The ends of a binary64 interval version around a finite `c` of either sign: what the binary64 `_in`
programs of `log2` and `log` need, whose results take both signs.

- `endsSF c e`: `endsF c e` (`Mathri.F64.Interval`) with the steps negated for a negative `c`. Its
  word has the sign bit, and a step away from zero raises it: `lo` is the word plus `dn`, `hi` the
  word minus `nz - dn`. The binary32 programs step the same way (`Mathri.F32.tailF`).
- `ends_encl_gapS`: from a finite nonzero `c` with `Gap c h` and the sign word `e` of `h - c`,
  `endsSF c e` encloses `h`. For a negative `c` it is `ends_encl_gap` on `|c|`, `-h` and `e` with
  its sign bit flipped, negated word by word (`encl_neg_word`).
-/
module

public import Mathri.F64.Ends
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 8000

/-- The ends around a finite nonzero `c` of either sign, from the sign word `e` of `h - c`. -/
def endsSF (c : Binary64) (e : BitVec 64) : Binary64 × Binary64 :=
  let wc := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c)
  let nz := ((e &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63
  let dn := (nz + (e >>> 63)) >>> 1
  let m := 0#64 - (wc >>> 63)
  (ExecFloat.Binary.ofNatBits (wc - ((dn ^^^ m) - m)).toNat,
    ExecFloat.Binary.ofNatBits (wc + (((nz - dn) ^^^ m) - m)).toNat)

/-! ## Negation on words -/

/-- **A word with the sign bit** is finite with the word without it, and its value is the
negation. -/
private theorem neg_word {w : ℕ} (h1 : 2 ^ 63 ≤ w) (h2 : w < 2 ^ 64) :
    (Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ↔
      Fin64 (ExecFloat.Binary.ofNatBits (w - 2 ^ 63) : Binary64)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) →
      val (ExecFloat.Binary.ofNatBits w : Binary64) =
        -val (ExecFloat.Binary.ofNatBits (w - 2 ^ 63) : Binary64)) := by
  have b1 := bits_lt64 w h2
  have b2 := bits_lt64 (w - 2 ^ 63) (by omega)
  refine ⟨?_, fun hf => ?_⟩
  · unfold Fin64
    rw [fin_iff_word64, fin_iff_word64, b1, b2]
    omega
  · have ha := abs_eq_word (ExecFloat.Binary.ofNatBits w : Binary64)
    rw [b1, show w % 2 ^ 63 = w - 2 ^ 63 by omega] at ha
    have hv := val_abs hf
    rw [ha] at hv
    have hs := (val_word_sign _ hf).2.1 (by rw [b1]; exact h1)
    rw [hv, abs_of_nonpos hs, neg_neg]

/-- `+∞` and `-∞` by their words. -/
private theorem eq_pinf_iff {b : ℕ} (hb : b < 2 ^ 64) :
    (ExecFloat.Binary.ofNatBits b : Binary64) = pinf ↔ b = 0x7ff0000000000000 := by
  constructor
  · intro h
    have := congrArg ExecFloat.Binary.toNatBits h
    rw [bits_lt64 b hb, pinf_bits] at this; exact this
  · rintro rfl; rfl

private theorem eq_ninf_iff {b : ℕ} (hb : b < 2 ^ 64) :
    (ExecFloat.Binary.ofNatBits b : Binary64) = ninf ↔ b = 0xfff0000000000000 := by
  constructor
  · intro h
    have := congrArg ExecFloat.Binary.toNatBits h
    rw [bits_lt64 b hb, show ExecFloat.Binary.toNatBits ninf = 0xfff0000000000000 from
      bits_lt64 _ (by norm_num)] at this
    exact this
  · rintro rfl; rfl

/-- The word `a + 2^63` (`a` without the sign bit) against `-v`: `v < a` gives `-a < -v`. -/
private theorem ltR_neg_word {a : ℕ} (ha : a < 2 ^ 63) {v : ℝ}
    (h : GtR (ExecFloat.Binary.ofNatBits a : Binary64) v) :
    LtR (ExecFloat.Binary.ofNatBits (a + 2 ^ 63) : Binary64) (-v) := by
  obtain ⟨n1, n2⟩ := neg_word (w := a + 2 ^ 63) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at n1 n2
  rcases h with h | ⟨fa, h⟩
  · left
    rw [eq_pinf_iff (by omega)] at h
    rw [eq_ninf_iff (by omega)]; omega
  · have f := n1.2 fa
    exact .inr ⟨f, by rw [n2 f]; linarith only [h]⟩

private theorem gtR_neg_word {a : ℕ} (ha : a < 2 ^ 63) {v : ℝ}
    (h : LtR (ExecFloat.Binary.ofNatBits a : Binary64) v) :
    GtR (ExecFloat.Binary.ofNatBits (a + 2 ^ 63) : Binary64) (-v) := by
  obtain ⟨n1, n2⟩ := neg_word (w := a + 2 ^ 63) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at n1 n2
  rcases h with h | ⟨fa, h⟩
  · exfalso
    rw [eq_ninf_iff (by omega)] at h; omega
  · have f := n1.2 fa
    exact .inr ⟨f, by rw [n2 f]; linarith only [h]⟩

/-- The converse directions. -/
private theorem gtR_of_neg_word {a : ℕ} (ha : a < 2 ^ 63) {v : ℝ}
    (h : LtR (ExecFloat.Binary.ofNatBits (a + 2 ^ 63) : Binary64) v) :
    GtR (ExecFloat.Binary.ofNatBits a : Binary64) (-v) := by
  obtain ⟨n1, n2⟩ := neg_word (w := a + 2 ^ 63) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at n1 n2
  rcases h with h | ⟨fa, h⟩
  · left
    rw [eq_ninf_iff (by omega)] at h
    rw [eq_pinf_iff (by omega)]; omega
  · exact .inr ⟨n1.1 fa, by rw [n2 fa] at h; linarith only [h]⟩

private theorem ltR_of_neg_word {a : ℕ} (ha : a < 2 ^ 63) {v : ℝ}
    (h : GtR (ExecFloat.Binary.ofNatBits (a + 2 ^ 63) : Binary64) v) :
    LtR (ExecFloat.Binary.ofNatBits a : Binary64) (-v) := by
  obtain ⟨n1, n2⟩ := neg_word (w := a + 2 ^ 63) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at n1 n2
  rcases h with h | ⟨fa, h⟩
  · exfalso
    rw [eq_pinf_iff (by omega)] at h; omega
  · exact .inr ⟨n1.1 fa, by rw [n2 fa] at h; linarith only [h]⟩

/-- **An enclosure negated word by word.** -/
theorem encl_neg_word {a b : ℕ} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) {v : ℝ}
    (h : Encl (ExecFloat.Binary.ofNatBits a) (ExecFloat.Binary.ofNatBits b) (-v)) :
    Encl (ExecFloat.Binary.ofNatBits (b + 2 ^ 63)) (ExecFloat.Binary.ofNatBits (a + 2 ^ 63)) v := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨nb1, nb2⟩ := neg_word (w := b + 2 ^ 63) (by omega) (by omega)
  obtain ⟨na1, na2⟩ := neg_word (w := a + 2 ^ 63) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at nb1 nb2 na1 na2
  refine ⟨?_, ?_, fun z hz l g => ?_⟩
  · rcases h2 with h2 | ⟨fb, h2⟩
    · left
      rw [eq_pinf_iff (by omega)] at h2
      rw [eq_ninf_iff (by omega)]; omega
    · exact .inr ⟨nb1.2 fb, by rw [nb2 (nb1.2 fb)]; linarith only [h2]⟩
  · rcases h1 with h1 | ⟨fa, h1⟩
    · exfalso
      rw [eq_ninf_iff (by omega)] at h1; omega
    · exact .inr ⟨na1.2 fa, by rw [na2 (na1.2 fa)]; linarith only [h1]⟩
  · have l' := ltR_of_neg_word ha (v := val z) g
    have g' := gtR_of_neg_word hb (v := val z) l
    rw [← val_neg hz] at l' g'
    exact h3 (-z) (neg_fin hz) l' g'

/-- `Gap` negated. -/
theorem gap_neg {c c' : Binary64} {h : ℝ} (hg : Gap c h) (hv : val c' = -val c) : Gap c' (-h) := by
  intro z hz
  obtain ⟨g1, g2⟩ := hg (-z) (neg_fin hz)
  rw [val_neg hz] at g1 g2
  exact ⟨fun a => by linarith only [g2 (by linarith only [a, hv])],
    fun a => by linarith only [g1 (by linarith only [a, hv])]⟩

/-- Flipping the sign bit of a sign word flips its sign. -/
private theorem signW_flip {e : BitVec 64} {r : ℝ} (h : SignW e r) :
    SignW (e ^^^ 0x8000000000000000#64) (-r) := by
  have hm : (e ^^^ 0x8000000000000000#64) &&& 0x7fffffffffffffff#64 = e &&& 0x7fffffffffffffff#64 := by
    bv_decide
  have hl : e ^^^ 0x8000000000000000#64 < 0x8000000000000000#64 ↔ ¬ e < 0x8000000000000000#64 := by
    bv_decide
  unfold SignW
  rw [hm]
  refine ⟨fun a => by rw [h.1 a, neg_zero], fun a b => ?_, fun a b => ?_⟩
  · exact neg_pos.2 (h.2.2 a (hl.1 b))
  · exact neg_lt_zero.2 (h.2.1 a (by by_contra c; exact b (hl.2 c)))

/-! ## The enclosure -/

/-- The words of `endsSF` for a word without the sign bit (`d = dn` and `nz - dn`). -/
private theorem steps_pos (wc d : BitVec 64) (hw : wc.toNat < 2 ^ 63) :
    (d ^^^ (0#64 - (wc >>> 63))) - (0#64 - (wc >>> 63)) = d := by
  have : wc >>> 63 = 0 := by bv_omega
  rw [this]; simp

private theorem steps_neg (wc d : BitVec 64) (hw : 2 ^ 63 ≤ wc.toNat) :
    (d ^^^ (0#64 - (wc >>> 63))) - (0#64 - (wc >>> 63)) = 0 - d := by
  have : wc >>> 63 = 1 := by bv_omega
  rw [this]; bv_decide

/-- **The ends enclose `h`**: from a finite nonzero `c` of either sign with no binary64 strictly
between it and `h`, and the sign word of `h - c`. -/
theorem ends_encl_gapS {c : Binary64} {e : BitVec 64} {h : ℝ} (fc : Fin64 c) (c0 : val c ≠ 0)
    (se : SignW e (h - val c)) (gap : Gap c h) :
    Encl (endsSF c e).1 (endsSF c e).2 h := by
  have hw := toNatBits_lt64 c
  set w := ExecFloat.Binary.toNatBits c with hwd
  have hwc : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat]; omega
  rcases lt_or_gt_of_ne c0 with cneg | cpos
  swap
  · -- positive: `endsF`
    obtain ⟨w0, w1⟩ := word_pos fc cpos
    have he : endsSF c e = endsF c e := by
      unfold endsSF endsF
      rw [ite_eq_left (by rw [← hwd, hwc]; exact w1)]
      have hs : ∀ d : BitVec 64, (d ^^^ (0#64 - (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) >>> 63))) -
          (0#64 - (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) >>> 63)) = d :=
        fun d => steps_pos _ d (by rw [← hwd, hwc]; omega)
      simp only [hs]
    rw [he]; exact ends_encl_gap fc cpos se gap
  · -- negative: `endsF` on `|c|`, negated
    have ws : 2 ^ 63 ≤ w := by
      by_contra hc
      exact absurd ((val_word_sign c fc).1 (by omega)) (not_le.2 cneg)
    have hcw : (ExecFloat.Binary.ofNatBits w : Binary64) = c := ExecFloat.Binary.ofNatBits_toNatBits c
    obtain ⟨n1, n2⟩ := neg_word ws hw
    rw [hcw] at n1 n2
    set c' : Binary64 := ExecFloat.Binary.ofNatBits (w - 2 ^ 63) with hc'
    have fc' := n1.1 fc
    have vc' : val c' = -val c := by rw [n2 fc]; ring
    have c0' : 0 < val c' := by rw [vc']; linarith only [cneg]
    have hb' : ExecFloat.Binary.toNatBits c' = w - 2 ^ 63 := bits_lt64 _ (by omega)
    have se' : SignW (e ^^^ 0x8000000000000000#64) (-h - val c') := by
      have := signW_flip se
      rwa [show -(h - val c) = -h - val c' by rw [vc']; ring] at this
    have E := ends_encl_gap fc' c0' se' (gap_neg gap vc')
    obtain ⟨w0, w1⟩ := word_pos fc' c0'
    rw [hb'] at w0 w1
    have hwc' : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c')).toNat = w - 2 ^ 63 := by
      rw [hb', BitVec.toNat_ofNat]; omega
    unfold endsF at E
    rw [ite_eq_left (by rw [hwc']; exact w1)] at E
    unfold endsSF
    have hs : ∀ d : BitVec 64, (d ^^^ (0#64 - (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) >>> 63))) -
        (0#64 - (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) >>> 63)) = 0 - d :=
      fun d => steps_neg _ d (by rw [← hwd, hwc]; exact ws)
    simp only [hs]
    obtain ⟨s0, sp, sn⟩ := steps e _ (and_mask e)
    obtain ⟨t0, tp, tn⟩ := steps (e ^^^ 0x8000000000000000#64) _ (and_mask _)
    have hm : (e ^^^ 0x8000000000000000#64) &&& 0x7fffffffffffffff#64 = e &&& 0x7fffffffffffffff#64 := by
      bv_decide
    have hl : e ^^^ 0x8000000000000000#64 < 0x8000000000000000#64 ↔ ¬ e < 0x8000000000000000#64 := by
      bv_decide
    rw [hm] at t0 tp tn E
    -- the words of the ends of `c'` and of `c`
    have key : ∀ dn' up' dn up : BitVec 64,
        (dn' = 0 ∨ dn' = 1) → (up' = 0 ∨ up' = 1) → dn = up' → up = dn' →
        Encl (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c') - dn').toNat)
          (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c') + up').toNat)
          (-h) →
        Encl (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 w - (0 - dn)).toNat)
          (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 w + (0 - up)).toNat) h := by
      intro dn' up' dn up hd hu e1 e2 hE
      subst dn up
      have hdn : dn'.toNat ≤ 1 := by rcases hd with rfl | rfl <;> decide
      have hup : up'.toNat ≤ 1 := by rcases hu with rfl | rfl <;> decide
      have z0 : (0 : BitVec 64).toNat = 0 := rfl
      have a1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c') - dn').toNat = w - 2 ^ 63 - dn'.toNat := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hb']; omega
      have b2 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c') + up').toNat = w - 2 ^ 63 + up'.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hb']; omega
      have b3 : (BitVec.ofNat 64 w - (0 - up')).toNat = w - 2 ^ 63 + up'.toNat + 2 ^ 63 := by
        rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, z0]; omega
      have a4 : (BitVec.ofNat 64 w + (0 - dn')).toNat = w - 2 ^ 63 - dn'.toNat + 2 ^ 63 := by
        rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, z0]; omega
      rw [a1, b2] at hE
      rw [b3, a4]
      exact encl_neg_word (by omega) (by omega) hE
    by_cases ha : e &&& 0x7fffffffffffffff#64 = 0
    · obtain ⟨d0, d1⟩ := s0 ha
      obtain ⟨d0', d1'⟩ := t0 ha
      rw [d1', d0'] at E
      rw [d1, d0]
      exact key 0 0 0 0 (.inl rfl) (.inl rfl) rfl rfl E
    by_cases hp : e < 0x8000000000000000#64
    · obtain ⟨d0, d1⟩ := sp ha hp
      obtain ⟨d0', d1'⟩ := tn ha (fun h => (hl.1 h) hp)
      rw [d1', d0'] at E
      rw [d1, d0]
      exact key 1 0 0 1 (.inr rfl) (.inl rfl) rfl rfl E
    · obtain ⟨d0, d1⟩ := sn ha hp
      obtain ⟨d0', d1'⟩ := tp ha (hl.2 hp)
      rw [d1', d0'] at E
      rw [d1, d0]
      exact key 0 1 1 0 (.inl rfl) (.inr rfl) rfl rfl E

/-- With the sign word `0` (an exact `c`), both ends are `c`. -/
theorem endsSF_zero (c : Binary64) : endsSF c 0#64 = (c, c) := by
  have h0 : ((0#64 &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63 = 0#64 := by decide
  have h1 : (0#64 >>> 63) = 0#64 := by decide
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c)).toNat = ExecFloat.Binary.toNatBits c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 c)]
  unfold endsSF
  simp only [h0, h1, BitVec.add_zero, BitVec.zero_ushiftRight, BitVec.zero_xor, BitVec.sub_self,
    BitVec.sub_zero, hw, ExecFloat.Binary.ofNatBits_toNatBits]

end Mathri.F64
