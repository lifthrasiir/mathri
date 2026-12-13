/-
Ends of a binary64 interval version from a truncation: what the binary64 `_in` programs of `sin`,
`cos` and `tan` need, whose paths each give one binary64 `c`, the rounding of the exact value `v`
toward zero, when `v` is no binary64.

- `TruncOK c v`: `c` is a nonzero finite binary64 of the sign of `v`, `|c| < |v|`, every finite
  binary64 above `|c|` in magnitude is above `|v|`, and `v` is no binary64.
- `EndsOK c e v`: `c` is a nonzero finite binary64 with no binary64 strictly between it and `v`,
  `e` carries the sign of `v - c`, and `v` is no binary64. The ends are then `c` and its neighbor
  on the side of `e` (`Mathri.F64.endsSF`).
- `truncOK_endsOK`: a truncation `c` gives `EndsOK c (bits c) v`, since `v - c` has the sign of
  `c`.
-/
module

public import Mathri.F64.EndsS
public import Mathri.F64.Directed
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Two reals nearer to each other than the second is to zero share a sign. -/
theorem pos_mul_of_near {a b : ℝ} (h : |a - b| < |b|) : 0 < a * b := by
  rcases lt_trichotomy b 0 with hb | hb | hb
  · rw [abs_of_neg hb] at h
    have := (abs_lt.1 h).2
    exact mul_pos_of_neg_of_neg (by linarith only [this]) hb
  · rw [hb, abs_zero] at h; exact absurd h (not_lt.2 (abs_nonneg _))
  · rw [abs_of_pos hb] at h
    have := (abs_lt.1 h).1
    exact mul_pos (by linarith only [this]) hb

/-- **A strict truncation**: `c`, nonzero and finite, is the rounding of `v` toward zero, and `v` is
no binary64. -/
def TruncOK (c : Binary64) (v : ℝ) : Prop :=
  Fin64 c ∧ 0 < val c * v ∧ |val c| < |v| ∧
    (∀ w : Binary64, Fin64 w → |val c| < |val w| → |v| < |val w|) ∧
    ∀ w : Binary64, Fin64 w → val w ≠ v

/-- **What strict ends need**: a nonzero finite `c` with no binary64 strictly between it and `v`,
the sign word `e` of `v - c`, and a `v` that is no binary64. -/
def EndsOK (c : Binary64) (e : BitVec 64) (v : ℝ) : Prop :=
  Fin64 c ∧ val c ≠ 0 ∧ Gap c v ∧ SignW e (v - val c) ∧ ∀ w : Binary64, Fin64 w → val w ≠ v

/-- The negation of a finite binary64 is one. -/
private theorem neg_fin_val {w : Binary64} (hw : Fin64 w) : Fin64 (-w) ∧ val (-w) = -val w :=
  ⟨neg_fin hw, val_neg hw⟩

/-- **A truncation gives strict ends**: `v - c` has the sign of `c`. -/
private theorem truncOK_endsOK {c : Binary64} {v : ℝ} (h : TruncOK c v) :
    EndsOK c (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c)) v := by
  obtain ⟨fc, hcv, hlt, habove, hnf⟩ := h
  have hc0 : val c ≠ 0 := fun h0 => by rw [h0, zero_mul] at hcv; exact lt_irrefl 0 hcv
  refine ⟨fc, hc0, fun z hz => ⟨fun hcz => ?_, fun hzc => ?_⟩, ?_, hnf⟩
  · -- `c < z`
    rcases lt_or_gt_of_ne hc0 with hn | hp
    · -- `c < 0`: `v < c` in value, so `v ≤ z`
      have hvn : v < 0 := by nlinarith only [hcv, hn]
      rw [abs_of_neg hn, abs_of_neg hvn] at hlt
      linarith only [hlt, hcz]
    · have hvp : 0 < v := by nlinarith only [hcv, hp]
      have hza : |val c| < |val z| := by
        rw [abs_of_pos hp, abs_of_pos (hp.trans hcz)]; exact hcz
      have := habove z hz hza
      rw [abs_of_pos hvp, abs_of_pos (hp.trans hcz)] at this
      exact this.le
  · -- `z < c`
    rcases lt_or_gt_of_ne hc0 with hn | hp
    · have hvn : v < 0 := by nlinarith only [hcv, hn]
      have hza : |val c| < |val z| := by
        rw [abs_of_neg hn, abs_of_neg (hzc.trans hn)]; linarith only [hzc]
      have := habove z hz hza
      rw [abs_of_neg hvn, abs_of_neg (hzc.trans hn)] at this
      linarith only [this]
    · have hvp : 0 < v := by nlinarith only [hcv, hp]
      rw [abs_of_pos hp, abs_of_pos hvp] at hlt
      linarith only [hlt, hzc]
  · -- the sign of `v - c` is that of `c`
    rcases lt_or_gt_of_ne hc0 with hn | hp
    · have hvn : v < 0 := by nlinarith only [hcv, hn]
      rw [abs_of_neg hn, abs_of_neg hvn] at hlt
      exact signW_bits fc (fun h => absurd h hc0) (fun h => absurd h (not_lt.2 hn.le))
        (fun _ => by linarith only [hlt])
    · have hvp : 0 < v := by nlinarith only [hcv, hp]
      rw [abs_of_pos hp, abs_of_pos hvp] at hlt
      exact signW_bits fc (fun h => absurd h hc0) (fun _ => by linarith only [hlt])
        (fun h => absurd h (not_lt.2 hp.le))

/-- **From a nearest binary64 to a value near `v`**: if `c` is a nearest binary64 to `u`, `v` is
nearer to `u` than `c` is, `c` is nonzero and `e` carries the sign of `u - c`, then `EndsOK c e v`. -/
theorem endsOK_of_near {c : Binary64} {e : BitVec 64} {u v : ℝ} (fc : Fin64 c) (hc0 : val c ≠ 0)
    (hn : Nearest c u) (hv : |v - u| < |u - val c|) (se : SignW e (u - val c)) :
    EndsOK c e v := by
  refine ⟨fc, hc0, gap_of_near hn hv, signW_near se hv, fun w hw hwv => ?_⟩
  have := hn w hw
  rw [hwv] at this
  linarith only [this, hv, abs_sub_comm u v]

/-! ## From a nearest binary64 to the truncation -/

/-- The step toward zero from `y` when `d` has the sign opposite to `y`: the word of `y` minus
one, else `y`. -/
def stepZ (y : Binary64) (d : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) -
    ((d ^^^ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)) >>> 63)).toNat

/-- The magnitude of a finite binary64 is the value of its word without the sign. -/
theorem abs_val_word {z : Binary64} (hz : Fin64 z) :
    |val z| = wordVal (ExecFloat.Binary.toNatBits z % 2 ^ 63) := by
  have fa := abs_fin hz
  have va := val_abs hz
  have ba := toNatBits_abs64 z
  rw [← va, val_eq_wordVal fa (by rw [ba]; exact Nat.mod_lt _ (by norm_num)), ba]

/-- A finite binary64 is its sign times its magnitude. -/
private theorem val_sign_word {z : Binary64} (hz : Fin64 z) :
    val z = (if ExecFloat.Binary.toNatBits z < 2 ^ 63 then 1 else -1) * |val z| := by
  obtain ⟨h1, h2, -, -⟩ := val_word_sign z hz
  split_ifs with h
  · rw [one_mul, abs_of_nonneg (h1 h)]
  · rw [abs_of_nonpos (h2 (by omega)), neg_one_mul, neg_neg]

/-- **The truncation on magnitudes**: if no binary64 magnitude lies strictly between `Y > 0` and
`S`, and `S` is none, then `Z` (`Y` itself when `S > Y`, the magnitude below `Y` when `S < Y`) is
positive, below `S`, and every magnitude above it is above `S`. -/
private theorem trunc_core {Y Z S : ℝ} (hY : 0 < Y)
    (gap : ∀ w : Binary64, Fin64 w → (Y < |val w| → S ≤ |val w|) ∧ (|val w| < Y → |val w| ≤ S))
    (nf : ∀ w : Binary64, Fin64 w → |val w| ≠ S)
    (hc : (Y < S ∧ Z = Y) ∨ (S < Y ∧ 0 < Z ∧ (∃ w : Binary64, Fin64 w ∧ |val w| = Z ∧ Z < Y) ∧
      ∀ w : Binary64, Fin64 w → |val w| < Y → |val w| ≤ Z)) :
    0 < Z ∧ Z < S ∧ ∀ w : Binary64, Fin64 w → Z < |val w| → S < |val w| := by
  rcases hc with ⟨hYS, rfl⟩ | ⟨hSY, hZ0, ⟨w0, fw0, hw0, hZY⟩, hmax⟩
  · refine ⟨hY, hYS, fun w hw hlt => lt_of_le_of_ne ((gap w hw).1 hlt) (nf w hw).symm⟩
  · have hZS : Z < S := by
      have := (gap w0 fw0).2 (by rw [hw0]; exact hZY)
      rw [hw0] at this
      exact lt_of_le_of_ne this (by rw [← hw0]; exact nf w0 fw0)
    refine ⟨hZ0, hZS, fun w hw hlt => ?_⟩
    by_contra hc
    rw [not_lt] at hc
    have := hmax w hw (lt_of_le_of_lt hc hSY)
    linarith only [this, hlt]

/-- A finite binary64 of the sign `σ` with the magnitude of `w`. -/
private theorem signed_rep {w : Binary64} (hw : Fin64 w) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ w' : Binary64, Fin64 w' ∧ val w' = σ * |val w| := by
  rcases hσ with rfl | rfl <;> rcases le_or_gt 0 (val w) with h | h
  · exact ⟨w, hw, by rw [one_mul, abs_of_nonneg h]⟩
  · exact ⟨-w, neg_fin hw, by rw [val_neg hw, one_mul, abs_of_neg h]⟩
  · exact ⟨-w, neg_fin hw, by rw [val_neg hw, abs_of_nonneg h]; ring⟩
  · exact ⟨w, hw, by rw [abs_of_neg h]; ring⟩

/-- Taking one from a word whose magnitude is at least 2 keeps it finite. -/
private theorem fin_sub_word {W b : ℕ} (hW : W < 2 ^ 64) (hm : 2 ≤ W % 2 ^ 63) (hb : b ≤ 1)
    (hf : W / 2 ^ 52 % 2048 ≠ 2047) :
    (W - b) / 2 ^ 52 % 2048 ≠ 2047 ∧ (W - b) % 2 ^ 63 = W % 2 ^ 63 - b ∧
      ((W - b) < 2 ^ 63 ↔ W < 2 ^ 63) := by
  omega

set_option maxRecDepth 10000 in
/-- **The step toward zero gives the truncation**: from `EndsOK y d v` (the sign word `d` of
`v - y`), with `y` above the smallest positive binary64 in magnitude, `stepZ y d` is a strict
truncation of `v`. -/
theorem truncOK_stepZ {y : Binary64} {d : BitVec 64} {v : ℝ} (h : EndsOK y d v)
    (hm : 2 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63) : TruncOK (stepZ y d) v := by
  obtain ⟨fy, -, gap, sd, nf⟩ := h
  set W := ExecFloat.Binary.toNatBits y with hWd
  have hW := toNatBits_lt64 y
  have hdl := d.isLt
  set b := (d.toNat / 2 ^ 63) ^^^ (W / 2 ^ 63) with hbd
  -- the bit `b` decides the step: `1` when `v - y` and `y` have opposite signs
  have hsgn : (d.toNat < 2 ^ 63 ↔ W < 2 ^ 63) → b = 0 := by
    intro hiff
    by_cases hd : d.toNat < 2 ^ 63
    · rw [hbd, Nat.div_eq_of_lt hd, Nat.div_eq_of_lt (hiff.1 hd)]; rfl
    · rw [hbd, show d.toNat / 2 ^ 63 = 1 by omega, show W / 2 ^ 63 = 1 by have := mt hiff.2 hd; omega]
      rfl
  have hsgn1 : ¬ (d.toNat < 2 ^ 63 ↔ W < 2 ^ 63) → b = 1 := by
    intro hiff
    by_cases hd : d.toNat < 2 ^ 63
    · have : ¬ W < 2 ^ 63 := fun h => hiff ⟨fun _ => h, fun _ => hd⟩
      rw [hbd, Nat.div_eq_of_lt hd, show W / 2 ^ 63 = 1 by omega]; rfl
    · have : W < 2 ^ 63 := by
        by_contra h; exact hiff ⟨fun h' => absurd h' hd, fun h' => absurd h' h⟩
      rw [hbd, Nat.div_eq_of_lt this, show d.toNat / 2 ^ 63 = 1 by omega]; rfl
  have hb1 : b ≤ 1 := by
    by_cases hiff : (d.toNat < 2 ^ 63 ↔ W < 2 ^ 63)
    · rw [hsgn hiff]; norm_num
    · rw [hsgn1 hiff]
  -- the word of `z`
  set z := stepZ y d with hzd
  have hzw : ExecFloat.Binary.toNatBits z = W - b := by
    have hb : ((d ^^^ BitVec.ofNat 64 W) >>> 63).toNat = b := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW,
        Nat.shiftRight_eq_div_pow, Nat.xor_div_two_pow]
    rw [hzd, stepZ, bits_lt64 _ (BitVec.isLt _), BitVec.toNat_sub, hb, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hW]
    omega
  obtain ⟨fzw, hzm, hzs⟩ := fin_sub_word hW hm hb1 ((fin_iff_word64 y).1 fy)
  have fz : Fin64 z := (fin_iff_word64 z).2 (by rw [hzw]; exact fzw)
  -- signs and magnitudes
  set σ : ℝ := if W < 2 ^ 63 then 1 else -1 with hσd
  have hσ : σ = 1 ∨ σ = -1 := by rw [hσd]; split_ifs <;> simp
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hyY : val y = σ * |val y| := val_sign_word fy
  have hzZ : val z = σ * |val z| := by
    have := val_sign_word fz
    rw [hzw] at this
    rw [hσd, ← if_congr hzs rfl rfl]; exact this
  have hY : |val y| = wordVal (W % 2 ^ 63) := abs_val_word fy
  have hZ : |val z| = wordVal (W % 2 ^ 63 - b) := by rw [abs_val_word fz, hzw, hzm]
  have hY0 : 0 < |val y| := abs_pos.2 ((val_word_sign y fy).2.2.1 (by omega))
  have hz0 : ExecFloat.Binary.toNatBits z % 2 ^ 63 ≠ 0 := by rw [hzw, hzm]; omega
  have hZpos : 0 < |val z| := abs_pos.2 ((val_word_sign z fz).2.2.1 hz0)
  -- the gap, in magnitudes
  have gm : ∀ w : Binary64, Fin64 w →
      (|val y| < |val w| → σ * v ≤ |val w|) ∧ (|val w| < |val y| → |val w| ≤ σ * v) := by
    intro w hw
    obtain ⟨w', fw', hw'⟩ := signed_rep hw hσ
    obtain ⟨g1, g2⟩ := gap w' fw'
    rw [hw', hyY] at g1 g2
    rcases hσ with h | h <;> rw [h] at g1 g2 ⊢ <;> refine ⟨fun hh => ?_, fun hh => ?_⟩
    · have := g1 (by linarith only [hh]); linarith only [this]
    · have := g2 (by linarith only [hh]); linarith only [this]
    · have := g2 (by linarith only [hh]); linarith only [this]
    · have := g1 (by linarith only [hh]); linarith only [this]
  have nfm : ∀ w : Binary64, Fin64 w → |val w| ≠ σ * v := by
    intro w hw hwv
    obtain ⟨w', fw', hw'⟩ := signed_rep hw hσ
    apply nf w' fw'
    rw [hw', hwv, ← mul_assoc, hσσ, one_mul]
  -- the side of `v`
  have hne : v - val y ≠ 0 := sub_ne_zero.2 (fun h => nf y fy h.symm)
  have hd0 : d &&& 0x7fffffffffffffff#64 ≠ 0 := fun h => hne (sd.1 h)
  have hdlt : d < 0x8000000000000000#64 ↔ d.toNat < 2 ^ 63 := by rw [BitVec.lt_def]; rfl
  have side : (b = 0 ∧ |val y| < σ * v) ∨ (b = 1 ∧ σ * v < |val y|) := by
    by_cases hiff : (d.toNat < 2 ^ 63 ↔ W < 2 ^ 63)
    · refine Or.inl ⟨hsgn hiff, ?_⟩
      by_cases hd : d.toNat < 2 ^ 63
      · have := sd.2.1 hd0 (hdlt.2 hd)
        have hσ1 : σ = 1 := by rw [hσd, ite_eq_left (hiff.1 hd)]
        rw [hσ1] at hyY ⊢; linarith only [this, hyY]
      · have := sd.2.2 hd0 (mt hdlt.1 hd)
        have hσ1 : σ = -1 := by rw [hσd, ite_eq_right (mt hiff.2 hd)]
        rw [hσ1] at hyY ⊢; linarith only [this, hyY]
    · refine Or.inr ⟨hsgn1 hiff, ?_⟩
      by_cases hd : d.toNat < 2 ^ 63
      · have := sd.2.1 hd0 (hdlt.2 hd)
        have hσ1 : σ = -1 := by
          rw [hσd, ite_eq_right (fun h => hiff ⟨fun _ => h, fun _ => hd⟩)]
        rw [hσ1] at hyY ⊢; linarith only [this, hyY]
      · have := sd.2.2 hd0 (mt hdlt.1 hd)
        have hσ1 : σ = 1 := by
          rw [hσd, ite_eq_left (by by_contra h; exact hiff ⟨fun h' => absurd h' hd, fun h' => absurd h' h⟩)]
        rw [hσ1] at hyY ⊢; linarith only [this, hyY]
  -- the truncation on magnitudes
  have hc : (|val y| < σ * v ∧ |val z| = |val y|) ∨ (σ * v < |val y| ∧ 0 < |val z| ∧
      (∃ w : Binary64, Fin64 w ∧ |val w| = |val z| ∧ |val z| < |val y|) ∧
      ∀ w : Binary64, Fin64 w → |val w| < |val y| → |val w| ≤ |val z|) := by
    rcases side with ⟨hb0, hs⟩ | ⟨hb0, hs⟩
    · exact Or.inl ⟨hs, by rw [hZ, hY, hb0, Nat.sub_zero]⟩
    · refine Or.inr ⟨hs, hZpos, ⟨z, fz, rfl, ?_⟩, fun w hw hlt => ?_⟩
      · rw [hZ, hY]; exact wordVal_lt (by omega)
      · rw [hZ, abs_val_word hw]
        rw [abs_val_word hw, hY] at hlt
        apply wordVal_le
        by_contra hc
        exact absurd (wordVal_le (show W % 2 ^ 63 ≤ ExecFloat.Binary.toNatBits w % 2 ^ 63 by omega))
          (not_le.2 hlt)
  obtain ⟨hZ0, hZS, habove⟩ := trunc_core hY0 gm nfm hc
  have hS0 : 0 < σ * v := hZ0.trans hZS
  have hv : v = σ * (σ * v) := by rw [← mul_assoc, hσσ, one_mul]
  have hvabs : |v| = σ * v := by
    rw [hv, abs_mul, abs_of_pos hS0]
    rcases hσ with h | h <;> rw [h] <;> norm_num
  refine ⟨fz, ?_, by rw [hvabs]; exact hZS, fun w hw h => hvabs ▸ habove w hw h, nf⟩
  rw [hzZ, hv, show σ * |val z| * (σ * (σ * v)) = (σ * σ) * (|val z| * (σ * v)) by ring, hσσ, one_mul]
  exact mul_pos hZ0 hS0

/-! ## The ends of a truncation -/

/-- A truncation negates. -/
theorem truncOK_neg {c : Binary64} {v : ℝ} (h : TruncOK c v) : TruncOK (-c) (-v) := by
  obtain ⟨fc, hcv, hlt, hab, nf⟩ := h
  refine ⟨neg_fin fc, ?_, ?_, fun w hw hw' => ?_, fun w hw hwv => ?_⟩
  · rw [val_neg fc]; linarith only [hcv]
  · rw [val_neg fc, abs_neg, abs_neg]; exact hlt
  · rw [abs_neg]; rw [val_neg fc, abs_neg] at hw'; exact hab w hw hw'
  · exact nf (-w) (neg_fin hw) (by rw [val_neg hw, hwv, neg_neg])

set_option maxRecDepth 20000 in
/-- A binary64 of magnitude at least `2^-1073` has a magnitude word of at least 2. -/
theorem word_two_of_abs {y : Binary64} (fy : Fin64 y) (h : (2 : ℝ) ^ (-1073 : ℤ) < |val y|) :
    2 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 := by
  obtain ⟨f2, v2⟩ := val_sub_word (n := 2) (by norm_num)
  have fa := abs_fin fy
  have hlt : val (ExecFloat.Binary.ofNatBits 2 : Binary64) < val (ExecFloat.Binary.abs y) := by
    rw [v2, val_abs fy, show ((2 : ℕ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) = 2 ^ (-1073 : ℤ) by
      rw [show (-1073 : ℤ) = 1 + -1074 by norm_num, zpow_add₀ (by norm_num)]; norm_num]
    exact h
  have := word_lt_of_val f2 fa (by rw [bits_lt64 _ (by norm_num)]; norm_num)
    (by rw [toNatBits_abs64]; exact Nat.mod_lt _ (by norm_num)) hlt
  rw [bits_lt64 _ (by norm_num), toNatBits_abs64] at this
  omega

/-- The end toward zero keeps the sign of a nonzero word. -/
private theorem endsSF_sign_words (wc e : BitVec 64) (h0 : wc &&& 0x7fffffffffffffff#64 ≠ 0) :
    let nz := ((e &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63
    let dn := (nz + (e >>> 63)) >>> 1
    let m := 0#64 - (wc >>> 63)
    (wc < 0x8000000000000000#64 → wc - ((dn ^^^ m) - m) < 0x8000000000000000#64) ∧
      (¬ wc < 0x8000000000000000#64 → ¬ wc + (((nz - dn) ^^^ m) - m) < 0x8000000000000000#64) := by
  intro nz dn m
  constructor <;> intro h <;> bv_decide

set_option maxRecDepth 10000 in
/-- **Strict ends give a strict enclosure**: `endsSF c e` from `EndsOK c e v`. -/
theorem enclX_ends {c : Binary64} {e : BitVec 64} {v : ℝ} (h : EndsOK c e v) :
    EnclX (endsSF c e).1 (endsSF c e).2 v := by
  obtain ⟨fc, c0, gap, se, nf⟩ := h
  have hw := toNatBits_lt64 c
  set wc := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) with hwcd
  have hwc : wc.toNat = ExecFloat.Binary.toNatBits c := by rw [hwcd, BitVec.toNat_ofNat]; omega
  have hs := val_word_sign c fc
  have h0 : wc &&& 0x7fffffffffffffff#64 ≠ 0 := by
    intro h
    have := and_mask wc
    rw [h, hwc] at this
    exact c0 (hs.2.2.2 (by rw [← this]; rfl))
  obtain ⟨e1, e2⟩ := endsSF_sign_words wc e h0
  have hlt : wc < 0x8000000000000000#64 ↔ ExecFloat.Binary.toNatBits c < 2 ^ 63 := by
    rw [BitVec.lt_def, hwc]; rfl
  obtain ⟨fz, vz⟩ := val_sub_word (n := 0) (by norm_num)
  rw [Nat.cast_zero, zero_mul] at vz
  have g0 := gap _ fz
  rw [vz] at g0
  refine ⟨ends_encl_gapS fc c0 se gap, fun _ => nf, fun hv _ _ => ?_, fun hv _ _ => ?_⟩
  · have hp : 0 < val c := by
      by_contra hc
      have := g0.1 (lt_of_le_of_ne (not_lt.1 hc) c0)
      linarith only [this, hv]
    have hc63 : ExecFloat.Binary.toNatBits c < 2 ^ 63 := by
      by_contra h; exact absurd (hs.2.1 (by omega)) (not_le.2 hp)
    have := e1 (hlt.2 hc63)
    rw [BitVec.lt_def] at this
    unfold endsSF signBit
    simp only
    rw [bits_lt64 _ (BitVec.isLt _)]
    exact decide_eq_false (by rw [← hwcd]; exact not_le.2 this)
  · have hn : val c < 0 := by
      by_contra hc
      have := g0.2 (lt_of_le_of_ne (not_lt.1 hc) (Ne.symm c0))
      linarith only [this, hv]
    have hc63 : ¬ ExecFloat.Binary.toNatBits c < 2 ^ 63 := fun h => absurd (hs.1 h) (not_le.2 hn)
    have := e2 (mt hlt.1 hc63)
    rw [BitVec.lt_def] at this
    unfold endsSF signBit
    simp only
    rw [bits_lt64 _ (BitVec.isLt _)]
    exact decide_eq_true (by rw [← hwcd]; exact not_lt.1 this)

/-- **A strict truncation gives a strict enclosure**: the ends around `c` from its own word. -/
theorem enclX_trunc {c : Binary64} {v : ℝ} (h : TruncOK c v) :
    EnclX (endsSF c (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c))).1
      (endsSF c (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c))).2 v :=
  enclX_ends (truncOK_endsOK h)

/-! ## Truncations from words -/

/-- A truncation depends only on the value of a finite binary64. -/
theorem truncOK_congr {c c' : Binary64} {v : ℝ} (h : TruncOK c v) (fc' : Fin64 c')
    (hv : val c' = val c) : TruncOK c' v := by
  obtain ⟨-, h1, h2, h3, h4⟩ := h
  exact ⟨fc', hv ▸ h1, hv ▸ h2, fun w hw hw' => h3 w hw (hv ▸ hw'), h4⟩

private theorem xor_sign_lt (z : BitVec 64) (h : z < 0x8000000000000000#64) :
    z ^^^ 0x8000000000000000#64 = z + 0x8000000000000000#64 := by bv_decide

private theorem xor_sign_ge (z : BitVec 64) (h : ¬ z < 0x8000000000000000#64) :
    z ^^^ 0x8000000000000000#64 = z - 0x8000000000000000#64 := by bv_decide

/-- The sign bit flipped: a finite word negates. -/
theorem val_xor_sign (z : BitVec 64) (fz : Fin64 (ExecFloat.Binary.ofNatBits z.toNat : Binary64)) :
    Fin64 (ExecFloat.Binary.ofNatBits (z ^^^ 0x8000000000000000#64).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (z ^^^ 0x8000000000000000#64).toNat : Binary64) =
        -val (ExecFloat.Binary.ofNatBits z.toNat : Binary64) := by
  have hz := z.isLt
  have c : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  by_cases h : z.toNat < 2 ^ 63
  · have hx : (z ^^^ 0x8000000000000000#64).toNat = z.toNat + 2 ^ 63 := by
      rw [xor_sign_lt z (by rw [BitVec.lt_def, c]; exact h), BitVec.toNat_add, c]; omega
    obtain ⟨n1, n2⟩ := neg_word (w := z.toNat + 2 ^ 63) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at n1 n2
    rw [hx]
    exact ⟨n1.2 fz, n2 (n1.2 fz)⟩
  · have hx : (z ^^^ 0x8000000000000000#64).toNat = z.toNat - 2 ^ 63 := by
      rw [xor_sign_ge z (by rw [BitVec.lt_def, c]; exact h), BitVec.toNat_sub, c]; omega
    obtain ⟨n1, n2⟩ := neg_word (w := z.toNat) (by omega) hz
    rw [hx]
    refine ⟨n1.1 fz, ?_⟩
    rw [n2 fz, neg_neg]

set_option maxRecDepth 10000 in
/-- **A truncation between two adjacent positive words**: if `v` lies strictly between the values
of the positive words `a` and `a + 1`, then `a` is a strict truncation of `v`. -/
private theorem truncOK_of_adj {a : ℕ} (ha : 1 ≤ a) (ha' : a + 1 < 0x7ff0000000000000) {v : ℝ}
    (h1 : val (ExecFloat.Binary.ofNatBits a : Binary64) < v)
    (h2 : v < val (ExecFloat.Binary.ofNatBits (a + 1) : Binary64)) :
    TruncOK (ExecFloat.Binary.ofNatBits a : Binary64) v := by
  have fa : Fin64 (ExecFloat.Binary.ofNatBits a : Binary64) := fin_of_word (by omega)
  have fb : Fin64 (ExecFloat.Binary.ofNatBits (a + 1) : Binary64) := fin_of_word ha'
  have ba := bits_lt64 a (by omega)
  have bb := bits_lt64 (a + 1) (by omega)
  have va := val_eq_wordVal fa (by rw [ba]; omega)
  have vb := val_eq_wordVal fb (by rw [bb]; omega)
  rw [ba] at va
  rw [bb] at vb
  have ha0 : 0 < val (ExecFloat.Binary.ofNatBits a : Binary64) := by
    have hs := val_word_sign _ fa
    rw [ba] at hs
    exact lt_of_le_of_ne (hs.1 (by omega)) (Ne.symm (hs.2.2.1 (by omega)))
  have hv0 : 0 < v := ha0.trans h1
  -- every finite magnitude above `a` is at least `a + 1`
  have above : ∀ w : Binary64, Fin64 w → val (ExecFloat.Binary.ofNatBits a : Binary64) < |val w| →
      val (ExecFloat.Binary.ofNatBits (a + 1) : Binary64) ≤ |val w| := by
    intro w hw hlt
    rw [abs_val_word hw, va] at hlt
    rw [abs_val_word hw, vb]
    apply wordVal_le
    by_contra hc
    exact absurd (wordVal_le (show ExecFloat.Binary.toNatBits w % 2 ^ 63 ≤ a by omega)) (not_le.2 hlt)
  refine ⟨fa, mul_pos ha0 hv0, by rw [abs_of_pos ha0, abs_of_pos hv0]; exact h1,
    fun w hw hlt => ?_, fun w hw hwv => ?_⟩
  · rw [abs_of_pos ha0] at hlt
    rw [abs_of_pos hv0]
    exact lt_of_lt_of_le h2 (above w hw hlt)
  · have := above w hw (by rw [hwv, abs_of_pos hv0]; exact h1)
    rw [hwv, abs_of_pos hv0] at this
    linarith only [this, h2]

/-- Two words that are consecutive binary64 numbers of one sign, the second farther from zero
when negative: `(rd, ru)` around a value that is no binary64. -/
def adjW (rd ru : ℕ) : Bool :=
  (decide (rd < 2 ^ 63) && decide (1 ≤ rd) && ru == rd + 1 && decide (ru < 0x7ff0000000000000)) ||
    (decide (2 ^ 63 + 1 ≤ ru) && rd == ru + 1 && decide (rd < 0xfff0000000000000))

/-- The word of the end toward zero. -/
def zW (rd ru : ℕ) : ℕ := if rd < 2 ^ 63 then rd else ru

set_option maxRecDepth 10000 in
/-- **A truncation from adjacent ends**: if `v` lies strictly between the consecutive `rd` and
`ru`, the one toward zero is a strict truncation of `v`. -/
theorem truncOK_of_adjW {rd ru : ℕ} (hadj : adjW rd ru = true) {v : ℝ}
    (h1 : val (ExecFloat.Binary.ofNatBits rd : Binary64) < v)
    (h2 : v < val (ExecFloat.Binary.ofNatBits ru : Binary64)) :
    TruncOK (ExecFloat.Binary.ofNatBits (zW rd ru) : Binary64) v := by
  unfold adjW at hadj
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hadj
  rcases hadj with ⟨⟨⟨hr, h1r⟩, rfl⟩, hu⟩ | ⟨⟨hu, rfl⟩, hr⟩
  · rw [zW, ite_eq_left hr]
    exact truncOK_of_adj h1r hu h1 h2
  · rw [zW, ite_eq_right (by omega)]
    obtain ⟨n1, n2⟩ := neg_word (w := ru) (by omega) (by omega)
    obtain ⟨m1, m2⟩ := neg_word (w := ru + 1) (by omega) (by omega)
    have fu : Fin64 (ExecFloat.Binary.ofNatBits (ru - 2 ^ 63) : Binary64) := fin_of_word (by omega)
    have fd : Fin64 (ExecFloat.Binary.ofNatBits (ru - 2 ^ 63 + 1) : Binary64) := fin_of_word (by omega)
    have e1 : ru + 1 - 2 ^ 63 = ru - 2 ^ 63 + 1 := by omega
    rw [e1] at m1 m2
    have hz := truncOK_of_adj (a := ru - 2 ^ 63) (v := -v) (by omega) (by omega)
      (by have := n2 (n1.2 fu); linarith only [this, h2])
      (by have := m2 (m1.2 fd); linarith only [this, h1])
    have := truncOK_neg hz
    rw [neg_neg] at this
    exact truncOK_congr this (n1.2 fu) (by rw [n2 (n1.2 fu), val_neg fu])

private theorem endsSF_zero_words (wc e : BitVec 64) (h0 : e &&& 0x7fffffffffffffff#64 = 0) :
    let nz := ((e &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63
    let dn := (nz + (e >>> 63)) >>> 1
    let m := 0#64 - (wc >>> 63)
    wc - ((dn ^^^ m) - m) = wc ∧ wc + (((nz - dn) ^^^ m) - m) = wc := by
  intro nz dn m
  constructor <;> bv_decide

/-- With a sign word of magnitude zero (an exact `c`, of either sign), both ends are `c`. -/
theorem endsSF_zero_mag (c : Binary64) {e : BitVec 64} (h0 : e &&& 0x7fffffffffffffff#64 = 0) :
    endsSF c e = (c, c) := by
  obtain ⟨e1, e2⟩ := endsSF_zero_words (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c)) e h0
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c)).toNat = ExecFloat.Binary.toNatBits c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 c)]
  unfold endsSF
  simp only
  rw [e1, e2, hw, ExecFloat.Binary.ofNatBits_toNatBits]

end Mathri.F64
