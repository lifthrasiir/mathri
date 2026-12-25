/-
The constants around the slow path of the binary64 `atanpi_in` and `acospi_in` (`Mathri.Atanpi.constF64`)
enclose the value: from `2^54/π` on `|atanpi x|` lies strictly between `1/2 - 2^-54` and `1/2`
(`atanpi_const`), and for `0 < |x| < 3·2^-54` `acospi x` lies strictly between `1/2 - 2^-54` and `1/2` or `1/2`
and `1/2 + 2^-53` (`acospi_const`).
-/
module

public import Mathri.Atanpi.F64.IN.Const
public import Mathri.Atanpi.Spec64
import Mathri.F64.Bits
import Mathri.F64.EndsX
import Mathri.F64.Err
import Mathri.F64.Sign
import Mathri.Real.ArcsinTaylor
import Mathri.Real.Atan
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats _root_.Real

set_option exponentiation.threshold 2000

/-! ## Consecutive values -/

/-- The binary64 values next to `±1/2`. -/
private theorem half_words :
    (Fin64 (ExecFloat.Binary.ofNatBits 0x3fdfffffffffffff) ∧
      val (ExecFloat.Binary.ofNatBits 0x3fdfffffffffffff) = 1 / 2 - 1 / 2 ^ 54) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits 0x3fe0000000000000) ∧
      val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000) = 1 / 2) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits 0x3fe0000000000001) ∧
      val (ExecFloat.Binary.ofNatBits 0x3fe0000000000001) = 1 / 2 + 1 / 2 ^ 53) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits 0xbfe0000000000000) ∧
      val (ExecFloat.Binary.ofNatBits 0xbfe0000000000000) = -(1 / 2)) ∧
    Fin64 (ExecFloat.Binary.ofNatBits 0xbfdfffffffffffff) ∧
      val (ExecFloat.Binary.ofNatBits 0xbfdfffffffffffff) = -(1 / 2 - 1 / 2 ^ 54) := by
  have a1 := of_decodes (w := 0x3fdfffffffffffff) (q := 1 / 2 - 1 / 2 ^ 54) (by decide +kernel)
  have a2 := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  have a3 := of_decodes (w := 0x3fe0000000000001) (q := 1 / 2 + 1 / 2 ^ 53) (by decide +kernel)
  have a4 := of_decodes (w := 0xbfe0000000000000) (q := -(1 / 2)) (by decide +kernel)
  have a5 := of_decodes (w := 0xbfdfffffffffffff) (q := -(1 / 2 - 1 / 2 ^ 54)) (by decide +kernel)
  exact ⟨⟨a1.1, by rw [a1.2]; norm_num⟩, ⟨a2.1, by rw [a2.2]; norm_num⟩, ⟨a3.1, by rw [a3.2]; norm_num⟩,
    ⟨a4.1, by rw [a4.2]; norm_num⟩, a5.1, by rw [a5.2]; norm_num⟩

/-- Consecutive binary64 values enclose strictly what lies strictly between them. -/
private theorem between {a b : Binary64} {f : ℝ} (fa : Fin64 a) (fb : Fin64 b) (a0 : val a ≠ 0)
    (b0 : val b ≠ 0) (h : ∀ z : Binary64, Fin64 z → val a < val z → val b ≤ val z)
    (h1 : val a < f) (h2 : f < val b) : EnclX a b f := by
  refine enclX_of ⟨.inr ⟨fa, h1.le⟩, .inr ⟨fb, h2.le⟩, fun z hz hlo hhi => ?_⟩ (fun z hz e => ?_)
    (fun _ _ e => absurd e a0) (fun _ _ e => absurd e b0)
  · rcases hlo with hlo | ⟨-, hlo⟩
    · exact absurd (hlo ▸ fa) ninf_not_fin
    rcases hhi with hhi | ⟨-, hhi⟩
    · exact absurd (hhi ▸ fb) pinf_not_fin
    exact absurd (h z hz hlo) (not_le.2 hhi)
  · have := h z hz (by rw [e]; exact h1)
    rw [e] at this; exact absurd this (not_le.2 h2)

/-- No binary64 lies between `1/2 - 2^-54` and `1/2`. -/
private theorem below_next (z : Binary64) (hz : Fin64 z) (h : 1 / 2 - 1 / 2 ^ 54 < val z) : 1 / 2 ≤ val z := by
  obtain ⟨⟨f1, v1⟩, ⟨-, v2⟩, -⟩ := half_words
  have hN := (next_spec f1 (by rw [v1]; norm_num)).2
  rw [toNatBits_ofNatBits_lt _ (by norm_num)] at hN
  rw [← v2]
  exact (hN z hz (by rw [v1]; exact h)).2

private theorem half_below {f : ℝ} (h1 : 1 / 2 - 1 / 2 ^ 54 < f) (h2 : f < 1 / 2) :
    EnclX (ExecFloat.Binary.ofNatBits 0x3fdfffffffffffff) (ExecFloat.Binary.ofNatBits 0x3fe0000000000000) f := by
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, -⟩ := half_words
  exact between f1 f2 (by rw [v1]; norm_num) (by rw [v2]; norm_num)
    (fun z hz h => by rw [v2]; exact below_next z hz (by rw [← v1]; exact h))
    (by rw [v1]; exact h1) (by rw [v2]; exact h2)

private theorem half_above {f : ℝ} (h1 : 1 / 2 < f) (h2 : f < 1 / 2 + 1 / 2 ^ 53) :
    EnclX (ExecFloat.Binary.ofNatBits 0x3fe0000000000000) (ExecFloat.Binary.ofNatBits 0x3fe0000000000001) f := by
  obtain ⟨-, ⟨f1, v1⟩, ⟨f2, v2⟩, -⟩ := half_words
  have hN := (next_spec f1 (by rw [v1]; norm_num)).2
  rw [toNatBits_ofNatBits_lt _ (by norm_num)] at hN
  exact between f1 f2 (by rw [v1]; norm_num) (by rw [v2]; norm_num) (fun z hz h => (hN z hz h).2)
    (by rw [v1]; exact h1) (by rw [v2]; exact h2)

private theorem neg_half {f : ℝ} (h1 : -(1 / 2) < f) (h2 : f < -(1 / 2 - 1 / 2 ^ 54)) :
    EnclX (ExecFloat.Binary.ofNatBits 0xbfe0000000000000) (ExecFloat.Binary.ofNatBits 0xbfdfffffffffffff) f := by
  obtain ⟨-, -, -, ⟨f1, v1⟩, f2, v2⟩ := half_words
  refine between f1 f2 (by rw [v1]; norm_num) (by rw [v2]; norm_num) (fun z hz h => ?_)
    (by rw [v1]; exact h1) (by rw [v2]; exact h2)
  rw [v1] at h
  rw [v2]
  by_contra hc
  have k := below_next (-z) (neg_fin hz) (by rw [val_neg hz]; linarith only [hc])
  rw [val_neg hz] at k
  linarith only [k, h]

/-! ## The constants -/

/-- Off its range `constF64` is the slow path. -/
theorem constF64_slow {lo len : BitVec 64} (hl : lo.toNat + len.toNat ≤ 2 ^ 63) (a b : BitVec 64 × BitVec 64)
    (slow : Binary64 → Binary64 × Binary64) {x : Binary64}
    (h : ¬ (lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat + len.toNat)) :
    constF64 lo len a b slow x = slow x := by
  unfold constF64
  refine ite_eq_right (fun hc => h ?_)
  rw [BitVec.toNat_sub, sp64_absW] at hc
  have := lo.isLt
  omega

/-- The constants enclose `f` when both do, each for its sign. -/
private theorem constF64_encl {lo len : BitVec 64} (hl : lo.toNat + len.toNat ≤ 2 ^ 63)
    {a b : BitVec 64 × BitVec 64} {slow : Binary64 → Binary64 × Binary64} {x : Binary64} {f : ℝ}
    (hc : lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat + len.toNat →
      (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x → EnclX (ExecFloat.Binary.ofNatBits a.1.toNat)
        (ExecFloat.Binary.ofNatBits a.2.toNat) f) ∧
      (ExecFloat.Binary.toNatBits x < 2 ^ 63 → EnclX (ExecFloat.Binary.ofNatBits b.1.toNat)
        (ExecFloat.Binary.ofNatBits b.2.toNat) f))
    (hs : EnclX (slow x).1 (slow x).2 f) :
    EnclX (constF64 lo len a b slow x).1 (constF64 lo len a b slow x).2 f := by
  by_cases h : lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat + len.toNat
  · unfold constF64
    rw [ite_eq_left (by rw [BitVec.toNat_sub, sp64_absW]; have := lo.isLt; omega)]
    obtain ⟨hn, hp⟩ := hc h.1 h.2
    have l : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
    unfold constPair64
    rw [sp64_bits, l]
    split_ifs with h63
    · exact hn (by omega)
    · exact hp (by omega)
  · rw [constF64_slow hl a b slow h]; exact hs

/-- `|x|` against the value of a word. -/
private theorem abs_cmp {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 ≤ c) {v : ℝ}
    (hv : wordAbs c = v) : (ExecFloat.Binary.toNatBits x % 2 ^ 63 < c → |val x| < v) ∧
      (c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 → v ≤ |val x|) := by
  have k := word_cmp hx hc
  rw [hv] at k
  refine ⟨k.1, fun h => ?_⟩
  rcases Nat.lt_or_ge c (ExecFloat.Binary.toNatBits x % 2 ^ 63) with h' | h'
  · exact (k.2.2 h').le
  · exact (k.2.1 (by omega)).ge

/-- `atanpi a` from `2^54/π` on. -/
private theorem atanpiR_half {a : ℝ} (ha : 5734161139222659 ≤ a) :
    1 / 2 - 1 / 2 ^ 54 < atanpiR a ∧ atanpiR a < 1 / 2 := by
  have ha0 : 0 < a := by linarith only [ha]
  have hpi := Real.pi_gt_d20
  have e := arctan_inv_of_pos ha0
  have hi : arctan a⁻¹ ≤ a⁻¹ := by
    have := Mathri.Real.abs_arctan_le a⁻¹
    rw [abs_of_pos (inv_pos.2 ha0)] at this
    exact (le_abs_self _).trans this
  have hai : a⁻¹ ≤ 1 / 5734161139222659 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) ha
  have h1 := arctan_lt_pi_div_two a
  unfold atanpiR
  constructor
  · rw [lt_div_iff₀ pi_pos]
    norm_num at hpi
    linarith only [e, hi, hai, hpi]
  · rw [div_lt_iff₀ pi_pos]; linarith only [h1]

/-- **The constants of `atanpi_in`**, from the word of `2^54/π` to that of `∞`. -/
theorem atanpi_const {slow : Binary64 → Binary64 × Binary64} {x : Binary64} (hx : Fin64 x)
    (hs : EnclX (slow x).1 (slow x).2 (atanpiR (val x))) :
    EnclX (constF64 0x43345f306dc9c883#64 0x3cbba0cf9236377d#64
      (0xbfe0000000000000#64, 0xbfdfffffffffffff#64) (0x3fdfffffffffffff#64, 0x3fe0000000000000#64) slow x).1
      (constF64 0x43345f306dc9c883#64 0x3cbba0cf9236377d#64
      (0xbfe0000000000000#64, 0xbfdfffffffffffff#64) (0x3fdfffffffffffff#64, 0x3fe0000000000000#64) slow x).2
      (atanpiR (val x)) := by
  refine constF64_encl (by decide) (fun w0 _ => ?_) hs
  obtain ⟨a1, a2⟩ := atanpiR_half ((abs_cmp hx (c := 0x43345f306dc9c883) (v := 5734161139222659) (by norm_num)
    (by unfold wordAbs; norm_num)).2 w0)
  have hsx := val_word_sign x hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e : atanpiR (val x) = -atanpiR |val x| := by
      rw [abs_of_nonpos (hsx.2.1 h)]; unfold atanpiR; rw [arctan_neg]; ring
    rw [e]
    exact neg_half (by linarith only [a2]) (by linarith only [a1])
  · rw [abs_of_nonneg (hsx.1 h)] at a1 a2
    exact half_below a1 a2

/-- `arcsin a` for `a < 3/2^54`. -/
private theorem arcsin_const {a : ℝ} (h0 : 0 < a) (h1 : a < 3 / 2 ^ 54) :
    0 < arcsin a / π ∧ arcsin a / π < 1 / 2 ^ 54 := by
  refine ⟨div_pos (arcsin_pos.2 h0) pi_pos, ?_⟩
  obtain ⟨-, v1⟩ := Mathri.Real.arcsin_taylor3 h0 (by linarith only [h1])
  rw [div_lt_iff₀ pi_pos]
  have a2 : a ^ 2 ≤ 1 / 2 ^ 40 := (pow_le_pow_left₀ h0.le h1.le 2).trans (by norm_num)
  have a3 := mul_le_mul_of_nonneg_left a2 h0.le
  have a5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg a) a2 2) h0.le
  rw [show a * a ^ 2 = a ^ 3 by ring] at a3
  rw [show a * (a ^ 2) ^ 2 = a ^ 5 by ring] at a5
  linarith only [v1, a3, a5, h1, Real.pi_gt_d2]

/-- **The constants of `acospi_in`**, below the word of `3·2^-54`. -/
theorem acospi_const {slow : Binary64 → Binary64 × Binary64} {x : Binary64} (hx : Fin64 x)
    (hs : EnclX (slow x).1 (slow x).2 (acospiR (val x))) :
    EnclX (constF64 1#64 0x3ca7ffffffffffff#64
      (0x3fe0000000000000#64, 0x3fe0000000000001#64) (0x3fdfffffffffffff#64, 0x3fe0000000000000#64) slow x).1
      (constF64 1#64 0x3ca7ffffffffffff#64
      (0x3fe0000000000000#64, 0x3fe0000000000001#64) (0x3fdfffffffffffff#64, 0x3fe0000000000000#64) slow x).2
      (acospiR (val x)) := by
  refine constF64_encl (by decide) (fun w0 w1 => ?_) hs
  have l : (1#64).toNat = 1 ∧ (0x3ca7ffffffffffff#64).toNat = 0x3ca7ffffffffffff := ⟨rfl, rfl⟩
  rw [l.1] at w0
  rw [l.1, l.2] at w1
  have h1 := (abs_cmp hx (c := 0x3ca8000000000000) (v := 3 / 2 ^ 54) (by norm_num)
    (by unfold wordAbs; norm_num)).1 (by omega)
  have hsx := val_word_sign x hx
  obtain ⟨a1, a2⟩ := arcsin_const (abs_pos.2 (hsx.2.2.1 (by omega))) h1
  have e : acospiR (val x) = 1 / 2 - arcsin (val x) / π := by
    unfold acospiR; rw [arccos_eq_pi_div_two_sub_arcsin]; field_simp
  rw [e]
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · rw [abs_of_nonpos (hsx.2.1 hs), arcsin_neg, neg_div] at a1 a2
    exact half_above (by linarith only [a1]) (by linarith only [a2])
  · rw [abs_of_nonneg (hsx.1 hs)] at a1 a2
    exact half_below (by linarith only [a2]) (by linarith only [a1])

end Mathri.Atanpi
