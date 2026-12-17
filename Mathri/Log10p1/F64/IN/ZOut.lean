/-
The truncating output of the tiny accurate path of the binary64 `log10p1_in` (`3·2^-1022 ≤ |x| <
2^-53`): `sin_in`'s `Mathri.Sin.c64z_truncOKSh` (the word `RZ(±N/2^224·2^p/2^q)`, a strict
truncation of a value it is near) for the exponent shift `E - 981`, `3 ≤ E ≤ 969`, which needs
`N ≥ 2^180` (true there: `N ≈ |log10p1 x|·2^(1205-E) ≥ 2^180`) where `sin_in`'s statement asks
`q ≤ 900`. The proofs are `sin_in`'s, as `log2p1_in`'s `Mathri.Log2p1.F64.IN.ZOut` has them for the
shift `E - 979`. The word of `log2_in`'s printer, `Mathri.Log2.c64BitsZ` (`gOutZ`), is that of
`Mathri.Sin.c64BitsZ` (`c64BitsZ_eq`).
-/
module

public import Mathri.Sin.F64.IN.AccOut
public import Mathri.Log2.F64.IN.AccOut
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

set_option exponentiation.threshold 2000

private theorem or_one_div' (x : ℕ) : (x ||| 1) / 2 ^ 11 = x / 2 ^ 11 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or,
    Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega)), Bool.or_false]

/-- The two truncated words agree. -/
theorem c64BitsZ_eq {N : ℕ} (hlo : 2 ^ 162 ≤ N) (s : Bool) :
    Mathri.Log2.c64BitsZ N s = Mathri.Sin.c64BitsZ N s := by
  have hL : 162 ≤ N.log2 := (Nat.le_log2 (by positivity)).2 hlo
  have hj : shiftRightJam N (N.log2 - 63) / 2 ^ 11 = N / 2 ^ (N.log2 - 52) := by
    rw [Mathri.F64.jam_eq]
    split_ifs
    · rw [Nat.div_div_eq_div_mul, ← pow_add, show N.log2 - 63 + 11 = N.log2 - 52 by omega]
    · rw [or_one_div', Nat.div_div_eq_div_mul, ← pow_add, show N.log2 - 63 + 11 = N.log2 - 52 by omega]
  unfold Mathri.Log2.c64BitsZ Mathri.Sin.c64BitsZ
  rw [hj]

theorem c64BitsZSh_spec' {N : ℕ} (hlo : 2 ^ 180 ≤ N) (hhi : N < 2 ^ 225) (s : Bool) {p q : ℕ}
    (hp : p ≤ 1014) (hq : q ≤ p + 978) :
    c64BitsZSh N s p q < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits (c64BitsZSh N s p q) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (c64BitsZSh N s p q) : Binary64) =
        (if s then -1 else 1) * (((N / 2 ^ (N.log2 - 52) : ℕ) : ℝ) *
          (2 : ℝ) ^ ((N.log2 : ℤ) - 276 + ((p : ℤ) - q))) := by
  obtain ⟨hL1, hL2, hM1, hM2, -, -⟩ := c64z_mant (le_trans (by norm_num) hlo) hhi
  have hL180 : 180 ≤ N.log2 := (Nat.le_log2 (by positivity)).2 hlo
  have hw : c64BitsZSh N s p q =
      (if s then 2 ^ 63 else 0) + (N.log2 + 799 + p - q) * 2 ^ 52 + (N / 2 ^ (N.log2 - 52) - 2 ^ 52) := by
    unfold c64BitsZSh c64BitsZ
    split_ifs <;> omega
  set L := N.log2
  set M := N / 2 ^ (L - 52)
  obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (L + 799 + p - q) (M - 2 ^ 52) (by omega) (by omega)
    (by omega)
  rw [hw]
  refine ⟨by split_ifs <;> omega, hf, ?_⟩
  have he : ((L + 799 + p - q : ℕ) : ℤ) - 1075 = (L : ℤ) - 276 + ((p : ℤ) - q) := by
    push_cast [show q ≤ L + 799 + p by omega]; ring
  rw [hv, show 2 ^ 52 + (M - 2 ^ 52) = M by omega, mul_assoc, he]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- **The truncation is below the exact value, and nothing lies between**: if `N/2^224 · 2^p/2^q` is
within `B` of `a` and every binary64 is farther than `B` from `a`, then the truncation
`T = RZ(N/2^224 · 2^p/2^q)` is below `a`, and every binary64 above `T` in magnitude is above `a`. -/
private theorem c64z_truncSh' {N : ℕ} (hlo : 2 ^ 180 ≤ N) (hhi : N < 2 ^ 225) {p q : ℕ} (hp : p ≤ 1014)
    (hq : q ≤ p + 978) {a B : ℝ}
    (ha : |(N : ℝ) / 2 ^ 224 * (2 : ℝ) ^ ((p : ℤ) - q) - a| ≤ B)
    (hfar : ∀ w : Binary64, Fin64 w → B < |val w - a|) :
    ((N / 2 ^ (N.log2 - 52) : ℕ) : ℝ) * (2 : ℝ) ^ ((N.log2 : ℤ) - 276 + ((p : ℤ) - q)) < a ∧
      ∀ w : Binary64, Fin64 w →
        ((N / 2 ^ (N.log2 - 52) : ℕ) : ℝ) * (2 : ℝ) ^ ((N.log2 : ℤ) - 276 + ((p : ℤ) - q)) < |val w| →
          a < |val w| := by
  obtain ⟨hL1, hL2, hM1, hM2, hMlo, hMhi⟩ := c64z_mant (le_trans (by norm_num) hlo) hhi
  obtain ⟨-, fc, vc⟩ := c64BitsZSh_spec' hlo hhi false hp hq
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at vc
  set L := N.log2 with hLd
  set M := N / 2 ^ (L - 52) with hMd
  set d : ℤ := (p : ℤ) - q with hdd
  have hc0 : (0 : ℝ) < 2 ^ d := by positivity
  set T0 := (M : ℝ) * (2 : ℝ) ^ ((L : ℤ) - 276) with hT0d
  set v0 := (N : ℝ) / 2 ^ 224 with hv0d
  have hTe : (M : ℝ) * (2 : ℝ) ^ ((L : ℤ) - 276 + d) = T0 * 2 ^ d := by
    rw [hT0d, zpow_add₀ (by norm_num), mul_assoc]
  rw [hTe] at vc ⊢
  set T := T0 * 2 ^ d with hTd
  set v := v0 * 2 ^ d with hvd
  -- `T0 ≤ v0 < T0 + 2^(L-276)`
  have hq' : (2 : ℝ) ^ ((L : ℤ) - 276) = (2 ^ (L - 52) : ℕ) / 2 ^ 224 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, eq_div_iff (by positivity), ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ (by norm_num)]
    congr 1; push_cast [show 52 ≤ L by omega]; ring
  have hq0 : (0 : ℝ) < 2 ^ ((L : ℤ) - 276) := by positivity
  have hTv0 : T0 ≤ v0 := by
    rw [hT0d, hq', hv0d, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    exact_mod_cast hMlo
  have hvT0 : v0 < T0 + 2 ^ ((L : ℤ) - 276) := by
    rw [hT0d, hq', hv0d, ← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right (by positivity)]
    have : ((M : ℝ) + 1) * ((2 ^ (L - 52) : ℕ) : ℝ) = (((M + 1) * 2 ^ (L - 52) : ℕ) : ℝ) := by
      push_cast; ring
    rw [show (M : ℝ) * ((2 ^ (L - 52) : ℕ) : ℝ) + ((2 ^ (L - 52) : ℕ) : ℝ) =
      ((M : ℝ) + 1) * ((2 ^ (L - 52) : ℕ) : ℝ) by ring, this]
    exact_mod_cast hMhi
  have hTlo0 : (2 : ℝ) ^ ((L : ℤ) - 224) ≤ T0 := by
    rw [hT0d, show (L : ℤ) - 224 = 52 + ((L : ℤ) - 276) by ring, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM1) hq0.le
  -- scaled by `2^d`
  have hTv : T ≤ v := mul_le_mul_of_nonneg_right hTv0 hc0.le
  have hvT : v < T + 2 ^ ((L : ℤ) - 276 + d) := by
    rw [zpow_add₀ (by norm_num), hTd, hvd, ← add_mul]
    exact mul_lt_mul_of_pos_right hvT0 hc0
  have hTlo : (2 : ℝ) ^ ((L : ℤ) - 224 + d) ≤ T := by
    rw [zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_right hTlo0 hc0.le
  have hva := abs_le.1 ha
  -- `T < a`
  have hTa : T < a := by
    by_contra hc
    rw [not_lt] at hc
    have := hfar _ fc
    rw [vc, abs_of_nonneg (by linarith only [hc])] at this
    linarith only [this, hTv, hva.2]
  refine ⟨hTa, fun w hw hTw => ?_⟩
  -- a binary64 above `T` in magnitude is above `v`
  have hgw : OnGrid |val w| := by rw [← val_abs hw]; exact onGrid_val (abs_fin hw)
  have hq1 : (0 : ℝ) < 2 ^ ((L : ℤ) - 276 + d) := by positivity
  obtain ⟨n, hn⟩ := exists_int_of_le hgw ((L : ℤ) - 224 + d)
    (by rw [abs_abs]; linarith only [hTlo, hTw])
  rw [show (L : ℤ) - 224 + d - 52 = (L : ℤ) - 276 + d by ring] at hn
  have hTe' : T = (M : ℝ) * 2 ^ ((L : ℤ) - 276 + d) := hTe.symm
  have hnM : (M : ℤ) + 1 ≤ n := by
    have h1 : (M : ℝ) * 2 ^ ((L : ℤ) - 276 + d) < n * 2 ^ ((L : ℤ) - 276 + d) := by
      rw [← hTe', ← hn]; exact hTw
    have := lt_of_mul_lt_mul_right h1 hq1.le
    exact_mod_cast this
  have hwv : v < |val w| := by
    rw [hn]
    have : ((M : ℝ) + 1) * 2 ^ ((L : ℤ) - 276 + d) ≤ n * 2 ^ ((L : ℤ) - 276 + d) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hnM) hq1.le
    linarith only [this, hvT, hTe']
  -- and above `a`, else it would be within `2^-126·a` of `a`
  by_contra hc
  rw [not_lt] at hc
  have := hfar _ (abs_fin hw)
  rw [val_abs hw, abs_of_nonpos (by linarith only [hc])] at this
  linarith only [this, hwv, hva.1]

set_option maxRecDepth 10000 in
/-- **A signed accurate value gives a strict truncation**: if `±N/2^224 · 2^p/2^q` (the sign `σ`)
is within `B < |s|` of `s` and every binary64 is farther than `B` from `|s|`, the word
`c64BitsZSh N σ p q` is a strict truncation of `s`. -/
theorem c64z_truncOKSh' {N : ℕ} (hlo : 2 ^ 180 ≤ N) (hhi : N < 2 ^ 225) {p q : ℕ} (hp : p ≤ 1014)
    (hq : q ≤ p + 978) {σ : Bool} {s B : ℝ}
    (hs : |(if σ then -1 else 1) * ((N : ℝ) / 2 ^ 224 * (2 : ℝ) ^ ((p : ℤ) - q)) - s| ≤ B)
    (hB : B < |s|) (hfar : ∀ w : Binary64, Fin64 w → B < abs (val w - |s|)) :
    TruncOK (ExecFloat.Binary.ofNatBits (c64BitsZSh N σ p q) : Binary64) s := by
  have hNp : (0 : ℝ) < (N : ℝ) / 2 ^ 224 * (2 : ℝ) ^ ((p : ℤ) - q) := by
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by positivity)
    positivity
  have hσ : |(if σ then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  -- `s` is nonzero and has the sign `σ`
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hs
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hB
    exact absurd hB (not_lt.2 hB0)
  have hss : 0 < (if σ then -1 else 1) * ((N : ℝ) / 2 ^ 224 * (2 : ℝ) ^ ((p : ℤ) - q)) * s :=
    pos_mul_of_near (lt_of_le_of_lt hs hB)
  have ha : abs ((N : ℝ) / 2 ^ 224 * (2 : ℝ) ^ ((p : ℤ) - q) - |s|) ≤ B := by
    refine le_trans ?_ hs
    have := abs_abs_sub_abs_le ((if σ then -1 else 1) * ((N : ℝ) / 2 ^ 224 * (2 : ℝ) ^ ((p : ℤ) - q))) s
    rwa [abs_mul, hσ, one_mul, abs_of_pos hNp] at this
  obtain ⟨hTa, habove⟩ := c64z_truncSh' hlo hhi hp hq ha hfar
  obtain ⟨-, fc, vc⟩ := c64BitsZSh_spec' hlo hhi σ hp hq
  have hT0 : 0 < ((N / 2 ^ (N.log2 - 52) : ℕ) : ℝ) * (2 : ℝ) ^ ((N.log2 : ℤ) - 276 + ((p : ℤ) - q)) := by
    have := (c64z_mant (le_trans (by norm_num) hlo) hhi).2.2.1
    have : (0 : ℝ) < ((N / 2 ^ (N.log2 - 52) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < _)
    positivity
  have hcabs : |val (ExecFloat.Binary.ofNatBits (c64BitsZSh N σ p q) : Binary64)| =
      ((N / 2 ^ (N.log2 - 52) : ℕ) : ℝ) * (2 : ℝ) ^ ((N.log2 : ℤ) - 276 + ((p : ℤ) - q)) := by
    rw [vc, abs_mul, hσ, one_mul, abs_of_pos hT0]
  refine ⟨fc, ?_, by rw [hcabs]; exact hTa, fun w hw h => habove w hw (hcabs ▸ h), fun w hw hwv => ?_⟩
  · rw [vc]
    have := hss
    split_ifs at this ⊢ <;> nlinarith only [this, hT0, hNp]
  · -- `w = s` would put a binary64 at `s`, and `-w` at `|s|` or `w` itself there
    rcases lt_or_gt_of_ne hs0 with hn | hp
    · have := hfar (-w) (neg_fin hw)
      rw [val_neg hw, hwv, abs_of_neg hn, show -s - -s = 0 by ring, abs_zero] at this
      exact absurd this (not_lt.2 hB0)
    · have := hfar w hw
      rw [hwv, abs_of_pos hp, sub_self, abs_zero] at this
      exact absurd this (not_lt.2 hB0)


set_option maxRecDepth 10000 in
/-- **The tiny path's word is a strict truncation**: `RZ(±N/2^224·2^(E - 981))` of a value `s`
within `B < |s|` of it, no binary64 within `B` of `|s|`, for `3 ≤ E ≤ 1014` and `N ≥ 2^180`. -/
theorem tnZ_truncOK {N E : ℕ} (hlo : 2 ^ 180 ≤ N) (hhi : N < 2 ^ 225) (hE1 : 3 ≤ E)
    (hE2 : E ≤ 1014) {σ : Bool} {s B : ℝ}
    (hs : |(if σ then -1 else 1) * ((N : ℝ) / 2 ^ 224 * (2 : ℝ) ^ ((E : ℤ) - 981)) - s| ≤ B)
    (hB : B < |s|) (hfar : ∀ w : Binary64, Fin64 w → B < abs (val w - |s|)) :
    Mathri.Log2.c64BitsZ N σ + E * 2 ^ 52 - 981 * 2 ^ 52 < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (Mathri.Log2.c64BitsZ N σ + E * 2 ^ 52 - 981 * 2 ^ 52) :
        Binary64) s := by
  rw [c64BitsZ_eq (le_trans (by norm_num) hlo)]
  exact ⟨(c64BitsZSh_spec' hlo hhi σ hE2 (by omega)).1,
    c64z_truncOKSh' hlo hhi hE2 (by omega) (by push_cast; exact hs) hB hfar⟩

end Mathri.Log10p1
