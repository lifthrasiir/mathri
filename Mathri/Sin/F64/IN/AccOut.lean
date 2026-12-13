/-
The output of the accurate path of the binary64 `sin_in` and `cos_in`: the binary64 word of
`±N/2^224` truncated to 53 bits, `RZ(±N/2^224)`, instead of `mathri_sin_cr`'s rounding to nearest.

Under the strict axiom no binary64 lies within `2^-124·|s|` of `s`, and the accurate value
`N/2^224` is within `2^-126·|s|` of `|s|`: no binary64 lies between them, so the truncation of the
one is that of the other, and it is below `|s|` (`c64z_truncSh`, also with the exponent moved by
`p - q`, for the quotient of `tan_in`). With the sign, the word is a strict
truncation of `s` (`Mathri.F64.TruncOK`, `c64z_truncOK`).
-/
module

public import Mathri.Sin.F64.CR.AccOut
public import Mathri.F64.EndsZ
import Mathri.F64.Abs
public import Mathri.Sin.F64.IN.TMD
import Mathri.Sin.F64.PHR

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The binary64 word of `±RZ(N/2^224)` for `2^162 ≤ N < 2^225`. -/
def c64BitsZ (N : ℕ) (s : Bool) : ℕ :=
  (if s then 2 ^ 63 else 0) + (N.log2 + 798) * 2 ^ 52 + N / 2 ^ (N.log2 - 52)

/-- The 53 top bits of `N`. -/
theorem c64z_mant {N : ℕ} (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) :
    let L := N.log2
    162 ≤ L ∧ L < 225 ∧ 2 ^ 52 ≤ N / 2 ^ (L - 52) ∧ N / 2 ^ (L - 52) < 2 ^ 53 ∧
      N / 2 ^ (L - 52) * 2 ^ (L - 52) ≤ N ∧ N < (N / 2 ^ (L - 52) + 1) * 2 ^ (L - 52) := by
  intro L
  have hN0 : N ≠ 0 := by positivity
  have hL1 : 162 ≤ L := (Nat.le_log2 hN0).2 hlo
  have hL2 : L < 225 := (Nat.log2_lt hN0).2 hhi
  have h1 : 2 ^ L ≤ N := Nat.log2_self_le hN0
  have h2 : N < 2 ^ (L + 1) := Nat.lt_log2_self
  have hp : 2 ^ L = 2 ^ 52 * 2 ^ (L - 52) := by rw [← pow_add]; congr 1; omega
  have hp1 : 2 ^ (L + 1) = 2 ^ 53 * 2 ^ (L - 52) := by rw [← pow_add]; congr 1; omega
  refine ⟨hL1, hL2, (Nat.le_div_iff_mul_le (by positivity)).2 (hp ▸ h1),
    (Nat.div_lt_iff_lt_mul (by positivity)).2 (hp1 ▸ h2), Nat.div_mul_le_self _ _, ?_⟩
  have := Nat.lt_div_mul_add (a := N) (b := 2 ^ (L - 52)) (by positivity)
  linarith only [this]

theorem c64BitsZ_spec {N : ℕ} (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) (s : Bool) :
    Fin64 (ExecFloat.Binary.ofNatBits (c64BitsZ N s) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (c64BitsZ N s) : Binary64) =
        (if s then -1 else 1) * (((N / 2 ^ (N.log2 - 52) : ℕ) : ℝ) * (2 : ℝ) ^ ((N.log2 : ℤ) - 276)) := by
  obtain ⟨hL1, hL2, hM1, hM2, -, -⟩ := c64z_mant hlo hhi
  set L := N.log2
  set M := N / 2 ^ (L - 52)
  obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (L + 799) (M - 2 ^ 52) (by omega) (by omega) (by omega)
  unfold c64BitsZ
  rw [show (if s then 2 ^ 63 else 0) + (L + 798) * 2 ^ 52 + M =
    (if s then 2 ^ 63 else 0) + (L + 799) * 2 ^ 52 + (M - 2 ^ 52) by omega]
  refine ⟨hf, ?_⟩
  have he : ((L + 799 : ℕ) : ℤ) - 1075 = (L : ℤ) - 276 := by push_cast; ring
  rw [hv, show 2 ^ 52 + (M - 2 ^ 52) = M by omega, mul_assoc, he]

theorem c64BitsZ_lt {N : ℕ} (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) (s : Bool) :
    c64BitsZ N s < 2 ^ 64 := by
  obtain ⟨-, hL2, -, hM2, -, -⟩ := c64z_mant hlo hhi
  unfold c64BitsZ
  split <;> omega

/-- The word of `±RZ(N/2^224 · 2^p/2^q)`: `c64BitsZ N s` with its exponent field moved by `p - q`. -/
def c64BitsZSh (N : ℕ) (s : Bool) (p q : ℕ) : ℕ := c64BitsZ N s + p * 2 ^ 52 - q * 2 ^ 52

theorem c64BitsZSh_spec {N : ℕ} (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) (s : Bool) {p q : ℕ}
    (hp : p ≤ 1000) (hq : q ≤ 900) :
    c64BitsZSh N s p q < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits (c64BitsZSh N s p q) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (c64BitsZSh N s p q) : Binary64) =
        (if s then -1 else 1) * (((N / 2 ^ (N.log2 - 52) : ℕ) : ℝ) *
          (2 : ℝ) ^ ((N.log2 : ℤ) - 276 + ((p : ℤ) - q))) := by
  obtain ⟨hL1, hL2, hM1, hM2, -, -⟩ := c64z_mant hlo hhi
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

private theorem c64BitsZSh_zero (N : ℕ) (s : Bool) : c64BitsZSh N s 0 0 = c64BitsZ N s := by
  simp [c64BitsZSh]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
/-- **The truncation is below the exact value, and nothing lies between**: if `N/2^224 · 2^p/2^q` is
within `B` of `a` and every binary64 is farther than `B` from `a`, then the truncation
`T = RZ(N/2^224 · 2^p/2^q)` is below `a`, and every binary64 above `T` in magnitude is above `a`. -/
private theorem c64z_truncSh {N : ℕ} (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) {p q : ℕ} (hp : p ≤ 1000)
    (hq : q ≤ 900) {a B : ℝ}
    (ha : |(N : ℝ) / 2 ^ 224 * (2 : ℝ) ^ ((p : ℤ) - q) - a| ≤ B)
    (hfar : ∀ w : Binary64, Fin64 w → B < |val w - a|) :
    ((N / 2 ^ (N.log2 - 52) : ℕ) : ℝ) * (2 : ℝ) ^ ((N.log2 : ℤ) - 276 + ((p : ℤ) - q)) < a ∧
      ∀ w : Binary64, Fin64 w →
        ((N / 2 ^ (N.log2 - 52) : ℕ) : ℝ) * (2 : ℝ) ^ ((N.log2 : ℤ) - 276 + ((p : ℤ) - q)) < |val w| →
          a < |val w| := by
  obtain ⟨hL1, hL2, hM1, hM2, hMlo, hMhi⟩ := c64z_mant hlo hhi
  obtain ⟨-, fc, vc⟩ := c64BitsZSh_spec hlo hhi false hp hq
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
theorem c64z_truncOKSh {N : ℕ} (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) {p q : ℕ} (hp : p ≤ 1000)
    (hq : q ≤ 900) {σ : Bool} {s B : ℝ}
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
  obtain ⟨hTa, habove⟩ := c64z_truncSh hlo hhi hp hq ha hfar
  obtain ⟨-, fc, vc⟩ := c64BitsZSh_spec hlo hhi σ hp hq
  have hT0 : 0 < ((N / 2 ^ (N.log2 - 52) : ℕ) : ℝ) * (2 : ℝ) ^ ((N.log2 : ℤ) - 276 + ((p : ℤ) - q)) := by
    have := (c64z_mant hlo hhi).2.2.1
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
/-- **A signed accurate value gives a strict truncation** (`c64z_truncOKSh` unshifted). -/
theorem c64z_truncOK {N : ℕ} (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) {σ : Bool} {s : ℝ}
    (hs : |(if σ then -1 else 1) * ((N : ℝ) / 2 ^ 224) - s| ≤ |s| / 2 ^ 126)
    (hfar : ∀ w : Binary64, Fin64 w → |s| / 2 ^ 124 < abs (val w - |s|)) :
    TruncOK (ExecFloat.Binary.ofNatBits (c64BitsZ N σ) : Binary64) s := by
  have hNp : (0 : ℝ) < (N : ℝ) / 2 ^ 224 := by
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by positivity)
    positivity
  have hσ : |(if σ then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  have ha0 : 0 < |s| := by
    refine abs_pos.2 fun h0 => ?_
    rw [h0, sub_zero, abs_zero, zero_div, abs_mul, hσ, one_mul] at hs
    exact absurd hs (not_le.2 (by rwa [abs_of_pos hNp]))
  have h := c64z_truncOKSh hlo hhi (p := 0) (q := 0) (by norm_num) (by norm_num) (σ := σ) (s := s)
    (by rw [Nat.cast_zero, sub_zero, zpow_zero, mul_one]; exact hs) (div_lt_self ha0 (by norm_num))
    (fun w hw => lt_trans (div_lt_div_of_pos_left ha0 (by positivity) (by norm_num)) (hfar w hw))
  rwa [c64BitsZSh_zero] at h

set_option maxRecDepth 10000 in
/-- **The strict axiom for either sign**: for a finite `x` with `|x| ≥ 2^-26` whose magnitude is
no exception, no binary64 lies within `2^-124·|sin x|` of `|sin x|`. -/
private theorem sin_in_far {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|)
    (hne : ∀ h ∈ Mathri.TMD.sinInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) :
    ∀ w : Binary64, Fin64 w → |Real.sin (val x)| / 2 ^ 124 < abs (val w - |Real.sin (val x)|) := by
  have fa := abs_fin hx
  have va := val_abs hx
  have ba : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [abs_eq_word]
    exact bits_lt64 _ (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))
  have hax := Mathri.TMD.sin_in_tmd.1 (ExecFloat.Binary.abs x) fa (by rw [va]; exact hlo)
    (fun h hh => by rw [ba]; exact hne h hh)
  have hsa : |Real.sin (|val x|)| = |Real.sin (val x)| := by
    rcases abs_choice (val x) with h | h <;> rw [h]
    rw [Real.sin_neg, abs_neg]
  have key : ∀ y : Binary64, Fin64 y →
      |Real.sin (|val x|)| / 2 ^ 124 < |val y - Real.sin (|val x|)| := fun y hy => by
    have := hax y hy
    unfold Mathri.TMD.sinInB at this
    rw [va] at this
    exact this
  intro w hw
  rcases le_or_gt 0 (Real.sin (|val x|)) with hp | hn
  · have hS : |Real.sin (val x)| = Real.sin (|val x|) := by rw [← hsa, abs_of_nonneg hp]
    have := key w hw
    rw [abs_of_nonneg hp] at this
    rw [hS]
    exact this
  · have hS : |Real.sin (val x)| = -Real.sin (|val x|) := by rw [← hsa, abs_of_neg hn]
    have := key (-w) (neg_fin hw)
    rw [abs_of_neg hn, val_neg hw] at this
    rw [hS, show val w - -Real.sin (|val x|) = -(-val w - Real.sin (|val x|)) by ring, abs_neg]
    exact this

set_option maxRecDepth 10000 in
/-- **The accurate path of `sin_in`, from the word of `x`** (axiom `Mathri.TMD.sin_in_tmd`): on a
finite `x` with `|x| ≥ 2^-26` whose magnitude is no exception, with the biased exponent `E` and the
fraction `F` of its word and `(N, s) = c64Acc E (F + 2^52)`, the word `c64BitsZ N (s xor sign x)`
is a strict truncation of `sin x`; `N` lies in `[2^162, 2^225)`. -/
theorem c64_accZ_word {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|)
    (hne : ∀ h ∈ Mathri.TMD.sinInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) :
    let w := ExecFloat.Binary.toNatBits x
    let E := w / 2 ^ 52 % 2048
    let A := c64Acc E (w % 2 ^ 52 + 2 ^ 52)
    996 ≤ E ∧ E ≤ 2046 ∧ 2 ^ 162 ≤ A.1 ∧ A.1 < 2 ^ 225 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (c64BitsZ A.1 (A.2 ^^ decide (w / 2 ^ 63 = 1))) : Binary64)
        (Real.sin (val x)) := by
  intro w E A
  obtain ⟨hE996, hE2046, hX, hsgn⟩ := acc_word_input hx (le_trans (by norm_num) hlo)
  have hmlt : w % 2 ^ 52 + 2 ^ 52 < 2 ^ 53 := by have := Nat.mod_lt w (show 0 < 2 ^ 52 by positivity); omega
  set sx := decide (w / 2 ^ 63 = 1) with hsx
  have hsin : Real.sin (val x) = (if sx then -1 else 1) * Real.sin (|val x|) := by
    split_ifs at hsgn with hs
    · have : sx = true := by rw [hsx]; exact decide_eq_true hs
      rw [ite_eq_left this]
      conv_lhs => rw [hsgn]
      rw [neg_one_mul, Real.sin_neg, neg_one_mul]
    · have : sx = false := by rw [hsx]; exact decide_eq_false hs
      rw [ite_eq_right (by simp [this])]
      conv_lhs => rw [hsgn]
      rw [one_mul, one_mul]
  have h1 : |(if sx then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  have hsa : |Real.sin (|val x|)| = |Real.sin (val x)| := by rw [hsin, abs_mul, h1, one_mul]
  have hsl := d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx)
  rw [← hsa] at hsl
  have hacc : |c64Val A - Real.sin (|val x|)| ≤ |Real.sin (|val x|)| / 2 ^ 126 := c64Acc_spec hmlt hX hsl
  obtain ⟨hN1, hN2⟩ := acc_N_bounds hsl (Real.abs_sin_le_one _) hacc
  refine ⟨hE996, hE2046, hN1, hN2, c64z_truncOK hN1 hN2 ?_ (sin_in_far hx hlo hne)⟩
  have hv : (if A.2 ^^ sx then -1 else 1) * ((A.1 : ℝ) / 2 ^ 224) = (if sx then -1 else 1) * c64Val A := by
    unfold c64Val
    cases A.2 <;> cases sx <;> simp [neg_div]
  rw [hv, show (if sx then (-1 : ℝ) else 1) * c64Val A - Real.sin (val x) =
    (if sx then -1 else 1) * (c64Val A - Real.sin (|val x|)) by rw [hsin]; ring, abs_mul, h1, one_mul,
    ← hsa]
  exact hacc

end Mathri.Sin
