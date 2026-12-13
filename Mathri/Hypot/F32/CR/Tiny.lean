/-
Below `2^-126`, `r = RN(√RN(x² + y²))` rounds to binary32 as `h = √(x² + y²)` does.

There every binary32 step is `2^-149`, and the midpoints are the odd multiples `k·2^-150`. With
`x = a·2^-149` and `y = b·2^-149`, `h² - (k·2^-150)² = (4(a² + b²) - k²)·2^-300` is an odd multiple
of `2^-300`, so `|h - k·2^-150| ≥ 2^-300 / (h + k·2^-150) ≥ 2^-176`, while `|r - h| < 2^-177`.
-/
module

public import Mathri.Hypot.F32.Err
public import Mathri.Hypot.F32.CR.Round

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A square root of `4M` steps `g²` is at least `g/2^26` away from an odd multiple of `g`. -/
private theorem odd_gap {h g : ℝ} {M k : ℤ} (hg : 0 < g) (h0 : 0 ≤ h) (hh : h ^ 2 = 4 * M * g ^ 2)
    (hk0 : 0 < k) (hk1 : k ≤ 2 ^ 25) (hk : k % 2 = 1) (hh1 : h ≤ 2 ^ 25 * g) :
    g / 2 ^ 26 ≤ |h - k * g| := by
  have hodd : (1 : ℝ) ≤ |((4 * M - k ^ 2 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    have : 4 * M - k ^ 2 ≠ 0 := by
      intro h'
      have : (k ^ 2) % 2 = 1 := by rw [pow_two, Int.mul_emod, hk]; rfl
      omega
    exact_mod_cast Int.one_le_abs this
  have hk1' : (k : ℝ) ≤ 2 ^ 25 := by exact_mod_cast hk1
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hd : |h - k * g| * (h + k * g) = |((4 * M - k ^ 2 : ℤ) : ℝ)| * g ^ 2 := by
    rw [← abs_of_nonneg (show 0 ≤ h + k * g by positivity), ← abs_mul,
      show (h - k * g) * (h + k * g) = h ^ 2 - (k * g) ^ 2 by ring, hh,
      ← abs_of_pos (pow_pos hg 2), ← abs_mul, abs_of_pos (pow_pos hg 2)]
    push_cast; ring_nf
  have hs : h + k * g ≤ 2 ^ 26 * g := by nlinarith only [hh1, hk1', hg]
  have hpos : 0 < h + k * g := by positivity
  have h1 : g ^ 2 ≤ |h - k * g| * (2 ^ 26 * g) := by
    calc g ^ 2 = 1 * g ^ 2 := (one_mul _).symm
      _ ≤ |((4 * M - k ^ 2 : ℤ) : ℝ)| * g ^ 2 := mul_le_mul_of_nonneg_right hodd (sq_nonneg _)
      _ = |h - k * g| * (h + k * g) := hd.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  rw [div_le_iff₀ (by norm_num)]
  nlinarith only [h1, hg]

/-- The core of `round_tiny`, in steps `g = 2^-150`: `R = n·2g` is within `g` of `h`. -/
private theorem tiny_core {h r R g : ℝ} {a b n : ℤ} (hp : 0 < g) (hh0 : 0 ≤ h)
    (hN : h ^ 2 = 4 * (a ^ 2 + b ^ 2 : ℤ) * g ^ 2) (hr : r < 2 ^ 24 * g) (hrh : |r - h| ≤ h / 2 ^ 52)
    (hRr : |R - r| ≤ g) (hn : R = n * (2 * g)) (hR0 : 0 ≤ R) (hR1 : R ≤ 2 ^ 24 * g) :
    0 ≤ n ∧ n ≤ 2 ^ 23 ∧ |h - n * (2 * g)| < g := by
  have hrh' := abs_le.1 hrh
  have hh1 : h < 2 ^ 25 * g := by linarith only [hrh'.1, hr, hp]
  have hd : |r - h| < g / 2 ^ 27 := by linarith only [hrh, hh1, hp]
  have hd' := abs_lt.1 hd
  have hRr' := abs_le.1 hRr
  have hn0 : 0 ≤ n := by
    have : (0 : ℝ) ≤ n := by
      have : 0 ≤ (n : ℝ) * (2 * g) := hn ▸ hR0
      nlinarith only [this, hp]
    exact_mod_cast this
  have hn1 : n ≤ 2 ^ 23 := by
    have : (n : ℝ) ≤ 2 ^ 23 := by
      have : (n : ℝ) * (2 * g) ≤ 2 ^ 24 * g := hn ▸ hR1
      nlinarith only [this, hp]
    exact_mod_cast this
  refine ⟨hn0, hn1, ?_⟩
  rw [← hn]
  by_contra hc
  rw [abs_lt, not_and_or, not_lt, not_lt] at hc
  rcases hc with hc | hc
  · -- below the midpoint `R - g`
    by_cases hn0' : n = 0
    · rw [hn, hn0'] at hc; push_cast at hc; linarith only [hc, hh0, hp]
    have gap := odd_gap hp hh0 hN (k := 2 * n - 1) (by omega) (by omega) (by omega) hh1.le
    push_cast at gap
    rw [hn] at hc hRr'
    rw [abs_of_nonpos (by linarith only [hc])] at gap
    linarith only [gap, hd'.2, hRr'.2, hp, hc]
  · -- above the midpoint `R + g`
    have gap := odd_gap hp hh0 hN (k := 2 * n + 1) (by omega) (by omega) (by omega) hh1.le
    push_cast at gap
    rw [hn] at hc hRr'
    rw [abs_of_nonneg (by linarith only [hc])] at gap
    linarith only [gap, hd'.1, hRr'.1, hp, hc]

set_option maxRecDepth 8000 in
/-- **Below `2^-126`**, `r` rounds as `h`. -/
theorem round_tiny {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2) (hr : val (rF x y) < 2 ^ (-126 : ℤ)) :
    Model.roundAt F32.fmt (norm (F32.val x) (F32.val y)) =
      Model.roundAt F32.fmt (val (rF x y)) := by
  have herr := rF_err hx hy h0
  obtain ⟨-, -, hr0⟩ := rF_spec hx hy
  obtain ⟨a, ha⟩ := F32_onGrid_int (F32.onGrid_val hx)
  obtain ⟨b, hb⟩ := F32_onGrid_int (F32.onGrid_val hy)
  set h := norm (F32.val x) (F32.val y) with hhdef
  set r := val (rF x y)
  set R := Model.roundAt F32.fmt r with hR
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have hh2 : h ^ 2 = F32.val x ^ 2 + F32.val y ^ 2 := Real.sq_sqrt h0.le
  have hp := F64.two_zpow_pos (-150)
  have e149 : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by
    rw [show (-149 : ℤ) = -150 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have e126 : (2 : ℝ) ^ (-126 : ℤ) = 2 ^ 24 * 2 ^ (-150 : ℤ) := by
    rw [show (-126 : ℤ) = 24 + (-150) by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have e53 : (3 / 2 + 1 / 2 ^ 28) * (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 ^ 52 := by
    rw [zpow_neg]; norm_num
  have hgR : Model.roundAt F32.fmt (2 ^ (-126 : ℤ)) = 2 ^ (-126 : ℤ) :=
    F32.roundAt_of_onGrid (by simpa using F32.onGrid_of_int_le 1 (-126) (by norm_num) (by norm_num))
  have hR0 : 0 ≤ R := by
    have := Model.roundAt_mono F32.fmt hr0
    rwa [show Model.roundAt F32.fmt 0 = 0 from F32.roundAt_of_onGrid F32.onGrid_zero] at this
  have hR1 : R ≤ 2 ^ (-126 : ℤ) := hgR ▸ Model.roundAt_mono F32.fmt hr.le
  -- a grid point within half a step of `r`, and so `R`
  set K : ℤ := ⌊r / 2 ^ (-149 : ℤ) + 1 / 2⌋ with hK
  have hKg : F32.OnGrid ((K : ℝ) * 2 ^ (-149 : ℤ)) := by
    refine F32.onGrid_of_int_le K (-149) ?_ le_rfl
    have hp' := F64.two_zpow_pos (-149)
    have k0 : 0 ≤ K := Int.floor_nonneg.2 (by positivity)
    have k1 : K ≤ 2 ^ 23 := by
      rw [hK, Int.floor_le_iff]
      rw [e149] at hp' ⊢; rw [e126] at hr
      have : r / (2 * 2 ^ (-150 : ℤ)) < 2 ^ 23 := by
        rw [div_lt_iff₀ hp']; linarith only [hr]
      push_cast; linarith only [this]
    rw [abs_of_nonneg k0]; exact k1.trans (by norm_num)
  have hRr : |R - r| ≤ 2 ^ (-150 : ℤ) := by
    refine (F32.round_nearest hKg r).trans ?_
    have hp' := F64.two_zpow_pos (-149)
    have f1 := Int.floor_le (r / 2 ^ (-149 : ℤ) + 1 / 2)
    have f2 := Int.lt_floor_add_one (r / 2 ^ (-149 : ℤ) + 1 / 2)
    rw [← hK] at f1 f2
    have hq : r / 2 ^ (-149 : ℤ) * 2 ^ (-149 : ℤ) = r := div_mul_cancel₀ _ hp'.ne'
    generalize r / 2 ^ (-149 : ℤ) = q at f1 f2 hq
    rw [abs_le, ← hq, e149]
    have m1 := mul_nonneg (show 0 ≤ q + 1 / 2 - K by linarith only [f1]) hp.le
    have m2 := mul_pos (show 0 < K + 1 / 2 - q by linarith only [f2]) hp
    generalize (2 : ℝ) ^ (-150 : ℤ) = g at m1 m2 ⊢
    constructor <;> linarith only [m1, m2]
  obtain ⟨n, hn⟩ := F32_onGrid_int (F32.onGrid_roundAt r)
  rw [← hR, e149] at hn
  have hN : h ^ 2 = 4 * (a ^ 2 + b ^ 2 : ℤ) * (2 ^ (-150 : ℤ)) ^ 2 := by
    rw [hh2, ha, hb, e149]; push_cast; ring
  have hrh : |r - h| ≤ h / 2 ^ 52 := by
    refine herr.trans ?_
    calc (3 / 2 + 1 / 2 ^ 28) * 2 ^ (-53 : ℤ) * h ≤ 1 / 2 ^ 52 * h :=
          mul_le_mul_of_nonneg_right e53 hh0
      _ = h / 2 ^ 52 := by ring
  rw [e126] at hr hR1
  obtain ⟨hn0, hn1, hc⟩ := tiny_core hp hh0 hN hr hrh hRr hn hR0 hR1
  rw [hn, ← e149]
  rw [← e149] at hc
  refine round32_eq le_rfl hn0 (by omega) (.inl rfl) ?_ (.inl rfl)
  rw [e149, mul_div_cancel_left₀ _ two_ne_zero, ← e149]; exact hc

end Mathri.Hypot.F32
