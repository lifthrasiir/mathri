/-
`compoundnf(x, -2)` for `x ≥ 2^53` (`Mathri.Compoundn.cmBig`): with `T = b·x = Th + Tl` (`Th` the
high 26 bits), `S = (1 - Th·x) - Tl·x = 1 - b·x²` is exact, and `2T < S` decides the side of `b`:
`S - 2T` is a multiple of `2^(j+e) > b`.
-/
module

public import Mathri.Compoundn.F32.CR.Big
import Mathri.Compoundn.F32.CR.BigSplit
import Mathri.F64.Exact
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
/-- The exact test of `n = -2`: `2T < (1 - Th·x) - Tl·x` is `b < (1 + x)^-2`. -/
theorem cm_m2_side {x : Binary32} (hx : F32.Fin32 x) (h53 : (2 : ℝ) ^ 53 ≤ F32.val x) {m : ℕ}
    {e : ℤ} (hm1 : 2 ^ 23 ≤ m) (hm2 : m < 2 ^ 24) (he1 : 30 ≤ e) (he2 : e ≤ 105)
    (hxv : F32.val x = m * 2 ^ e)
    {b : Binary64} (fb : Fin64 b) {q : ℕ} {j : ℤ} (hq1 : 2 ^ 24 ≤ q) (hq2 : q < 2 ^ 25)
    (hbv : val b = q * 2 ^ j) (hBx1 : 1 - 1 / 2 ^ 23 ≤ val b * (F32.val x * F32.val x))
    (hBx2 : val b * (F32.val x * F32.val x) ≤ 1 + 1 / 2 ^ 23) :
    (decide (b * extF x + b * extF x < d64 wOne64 - NoFma.hi (b * extF x) 27 * extF x -
        (b * extF x - NoFma.hi (b * extF x) 27) * extF x) = true →
        val b < 1 / ((1 + F32.val x) * (1 + F32.val x))) ∧
      (decide (b * extF x + b * extF x < d64 wOne64 - NoFma.hi (b * extF x) 27 * extF x -
        (b * extF x - NoFma.hi (b * extF x) 27) * extF x) = false →
        1 / ((1 + F32.val x) * (1 + F32.val x)) < val b) := by
  obtain ⟨fX, vX⟩ := ext_spec hx
  obtain ⟨f1, v1⟩ := wOne64_spec
  set X := extF x
  have hm1r : (2 ^ 23 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm2r : (m : ℝ) < 2 ^ 24 := by exact_mod_cast hm2
  have hx0 : 0 < F32.val x := by linarith only [h53, show (0 : ℝ) < 2 ^ 53 by positivity]
  have hq1r : (2 ^ 24 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq2r : (q : ℝ) < 2 ^ 25 := by exact_mod_cast hq2
  have hJ : (0 : ℝ) < 2 ^ j := zpow_pos (by norm_num) _
  have hbJ : 2 ^ 24 * 2 ^ j ≤ val b := by rw [hbv]; exact mul_le_mul_of_nonneg_right hq1r hJ.le
  have hbJ2 : val b < 2 ^ 25 * 2 ^ j := by rw [hbv]; exact mul_lt_mul_of_pos_right hq2r hJ
  set D := F32.val x * F32.val x with hDd
  -- the scales: `W = 2^(j+e)`, `U = W·2^e`, `1 = 2^t·U`
  obtain ⟨en, hen⟩ : ∃ en : ℕ, (en : ℤ) = e := ⟨e.toNat, by omega⟩
  have hEn : (2 : ℝ) ^ e = 2 ^ en := by rw [← hen, zpow_natCast]
  set W := (2 : ℝ) ^ (j + e) with hWd
  have hW : 0 < W := zpow_pos (by norm_num) _
  have hWJ : W = 2 ^ j * 2 ^ en := by rw [hWd, zpow_add₀ (by norm_num), hEn]
  have hxm : F32.val x = m * 2 ^ en := by rw [hxv, hEn]
  have hT : val b * F32.val x = ((q * m : ℕ) : ℝ) * W := by
    rw [hbv, hxm, hWJ]; push_cast; ring
  have hBD : val b * D = ((q * m * m : ℕ) : ℝ) * W * 2 ^ en := by
    rw [hDd, ← mul_assoc, hT, hxm]; push_cast; ring
  have hqm1 : (2 ^ 47 : ℝ) ≤ ((q * m : ℕ) : ℝ) := by push_cast; nlinarith only [hq1r, hm1r]
  have hqm2 : ((q * m : ℕ) : ℝ) < 2 ^ 49 := by push_cast; nlinarith only [hq2r, hm2r, hq1r, hm1r]
  have hqmm1 : (2 ^ 70 : ℝ) ≤ ((q * m * m : ℕ) : ℝ) := by
    push_cast; have := mul_le_mul hqm1 hm1r (by norm_num) (by positivity)
    push_cast at this; nlinarith only [this]
  have hqmm2 : ((q * m * m : ℕ) : ℝ) < 2 ^ 73 := by
    push_cast; have := mul_lt_mul'' hqm2 hm2r (by positivity) (by positivity)
    push_cast at this; nlinarith only [this]
  -- `U = W·2^e` between `2^-74` and `2^-69`
  have hU1 : 1 / 2 ^ 74 ≤ W * 2 ^ en := by
    have : ((q * m * m : ℕ) : ℝ) * (W * 2 ^ en) ≥ 1 - 1 / 2 ^ 23 := by
      rw [← mul_assoc, ← hBD]; exact hBx1
    by_contra hc
    have h2 : ((q * m * m : ℕ) : ℝ) * (W * 2 ^ en) < 2 ^ 73 * (1 / 2 ^ 74) :=
      mul_lt_mul'' hqmm2 (not_le.1 hc) (by positivity) (by positivity)
    linarith only [this, h2]
  have hU2 : W * 2 ^ en ≤ 1 / 2 ^ 69 := by
    have : ((q * m * m : ℕ) : ℝ) * (W * 2 ^ en) ≤ 1 + 1 / 2 ^ 23 := by
      rw [← mul_assoc, ← hBD]; exact hBx2
    by_contra hc
    have h2 : (2 ^ 70 : ℝ) * (1 / 2 ^ 69) < ((q * m * m : ℕ) : ℝ) * (W * 2 ^ en) :=
      mul_lt_mul' hqmm1 (not_le.1 hc) (by positivity) (by positivity)
    linarith only [this, h2]
  -- `U = 2^(j + 2e)` is `2^-t`
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = -(j + 2 * e) := by
    refine ⟨(-(j + 2 * e)).toNat, ?_⟩
    have : j + 2 * e ≤ -69 := by
      by_contra hc
      have h1 : (2 : ℝ) ^ (-68 : ℤ) ≤ 2 ^ (j + 2 * e) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (j + 2 * e) = W * 2 ^ en := by
        rw [hWd, ← hEn, ← zpow_add₀ (by norm_num)]; ring_nf
      rw [h2, show (2 : ℝ) ^ (-68 : ℤ) = 1 / 2 ^ 68 by norm_num] at h1
      linarith only [h1, hU2]
    omega
  have h1U : (1 : ℝ) = 2 ^ t * (W * 2 ^ en) := by
    rw [hWd, ← hEn, ← zpow_add₀ (by norm_num), ← zpow_natCast, ← zpow_add₀ (by norm_num), ht]
    ring_nf; simp
  have ht74 : t ≤ 74 := by
    have h1 : (2 : ℝ) ^ t * (1 / 2 ^ 74) ≤ 1 :=
      calc (2 : ℝ) ^ t * (1 / 2 ^ 74) ≤ 2 ^ t * (W * 2 ^ en) :=
            mul_le_mul_of_nonneg_left hU1 (by positivity)
        _ = 1 := h1U.symm
    have h2 : (2 : ℝ) ^ t ≤ 2 ^ 74 := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ 74)
      rwa [mul_assoc, one_div_mul_cancel (by positivity), mul_one, one_mul] at this
    have : 2 ^ t ≤ 2 ^ 74 := by exact_mod_cast h2
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  have hje : -180 ≤ j + e := by omega
  have hW179 : (2 : ℝ) ^ (-180 : ℤ) ≤ W := zpow_le_zpow_right₀ (by norm_num) hje
  -- `T = b·X`, exact
  have hTg : OnGrid (val b * val X) := by
    rw [vX, hT]
    refine onGrid_of_int ((q * m : ℕ) : ℤ) _ ?_ (by omega)
    rw [abs_of_nonneg (by positivity)]
    have : q * m < 2 ^ 53 := by nlinarith only [hq2, hm2]
    exact_mod_cast this
  have hTW : (0 : ℝ) < ((q * m : ℕ) : ℝ) * W := mul_pos (by positivity) hW
  have hTpos : 2 ^ 47 * W ≤ ((q * m : ℕ) : ℝ) * W := mul_le_mul_of_nonneg_right hqm1 hW.le
  have hT2 : ((q * m : ℕ) : ℝ) * W ≤ 2 := by
    have : val b * F32.val x * F32.val x ≤ 1 + 1 / 2 ^ 23 := by rw [mul_assoc]; exact hBx2
    rw [hT] at this
    nlinarith only [this, h53, hTpos, hW]
  have fT : Fin64 (b * X) := mul_fin fb fX (by
    rw [vX, hT, abs_of_pos hTW]
    linarith only [hT2, show (2 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have vT : val (b * X) = ((q * m : ℕ) : ℝ) * W := by rw [mul_exact fT hTg, vX, hT]
  set T := b * X with hTd
  -- `S = (1 - Th·X) - Tl·X = 1 - b·x²`, exact
  have h1U' : (1 : ℝ) = 2 ^ t * 2 ^ (j + e + e) := by
    rw [h1U, hWd, ← hEn, ← zpow_add₀ (by norm_num)]
  obtain ⟨fS, vS⟩ := cm_splitS fT fX hqm1 hqm2 hm2 vT hje (by rw [vX, hxv]) (by omega)
    (by omega) (by rw [vX]; exact hx0) (by rw [vT]; exact hT2)
    (by rw [vT, vX, ← hT, mul_assoc]; exact hBx1) (by rw [vT, vX, ← hT, mul_assoc]; exact hBx2) h1U'
  rw [vT, vX, ← hT, mul_assoc] at vS
  have hSW : 1 - val b * D = (((2 ^ t * 2 ^ en : ℕ) : ℤ) - ((q * m * m * 2 ^ en : ℕ) : ℤ) : ℤ) *
      W := by
    rw [hBD]; push_cast
    have := h1U
    linear_combination this
  -- `2T`, exact
  have hT2g : OnGrid (val T + val T) := by
    rw [vT]
    have e1 : ((q * m : ℕ) : ℝ) * W + ((q * m : ℕ) : ℝ) * W =
        (((2 * (q * m) : ℕ) : ℤ) : ℝ) * 2 ^ (j + e) := by rw [hWd]; push_cast; ring
    rw [e1]
    refine onGrid_of_int _ _ ?_ (by omega)
    rw [abs_of_nonneg (by positivity)]
    have : 2 * (q * m) < 2 ^ 53 := by nlinarith only [hq2, hm2]
    exact_mod_cast this
  have f2T : Fin64 (T + T) := add_fin fT fT (by
    rw [vT, abs_of_pos (by linarith only [hTW])]
    linarith only [hT2, show (4 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have v2T : val (T + T) = 2 * (val b * F32.val x) := by rw [add_exact f2T hT2g, vT, hT]; ring
  have hP1 : (1 + F32.val x) * (1 + F32.val x) = D + 2 * F32.val x + 1 := by rw [hDd]; ring
  have hPp : 0 < (1 + F32.val x) * (1 + F32.val x) := by positivity
  have hbx : val b * (2 * F32.val x) = 2 * (val b * F32.val x) := by ring
  constructor
  · intro h
    -- `2T < S`: `S - 2T` is a positive multiple of `W > b`
    have h' := of_decide_eq_true h
    rw [lt_iff f2T fS, vS, v2T] at h'
    set L : ℤ := ((2 ^ t * 2 ^ en : ℕ) : ℤ) - ((q * m * m * 2 ^ en : ℕ) : ℤ) - 2 * ((q * m : ℕ) : ℤ)
      with hLd
    have hL : 1 - val b * D - 2 * (val b * F32.val x) = (L : ℝ) * W := by
      rw [hSW, hT, hLd]; push_cast; ring
    have hL0 : (0 : ℝ) < L := by
      have : (0 : ℝ) < (L : ℝ) * W := by rw [← hL]; linarith only [h']
      exact pos_of_mul_pos_left this hW.le
    have hL1 : (1 : ℝ) ≤ L := by
      have : (0 : ℤ) < L := by exact_mod_cast hL0
      exact_mod_cast this
    have hbW : val b < W := by
      have h30 : (2 : ℝ) ^ 30 ≤ 2 ^ en := by
        have : (30 : ℕ) ≤ en := by omega
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
      rw [hWJ]; nlinarith only [hbJ2, h30, hJ]
    have : val b < 1 - val b * D - 2 * (val b * F32.val x) := by
      rw [hL]; nlinarith only [hL1, hW, hbW]
    rw [lt_div_iff₀ hPp, hP1]; linarith only [this, hbx]
  · intro h
    have h' := of_decide_eq_false h
    rw [lt_iff f2T fS, vS, v2T, not_lt] at h'
    have hb0 : 0 < val b := by linarith only [hbJ, hJ]
    rw [div_lt_iff₀ hPp, hP1]; nlinarith only [h', hb0, hbx]

/-- **`n = -2`**. -/
theorem cmBig_m2 {x : Binary32} (hx : F32.Fin32 x) (h53 : (2 : ℝ) ^ 53 ≤ F32.val x) :
    Mathri.Cbrt.F32.CellOf ((1 + F32.val x) ^ (-2 : ℤ)) (cmBig (-2) x) := by
  obtain ⟨m, e, hm1, hm2, he1, he2, hxv⟩ := cm_decomp hx h53
  obtain ⟨fX, vX⟩ := ext_spec hx
  obtain ⟨f1, v1⟩ := wOne64_spec
  set X := extF x
  have hm1r : (2 ^ 23 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm2r : (m : ℝ) < 2 ^ 24 := by exact_mod_cast hm2
  have hE : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) _
  have hx0 : 0 < F32.val x := by linarith only [h53, show (0 : ℝ) < 2 ^ 53 by positivity]
  have hxM : F32.val x ≤ 2 ^ 129 := by
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (105 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he2
    rw [hxv]; calc (m : ℝ) * 2 ^ e ≤ 2 ^ 24 * 2 ^ (105 : ℤ) := by gcongr
      _ = 2 ^ 129 := by norm_num
  -- `d = x²`, exact
  have hdg : OnGrid (val X * val X) := by
    have e1 : val X * val X = (((m * m : ℕ) : ℤ) : ℝ) * 2 ^ (2 * e) := by
      rw [vX, hxv, two_mul, zpow_add₀ (by norm_num)]; push_cast; ring
    rw [e1]
    refine onGrid_of_int _ _ ?_ (by omega)
    rw [abs_of_nonneg (by positivity)]
    have : m * m < 2 ^ 53 := by nlinarith only [hm2]
    exact_mod_cast this
  have hD0 : (2 : ℝ) ^ 106 ≤ F32.val x * F32.val x := by nlinarith only [h53]
  have hD1 : F32.val x * F32.val x ≤ 2 ^ 258 := by nlinarith only [hxM, hx0]
  have hdf : Fin64 (X * X) := mul_fin fX fX (by
    rw [vX, abs_mul_self]; linarith only [hD1, show (2 : ℝ) ^ 258 ≤ 2 ^ (1023 : ℤ) by norm_num])
  have hdv : val (X * X) = F32.val x * F32.val x := by rw [mul_exact hdf hdg, vX]
  -- `a = RN(1/d)`
  have hq : |val (d64 wOne64) / val (X * X)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, hdv, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    nlinarith only [hD0]
  have fa : Fin64 (d64 wOne64 / (X * X)) := div_fin f1 hdf (by rw [hdv]; positivity) hq
  have ha := roundAt_err (val (d64 wOne64) / val (X * X))
  rw [← div_val hdf fa, v1, hdv,
    abs_of_pos (show (0 : ℝ) < 1 / (F32.val x * F32.val x) by positivity)] at ha
  set a := d64 wOne64 / (X * X) with had
  have hua : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num
  rw [hua] at ha
  have hix : 1 / 2 ^ 258 ≤ 1 / (F32.val x * F32.val x) :=
    one_div_le_one_div_of_le (by positivity) hD1
  have hix2 : 1 / (F32.val x * F32.val x) ≤ 1 / 2 ^ 106 :=
    one_div_le_one_div_of_le (by positivity) hD0
  have hyx : 1 / (F32.val x * F32.val x) * (F32.val x * F32.val x) = 1 := by field_simp
  set y := 1 / (F32.val x * F32.val x) with hy
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  have hη2 : η ≤ y / 2 ^ 700 := by
    calc η ≤ 1 / 2 ^ 1000 := hη
      _ ≤ 1 / 2 ^ 258 / 2 ^ 700 := by norm_num
      _ ≤ y / 2 ^ 700 := by gcongr
  have hav1 : y * (1 - 1 / 2 ^ 52) ≤ val a := by linarith only [ha1, hη2, hix]
  have hav2 : val a ≤ y * (1 + 1 / 2 ^ 52) := by linarith only [ha2, hη2, hix]
  have hA : cmBigA (-2) X = a := by simp [cmBigA, had, d64, f64w]
  have hU : ∀ b, cmBigUp (-2) X b = decide (b * X + b * X <
      d64 wOne64 - NoFma.hi (b * X) 27 * X - (b * X - NoFma.hi (b * X) 27) * X) := by
    intro b; simp [cmBigUp, d64, f64w]
  unfold cmBig
  rw [hA, hU]
  have ha0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val a := by
    have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 258 * (1 - 1 / 2 ^ 52) := by norm_num
    have h4 : 1 / 2 ^ 258 * (1 - 1 / 2 ^ 52) ≤ y * (1 - 1 / 2 ^ 52) :=
      mul_le_mul_of_nonneg_right hix (by norm_num)
    exact le_trans this (le_trans h4 hav1)
  have ha1' : val a ≤ 2 ^ 128 - 2 ^ 105 + 2 ^ 81 := by
    have : 1 / 2 ^ 106 * (1 + 1 / 2 ^ 52) ≤ (2 ^ 128 - 2 ^ 105 + 2 ^ 81 : ℝ) := by norm_num
    have h4 : y * (1 + 1 / 2 ^ 52) ≤ 1 / 2 ^ 106 * (1 + 1 / 2 ^ 52) :=
      mul_le_mul_of_nonneg_right hix2 (by norm_num)
    linarith only [this, hav2, h4]
  have h1x : 0 < 1 + F32.val x := by linarith only [hx0]
  have hv : (1 + F32.val x) ^ (-2 : ℤ) = 1 / ((1 + F32.val x) * (1 + F32.val x)) := by
    rw [zpow_neg, zpow_two, one_div]
  -- `v` within `2^-51·y` of `y`
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hvx : |1 / ((1 + F32.val x) * (1 + F32.val x)) - y| ≤ y / 2 ^ 51 := by
    have e : 1 / ((1 + F32.val x) * (1 + F32.val x)) - y =
        -(y * ((2 * F32.val x + 1) / ((1 + F32.val x) * (1 + F32.val x)))) := by
      rw [hy]; field_simp; ring
    have h2 : (2 * F32.val x + 1) / ((1 + F32.val x) * (1 + F32.val x)) ≤ 1 / 2 ^ 51 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [h53, hx0]
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    calc y * ((2 * F32.val x + 1) / ((1 + F32.val x) * (1 + F32.val x))) ≤ y * (1 / 2 ^ 51) :=
          mul_le_mul_of_nonneg_left h2 hy0
      _ = y / 2 ^ 51 := by ring
  obtain ⟨fb, q, j, hq1, hq2, -, -, hbv, hab, -⟩ :=
    cmR25_spec fa ha0 (by linarith only [ha1', show (2 : ℝ) ^ 128 + 2 ^ 81 ≤ 2 ^ 1000 by norm_num])
  set b := cmR25 a with hbd
  have hq1r : (2 ^ 24 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq2r : (q : ℝ) < 2 ^ 25 := by exact_mod_cast hq2
  have hJ : (0 : ℝ) < 2 ^ j := zpow_pos (by norm_num) _
  have hbJ : 2 ^ 24 * 2 ^ j ≤ val b := by rw [hbv]; exact mul_le_mul_of_nonneg_right hq1r hJ.le
  have hbJ2 : val b < 2 ^ 25 * 2 ^ j := by rw [hbv]; exact mul_lt_mul_of_pos_right hq2r hJ
  have hab' := abs_le.1 hab
  have p1 : (2 : ℝ) ^ (j - 1) = 2 ^ j / 2 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  rw [p1] at hab'
  set D := F32.val x * F32.val x with hDd
  -- `b·x²` is near `1`
  have hAx1 : 1 - 1 / 2 ^ 52 ≤ val a * D := by
    have := mul_le_mul_of_nonneg_right hav1 (by positivity : (0 : ℝ) ≤ D)
    nlinarith only [this, hyx]
  have hAx2 : val a * D ≤ 1 + 1 / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_right hav2 (by positivity : (0 : ℝ) ≤ D)
    nlinarith only [this, hyx]
  have hJB : 2 ^ j / 2 ≤ val b / 2 ^ 25 := by linarith only [hbJ]
  have hBx2 : val b * D ≤ 1 + 1 / 2 ^ 23 := by
    have h1 : val b * (1 - 1 / 2 ^ 25) ≤ val a := by linarith only [hab'.1, hJB]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ D)
    nlinarith only [h2, hAx2]
  have hBx1 : 1 - 1 / 2 ^ 23 ≤ val b * D := by
    have h1 : val a ≤ val b * (1 + 1 / 2 ^ 25) := by linarith only [hab'.2, hJB]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ D)
    nlinarith only [h2, hAx1]
  have hS := cm_m2_side hx h53 hm1 hm2 he1 he2 hxv fb hq1 hq2 hbv hBx1 hBx2
  refine cm_cell_of fa ha0 ha1' ?_ _ (fun h => ?_) (fun h => ?_)
  · rw [hv]
    have h3 : |1 / ((1 + F32.val x) * (1 + F32.val x)) - val a| ≤
        |1 / ((1 + F32.val x) * (1 + F32.val x)) - y| + |y - val a| := abs_sub_le _ _ _
    have h4 : |y - val a| ≤ y / 2 ^ 52 + y / 2 ^ 700 := by
      rw [abs_sub_comm, abs_le]; constructor <;> nlinarith only [ha1, ha2, hη2]
    have h5 : y ≤ val a * (1 + 1 / 2 ^ 50) := by nlinarith only [hav1, hy0]
    nlinarith only [h3, h4, h5, hvx, hy0]
  · rw [hv]; exact hS.1 h
  · rw [hv]; exact hS.2 h

end Mathri.Compoundn
