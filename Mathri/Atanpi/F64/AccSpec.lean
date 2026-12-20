/-
**The accurate path of the correctly rounded binary64 `atanpi` rounds right** (axiom
`Mathri.TMD.atanpi_tmd`): for a finite `x` with `2^-60 ≤ |x| < 2^54`, the word `atanpiAcc D w` is
that of `RN(arctan x/π)`.

`V` is `atan`'s, within `2^-138·φ·F + 10` of `φ·F` (`φ = arctan|x|`, `F = 2^190`); the product by
`IP = ⌊2^192/π⌋` and the truncation add at most `2^37` to `N ≈ (φ/π)·2^224 ≥ 2^162.2`, so that `N`
is within `2^-124` (relative) of `(φ/π)·2^224`, inside the axiom's `2^-119` (`pi_out_round`).
-/
module

public import Mathri.Atanpi.F64.LinAcc
public import Mathri.Atan.F64.CR.AccSpecSin
import Mathri.Atanpi.F64.CR.TMD
import Mathri.Atanpi.F64.IN.TMD
import Mathri.Atanpi.F64.TinySpec
import Mathri.Atan.F64.CR.AccSpec
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.F64.FixOut
public import Mathri.Log2.F64.IN.AccOut
import Mathri.F64.Exact
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Atan _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- **The decoded input**, for a finite `x` with `|x| ≥ 2^-60`. -/
theorem arc_word60 {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|) :
    963 ≤ arcE (ExecFloat.Binary.toNatBits x) ∧
      (arcA (ExecFloat.Binary.toNatBits x) : ℝ) = |val x| * 2 ^ 190 ∧
      val x = (if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) * |val x| := by
  set w := ExecFloat.Binary.toNatBits x with hw
  have hn : 2 ^ 52 ≤ w % 2 ^ 63 := by
    by_contra h
    have h1 := abs_val_lt_of_word (x := x) (by omega)
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 60 := by
      rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact absurd (h1.trans_le h2) (not_lt.2 hlo)
  have hv := val_word hx hn
  rw [← hw] at hv
  have habs : |val x| = wordAbs (w % 2 ^ 63) := by
    rw [hv, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp
  have hwa : wordAbs (w % 2 ^ 63) = (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1075) := by
    unfold wordAbs arcM arcE
    rw [Nat.mod_mod_of_dvd _ (by norm_num)]
  have hE1 : 963 ≤ arcE w := by
    by_contra h
    have h1 := (wordAbs_bounds (w % 2 ^ 63)).2
    have h2 : (2 : ℝ) ^ (((w % 2 ^ 63 / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤ 1 / 2 ^ 60 := by
      rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by unfold arcE at h; omega)
    rw [habs] at hlo
    exact absurd (h1.trans_le h2) (not_lt.2 hlo)
  refine ⟨hE1, ?_, ?_⟩
  · rw [habs, hwa]
    unfold arcA
    push_cast
    rw [mul_assoc, ← zpow_natCast, show (((arcE w - 885 : ℕ) : ℤ)) = ((arcE w : ℤ) - 1075) + 190 by omega,
      zpow_add₀ (by norm_num)]
    norm_num
  · rw [habs, hv]
    by_cases h : w < 2 ^ 63
    · have hs : arcS w = false := by unfold arcS; simp only [decide_eq_false_iff_not]; omega
      rw [hs, ite_eq_left h]; simp
    · have hs : arcS w = true := by unfold arcS; simp only [decide_eq_true_eq]; omega
      rw [hs, ite_eq_right h]; simp

/-- `±RN(u)` with the sign as a factor. -/
private theorem pi_roundAt_sgn (s : Bool) (u : ℝ) :
    (if s then -1 else 1) * Model.roundAt fmt u = Model.roundAt fmt ((if s then -1 else 1) * u) := by
  cases s
  · simp
  · simp only [ite_true, neg_one_mul, Model.roundAt_neg_nearest]

/-- **The product by `1/π`**: `V` within `2^-138·φ·F + 10` of `φ·F`, `0.99·2^-60 ≤ φ ≤ 1.6`:
`N = ⌊V·IP/2^158⌋` is in range and within `2^-124·f·2^224` of `f·2^224`, `f = φ/π`. -/
theorem pi_out_N {V : ℕ} {φ : ℝ} (hφ0 : 99 / 100 / 2 ^ 60 ≤ φ) (hφ1 : φ ≤ 8 / 5)
    (hV : |(V : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 138 + 10) :
    V < 2 ^ 192 ∧ 2 ^ 162 ≤ V * tpIP / 2 ^ 158 ∧ V * tpIP / 2 ^ 158 < 2 ^ 225 ∧ 0 < φ / π ∧
      |((V * tpIP / 2 ^ 158 : ℕ) : ℝ) / 2 ^ 224 - φ / π| ≤ φ / π / 2 ^ 120 := by
  obtain ⟨q1, q2⟩ := tpIP_pi
  have hp := pi_pos
  have hp3 := pi_gt_three
  have hp4 : π < 63 / 20 := by have := pi_lt_d2; norm_num at this ⊢; linarith only [this]
  have hV' := abs_le.1 hV
  have hVr : (V : ℝ) < 2 ^ 191 := by linarith only [hV'.2, hφ1]
  have hVlt : V < 2 ^ 192 := by
    have : (V : ℝ) < 2 ^ 192 := by linarith only [hVr]
    exact_mod_cast this
  set u : ℝ := 1 / π with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 / 3 := by rw [hu]; exact one_div_lt_one_div_of_lt (by norm_num) hp3
  have hu2 : 1 / (63 / 20) < u := by rw [hu]; exact one_div_lt_one_div_of_lt hp hp4
  set N := V * tpIP / 2 ^ 158 with hN
  set q : ℝ := (tpIP : ℝ) / 2 ^ 192
  have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg _
  -- `N` against `V·q·2^34`
  have hN1 : (N : ℝ) ≤ V * q * 2 ^ 34 := by
    have : ((N * 2 ^ 158 : ℕ) : ℝ) ≤ ((V * tpIP : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self _ _
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    have e : (V : ℝ) * q * 2 ^ 34 = (V : ℝ) * tpIP / 2 ^ 158 := by ring
    rw [e, le_div_iff₀ (by positivity)]; exact this
  have hN2 : (V : ℝ) * q * 2 ^ 34 < N + 1 := by
    have : ((V * tpIP : ℕ) : ℝ) < (((N + 1) * 2 ^ 158 : ℕ) : ℝ) := by
      exact_mod_cast (show V * tpIP < (N + 1) * 2 ^ 158 by
        rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity))
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at this
    have e : (V : ℝ) * q * 2 ^ 34 = (V : ℝ) * tpIP / 2 ^ 158 := by ring
    rw [e, div_lt_iff₀ (by positivity)]; exact this
  -- `V·q` against `V·u`
  have hq1 : (V : ℝ) * q ≤ V * u := mul_le_mul_of_nonneg_left q1 hV0
  have hq2 : (V : ℝ) * u ≤ V * q + 2 ^ 191 / 2 ^ 192 := by
    have h := mul_le_mul_of_nonneg_left (show u ≤ q + 1 / 2 ^ 192 by
      rw [show q + 1 / 2 ^ 192 = ((tpIP : ℝ) + 1) / 2 ^ 192 by ring]; exact q2.le) hV0
    have h2 : (V : ℝ) * (1 / 2 ^ 192) ≤ 2 ^ 191 / 2 ^ 192 := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hVr.le (by positivity)
    linarith only [h, h2]
  -- `V·u` against `f·2^190`, `f = φ/π`
  set f : ℝ := φ * u with hf
  have hf0 : 99 / 100 / 2 ^ 60 * (1 / (63 / 20)) ≤ f := by
    rw [hf]; exact mul_le_mul hφ0 hu2.le (by norm_num) (by linarith only [hφ0])
  have hVu1 : (V : ℝ) * u - f * 2 ^ 190 ≤ f * 2 ^ 190 / 2 ^ 138 + 10 * u := by
    have := mul_le_mul_of_nonneg_right hV'.2 hu0.le
    rw [hf]; nlinarith only [this]
  have hVu2 : -(f * 2 ^ 190 / 2 ^ 138 + 10 * u) ≤ (V : ℝ) * u - f * 2 ^ 190 := by
    have := mul_le_mul_of_nonneg_right hV'.1 hu0.le
    rw [hf]; nlinarith only [this]
  -- `N` within `f·2^224/2^138 + 2^37` of `f·2^224`
  have hNf : |(N : ℝ) - f * 2 ^ 224| ≤ f * 2 ^ 224 / 2 ^ 138 + 2 ^ 37 := by
    rw [abs_le]; constructor <;> nlinarith only [hN1, hN2, hq1, hq2, hVu1, hVu2, hu1, hu0]
  have hNlo : 2 ^ 162 ≤ N := by
    have : (2 : ℝ) ^ 162 ≤ N := by nlinarith only [hNf, hf0, abs_le.1 hNf]
    exact_mod_cast this
  have hNhi : N < 2 ^ 225 := by
    show V * tpIP / 2 ^ 158 < 2 ^ 225
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc V * tpIP < 2 ^ 192 * 2 ^ 191 := Nat.mul_lt_mul_of_lt_of_le hVlt tpIP_lt.le (by positivity)
      _ = 2 ^ 225 * 2 ^ 158 := by norm_num
  refine ⟨hVlt, hNlo, hNhi, ?_, ?_⟩
  · have := pi_pos; positivity
  have hfp : 0 < f := lt_of_lt_of_le (by norm_num) hf0
  have hff : φ / π = f := by rw [hf, hu, mul_one_div]
  rw [hff]
  have e : (N : ℝ) / 2 ^ 224 - f = ((N : ℝ) - f * 2 ^ 224) / 2 ^ 224 := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 224), div_le_iff₀ (by positivity)]
  have h37 : (2 : ℝ) ^ 37 ≤ f * 2 ^ 224 / 2 ^ 125 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hf0]
  have : f * 2 ^ 224 / 2 ^ 138 + f * 2 ^ 224 / 2 ^ 125 ≤ f / 2 ^ 120 * 2 ^ 224 := by
    rw [show f / 2 ^ 120 * 2 ^ 224 = f * 2 ^ 224 / 2 ^ 120 by ring]
    have : 0 ≤ f * 2 ^ 224 := by positivity
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [this]
  linarith only [hNf, this, h37]

/-- `|N/2^224 - f| ≤ f/2^120` with `g = ±f`: `±N/2^224` within `|g|/2^k` of `g`, `k ≤ 120`. -/
private theorem pi_out_near {N : ℕ} {f g : ℝ} {s : Bool} {k : ℕ} (hk : k ≤ 120) (hfp : 0 < f)
    (hN : |(N : ℝ) / 2 ^ 224 - f| ≤ f / 2 ^ 120) (hg : g = (if s then -1 else 1) * f) :
    |(if s then -1 else 1) * ((N : ℝ) / 2 ^ 224) - g| ≤ |g| / 2 ^ k := by
  have h1 : |(if s then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  have hga : |g| = f := by rw [hg, abs_mul, h1, one_mul, abs_of_pos hfp]
  rw [hga, hg, ← mul_sub, abs_mul, h1, one_mul]
  exact hN.trans (div_le_div_of_nonneg_left hfp.le (by positivity) (pow_le_pow_right₀ (by norm_num) hk))

/-- **The output rounds right**: as `pi_out_N`, with `g = ±φ/π` and the table-maker's bound
`2^-k`, `k ≤ 120`: `c64Bits N s` is the word of `RN(g)`. -/
theorem pi_out_round {V : ℕ} {φ g : ℝ} {s : Bool} {k : ℕ} (hk : k ≤ 120)
    (hφ0 : 99 / 100 / 2 ^ 60 ≤ φ) (hφ1 : φ ≤ 8 / 5)
    (hV : |(V : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 138 + 10)
    (hg : g = (if s then -1 else 1) * (φ / π))
    (hT : Model.roundAt fmt (g - |g| / 2 ^ k) = Model.roundAt fmt (g + |g| / 2 ^ k)) :
    V < 2 ^ 192 ∧ 2 ^ 162 ≤ V * tpIP / 2 ^ 158 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (Mathri.F64.c64Bits (V * tpIP / 2 ^ 158) s) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (Mathri.F64.c64Bits (V * tpIP / 2 ^ 158) s) : Binary64) =
        Model.roundAt fmt g := by
  obtain ⟨hVlt, hNlo, hNhi, hfp, hN⟩ := pi_out_N hφ0 hφ1 hV
  obtain ⟨fin, vN⟩ := Mathri.F64.c64Bits_spec hNlo hNhi s
  refine ⟨hVlt, hNlo, fin, ?_⟩
  rw [vN, pi_roundAt_sgn]
  have h1 : |(if s then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  have hga : |g| = φ / π := by rw [hg, abs_mul, h1, one_mul, abs_of_pos hfp]
  exact round_eq_of_tmd64 (by rw [hga]; positivity) hT (pi_out_near hk hfp hN hg)

/-- **The truncated output encloses `g`**: as `pi_out_round`, with the strict bound (no binary64
within `|g|/2^k` of `g`): `endsSF c (bits c)` for `c = c64BitsZ N s`. -/
theorem pi_out_trunc {V : ℕ} {φ g : ℝ} {s : Bool} {k : ℕ} (hk : k ≤ 120)
    (hφ0 : 99 / 100 / 2 ^ 60 ≤ φ) (hφ1 : φ ≤ 8 / 5)
    (hV : |(V : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 138 + 10)
    (hg : g = (if s then -1 else 1) * (φ / π))
    (hax : ∀ y : Binary64, Fin64 y → |g| / 2 ^ k < |val y - g|) :
    V < 2 ^ 192 ∧ 2 ^ 162 ≤ V * tpIP / 2 ^ 158 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (Mathri.Log2.c64BitsZ (V * tpIP / 2 ^ 158) s) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (Mathri.Log2.c64BitsZ (V * tpIP / 2 ^ 158) s))
          (BitVec.ofNat 64 (Mathri.Log2.c64BitsZ (V * tpIP / 2 ^ 158) s))).1
        (endsSF (ExecFloat.Binary.ofNatBits (Mathri.Log2.c64BitsZ (V * tpIP / 2 ^ 158) s))
          (BitVec.ofNat 64 (Mathri.Log2.c64BitsZ (V * tpIP / 2 ^ 158) s))).2 g := by
  obtain ⟨hVlt, hNlo, hNhi, hfp, hN⟩ := pi_out_N hφ0 hφ1 hV
  set N := V * tpIP / 2 ^ 158
  have hzY : |(if s then -1 else 1) * ((((N * 2 ^ 32 : ℕ) : ℝ)) / 2 ^ 256) - g| ≤ |g| / 2 ^ k := by
    have e : (((N * 2 ^ 32 : ℕ) : ℝ)) / 2 ^ 256 = (N : ℝ) / 2 ^ 224 := by push_cast; field_simp; ring
    rw [e]; exact pi_out_near hk hfp hN hg
  have := Mathri.Log2.outZ_case (T := N * 2 ^ 32) (N := N) (j := 32) (k := 0) (s := s) rfl
    (by norm_num) (by rw [Nat.mul_div_cancel _ (by positivity)]) hNlo hNhi hzY hax
  simp only [zero_mul, add_zero] at this
  exact ⟨hVlt, hNlo, this.2.1, this.2.2⟩

/-- `arctan` on `[2^-60, ∞)`: at least `0.99·2^-60`. -/
theorem atan_lb60 {t : ℝ} (ht : 1 / 2 ^ 60 ≤ t) : 99 / 100 / 2 ^ 60 ≤ arctan t := by
  have h1 := Mathri.Real.div_one_add_sq_le_arctan (show (0 : ℝ) ≤ 1 / 2 ^ 60 by norm_num)
  have h2 := arctan_strictMono.monotone ht
  have h3 : (99 / 100 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 60 / (1 + (1 / 2 ^ 60) ^ 2) := by norm_num
  linarith only [h1, h2, h3]

/-- **`V` of `atan`'s accurate path** is within `2^-138·φ·F + 10` of `φ·F`, `φ = arctan|x|`, for
`2^-60 ≤ |x| < 2^54`. -/
theorem atanpi_v_err {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 54) :
    |(atanV D (ExecFloat.Binary.toNatBits x) : ℝ) - arctan |val x| * 2 ^ 190| ≤
      arctan |val x| * 2 ^ 190 / 2 ^ 138 + 10 := by
  obtain ⟨hE1, hA, -⟩ := arc_word60 hx hlo
  obtain ⟨hw1, hw2⟩ := arc_word_one hx
  have hapos : 0 < |val x| := lt_of_lt_of_le (by norm_num) hlo
  unfold atanV
  split_ifs with h
  · have ha1 := hw1 h
    have hA0 : 0 < arcA (ExecFloat.Binary.toNatBits x) := by
      have : (0 : ℝ) < arcA (ExecFloat.Binary.toNatBits x) := by rw [hA]; positivity
      exact_mod_cast this
    have hAF : arcA (ExecFloat.Binary.toNatBits x) ≤ aF := by
      have : (arcA (ExecFloat.Binary.toNatBits x) : ℝ) ≤ 2 ^ 190 := by
        rw [hA]; exact mul_le_of_le_one_left (by positivity) ha1
      unfold aF; exact_mod_cast this
    have ht : (arcA (ExecFloat.Binary.toNatBits x) : ℝ) / (aF : ℕ) = |val x| := by
      rw [hA]; push_cast; field_simp
    have hθ := arc_theta_gen hD le_rfl (by unfold aF; norm_num) hA0 hAF ht hapos ha1
      (by rw [sub_self, abs_zero]; positivity)
    have h0 : 0 ≤ arctan |val x| := arctan_nonneg.2 hapos.le
    linarith only [hθ, h0]
  · have ha1 := hw2 h
    obtain ⟨-, hE68, -, hM, -, -⟩ := arc_word hx (le_trans (by norm_num) ha1.le)
    obtain ⟨hX, hX2, hY, hYX, ht⟩ := arc_word_big hE68 hM ha1 hhi
    have hi0 : 0 < |val x|⁻¹ := inv_pos.2 hapos
    have hi1 : |val x|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1.le
    have hθ := arc_theta_gen hD hX hX2 hY hYX ht hi0 hi1 (by rw [sub_self, abs_zero]; positivity)
    have e := arctan_inv_of_pos hapos
    have hP := abs_le.1 (arc_pi hD).1
    have hb0 : 0 ≤ arctan |val x|⁻¹ := arctan_nonneg.2 hi0.le
    have hb1 : arctan |val x|⁻¹ ≤ π / 4 := Mathri.Real.arctan_le_pi_div_four hi1
    have hθ' := abs_le.1 hθ
    set θ := arcTheta D (arcM (ExecFloat.Binary.toNatBits x) * 2 ^ 138)
      (2 ^ (1213 - arcE (ExecFloat.Binary.toNatBits x)))
    have hle : θ ≤ D.PI2 := by
      have : (θ : ℝ) ≤ D.PI2 := by nlinarith only [hθ'.2, hP.1, hb1, pi_gt_three]
      exact_mod_cast this
    rw [Nat.cast_sub hle, abs_le]
    have hφ : arctan |val x| = π / 2 - arctan |val x|⁻¹ := by rw [e]; ring
    rw [hφ]
    constructor <;> nlinarith only [hθ'.1, hθ'.2, hP.1, hP.2, hb0, hb1, pi_gt_three]

/-- **`atanpi`, accurate path** (axiom `Mathri.TMD.atanpi_tmd`): for `2^-60 ≤ |x| < 2^54`, the
program's precondition holds and the word `atanpiAcc D w` is that of `RN(arctan x/π)`. -/
theorem atanpiAcc_spec {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 54) :
    ArcPreAtanpi D (ExecFloat.Binary.toNatBits x) ∧
      Fin64 (ExecFloat.Binary.ofNatBits (atanpiAcc D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (atanpiAcc D (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (Real.arctan (val x) / π) := by
  obtain ⟨-, -, hsgn⟩ := arc_word60 hx hlo
  have hT := Mathri.TMD.atanpi_tmd x hx trivial
  have hφ0 := atan_lb60 hlo
  have hφ1 : arctan |val x| ≤ 8 / 5 := by
    have := arctan_lt_pi_div_two |val x|; linarith only [this, pi_lt_d2]
  have hg : Real.arctan (val x) / π = (if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) *
      (arctan |val x| / π) := by
    rw [arc_odd arctan_neg hsgn, mul_div_assoc]
  obtain ⟨hVlt, hNlo, fin, v⟩ :=
    pi_out_round (k := 119) (by norm_num) hφ0 hφ1 (atanpi_v_err hD hx hlo hhi) hg hT
  exact ⟨⟨hVlt, hNlo⟩, fin, v⟩

/-- **`atanpi_in`, accurate path** (axiom `Mathri.TMD.atanpi_in_tmd`): for `2^-60 ≤ |x| < 2^54`,
`|x| ≠ 1`, the program's precondition holds and the ends from the word `atanpiAccIn D w` enclose
`arctan x/π`. -/
theorem atanpiAccIn_spec {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 54) (h1 : |val x| ≠ 1) :
    ArcPreAtanpi D (ExecFloat.Binary.toNatBits x) ∧
      Fin64 (ExecFloat.Binary.ofNatBits (atanpiAccIn D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (atanpiAccIn D (ExecFloat.Binary.toNatBits x)))
          (BitVec.ofNat 64 (atanpiAccIn D (ExecFloat.Binary.toNatBits x)))).1
        (endsSF (ExecFloat.Binary.ofNatBits (atanpiAccIn D (ExecFloat.Binary.toNatBits x)))
          (BitVec.ofNat 64 (atanpiAccIn D (ExecFloat.Binary.toNatBits x)))).2
        (Real.arctan (val x) / π) := by
  obtain ⟨-, -, hsgn⟩ := arc_word60 hx hlo
  have h0 : val x ≠ 0 := fun e => by rw [e, abs_zero] at hlo; exact absurd hlo (by norm_num)
  have hT := Mathri.TMD.atanpi_in_tmd x hx h0 h1 (hhi.trans (by norm_num))
  have hφ0 := atan_lb60 hlo
  have hφ1 : arctan |val x| ≤ 8 / 5 := by
    have := arctan_lt_pi_div_two |val x|; linarith only [this, pi_lt_d2]
  have hg : Real.arctan (val x) / π = (if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) *
      (arctan |val x| / π) := by
    rw [arc_odd arctan_neg hsgn, mul_div_assoc]
  obtain ⟨hVlt, hNlo, fin, he⟩ :=
    pi_out_trunc (k := 118) (by norm_num) hφ0 hφ1 (atanpi_v_err hD hx hlo hhi) hg hT
  exact ⟨⟨hVlt, hNlo⟩, fin, he⟩

end Mathri.Atanpi
