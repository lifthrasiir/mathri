/-
The last operation of `Mathri.Atan.ArcRow.ker` and the bounds of `κ·arcsin a` on a cell
(`lastOK_spec`, `asin_bounds`).
-/
module

public import Mathri.Atan.F32.CR.ArcRow.Approx
public import Mathri.IR.SL.Exact
import Mathlib.Analysis.Real.Pi.Bounds
import Mathri.IR.SL.Sound
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Atan.ArcRow

open Mathri.IR Mathri.F64 FloatLib.Floats _root_.Real

set_option exponentiation.threshold 2000

/-- **The last operation** in any mode: `c + u·p`, rounded, is within `2^-M` of `F` relatively, when `c + ũ·p̃` is
within `ec` of `F`. -/
theorem lastOK_spec (m0 : Mode) {M : ℕ} {U P : SL.AV} {ec m l : ℕ} (h : lastOK M U P ec m l = true) {ρ : ℝ}
    (hρ : cfg.Ok ρ) {u p c : Binary64} {ut pt F : ℝ} (hu : U.Good ρ u ut) (hp : P.Good ρ p pt)
    (hc : Fin64 c) (he : |val c + ut * pt - F| * SL.S ≤ ec * ρ ^ U.p)
    (hm : |F| * SL.S ≤ m * ρ ^ U.p) (hl : l * ρ ^ U.p ≤ |F| * SL.S) :
    Fin64 (ExecFloat.Binary.fma u p c m0) ∧
      |val (ExecFloat.Binary.fma u p c m0) - F| ≤ 1 / 2 ^ M * |F| := by
  unfold lastOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hp0, h⟩ := h
  split at h
  case h_2 => exact absurd h (by simp)
  rename_i r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hS := SL.S_pos
  have hrp := pow_nonneg hρ.nonneg U.p
  have hup := SL.mulX_holds hρ hu.2 hp.2
  have hpp : (U.mulX P).p = U.p := by unfold SL.AV.mulX; simp only [hp0, Nat.add_zero]
  have hz : ({ m, l, e := (U.mulX P).e + ec, p := U.p, g := 1074 } : SL.AV).Holds ρ
      (val u * val p + val c) F := by
    refine ⟨hm, hl, ?_, fun hg => absurd hg (by norm_num)⟩
    have e1 := hup.e
    rw [hpp] at e1
    have tri : |val u * val p + val c - F| ≤ |val u * val p - ut * pt| + |val c + ut * pt - F| := by
      have := abs_add_le (val u * val p - ut * pt) (val c + ut * pt - F)
      rwa [show val u * val p - ut * pt + (val c + ut * pt - F) = val u * val p + val c - F by ring] at this
    have := mul_le_mul_of_nonneg_right tri hS.le
    push_cast
    linarith only [this, e1, he]
  obtain ⟨hz1, hh, hrp', -, hrl, -⟩ := SL.rndM_holds m0 hρ hz hr
  obtain ⟨hfin, hval⟩ := fmaM_val m0 hu.1 hp.1 hc
    (hz1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  refine ⟨hfin, ?_⟩
  rw [hval]
  have e2 := hh.e
  have hrp'' : r.p = U.p := hrp'
  rw [hrp''] at e2
  have hrl' : r.l = l := hrl
  have h3 : (r.e : ℝ) * 2 ^ M ≤ l := by rw [← hrl']; exact_mod_cast h2
  have hM : (0 : ℝ) < 2 ^ M := by positivity
  have h4 : |Formats.BinaryInterchange.Model.roundAt fmt (val u * val p + val c) m0 - F| * SL.S * 2 ^ M ≤
      |F| * SL.S := by
    calc _ ≤ r.e * ρ ^ U.p * 2 ^ M := mul_le_mul_of_nonneg_right e2 hM.le
      _ = r.e * 2 ^ M * ρ ^ U.p := by ring
      _ ≤ l * ρ ^ U.p := mul_le_mul_of_nonneg_right h3 hrp
      _ ≤ _ := hl
  rw [one_div_mul_eq_div, le_div_iff₀ hM]
  refine le_of_mul_le_mul_right ?_ hS
  linarith only [h4]

/-- The arcsine is between its tangent at `c` and a steeper line. -/
private theorem asin_line {a c v : ℝ} (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) (hv : 0 ≤ v)
    (hb : ∀ t, t ≤ max a c → 0 ≤ t → 1 ≤ v ^ 2 * (1 - t ^ 2)) :
    |arcsin a - arcsin c| ≤ v * |a - c| := by
  have hd : ∀ t ∈ Set.uIcc c a, 0 ≤ t ∧ 1 ≤ v ^ 2 * (1 - t ^ 2) := fun t ht => by
    rcases Set.mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hc0.trans h1, hb t (h2.trans (le_max_left _ _)) (hc0.trans h1)⟩
    · exact ⟨ha0.trans h1, hb t (h2.trans (le_max_right _ _)) (ha0.trans h1)⟩
  have h := (convex_uIcc c a).norm_image_sub_le_of_norm_hasDerivWithin_le (C := v) (f := arcsin)
    (f' := fun t => 1 / √(1 - t ^ 2))
    (fun t ht => by
      obtain ⟨h0, h1⟩ := hd t ht
      have h2 : 0 < 1 - t ^ 2 := by
        by_contra hc
        have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg v) (not_lt.1 hc)
        linarith only [this, h1]
      exact (Real.hasDerivAt_arcsin (by linarith only [h0]) (by
        rintro rfl; norm_num at h2)).hasDerivWithinAt)
    (fun t ht => by
      obtain ⟨h0, h1⟩ := hd t ht
      have h2 : 0 < 1 - t ^ 2 := by
        by_contra hc
        have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg v) (not_lt.1 hc)
        linarith only [this, h1]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (Real.sqrt_pos.2 h2)]
      have h3 := Real.one_le_sqrt.2 h1
      rwa [Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv] at h3)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at h

private theorem slope {A v : ℕ} (h : slopeOK A v = true) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ A / 2048) :
    1 ≤ ((v : ℝ) / 2 ^ 60) ^ 2 * (1 - t ^ 2) := by
  simp only [slopeOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h3⟩ := h
  have h4 : (2 : ℝ) ^ 120 * (2048 * 2048) ≤ v * v * (2048 * 2048 - A * A) := by
    have hA : A * A ≤ 2048 * 2048 := Nat.mul_le_mul h2.le h2.le
    have := (Nat.cast_le (α := ℝ)).2 h3
    rw [Nat.cast_mul, Nat.cast_mul (v * v), Nat.cast_sub hA] at this
    push_cast at this; norm_num at this ⊢; linarith only [this]
  have h5 : t ^ 2 ≤ (A / 2048) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h6 : (1 : ℝ) ≤ ((v : ℝ) / 2 ^ 60) ^ 2 * (1 - (A / 2048) ^ 2) := by
    have e : ((v : ℝ) / 2 ^ 60) ^ 2 * (1 - (A / 2048) ^ 2) =
        v * v * (2048 * 2048 - A * A) / (2 ^ 120 * (2048 * 2048)) := by
      rw [show (2 : ℝ) ^ 120 = 2 ^ 60 * 2 ^ 60 by rw [← pow_add]]; field_simp
    rw [e, le_div_iff₀ (by positivity), one_mul]; exact h4
  exact h6.trans (mul_le_mul_of_nonneg_left (by linarith only [h5]) (sq_nonneg _))

/-- **The bounds of `κ·arcsin a` on the cell.** -/
theorem asin_bounds {φ : Fam} {H C θ v v2 : ℕ} (hHC : H ≤ C) (hvC : slopeOK C v = true)
    (hA : ArcCell.anchorOK (((C : ℤ) : ℚ) / 2048) (θ / 2 ^ 110) ((θ + 1) / 2 ^ 110) 40 = true) {κ : ℝ}
    (hκ : |κ * 2 ^ 256 - φ.k0| ≤ (φ.ek : ℝ)) (h0 : 0 ≤ κ) {x : ℝ} (hx : |x| ≤ 1) :
    let F := κ * arcsin ((C + H * x) / 2048) * 2 ^ 256
    (asinLo φ H θ v : ℝ) ≤ F ∧ (slopeOK (C + H) v2 = true → F ≤ asinHi φ H θ v2) := by
  intro F
  obtain ⟨A1, A2⟩ := ArcCell.asin_anchor hA
  push_cast at A1 A2
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hHC' : (H : ℝ) ≤ C := by exact_mod_cast hHC
  have m1 := mul_le_mul_of_nonneg_left x1 hH0
  have m2 := mul_le_mul_of_nonneg_left x2 hH0
  set a : ℝ := (C + H * x) / 2048 with ha
  set c : ℝ := C / 2048 with hc
  have ha0 : 0 ≤ a := div_nonneg (by linarith only [m1, hHC']) (by norm_num)
  have hc0 : 0 ≤ c := by positivity
  have hac : |a - c| ≤ H / 2048 := by
    rw [ha, hc, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2048),
      div_le_div_iff_of_pos_right (by norm_num), abs_le]
    constructor <;> linarith only [m1, m2]
  have hZ0 : 0 ≤ arcsin a := Real.arcsin_nonneg.2 ha0
  have hZ2 : arcsin a ≤ 2 := by
    have := Real.arcsin_le_pi_div_two a; have := Real.pi_le_four; linarith
  have hek : (0 : ℝ) ≤ φ.ek := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ φ.k0 := Nat.cast_nonneg _
  have hF : |F - φ.k0 * arcsin a| ≤ 2 * φ.ek := by
    rw [show F - φ.k0 * arcsin a = (κ * 2 ^ 256 - φ.k0) * arcsin a by simp only [F]; ring, abs_mul,
      abs_of_nonneg hZ0, mul_comm 2]
    exact mul_le_mul hκ hZ2 hZ0 hek
  obtain ⟨F1, F2⟩ := abs_le.1 hF
  have fl : ∀ n d : ℕ, 0 < d → ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d ∧ (n : ℝ) / d ≤ (n / d : ℕ) + 1 := fun n d hd => by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    refine ⟨Nat.cast_div_le, ?_⟩
    rw [div_le_iff₀ hd']; exact_mod_cast SL.le_div n hd
  have lin : ∀ w : ℕ, (φ.k0 : ℝ) * ((w : ℝ) / 2 ^ 60 * (H / 2048)) = ((H * w * φ.k0 : ℕ) : ℝ) / ((2048 * 2 ^ 60 : ℕ) : ℝ) :=
    fun w => by push_cast; field_simp; ring
  constructor
  · have hz : (θ : ℝ) / 2 ^ 110 - v / 2 ^ 60 * (H / 2048) ≤ arcsin a := by
      rcases le_total a c with h | h
      · have hl := asin_line ha0 hc0 (by positivity : (0 : ℝ) ≤ v / 2 ^ 60) (fun t ht ht0 =>
          slope hvC ht0 (by rwa [max_eq_right h] at ht))
        have := mul_le_mul_of_nonneg_left hac (by positivity : (0 : ℝ) ≤ v / 2 ^ 60)
        have := (abs_le.1 hl).1
        linarith
      · have := Real.monotone_arcsin h
        have : (0 : ℝ) ≤ v / 2 ^ 60 * (H / 2048) := by positivity
        linarith
    have h1 := mul_le_mul_of_nonneg_left hz hk0
    rw [mul_sub, lin] at h1
    obtain ⟨g1, -⟩ := fl (φ.k0 * θ) (2 ^ 110) (by positivity)
    obtain ⟨-, g2⟩ := fl (H * v * φ.k0) (2048 * 2 ^ 60) (by positivity)
    have g1' : ((φ.k0 * θ / 2 ^ 110 : ℕ) : ℝ) ≤ φ.k0 * (θ / 2 ^ 110) := by
      refine g1.trans (le_of_eq ?_); push_cast; ring
    unfold asinLo
    by_cases ht : H * v * φ.k0 / (2048 * 2 ^ 60) + 2 + 4 * φ.ek ≤ φ.k0 * θ / 2 ^ 110
    · rw [Nat.cast_sub ht, Nat.cast_add, Nat.cast_add, Nat.cast_mul 4, Nat.cast_ofNat, Nat.cast_ofNat]
      linarith only [h1, g1', g2, F1, hek]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
      exact mul_nonneg (mul_nonneg h0 hZ0) (by positivity)
  · intro hv2
    have hz : arcsin a ≤ (θ + 1) / 2 ^ 110 + v2 / 2 ^ 60 * (H / 2048) := by
      have hl := asin_line ha0 hc0 (by positivity : (0 : ℝ) ≤ v2 / 2 ^ 60) (fun t ht ht0 =>
        slope hv2 ht0 (ht.trans (max_le (by
          rw [ha]; push_cast; exact div_le_div_of_nonneg_right (by linarith only [m2]) (by norm_num)) (by
          rw [hc]; push_cast; exact div_le_div_of_nonneg_right (by linarith only [hH0]) (by norm_num)))))
      have := mul_le_mul_of_nonneg_left hac (by positivity : (0 : ℝ) ≤ v2 / 2 ^ 60)
      have := (abs_le.1 hl).2
      linarith
    have h1 := mul_le_mul_of_nonneg_left hz hk0
    rw [mul_add, lin] at h1
    obtain ⟨-, g1⟩ := fl (φ.k0 * (θ + 1)) (2 ^ 110) (by positivity)
    obtain ⟨-, g2⟩ := fl (H * v2 * φ.k0) (2048 * 2 ^ 60) (by positivity)
    have g1' : (φ.k0 : ℝ) * ((θ + 1) / 2 ^ 110) ≤ ((φ.k0 * (θ + 1) / 2 ^ 110 : ℕ) : ℝ) + 1 := by
      refine le_trans (le_of_eq ?_) g1; push_cast; ring
    unfold asinHi
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul 4, Nat.cast_ofNat, Nat.cast_ofNat]
    linarith only [h1, g1', g2, F2, hek]

end Mathri.Atan.ArcRow
