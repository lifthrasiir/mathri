/-
The interval output of the accurate path of `compoundnf`, arm by arm: `Mathri.Compoundn.cmAccA`
and `cmAccB` with `cmOutIn` in place of `cmOut` (`cmAccA_in`, `cmAccB_in`), from `CmNear` of
`(1 + x)^n` (`cm_near`): the axiom `Mathri.TMD.compoundnf_in_tmd` where it applies, and in closed
form near `1` (`|n·log(1 + x)| < 2^-26` with `|x| ≥ 2^-89` puts `(1 + x)^n` between `1 ± 2^-25`, at
least `2^-91` from `1`).

The word programs of the accurate path compute both outputs at once (`cmFromT2`): `cmFromT` below
bit 32 for `compoundnf_cr`, `cmFromTIn` above for `compoundnf_in`.
-/
module

public import Mathri.Compoundn.F32.CR.Acc
public import Mathri.Compoundn.F32.CR.AccOutIn
import Mathri.Compoundn.F32.IN.TMD
import Mathri.Pow.F32.CR.Far
import Mathri.Pow.F32.Kernel
import Mathri.Pow.F64.CR.AccLog
import Mathri.Pow.F64.CR.AccT

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow

set_option exponentiation.threshold 400

/-- The interval word from `Toff`. -/
def cmFromTIn (D : PAccData) (Toff : ℕ) : ℕ := cmOutIn (paExp D Toff) (Toff / 2 ^ 256)

/-- Both words from `Toff`. -/
def cmFromT2 (D : PAccData) (Toff : ℕ) : ℕ := cmOut2 (paExp D Toff) (Toff / 2 ^ 256)

theorem cmFromT2_lo (D : PAccData) (Toff : ℕ) :
    BitVec.ofNat 32 (cmFromT2 D Toff) = BitVec.ofNat 32 (cmFromT D Toff) := cmOut2_lo _ _

theorem cmFromT2_hi (D : PAccData) (Toff : ℕ) : cmFromT2 D Toff / 2 ^ 32 = cmFromTIn D Toff :=
  cmOut2_hi _ _

/-! ## Near `1` -/

/-- `|log(1 + x)| ≥ 2^-90` for `|x| ≥ 2^-89`. -/
private theorem log_ge {x : ℝ} (hx1 : -1 < x) (h89 : 1 / 2 ^ 89 ≤ |x|) :
    1 / 2 ^ 90 ≤ |Real.log (1 + x)| := by
  have hp : 0 < 1 + x := by linarith only [hx1]
  have hl1 : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos hp; linarith only [this]
  have hl2 : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := Real.one_sub_inv_le_log_of_pos hp
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at h89
    have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [e, div_le_iff₀ hp] at hl2
    have hl0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith only [h0])
    rw [abs_of_nonneg hl0]
    by_contra hc
    rw [not_le] at hc
    have : Real.log (1 + x) * (1 + x) < 1 / 2 ^ 90 * (1 + x) := mul_lt_mul_of_pos_right hc hp
    nlinarith only [this, hl2, h89]
  · rw [abs_of_neg h0] at h89
    rw [abs_of_neg (by linarith only [hl1, h0])]
    linarith only [hl1, h89]

/-- `|exp a - 1| ≥ 2^-91` for `2^-90 ≤ |a| ≤ 2^-26`. -/
private theorem exp_far {a : ℝ} (h1 : 1 / 2 ^ 90 ≤ |a|) (h2 : |a| < 1 / 2 ^ 26) :
    1 / 2 ^ 91 ≤ |Real.exp a - 1| := by
  rcases le_or_gt 0 a with h0 | h0
  · rw [abs_of_nonneg h0] at h1
    have := Real.add_one_le_exp a
    rw [abs_of_nonneg (by linarith only [this, h0])]
    linarith only [this, h1]
  · rw [abs_of_neg h0] at h1 h2
    have hE := Real.exp_pos a
    have hF := Real.add_one_le_exp (-a)
    have hm : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp a * (-a + 1) ≤ 1 := by
      calc Real.exp a * (-a + 1) ≤ Real.exp a * Real.exp (-a) :=
            mul_le_mul_of_nonneg_left hF hE.le
        _ = 1 := hm
    have h4 : Real.exp a ≤ 1 := by
      have := Real.exp_le_exp.2 h0.le; rwa [Real.exp_zero] at this
    have h5 : 1 / 2 ≤ Real.exp a := by
      have := Real.add_one_le_exp a; linarith only [this, h2]
    rw [abs_of_nonpos (by linarith only [h4])]
    nlinarith only [h3, h5, h1]

/-- **`(1 + x)^n` has no binary32 within `2^-130` of it but itself**, for finite `x > -1` with
`|x| ≥ 2^-89`, `n ∉ {0, 1}` in the range of `int64_t`, and `2^-151 ≤ (1 + x)^n ≤ 2^128`. -/
theorem cm_near {x : Binary32} {n : ℤ} (hx : F32.Fin32 x) (hx1 : -1 < F32.val x)
    (h89 : 1 / 2 ^ 89 ≤ |F32.val x|) (hn1 : n ≠ 1) (hn00 : n ≠ 0) (hn0 : -2 ^ 63 ≤ n)
    (hn2 : n < 2 ^ 63) (hv1 : 1 / 2 ^ 151 ≤ (1 + F32.val x) ^ n)
    (hv2 : (1 + F32.val x) ^ n ≤ 2 ^ 128) : CmNear ((1 + F32.val x) ^ n) := by
  have hpos : 0 < 1 + F32.val x := by linarith only [hx1]
  have hx0 : F32.val x ≠ 0 := by
    intro h; rw [h, abs_zero] at h89; norm_num at h89
  intro z hz hd
  by_cases hs : |(n : ℝ) * Real.log (1 + F32.val x)| < 1 / 2 ^ 26
  · exfalso
    have hl := log_ge hx1 h89
    have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn00
    have ha : 1 / 2 ^ 90 ≤ |(n : ℝ) * Real.log (1 + F32.val x)| := by
      rw [abs_mul]; nlinarith only [hn', hl]
    have hf := exp_far ha hs
    rw [onePlus_zpow_eq_exp hpos] at hd
    generalize (n : ℝ) * Real.log (1 + F32.val x) = a at hs ha hf hd
    obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
    have hE : Real.exp a < 2 := by
      rcases le_or_gt 0 a with h0 | h0
      · linarith only [((cmFar_near_side hs1 hs2).1 (by
          rcases lt_or_eq_of_le h0 with h | h
          · exact h
          · rw [← h, abs_zero] at ha; norm_num at ha)).2]
      · linarith only [((cmFar_near_side hs1 hs2).2 h0).2]
    have hE0 := Real.exp_pos a
    have hd' := abs_le.1 hd
    have hb : Real.exp a / 2 ^ 130 < 1 / 2 ^ 129 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hE]
    have hz1 : F32.val z = 1 := by
      have e := F32.roundAt_of_onGrid (F32.onGrid_val hz)
      rw [← e]
      have hn := Real.add_one_le_exp a
      have hup : Real.exp a < 1 + 1 / 2 ^ 25 := by
        rcases le_or_gt a 0 with h0 | h0
        · have := Real.exp_le_exp.2 h0; rw [Real.exp_zero] at this; linarith only [this]
        · exact ((cmFar_near_side hs1 hs2).1 h0).2
      exact roundAt_one (by linarith only [hn, hs1, hd'.1, hb])
        (by linarith only [hup, hd'.2, hb])
    rw [hz1, abs_sub_comm] at hd
    linarith only [hd, hf, hb]
  · rcases Mathri.TMD.compoundnf_in_tmd x n hx hx1 hx0 hn0 hn2 hn1 (not_lt.1 hs) hv1 hv2 z hz with
      h | h
    · exact h
    · exact absurd hd (not_le.2 h)

/-! ## The arms -/

/-- `ie' ≤ 2176` and the interval word, from `Toff` within `3` units of `(2048 + t)·2^256`,
`t ≤ 128.9`, `2^t = (1 + x)^n`. -/
private theorem cmFromTIn_spec {D : PAccData} (hD : PAccOK D) {x : Binary32} (hx : F32.Fin32 x)
    (hx1 : -1 < F32.val x) (h89 : 1 / 2 ^ 89 ≤ |F32.val x|) {n : ℤ} (hn1 : n ≠ 1) (hn00 : n ≠ 0)
    (hn0 : -2 ^ 63 ≤ n) (hn2 : n < 2 ^ 63) {t : ℝ} (ht : (2 : ℝ) ^ t = (1 + F32.val x) ^ n)
    (ht2 : t ≤ 1289 / 10) {Toff : ℕ} (hT : |(Toff : ℝ) - (2048 + t) * 2 ^ 256| ≤ 3) :
    InN (cmFromTIn D Toff) ((1 + F32.val x) ^ n) := by
  obtain ⟨hR, hN⟩ := paAcc_near_t hD hT
  rw [ht] at hN
  have hie : Toff / 2 ^ 256 ≤ 2176 := by
    have h1 : (Toff : ℝ) < 2177 * 2 ^ 256 := by
      have := (abs_le.1 hT).2
      nlinarith only [this, ht2]
    have h2 : Toff < 2177 * 2 ^ 256 := by exact_mod_cast h1
    omega
  have hc : (0 : ℝ) < (2 : ℝ) ^ (((Toff / 2 ^ 256 : ℕ) : ℤ) - 2304) := zpow_pos (by norm_num) _
  have hv0 : 0 < (1 + F32.val x) ^ n := zpow_pos (by linarith only [hx1]) n
  exact cmOutIn_spec hR hie (lt_of_lt_of_le hN (mul_le_mul_of_nonneg_right (by norm_num) hc.le))
    hv0 (fun h1 h2 => cm_near hx hx1 h89 hn1 hn00 hn0 hn2 h1 h2.le)

/-- **Arm (a), interval**: for `X = 1 + x` a finite binary64 and `|x| ≥ 2^-89`, the word of the
ends of `(1 + x)^n`, given `-1100 ≤ n·log2(1 + x) ≤ 128.9`. -/
theorem cmAccA_in {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary32} (hx : F32.Fin32 x) (hx1 : -1 < F32.val x) (h89 : 1 / 2 ^ 89 ≤ |F32.val x|)
    {X : Binary64} (hX : Fin64 X) (hXv : val X = 1 + F32.val x) {n : ℤ} (hn1 : n ≠ 1)
    (hn00 : n ≠ 0) (hn0 : -2 ^ 63 ≤ n) (hn2 : n < 2 ^ 63)
    (ht1 : -1100 ≤ n * Real.logb 2 (1 + F32.val x))
    (ht2 : n * Real.logb 2 (1 + F32.val x) ≤ 1289 / 10) :
    InN (cmFromTIn D (paT D (l64AccW X) n.natAbs (cmEN (decide (n < 0))))) ((1 + F32.val x) ^ n) := by
  have hpos : 0 < val X := by rw [hXv]; linarith only [hx1]
  obtain ⟨hbe, hyv, hy64⟩ := cmEN_spec hn0 hn2
  have hyL : |(n : ℝ) * Real.logb 2 (val X)| ≤ 1100 := by
    rw [hXv, abs_le]; constructor <;> linarith only [ht1, ht2]
  have hT := (paToff_err hbe hyv hy64 hyL (paLog_err hI hDL hD hRn hX hpos)).1
  rw [hXv] at hT
  refine cmFromTIn_spec hD hx hx1 h89 hn1 hn00 hn0 hn2 ?_ ht2 hT
  rw [← rpow_eq_two_rpow (by linarith only [hx1]), Real.rpow_intCast]

/-- **Arm (b), interval**: for `2^-89 ≤ |x| ≤ 2^-8` with `a = |x|·2^128` an integer, the word of
the ends of `(1 + x)^n`, given `-1100 ≤ n·log2(1 + x) ≤ 128.9`. -/
theorem cmAccB_in {D : PAccData} (hD : PAccOK D) {x : Binary32} (hx : F32.Fin32 x)
    (h89 : 1 / 2 ^ 89 ≤ |F32.val x|) (hx8 : |F32.val x| ≤ 1 / 256) {a : ℕ}
    (ha : (a : ℝ) = |F32.val x| * 2 ^ 128) {wneg : Bool} (hwneg : wneg = true ↔ F32.val x < 0)
    {n : ℤ} (hn1 : n ≠ 1) (hn00 : n ≠ 0) (hn0 : -2 ^ 63 ≤ n) (hn2 : n < 2 ^ 63)
    (ht1 : -1100 ≤ n * Real.logb 2 (1 + F32.val x))
    (ht2 : n * Real.logb 2 (1 + F32.val x) ≤ 1289 / 10) :
    InN (cmFromTIn D (paToff (if wneg then 0 else cmM D a wneg) (if wneg then cmM D a wneg else 0)
      n.natAbs (cmEN (decide (n < 0))))) ((1 + F32.val x) ^ n) := by
  have hx1 : -1 < F32.val x := by linarith only [(abs_le.1 hx8).1]
  have hyL : |(n : ℝ) * Real.logb 2 (1 + F32.val x)| ≤ 1100 := by
    rw [abs_le]; constructor <;> linarith only [ht1, ht2]
  obtain ⟨hT, -⟩ := cmB_toff hD hx8 ha hwneg hn0 hn2 hyL
  refine cmFromTIn_spec hD hx hx1 h89 hn1 hn00 hn0 hn2 ?_ ht2 hT
  rw [← rpow_eq_two_rpow (by linarith only [hx1]), Real.rpow_intCast]

end Mathri.Compoundn
