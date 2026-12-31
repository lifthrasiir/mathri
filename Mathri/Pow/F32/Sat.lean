/-
The binary32 neighbours of a binary64 `E > 0` (`Mathri.F32.cutEnds`) cut to `[2^-149, largest finite]` where they
leave the range: the lower one to at most the largest finite number, the upper one to at least `2^-149`
(`cutSat`). So they enclose an overflow and an underflow too, with no test of the range (`cutSat_spec`).
-/
module

public import Mathri.F32.Cut
import Mathri.Pow.F32.IN.Ends
import Mathri.Pow.F32.Shell
import Mathri.F32.EFT
import Mathri.F32.EndsX
import Mathri.F32.Bits
import Mathri.F32.Ovf
import Mathri.F32.RoundNear
import Mathri.F64.ModeRound
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pow.F32

open Mathri.F64 Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The largest finite binary32. -/
abbrev fMax : Binary32 := ExecFloat.Binary.ofNatBits 0x7f7fffff
/-- `2^-149`. -/
abbrev fMin : Binary32 := ExecFloat.Binary.ofNatBits 1

/-- The two ends, the lower one at most the largest finite number, the upper one at least `2^-149`. -/
def cutSat (E : Binary64) : Binary32 × Binary32 :=
  (if decide ((cutEnds E).1 < fMax) then (cutEnds E).1 else fMax,
    if decide ((cutEnds E).2 < fMin) then fMin else (cutEnds E).2)

private theorem max_spec : F32.Fin32 fMax ∧ F32.val fMax = 16777215 * 2 ^ (104 : ℤ) := by
  have := of_toRat32' (v := fMax) (q := 2 ^ 128 - 2 ^ 104) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem min_spec : F32.Fin32 fMin ∧ F32.val fMin = 2 ^ (-149 : ℤ) := by
  have := of_toRat32' (v := fMin) (q := 1 / 2 ^ 149) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem le_max {a : Binary32} (h : F32.Fin32 a) : F32.val a ≤ F32.val fMax := by
  rw [max_spec.2, ← F32.posMax_eq]; exact (le_abs_self _).trans (F32.abs_val_le_posMax h)

/-- Two neighbours in the range stay as they are. -/
private theorem sat_adj {E : Binary64} {R : ℝ} (H : Adj (cutEnds E).1 (cutEnds E).2 R) :
    EnclX (cutSat E).1 (cutSat E).2 R := by
  obtain ⟨fl, fh, M, J, hM, hJ, hl, hh, k1, k2⟩ := H
  unfold cutSat
  have a : decide ((cutEnds E).1 < fMax) = true :=
    decide_eq_true ((F32.lt_iff fl max_spec.1).2 ((k1.trans k2).trans_le (le_max fh)))
  have b : ¬ decide ((cutEnds E).2 < fMin) = true := by
    rw [decide_eq_true_iff, F32.lt_iff fh min_spec.1, min_spec.2, hh, not_lt]
    have p : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ J := zpow_le_zpow_right₀ (by norm_num) hJ
    have q : (0 : ℝ) ≤ M := by exact_mod_cast (by omega : 0 ≤ M)
    have r := mul_nonneg q (F64.two_zpow_pos J).le
    linarith only [p, r]
  rw [ite_eq_left a, ite_eq_right b]
  exact F32.adj fl fh hM hl hh k1 k2

private theorem inf_ends {a b : Binary32} {R : ℝ} (ha : ¬ decide (a < fMax) = true)
    (hb : b = ExecFloat.Binary.ofNatBits 0x7f800000) (hR : F32.val fMax < R) :
    EnclX (if decide (a < fMax) then a else fMax) (if decide (b < fMin) then fMin else b) R := by
  rw [ite_eq_right ha, hb, ite_eq_right (by decide +kernel)]
  exact enclX_step (L := 0x7f7fffff) (by norm_num) hR (.inl (by norm_num))

/-- A tiny binary64 rounds to `+0`. -/
private theorem rnd_tiny {e : Binary64} (fe : Fin64 e) (e0 : 0 < val e) (s : val e < 1 / 2 ^ 150) :
    rndF e = ExecFloat.Binary.ofNatBits 0 := by
  obtain ⟨fz, vz⟩ := rnd_spec fe (by
    rw [abs_of_pos e0]; exact s.le.trans (le_trans (by norm_num) (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (0 : ℤ) ≤ 127))))
  have z : Model.roundAt F32.fmt (val e) = 0 := by
    have := F32.roundAt_eq_of_near (z := val e) (N := 0) (K := -149) (F32.roundAt_mul_of_le _ le_rfl)
      (by rw [Int.cast_zero, zero_mul]; exact F32.onGrid_zero)
      (by rw [Int.cast_zero, zero_mul, sub_zero, abs_of_pos e0]; refine s.trans_le ?_; norm_num)
    rw [this]; norm_num
  rw [z] at vz
  have sg : F32.signBit (rndF e) = false := signBit_rndM _ fe e0
  have w := F32.val_word_sign (rndF e) fz
  have m0 : ExecFloat.Binary.toNatBits (rndF e) % 2 ^ 31 = 0 := by
    by_contra c; exact w.2.2.1 c vz
  have lt := of_decide_eq_false sg
  rw [← ExecFloat.Binary.ofNatBits_toNatBits (rndF e)]
  exact congrArg _ (by omega)

/-- The ends of an underflow. -/
theorem cutSat_low {E : Binary64} (fE : Fin64 E) (h1 : (2 : ℝ) ^ (-200 : ℤ) ≤ val E) (h : val E ≤ 1 / 2 ^ 151)
    (hg : CutOK E) : cutSat E = (ExecFloat.Binary.ofNatBits 0, fMin) := by
  obtain ⟨l, u, A, c, m, e, g1, g2, v1, v2, hA1, hA2, hE, m1, m2⟩ := cut_vals fE h1 (h.trans (by norm_num)) hg
  have hU := F64.two_zpow_pos c
  have A1 : (2 : ℝ) ^ 23 ≤ A := by exact_mod_cast hA1
  have p1 := mul_le_mul_of_nonneg_right A1 hU.le
  have p3 := mul_le_mul_of_nonneg_right m1 hU.le
  have l0 : 0 < val l := by rw [v1]; linarith only [p1, hU]
  have up : val u < 1 / 2 ^ 150 := by
    rw [v2]
    rw [hE] at h
    have : (1 : ℝ) / 2 ^ 151 + 1 / 2 ^ 151 = 1 / 2 ^ 150 := by norm_num
    linarith only [h, p1, p3, hU, this]
  have lu : val l < val u := by rw [v1, v2]; linarith only [hU]
  unfold cutSat
  rw [e, rnd_tiny g1 l0 (lu.trans up), rnd_tiny g2 (l0.trans lu) up]
  decide +kernel

/-- The ends of an overflow. -/
theorem cutSat_high {E : Binary64} (fE : Fin64 E) (h : 13 / 10 * (2 : ℝ) ^ (128 : ℤ) ≤ val E)
    (h2 : val E ≤ 2 ^ (200 : ℤ)) (hg : CutOK E) : cutSat E = (fMax, ExecFloat.Binary.ofNatBits 0x7f800000) := by
  obtain ⟨l, u, A, c, m, e, g1, g2, v1, v2, hA1, hA2, hE, m1, m2⟩ := cut_vals fE
    (le_trans (by norm_num) h) h2 hg
  have hU := F64.two_zpow_pos c
  have A1 : (2 : ℝ) ^ 23 ≤ A := by exact_mod_cast hA1
  have p1 := mul_le_mul_of_nonneg_right A1 hU.le
  have p2 := mul_le_mul_of_nonneg_right m2 hU.le
  have hl : (2 : ℝ) ^ (128 : ℤ) ≤ val l := by
    rw [v1]
    rw [hE] at h
    have := F64.two_zpow_pos 128
    generalize (2 : ℝ) ^ (128 : ℤ) = B at *
    linarith only [h, p1, p2, hU, this]
  have lu : val l < val u := by rw [v1, v2]; linarith only [hU]
  unfold cutSat
  rw [e, rnd_inf g1 (le_trans (by norm_num) hl), rnd_inf g2 (le_trans (by norm_num) (hl.trans lu.le))]
  decide +kernel

/-- **The ends** of a real next to `E`, in the range or above it. -/
theorem cutSat_spec {E : Binary64} (fE : Fin64 E) (h : (2 : ℝ) ^ (-126 : ℤ) ≤ val E)
    (h2 : val E ≤ 2 ^ (200 : ℤ)) {R : ℝ} (hR : |val E - R| ≤ 1 / 2 ^ 38 * val E) (hg : CutOK E) : EnclX (cutSat E).1 (cutSat E).2 R := by
  obtain ⟨l, u, A, c, m, e, g1, g2, v1, v2, hA1, hA2, hE, m1, m2⟩ := cut_vals fE
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h) h2 hg
  have hU := F64.two_zpow_pos c
  have A1 : (2 : ℝ) ^ 23 ≤ A := by exact_mod_cast hA1
  have A2 : (A : ℝ) + 1 ≤ 2 ^ 24 := by exact_mod_cast hA2
  obtain ⟨b1, b2⟩ := between hU hE A2 m1 m2 hR
  have p1 := mul_le_mul_of_nonneg_right A1 hU.le
  have p2 := mul_le_mul_of_nonneg_right A2 hU.le
  have p3 := mul_le_mul_of_nonneg_right m1 hU.le
  by_cases top : ((A : ℝ) + 1) * 2 ^ c ≤ (Model.posMaxFinite F32.fmt).toReal
  · refine sat_adj ?_
    rw [e]
    exact pair g1 g2 v1 v2 hA1 hA2 (exp_ge hA2 hE m2 h) hE top m1 m2 hR
  · rw [F32.posMax_eq, not_le] at top
    have hc : 104 ≤ c := by
      by_contra hc
      have : (2 : ℝ) ^ c ≤ 2 ^ (103 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have e4 : (2 : ℝ) ^ (104 : ℤ) = 2 * 2 ^ (103 : ℤ) := by norm_num
      rw [e4] at top
      have := F64.two_zpow_pos 103
      linarith only [p2, top, this, ‹(2 : ℝ) ^ c ≤ 2 ^ (103 : ℤ)›]
    have big : (2 : ℝ) ^ (128 : ℤ) = 2 ^ 24 * 2 ^ (104 : ℤ) := by norm_num
    have B := F64.two_zpow_pos 104
    have hu : (2 : ℝ) ^ (128 : ℤ) ≤ val u := by
      rw [v2, big]
      rcases hc.eq_or_lt with q | q
      · rw [← q] at top ⊢
        have : (16777215 : ℝ) < A + 1 := lt_of_mul_lt_mul_right top B.le
        have : 16777215 < A + 1 := by exact_mod_cast this
        have : (2 : ℝ) ^ 24 ≤ A + 1 := by exact_mod_cast (by omega : 2 ^ 24 ≤ A + 1)
        exact mul_le_mul_of_nonneg_right this B.le
      · have : (2 : ℝ) ^ (105 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have e5 : (2 : ℝ) ^ (105 : ℤ) = 2 * 2 ^ (104 : ℤ) := by norm_num
        rw [e5] at this
        linarith only [p1, this, hU]
    have iu : rndF u = ExecFloat.Binary.ofNatBits 0x7f800000 := rnd_inf g2 (le_trans (by norm_num) hu)
    unfold cutSat
    rw [e]
    rcases hc.eq_or_lt with q | q
    · -- the last binade: `l` is the largest finite number
      rw [v2, ← q, big] at hu
      rw [← q] at v1 b1
      have a24 : (2 : ℝ) ^ 24 ≤ A + 1 := le_of_mul_le_mul_right hu B
      have ea : (A : ℝ) = 16777215 := by linarith only [a24, A2]
      rw [ea] at v1 b1
      have := (rnd_spec_max g1 (by rw [v1, F32.posMax_eq, abs_of_nonneg (by positivity)]))
      have gr := F32.onGrid_val max_spec.1
      rw [v1, ← max_spec.2, F32.roundAt_of_onGrid gr] at this
      refine inf_ends ?_ iu (by rw [max_spec.2]; exact b1)
      rw [decide_eq_true_iff, F32.lt_iff this.1 max_spec.1, this.2]
      exact lt_irrefl _
    · have : (2 : ℝ) ^ (105 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have e5 : (2 : ℝ) ^ (105 : ℤ) = 2 * 2 ^ (104 : ℤ) := by norm_num
      rw [e5] at this
      have hl : (2 : ℝ) ^ (128 : ℤ) ≤ val l := by rw [v1, big]; linarith only [p1, this]
      have il : rndF l = ExecFloat.Binary.ofNatBits 0x7f800000 := rnd_inf g1 (le_trans (by norm_num) hl)
      refine inf_ends (il ▸ (by decide +kernel :
        ¬ decide ((ExecFloat.Binary.ofNatBits 0x7f800000 : Binary32) < fMax) = true)) iu ?_
      rw [← v1] at b1
      rw [max_spec.2]
      refine lt_of_lt_of_le ?_ (hl.trans b1.le)
      rw [big]; exact mul_lt_mul_of_pos_right (by norm_num) B
end Mathri.Pow.F32
