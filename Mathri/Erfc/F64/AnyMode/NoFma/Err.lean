/-
The values of the FMA-free binary64 `erfc_in` in the caller's mode (docs/erfc.md): the pair `(h, l)` of a row is
near `erfc`, in every mode (`Mathri.F64.NearDD`).
-/
module

public import Mathri.Erfc.F64.AnyMode.NoFma.Check
public import Mathri.Erf.F64.AnyMode.NoFma.Err
import Mathri.F64.Bits
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Erfc

open Mathri.Real Mathri.Erf Mathri.F64 Mathri.IR FloatLib.Floats
open FloatLib.Numerics (erf)

set_option exponentiation.threshold 2000

/-- A row on the reduced argument `z`, `zs = σ·z`: the pair is near `v = 1 + σ·erf (j/16 + z)`. -/
theorem nfcCell_near (f : Bool) (m : Mode) {σ : ℚ} {ws : List ℕ} {wc j : ℕ} {C : RowC} {k : Binary64}
    (hK : isFinW wc = true → 1 ≤ dq wc → dq wc ≤ 7 / 6 → KNear wc k) (hσ : σ = 1 ∨ σ = -1)
    (hp : polyOK j ws C = true) (h : nfcRowOK f σ ws wc C.s0 C.eP = true) {z zs : Binary64} (fz : Fin64 z)
    (hz : |val z| ≤ 1 / 32) (hg : ∃ k : ℤ, val z * 2 ^ 112 = k) (fzs : Fin64 zs) (hzs : val zs = σ * val z)
    {v : ℝ} (hv : v = 1 + σ * erf (j / 16 + val z)) (hv4 : |v| ≤ 4) :
    ∃ e B, B ≤ 1 / 2 ^ 55 ∧ NearDD k (rowKerM f m ws z zs).1 (rowKerM f m ws z zs).2 v e B := by
  unfold nfcRowOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl, f10⟩, f11⟩, fc⟩, c1⟩, c2⟩, hB⟩, hW⟩, hk⟩ := h
  split at hk
  · exact absurd hk Bool.false_ne_true
  rename_i Er Lm hkb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨hlo, hE⟩, hL⟩ := hk
  have hfin : rowFin ws = true := by
    simp only [polyOK, Bool.and_eq_true] at hp; exact hp.1.1.1
  have hσr : (σ : ℝ) = 1 ∨ (σ : ℝ) = -1 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσa : |(σ : ℝ)| = 1 := by rcases hσr with h | h <;> rw [h] <;> norm_num
  have hzsa : |val zs| ≤ 1 / 32 := by rw [hzs, abs_mul, hσa, one_mul]; exact hz
  have hgs : ∃ k : ℤ, val zs * 2 ^ 112 = k := by
    obtain ⟨k, hk⟩ := hg
    rcases hσr with h | h
    · exact ⟨k, by rw [hzs, h, one_mul]; exact hk⟩
    · exact ⟨-k, by rw [hzs, h]; push_cast; rw [← hk]; ring⟩
  obtain ⟨fs, fl, k1, k2⟩ := kerM_close f m rowCfg_ok hl hkb (rowZ_good fz hz hg) (rowZ_good fzs hzsa hgs)
  rw [pow_zero, mul_one] at k1 k2
  rw [hzs, rowP_eq hfin, wv_dq f10, wv_dq f11] at k1
  have hq := polyOK_spec hp hz
  have hpa := abs_pv_le (r := 1 / 32) (s := val z) (by push_cast; exact hz) (rowPoly ws)
  set P := pv (rowPoly ws) (val z)
  set s0 := (C.s0 : ℝ)
  set e := erf (j / 16 + val z)
  set H := (dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0)
  have hPσ : |(σ : ℝ) * P - σ * (e - s0)| ≤ C.eP := by
    rw [← mul_sub, abs_mul, hσa, one_mul]; exact hq
  set lo : ℚ := |1 + σ * C.s0| - pabs (rowPoly ws) (1 / 32) - C.eP with hlodef
  have elo : (lo : ℝ) = |1 + (σ : ℝ) * s0| - pabs (rowPoly ws) (1 / 32) - C.eP := by
    rw [hlodef]; push_cast; rfl
  have hlo' : (1 : ℝ) / 2 ^ 20 ≤ lo := by
    have := (Rat.cast_le (K := ℝ)).2 hlo; push_cast at this ⊢; exact this
  have hlv : (lo : ℝ) ≤ |v| := by
    have e1 : 1 + (σ : ℝ) * s0 = v + (σ * P - σ * (e - s0)) - σ * P := by rw [hv]; ring
    have h1 := (abs_sub (v + (σ * P - σ * (e - s0))) (σ * P)).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [← e1, abs_mul, hσa, one_mul] at h1
    linarith only [h1, hPσ, hpa, elo]
  have hE' : (Er : ℝ) / 2 ^ 256 + |H - (1 + σ * s0)| + C.eP ≤ nfB wc * lo := by
    have := (Rat.cast_le (K := ℝ)).2 hE; push_cast at this ⊢; exact this
  have hL' : (Lm : ℝ) / 2 ^ 256 ≤ lo / 4000 := by
    have := (Rat.cast_le (K := ℝ)).2 hL; push_cast at this ⊢; exact this
  have hB' : (0 : ℝ) ≤ nfB wc := by exact_mod_cast hB
  refine ⟨_, _, nfB_le hW c1, nearK (hK fc c1 c2) c1 hB hW fs fl ?_ ?_ ?_ ?_⟩
  · have e1 : ∀ a b : ℝ, a + b - v = (a + b - (H + σ * P)) + (H - (1 + σ * s0)) +
        (σ * P - σ * (e - s0)) := fun a b => by rw [hv]; ring
    rw [e1]
    have t := (abs_add_le _ _).trans (add_le_add (abs_add_le
      (val (rowKerM f m ws z zs).1 + val (rowKerM f m ws z zs).2 - (H + σ * P)) (H - (1 + σ * s0))) hPσ)
    have t3 := mul_le_mul_of_nonneg_left hlv hB'
    linarith only [t, t3, k1, hE']
  · linarith only [k2, hL', hlv]
  · refine le_trans ?_ hlv
    refine le_trans ?_ hlo'
    rw [show (1 : ℝ) / 2 ^ 20 = 2 ^ (-20 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · exact hv4.trans (le_trans (show (4 : ℝ) ≤ 2 ^ (2 : ℤ) by norm_num)
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

end Mathri.Erfc
