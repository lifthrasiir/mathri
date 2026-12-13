/-
What the direct checks of `Mathri.Atan.F32.CR.AcosCell` say about real numbers.

* `ccellOK_sound`: `arccos x` lies strictly between the cell's midpoints.
* `hard_ccell`: a hard case rounds to its listed word.
-/
module

public import Mathri.Atan.F32.CR.AcosCell
public import Mathri.Atan.F32.CR.TMDCell
import Mathri.F32.TrigEncReal
import Mathri.Log.F32.CR.TMDCell

@[expose] public section

namespace Mathri.Atan.F32.CR

open _root_.Real Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log.F32.CR (wordQ cellLo cellHi cellWord cellQ wordOK round_cell)

/-- The claim of `Mathri.TMD.ArcTMD` for `arccos` at `v`. -/
def GoodC (v : ℝ) : Prop :=
  Model.roundAt fmt (arccos v - atanfB (arccos v)) = Model.roundAt fmt (arccos v + atanfB (arccos v))

/-- A passing `trigS`: `q.cLo ≤ 2^96·σ·cos θ ≤ q.cHi`, `σ = -1` when `neg`. -/
private theorem trigS_sound {neg : Bool} {n : ℕ} {q : Mathri.LaneGeo.RQ} (h : trigS neg n q = true) :
    (q.cLo : ℝ) ≤ 2 ^ 96 * ((if neg then -1 else 1) * cos ((n : ℝ) / 2 ^ 48)) ∧
      2 ^ 96 * ((if neg then -1 else 1) * cos ((n : ℝ) / 2 ^ 48)) ≤ q.cHi := by
  unfold trigS at h
  cases neg
  · obtain ⟨e1, e2, -, -⟩ := trigOK_sound h
    simp only [pow_zero, mul_one, div_one] at e1 e2
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact ⟨e1, e2⟩
  · obtain ⟨e1, e2, -, -⟩ := trigNOK_sound h
    simp only [pow_zero, mul_one, div_one] at e1 e2
    simp only [↓reduceIte, neg_mul, one_mul]; exact ⟨e1, e2⟩

private theorem cellLo_le_cellHi (Ng kk : ℕ) (hk : 1 ≤ kk) (hN : 2 ^ 23 ≤ Ng) : cellLo Ng kk ≤ cellHi Ng kk := by
  unfold cellLo cellHi
  split_ifs with h
  · rw [h]
    obtain ⟨j, hj⟩ : ∃ j, kk = j + 1 := ⟨kk - 1, by omega⟩
    rw [hj, Nat.add_sub_cancel, pow_succ 2 j]
    generalize 2 ^ j = a
    omega
  · exact Nat.mul_le_mul_right _ (by omega)

/-- `x < cos μl` and `cos μh < x` give `μl < arccos x < μh`, for `0 ≤ μl ≤ μh ≤ π`. -/
private theorem arccos_between {x μl μh : ℝ} (h0 : 0 ≤ μl) (hlh : μl ≤ μh) (hπ : μh ≤ π)
    (h1 : x < cos μl) (h2 : cos μh < x) : μl < arccos x ∧ arccos x < μh := by
  have c1 := neg_one_le_cos μh
  have c2 := cos_le_one μl
  constructor
  · have := arccos_lt_arccos (by linarith only [c1, h2]) h1 c2
    rwa [arccos_cos h0 (by linarith only [hlh, hπ])] at this
  · have := arccos_lt_arccos c1 h2 (by linarith only [h1, c2])
    rwa [arccos_cos (by linarith only [h0, hlh]) hπ] at this

/-- **A passing cell check**: `arccos x` lies strictly between the cell's midpoints. -/
private theorem ccellOK_sound {c : CCell} {sg : Bool} {xn xd : ℕ} (h : ccellOK c sg xn xd = true) :
    (cellLo c.Ng c.kk : ℝ) / 2 ^ 48 < arccos ((if sg then -1 else 1) * ((xn : ℝ) / xd)) ∧
      arccos ((if sg then -1 else 1) * ((xn : ℝ) / xd)) < (cellHi c.Ng c.kk : ℝ) / 2 ^ 48 := by
  unfold ccellOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hN1, -⟩, hk1⟩, -⟩, hxd⟩, hh⟩, ht1⟩, ht2⟩, hc⟩ := h
  obtain ⟨l1, l2⟩ := trigS_sound ht1
  obtain ⟨u1, u2⟩ := trigS_sound ht2
  set μl : ℝ := (cellLo c.Ng c.kk : ℝ) / 2 ^ 48
  set μh : ℝ := (cellHi c.Ng c.kk : ℝ) / 2 ^ 48
  have hμl : 0 ≤ μl := by positivity
  have hlh : μl ≤ μh := by
    have := cellLo_le_cellHi c.Ng c.kk hk1 hN1
    simp only [μl, μh]; gcongr
  have hpi := pi_gt_d2
  have hμh : μh ≤ π := by
    have : (cellHi c.Ng c.kk : ℝ) ≤ 3 * 2 ^ 48 := by exact_mod_cast hh
    have : μh ≤ 3 := by simp only [μh]; rw [div_le_iff₀ (by norm_num)]; linarith only [this]
    linarith only [this, hpi]
  have hxd' : (0 : ℝ) < xd := by exact_mod_cast hxd
  have hX0 : (0 : ℝ) ≤ (xn : ℝ) / xd := by positivity
  generalize hS : (2 : ℕ) ^ 96 = S at hc
  have hSr : (S : ℝ) = 2 ^ 96 := by rw [← hS]; norm_cast
  rw [← hSr] at l1 l2 u1 u2
  have hS0 : (0 : ℝ) < S := by rw [hSr]; positivity
  -- `a·xd < S·xn ↔ a/S < xn/xd`, and the reverse
  have lt1 : ∀ {a : ℕ}, a * xd < S * xn → (a : ℝ) / S < (xn : ℝ) / xd := fun {a} h => by
    have := (Nat.cast_lt (α := ℝ)).2 h; push_cast at this
    rw [div_lt_div_iff₀ hS0 hxd']; linarith only [this]
  have lt2 : ∀ {a : ℕ}, S * xn < a * xd → (xn : ℝ) / xd < (a : ℝ) / S := fun {a} h => by
    have := (Nat.cast_lt (α := ℝ)).2 h; push_cast at this
    rw [div_lt_div_iff₀ hxd' hS0]; linarith only [this]
  have dv : ∀ {a : ℝ} {t : ℝ}, a ≤ S * t → a / S ≤ t := fun h => by
    rw [div_le_iff₀ hS0]; linarith only [h]
  have dv' : ∀ {a : ℝ} {t : ℝ}, S * t ≤ a → t ≤ a / S := fun h => by
    rw [le_div_iff₀ hS0]; linarith only [h]
  apply arccos_between hμl hlh hμh
  · -- `x < cos μl`
    cases sg
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        Nat.blt_eq] at hc
      obtain ⟨⟨hn, hl⟩, -⟩ := hc
      rw [hn] at l1
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at l1 ⊢
      exact (lt2 hl).trans_le (dv (by exact_mod_cast l1))
    · simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq] at hc
      obtain ⟨⟨hxn, hl⟩, -⟩ := hc
      simp only [↓reduceIte, neg_mul, one_mul]
      have hX : (0 : ℝ) < (xn : ℝ) / xd := div_pos (by exact_mod_cast hxn) hxd'
      cases hnl : c.nlo
      · rw [hnl] at l1
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at l1
        have : (0 : ℝ) ≤ cos μl := by
          have := dv l1; exact le_trans (by positivity) this
        linarith only [this, hX]
      · rw [hnl] at l2 hl
        simp only [↓reduceIte, neg_mul, one_mul] at l2
        simp only [false_or, Bool.true_eq_false] at hl
        have := (dv' l2).trans_lt (lt1 hl)
        linarith only [this]
  · -- `cos μh < x`
    cases sg
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        Nat.blt_eq] at hc
      obtain ⟨-, hu⟩ := hc
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      cases hnh : c.nhi
      · rw [hnh] at u2 hu
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.blt_eq] at u2 hu
        exact (dv' u2).trans_lt (lt1 hu)
      · rw [hnh] at u1 hu
        simp only [↓reduceIte, neg_mul, one_mul, Nat.blt_eq] at u1 hu
        have : (0 : ℝ) < -cos μh := by
          have := dv u1; exact lt_of_lt_of_le (div_pos (by exact_mod_cast hu) hS0) this
        linarith only [this, hX0]
    · simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq] at hc
      obtain ⟨-, hnh, hu⟩ := hc
      rw [hnh] at u1
      simp only [↓reduceIte, neg_mul, one_mul] at u1 ⊢
      have := (lt2 hu).trans_le (dv u1)
      linarith only [this]

/-- The parameters of a passing cell check. -/
private theorem ccellOK_facts {c : CCell} {sg : Bool} {xn xd : ℕ} (h : ccellOK c sg xn xd = true) :
    2 ^ 23 ≤ c.Ng ∧ c.Ng < 2 ^ 24 ∧ 1 ≤ c.kk := by
  unfold ccellOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hN1, hN2⟩, hk1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact ⟨hN1, hN2, hk1⟩

/-- **A hard case**, checked directly: `RN(arccos x)` is the listed word. -/
theorem hard_ccell {hard : List (ℕ × ℕ)} {c : CCell} (h : hardCCellOK hard c = true)
    {y : ℕ} (hy : hard.lookup c.w = some y) :
    Model.roundAt fmt (arccos (val (ExecFloat.Binary.ofNatBits c.w : Binary32))) =
      val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  simp only [hardCCellOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hw, hc⟩, hl⟩, hd⟩ := h
  have hy' : y = cellWord false c.Ng c.kk := Option.some.inj (hy.symm.trans hl)
  obtain ⟨h1, h2, hk⟩ := ccellOK_facts hc
  obtain ⟨hs1, hs2⟩ := ccellOK_sound hc
  have hv := (Mathri.F32.of_decodes hw).2
  have e : (((if Nat.ble (2 ^ 31) c.w then -1 else 1) * ((wordQ (c.w % 2 ^ 31)).1 : ℚ) /
      (wordQ (c.w % 2 ^ 31)).2 : ℚ) : ℝ) =
      (if Nat.ble (2 ^ 31) c.w then -1 else 1) * (((wordQ (c.w % 2 ^ 31)).1 : ℝ) /
        (wordQ (c.w % 2 ^ 31)).2) := by
    split_ifs <;> push_cast <;> ring
  rw [hv, e, hy', (Mathri.F32.of_decodes hd).2, round_cell h1 h2 hk hs1 hs2]
  unfold cellQ; push_cast
  rw [zpow_sub₀ (by norm_num), zpow_natCast]; ring

end Mathri.Atan.F32.CR
