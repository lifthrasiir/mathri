/-
What the direct checks of `Mathri.Atan.F32.CR.Cell` say about real numbers.

* `cellOK_sound`: `arcsin x` lies strictly between the cell's midpoints.
* `hard_cell`: a hard case rounds to its listed word.
-/
module

public import Mathri.Atan.F32.CR.Cell
import Mathri.Log.F32.CR.TMDCell
import Mathri.F32.TrigEncReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathri.Atan.F32.CR.TMD

@[expose] public section

namespace Mathri.Atan.F32.CR

open _root_.Real Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log.F32.CR (wordQ cellLo cellHi cellWord cellQ wordOK round_cell val_wordOK)

/-- The claim of `Mathri.TMD.ArcTMD` for `arcsin` at `v`. -/
def Good (v : ℝ) : Prop :=
  Model.roundAt fmt (Real.arcsin v - atanfB (Real.arcsin v)) =
    Model.roundAt fmt (Real.arcsin v + atanfB (Real.arcsin v))

/-- **A passing cell check**: `arcsin x` lies strictly between the cell's midpoints. -/
private theorem cellOK_sound {c : TCell} {xn xd : ℕ} (h : cellOK c xn xd = true) :
    (cellLo c.Ng c.kk : ℝ) / 2 ^ 48 < Real.arcsin ((xn : ℝ) / xd) ∧
      Real.arcsin ((xn : ℝ) / xd) < (cellHi c.Ng c.kk : ℝ) / 2 ^ 48 := by
  unfold cellOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hk1⟩, -⟩, hxd⟩, hh⟩, ht1⟩, ht2⟩, c1⟩, c2⟩ := h
  obtain ⟨-, -, -, e1⟩ := trigOK_sound ht1
  obtain ⟨-, -, e2, -⟩ := trigOK_sound ht2
  simp only [pow_zero, mul_one, div_one] at e1 e2
  set μl : ℝ := (cellLo c.Ng c.kk : ℝ) / 2 ^ 48
  set μh : ℝ := (cellHi c.Ng c.kk : ℝ) / 2 ^ 48
  have hμl : 0 ≤ μl := by positivity
  have hμh0 : 0 ≤ μh := by positivity
  have hlh : μl ≤ μh := by
    have : cellLo c.Ng c.kk ≤ cellHi c.Ng c.kk := by
      unfold cellLo cellHi
      split_ifs with hN
      · rw [hN]
        obtain ⟨j, hj⟩ : ∃ j, c.kk = j + 1 := ⟨c.kk - 1, by omega⟩
        rw [hj, Nat.add_sub_cancel, pow_succ 2 j]
        generalize 2 ^ j = a
        omega
      · exact Nat.mul_le_mul_right _ (by omega)
    simp only [μl, μh]; gcongr
  have hpi := Real.pi_gt_d2
  have hμh : μh ≤ π / 2 := by
    have : (cellHi c.Ng c.kk : ℝ) ≤ 3 * 2 ^ 47 := by exact_mod_cast hh
    have : μh ≤ 3 / 2 := by
      simp only [μh]; rw [div_le_iff₀ (by norm_num)]; linarith only [this]
    linarith only [this, hpi]
  have hxd' : (0 : ℝ) < xd := by exact_mod_cast hxd
  set x : ℝ := (xn : ℝ) / xd
  generalize hS : (2 : ℕ) ^ 96 = S at c1 c2
  have hSr : (S : ℝ) = 2 ^ 96 := by rw [← hS]; norm_cast
  rw [← hSr] at e1 e2
  have hP : (0 : ℝ) < S := by rw [hSr]; positivity
  have hx1 : Real.sin μl < x := by
    have : ((c.lo.sHi * xd : ℕ) : ℝ) < ((S * xn : ℕ) : ℝ) := by exact_mod_cast c1
    push_cast at this
    have h2 : S * Real.sin μl * xd < S * xn := by
      have := mul_le_mul_of_nonneg_right e1 hxd'.le; linarith
    rw [lt_div_iff₀ hxd']
    have h3 : S * (Real.sin μl * xd) < S * xn := by linarith only [h2]
    exact lt_of_mul_lt_mul_left h3 hP.le
  have hx2 : x < Real.sin μh := by
    have : ((S * xn : ℕ) : ℝ) < ((c.hi.sLo * xd : ℕ) : ℝ) := by exact_mod_cast c2
    push_cast at this
    have h2 : S * xn < S * Real.sin μh * xd := by
      have := mul_le_mul_of_nonneg_right e2 hxd'.le; linarith
    rw [div_lt_iff₀ hxd']
    have h3 : S * xn < S * (Real.sin μh * xd) := by linarith only [h2]
    exact lt_of_mul_lt_mul_left h3 hP.le
  have hs0 : 0 ≤ Real.sin μl := Real.sin_nonneg_of_nonneg_of_le_pi hμl (by linarith)
  have hs1 := Real.sin_le_one μh
  constructor
  · have := Real.arcsin_lt_arcsin (by linarith only [hs0]) hx1 (by linarith only [hx2, hs1])
    rwa [Real.arcsin_sin (by linarith only [hμl, hpi]) (by linarith only [hμh, hlh])] at this
  · have := Real.arcsin_lt_arcsin (by linarith only [hs0, hx1]) hx2 hs1
    rwa [Real.arcsin_sin (by linarith only [hμh0, hpi]) hμh] at this

/-- The parameters of a passing cell check. -/
private theorem cellOK_facts {c : TCell} {xn xd : ℕ} (h : cellOK c xn xd = true) :
    2 ^ 23 ≤ c.Ng ∧ c.Ng < 2 ^ 24 ∧ 1 ≤ c.kk := by
  unfold cellOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hN1, hN2⟩, hk1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact ⟨hN1, hN2, hk1⟩

/-- **A hard case**, checked directly: `RN(arcsin x)` is the listed word. -/
theorem hard_cell {hard : List (ℕ × ℕ)} {c : TCell} (h : hardCellOK hard c = true)
    {y : ℕ} (hy : hard.lookup c.w = some y) :
    Model.roundAt fmt (Real.arcsin (val (ExecFloat.Binary.ofNatBits c.w : Binary32))) =
      val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  simp only [hardCellOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hw, hc⟩, hl⟩, hd⟩ := h
  have hy' : y = cellWord false c.Ng c.kk := Option.some.inj (hy.symm.trans hl)
  obtain ⟨h1, h2, hk⟩ := cellOK_facts hc
  obtain ⟨hs1, hs2⟩ := cellOK_sound hc
  rw [hy', (val_wordOK hw).2, (Mathri.F32.of_decodes hd).2, round_cell h1 h2 hk hs1 hs2]
  unfold cellQ; push_cast
  rw [zpow_sub₀ (by norm_num), zpow_natCast]; ring

end Mathri.Atan.F32.CR
