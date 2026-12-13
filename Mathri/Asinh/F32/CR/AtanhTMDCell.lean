/-
What the direct checks of `Mathri.Asinh.F32.CR.AtanhCell` say about real numbers.

* `tcellOK_sound`: `artanh x ± t`, `0 ≤ t ≤ bn/bd`, lie strictly between the cell's midpoints.
* `hard_tcell`: a hard case rounds to its listed word; `good_tcell`: any other checked input is
  `GoodA`.
-/
module

public import Mathri.Asinh.F32.CR.AtanhCell
import Mathri.Asinh.F32.CR.TMDCell
import Mathri.Log.F32.CR.TMDCell

@[expose] public section

namespace Mathri.Asinh.F32.CR

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log.F32.CR (wordQ cellLo cellHi cellWord cellQ wordOK round_cell exp_le_sq val_wordOK
  wordQ_pos)

/-- The claim of `Mathri.TMD.HypTMD` for `atanh`, with `c = 16`. -/
def GoodA (v : ℝ) : Prop :=
  Model.roundAt fmt (Real.artanh v - 16 / 2 ^ 53 * |Real.artanh v|) =
    Model.roundAt fmt (Real.artanh v + 16 / 2 ^ 53 * |Real.artanh v|)

/-- `tanh μ = 1 - 2/(e^(2μ) + 1)`. -/
theorem tanh_eq_exp (μ : ℝ) : Real.tanh μ = 1 - 2 / (Real.exp (2 * μ) + 1) := by
  have h := Real.exp_pos μ
  have e2 : Real.exp (2 * μ) = Real.exp μ * Real.exp μ := by rw [← Real.exp_add]; ring_nf
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, e2]
  field_simp
  ring

/-- `1 - 2/(E + 1)` is increasing in `E > -1`. -/
private theorem one_sub_le {E A : ℝ} (hE : 0 < E) (h : E ≤ A) : 1 - 2 / (E + 1) ≤ 1 - 2 / (A + 1) := by
  have : 2 / (A + 1) ≤ 2 / (E + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith only [hE]) (by linarith only [h])
  linarith only [this]

/-- `tanh a < x < 1`: `a < artanh x`. -/
theorem lt_artanh {a x : ℝ} (h : Real.tanh a < x) (hx : x < 1) : a < Real.artanh x := by
  rw [← Real.artanh_tanh a]
  exact Real.artanh_lt_artanh (Real.neg_one_lt_tanh a) hx h

/-- `-1 < x < tanh a`: `artanh x < a`. -/
theorem artanh_lt {a x : ℝ} (hx : -1 < x) (h : x < Real.tanh a) : Real.artanh x < a := by
  rw [← Real.artanh_tanh a]
  exact Real.artanh_lt_artanh hx (Real.tanh_lt_one a) h

set_option maxHeartbeats 400000 in
/-- **A passing cell check**: `artanh x ± t` lie strictly between the cell's midpoints. -/
private theorem tcellOK_sound {c : TCell} {xn xd bn bd : ℕ} (h : tcellOK c xn xd bn bd = true) {t : ℝ}
    (ht : t ≤ (bn : ℝ) / bd) (hx0 : 0 ≤ (xn : ℝ) / xd) :
    (cellLo c.Ng c.kk : ℝ) / 2 ^ 48 < Real.artanh ((xn : ℝ) / xd) - t ∧
      Real.artanh ((xn : ℝ) / xd) + t < (cellHi c.Ng c.kk : ℝ) / 2 ^ 48 := by
  unfold tcellOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hbb⟩, hxx⟩, hbd⟩, hp⟩, hp'⟩, c1⟩, c2⟩ := h
  have ep := expOK_enc hp
  have ep' := expOK_enc hp'
  generalize hS : (2 : ℕ) ^ 96 = S at c1 c2
  have hSr : (S : ℝ) = 2 ^ 96 := by rw [← hS]; norm_cast
  rw [← hSr] at ep ep'
  have hs0 : (0 : ℝ) < S := by rw [hSr]; positivity
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at ep ep'
  have hbd' : (0 : ℝ) < bd := by exact_mod_cast hbd
  have hxd0 : 0 < xd := by omega
  have hxd' : (0 : ℝ) < xd := by exact_mod_cast hxd0
  have hbn : 2 * bn * bd ≤ bd * bd := Nat.mul_le_mul_right _ (by omega)
  set B : ℝ := (bn : ℝ) / bd
  have hB0 : (0 : ℝ) ≤ B := by positivity
  have hB1 : B ≤ 1 / 4 := by
    rw [div_le_iff₀ hbd']
    have : ((4 * bn : ℕ) : ℝ) ≤ bd := by exact_mod_cast hbb
    push_cast at this; linarith only [this]
  set μl : ℝ := (cellLo c.Ng c.kk : ℝ) / 2 ^ 48
  set μh : ℝ := (cellHi c.Ng c.kk : ℝ) / 2 ^ 48
  set x : ℝ := (xn : ℝ) / xd
  have hx1 : x < 1 := by
    rw [div_lt_one hxd']; exact_mod_cast hxx
  have e2l : (((2 * cellLo c.Ng c.kk : ℕ) : ℝ) / 2 ^ 48) = 2 * μl := by push_cast; ring
  have e2h : (((2 * cellHi c.Ng c.kk : ℕ) : ℝ) / 2 ^ 48) = 2 * μh := by push_cast; ring
  rw [e2l] at ep
  rw [e2h] at ep'
  -- `1 - x` and the comparisons as reals
  have hxs : ((xd - xn : ℕ) : ℝ) = xd * (1 - x) := by
    rw [Nat.cast_sub hxx.le]; simp only [x]; field_simp
  have hD : (0 : ℝ) < (bd : ℝ) * bd := by positivity
  have c1' : ((xd - xn : ℕ) : ℝ) * (c.eh * (bd * bd + 2 * bn * bd + 4 * bn * bn) + S * (bd * bd)) <
      2 * S * (bd * bd) * xd := by exact_mod_cast c1
  have c2' : 2 * S * (bd * bd) * xd <
      ((xd - xn : ℕ) : ℝ) * (c.el' * ((bd * bd - 2 * bn * bd : ℕ) : ℝ) + S * (bd * bd)) := by
    exact_mod_cast c2
  push_cast [Nat.cast_sub hbn] at c2'
  rw [hxs] at c1' c2'
  have eU : (bd : ℝ) * bd + 2 * bn * bd + 4 * bn * bn = bd * bd * (1 + 2 * B + (2 * B) ^ 2) := by
    simp only [B]; field_simp; ring
  have eD : (bd : ℝ) * bd - 2 * bn * bd = bd * bd * (1 - 2 * B) := by
    simp only [B]; field_simp
  rw [eU] at c1'
  rw [eD] at c2'
  -- `(1 - x)·(A + 1) < 2` with `A = eh/S·(1 + 2B + 4B²)`, and `2 < (1 - x)·(A' + 1)`
  set A : ℝ := (c.eh : ℝ) / S * (1 + 2 * B + (2 * B) ^ 2)
  set A' : ℝ := (c.el' : ℝ) / S * (1 - 2 * B)
  have k1 : (1 - x) * (A + 1) < 2 := by
    have e : xd * (1 - x) * (c.eh * (bd * bd * (1 + 2 * B + (2 * B) ^ 2)) + S * (bd * bd)) =
        xd * S * (bd * bd) * ((1 - x) * (A + 1)) := by simp only [A]; field_simp
    rw [e] at c1'
    have hK : (0 : ℝ) < xd * S * (bd * bd) := by positivity
    have : (xd * S * (bd * bd) : ℝ) * ((1 - x) * (A + 1)) < (xd * S * (bd * bd) : ℝ) * 2 := by
      linarith only [c1']
    exact lt_of_mul_lt_mul_left this hK.le
  have k2 : 2 < (1 - x) * (A' + 1) := by
    have e : xd * (1 - x) * (c.el' * (bd * bd * (1 - 2 * B)) + S * (bd * bd)) =
        xd * S * (bd * bd) * ((1 - x) * (A' + 1)) := by simp only [A']; field_simp
    rw [e] at c2'
    have hK : (0 : ℝ) < xd * S * (bd * bd) := by positivity
    have : (xd * S * (bd * bd) : ℝ) * 2 < (xd * S * (bd * bd) : ℝ) * ((1 - x) * (A' + 1)) := by
      linarith only [c2']
    exact lt_of_mul_lt_mul_left this hK.le
  suffices hs : μl + B < Real.artanh x ∧ Real.artanh x < μh - B by
    constructor <;> linarith only [hs.1, hs.2, ht]
  have hx1' : 0 < 1 - x := by linarith only [hx1]
  constructor
  · apply lt_artanh _ hx1
    have hE : Real.exp (2 * (μl + B)) ≤ A := by
      rw [mul_add, Real.exp_add]
      calc Real.exp (2 * μl) * Real.exp (2 * B) ≤ (c.eh : ℝ) / S * (1 + 2 * B + (2 * B) ^ 2) :=
            mul_le_mul ep.2 (exp_le_sq _ (by linarith only [hB0]) (by linarith only [hB1]))
              (Real.exp_pos _).le (by positivity)
        _ = A := rfl
    have hA0 : 0 < A + 1 := by linarith only [hE, Real.exp_pos (2 * (μl + B))]
    calc Real.tanh (μl + B) = 1 - 2 / (Real.exp (2 * (μl + B)) + 1) := tanh_eq_exp _
      _ ≤ 1 - 2 / (A + 1) := one_sub_le (Real.exp_pos _) hE
      _ < x := by
          have : 1 - x < 2 / (A + 1) := by rw [lt_div_iff₀ hA0]; exact k1
          linarith only [this]
  · apply artanh_lt (by linarith only [hx0])
    have hE : A' ≤ Real.exp (2 * (μh - B)) := by
      rw [mul_sub, sub_eq_add_neg, Real.exp_add]
      have := exp_neg_ge (2 * B)
      calc A' = (c.el' : ℝ) / S * (1 - 2 * B) := rfl
        _ ≤ Real.exp (2 * μh) * Real.exp (-(2 * B)) :=
            mul_le_mul ep'.1 this (by linarith only [hB1]) (Real.exp_pos _).le
    have hA0 : 0 < A' + 1 := by
      have : 2 / (1 - x) < A' + 1 := by rw [div_lt_iff₀ hx1']; linarith only [k2]
      have : 0 < 2 / (1 - x) := by positivity
      linarith
    have hA'0 : 0 < A' := by
      have : (1 - x) * (A' + 1) ≤ 1 * (A' + 1) :=
        mul_le_mul_of_nonneg_right (by linarith only [hx0]) hA0.le
      linarith only [k2, this]
    calc x < 1 - 2 / (A' + 1) := by
          have : 2 / (A' + 1) < 1 - x := by rw [div_lt_iff₀ hA0]; linarith only [k2]
          linarith only [this]
      _ ≤ 1 - 2 / (Real.exp (2 * (μh - B)) + 1) := one_sub_le hA'0 hE
      _ = Real.tanh (μh - B) := (tanh_eq_exp _).symm

/-- The parameters of a passing cell check. -/
private theorem tcellOK_facts {c : TCell} {xn xd bn bd : ℕ} (h : tcellOK c xn xd bn bd = true) :
    2 ^ 23 ≤ c.Ng ∧ c.Ng < 2 ^ 24 ∧ 1 ≤ c.kk := by
  unfold tcellOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN1, hN2⟩, hk1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact ⟨hN1, hN2, hk1⟩

private theorem wordQ_nonneg (w : ℕ) : (0 : ℝ) ≤ ((wordQ w).1 : ℝ) / (wordQ w).2 := by positivity

/-- **A hard case**, checked directly: `RN(artanh x)` is the listed word. -/
theorem hard_tcell {c : TCell} (h : hardTCellOK c = true) {y : ℕ}
    (hy : Mathri.TMD.atanhfHard.lookup c.w = some y) :
    Model.roundAt fmt (Real.artanh (val (ExecFloat.Binary.ofNatBits c.w : Binary32))) =
      val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  simp only [hardTCellOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hw, hc⟩, hl⟩, hd⟩ := h
  have hy' : y = cellWord false c.Ng c.kk := Option.some.inj (hy.symm.trans hl)
  obtain ⟨h1, h2, hk⟩ := tcellOK_facts hc
  obtain ⟨hs1, hs2⟩ := tcellOK_sound hc (t := 0) (by simp) (wordQ_nonneg _)
  rw [hy', (val_wordOK hw).2, (Mathri.F32.of_decodes hd).2,
    round_cell h1 h2 hk (by linarith only [hs1]) (by linarith only [hs2])]
  unfold cellQ; push_cast
  rw [zpow_sub₀ (by norm_num), zpow_natCast]; ring

/-- **Any other input near an excepted lane**, checked directly. -/
theorem good_tcell {c : TCell} (h : goodTCellOK c = true) :
    GoodA (val (ExecFloat.Binary.ofNatBits c.w : Binary32)) := by
  simp only [goodTCellOK, Bool.and_eq_true] at h
  obtain ⟨hw, hc⟩ := h
  obtain ⟨h1, h2, hk⟩ := tcellOK_facts hc
  rw [GoodA, (val_wordOK hw).2]
  obtain ⟨h01, h02⟩ := tcellOK_sound hc (t := 0) (by positivity) (wordQ_nonneg _)
  rw [sub_zero] at h01
  rw [add_zero] at h02
  set F := Real.artanh (((wordQ c.w).1 : ℝ) / (wordQ c.w).2)
  have hF : 0 < F := lt_trans (by
    have : 0 < cellLo c.Ng c.kk := by
      unfold cellLo; split_ifs
      · exact Nat.mul_pos (by norm_num) (Nat.two_pow_pos _)
      · exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    positivity) h01
  rw [abs_of_pos hF]
  have hb : 16 / 2 ^ 53 * F ≤ ((16 * cellHi c.Ng c.kk : ℕ) : ℝ) / ((2 ^ 101 : ℕ) : ℝ) := by
    push_cast
    calc 16 / 2 ^ 53 * F ≤ 16 / 2 ^ 53 * ((cellHi c.Ng c.kk : ℝ) / 2 ^ 48) := by gcongr
      _ = _ := by ring
  have hs := tcellOK_sound hc hb (wordQ_nonneg _)
  rw [round_cell h1 h2 hk hs.1 (by linarith only [hs.2, hF]),
    round_cell h1 h2 hk (by linarith only [hs.1, hF]) hs.2]

end Mathri.Asinh.F32.CR
