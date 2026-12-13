/-
What the direct checks of `Mathri.Asinh.F32.CR.Cell` say about real numbers.

* `cellOK_sound`: `F(x) ± t`, `0 ≤ t ≤ bn/bd`, lie strictly between the cell's midpoints.
* `hard_cell`: a hard case rounds to its listed word; `good_cell`: any other checked input is
  `Good`.
-/
module

public import Mathri.Asinh.F32.CR.Cell
public import Mathri.Log.F32.CR.TMDCell
public import Mathri.F32.ExpEncReal

@[expose] public section

namespace Mathri.Asinh.F32.CR

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log.F32.CR (wordQ cellLo cellHi cellWord cellQ wordOK round_cell exp_le_sq val_wordOK
  wordQ_pos)

/-- `arcosh` (`sg`) or `arsinh`. -/
noncomputable def finv (sg : Bool) (x : ℝ) : ℝ := if sg then Real.arcosh x else Real.arsinh x

/-- The claim of `Mathri.TMD.HypTMD` with `c = 16`, for `F = finv sg`. -/
def Good (sg : Bool) (v : ℝ) : Prop :=
  Model.roundAt fmt (finv sg v - 16 / 2 ^ 53 * |finv sg v|) =
    Model.roundAt fmt (finv sg v + 16 / 2 ^ 53 * |finv sg v|)

/-! ## `sinh` and `cosh` near a midpoint -/

theorem exp_neg_ge (B : ℝ) : 1 - B ≤ Real.exp (-B) := by
  have := Real.add_one_le_exp (-B); linarith only [this]

private theorem sinh_add_le {μ B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 1) :
    Real.sinh (μ + B) ≤ (Real.exp μ * (1 + B + B ^ 2) - Real.exp (-μ) * (1 - B)) / 2 := by
  rw [Real.sinh_eq, Real.exp_add, show -(μ + B) = -μ + -B by ring, Real.exp_add]
  have a := exp_le_sq B h0 h1
  have b := exp_neg_ge B
  have e1 := Real.exp_pos μ
  have e2 := Real.exp_pos (-μ)
  have : Real.exp μ * Real.exp B ≤ Real.exp μ * (1 + B + B ^ 2) := by gcongr
  have : Real.exp (-μ) * (1 - B) ≤ Real.exp (-μ) * Real.exp (-B) := by gcongr
  linarith

private theorem sinh_sub_ge {μ B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 1) :
    (Real.exp μ * (1 - B) - Real.exp (-μ) * (1 + B + B ^ 2)) / 2 ≤ Real.sinh (μ - B) := by
  rw [Real.sinh_eq, show μ - B = μ + -B by ring, Real.exp_add, show -(μ + -B) = -μ + B by ring, Real.exp_add]
  have a := exp_le_sq B h0 h1
  have b := exp_neg_ge B
  have e1 := Real.exp_pos μ
  have e2 := Real.exp_pos (-μ)
  have : Real.exp μ * (1 - B) ≤ Real.exp μ * Real.exp (-B) := by gcongr
  have : Real.exp (-μ) * Real.exp B ≤ Real.exp (-μ) * (1 + B + B ^ 2) := by gcongr
  linarith

private theorem cosh_add_le {μ B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 1) :
    Real.cosh (μ + B) ≤ (Real.exp μ * (1 + B + B ^ 2) + Real.exp (-μ)) / 2 := by
  rw [Real.cosh_eq, Real.exp_add, show -(μ + B) = -μ + -B by ring, Real.exp_add]
  have a := exp_le_sq B h0 h1
  have b : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h0])
  have e1 := Real.exp_pos μ
  have e2 := Real.exp_pos (-μ)
  have : Real.exp μ * Real.exp B ≤ Real.exp μ * (1 + B + B ^ 2) := by gcongr
  have : Real.exp (-μ) * Real.exp (-B) ≤ Real.exp (-μ) * 1 := by gcongr
  linarith

private theorem cosh_sub_ge {μ B : ℝ} (h0 : 0 ≤ B) :
    (Real.exp μ * (1 - B) + Real.exp (-μ)) / 2 ≤ Real.cosh (μ - B) := by
  rw [Real.cosh_eq, show μ - B = μ + -B by ring, Real.exp_add, show -(μ + -B) = -μ + B by ring, Real.exp_add]
  have b := exp_neg_ge B
  have c : 1 ≤ Real.exp B := Real.one_le_exp h0
  have e1 := Real.exp_pos μ
  have e2 := Real.exp_pos (-μ)
  have : Real.exp μ * (1 - B) ≤ Real.exp μ * Real.exp (-B) := by gcongr
  have : Real.exp (-μ) * 1 ≤ Real.exp (-μ) * Real.exp B := by gcongr
  linarith

/-! ## The direct check -/

/-- The enclosures of a cell check: `pl ≤ 2^96·e^μ ≤ ph`, `ql ≤ 2^96·e^-μ ≤ qh`. -/
theorem expOK_enc {n pl ph : ℕ} {neg : Bool} (h : expOK 96 neg n 0 0 pl ph = true) :
    (pl : ℝ) / 2 ^ 96 ≤ Real.exp ((if neg then -1 else 1) * ((n : ℝ) / 2 ^ 48)) ∧
      Real.exp ((if neg then -1 else 1) * ((n : ℝ) / 2 ^ 48)) ≤ (ph : ℝ) / 2 ^ 96 := by
  have := expOK_sound h
  simp only [pow_zero, mul_one, div_one] at this
  unfold expArg at this
  constructor
  · rw [div_le_iff₀ (by norm_num)]; linarith only [this.1]
  · rw [le_div_iff₀ (by norm_num)]; linarith only [this.2]

/-! ## The cross-multiplied comparisons, as reals -/

section Cmp

variable {xn xd bn bd p q s : ℝ} (hs : 0 < s) (hbd : 0 < bd) (hxd : 0 < xd)
include hs hbd hxd

private theorem cmp_sinh_lo
    (c : p * (bd * bd + bn * bd + bn * bn) * xd < 2 * s * xn * (bd * bd) + q * (bd * bd - bn * bd) * xd) :
    (p / s * (1 + bn / bd + (bn / bd) ^ 2) - q / s * (1 - bn / bd)) / 2 < xn / xd := by
  have e : (p / s * (1 + bn / bd + (bn / bd) ^ 2) - q / s * (1 - bn / bd)) / 2 =
      (p * (bd * bd + bn * bd + bn * bn) - q * (bd * bd - bn * bd)) / (2 * s * (bd * bd)) := by
    field_simp
  rw [e, div_lt_div_iff₀ (by positivity) hxd]; linarith only [c]

private theorem cmp_sinh_hi
    (c : 2 * s * xn * (bd * bd) + q * (bd * bd + bn * bd + bn * bn) * xd < p * (bd * bd - bn * bd) * xd) :
    xn / xd < (p / s * (1 - bn / bd) - q / s * (1 + bn / bd + (bn / bd) ^ 2)) / 2 := by
  have e : (p / s * (1 - bn / bd) - q / s * (1 + bn / bd + (bn / bd) ^ 2)) / 2 =
      (p * (bd * bd - bn * bd) - q * (bd * bd + bn * bd + bn * bn)) / (2 * s * (bd * bd)) := by
    field_simp
  rw [e, div_lt_div_iff₀ hxd (by positivity)]; linarith only [c]

private theorem cmp_cosh_lo
    (c : (p * (bd * bd + bn * bd + bn * bn) + q * (bd * bd)) * xd < 2 * s * xn * (bd * bd)) :
    (p / s * (1 + bn / bd + (bn / bd) ^ 2) + q / s) / 2 < xn / xd := by
  have e : (p / s * (1 + bn / bd + (bn / bd) ^ 2) + q / s) / 2 =
      (p * (bd * bd + bn * bd + bn * bn) + q * (bd * bd)) / (2 * s * (bd * bd)) := by
    field_simp
  rw [e, div_lt_div_iff₀ (by positivity) hxd]; linarith only [c]

private theorem cmp_cosh_hi
    (c : 2 * s * xn * (bd * bd) < (p * (bd * bd - bn * bd) + q * (bd * bd)) * xd) :
    xn / xd < (p / s * (1 - bn / bd) + q / s) / 2 := by
  have e : (p / s * (1 - bn / bd) + q / s) / 2 =
      (p * (bd * bd - bn * bd) + q * (bd * bd)) / (2 * s * (bd * bd)) := by
    field_simp
  rw [e, div_lt_div_iff₀ hxd (by positivity)]; linarith only [c]

end Cmp

/-- `G(a) < x` for `G = sinh`: `a < arsinh x`. -/
theorem lt_arsinh {a x : ℝ} (h : Real.sinh a < x) : a < Real.arsinh x := by
  rw [← Real.arsinh_sinh a]; exact Real.arsinh_lt_arsinh.2 h

theorem arsinh_lt {a x : ℝ} (h : x < Real.sinh a) : Real.arsinh x < a := by
  rw [← Real.arsinh_sinh a]; exact Real.arsinh_lt_arsinh.2 h

/-- `cosh a < x`, `0 ≤ a`: `a < arcosh x`. -/
theorem lt_arcosh {a x : ℝ} (ha : 0 ≤ a) (h : Real.cosh a < x) : a < Real.arcosh x := by
  have hx : 1 ≤ x := le_trans (Real.one_le_cosh a) h.le
  by_contra hc
  push Not at hc
  have := Real.cosh_le_cosh.2 (show |Real.arcosh x| ≤ |a| by
    rw [abs_of_nonneg (Real.arcosh_nonneg hx), abs_of_nonneg ha]; exact hc)
  rw [Real.cosh_arcosh hx] at this
  linarith only [this, h]

theorem arcosh_lt {a x : ℝ} (hx : 1 ≤ x) (h : x < Real.cosh a) : Real.arcosh x < |a| := by
  by_contra hc
  push Not at hc
  have := Real.cosh_le_cosh.2 (show |a| ≤ |Real.arcosh x| by
    rw [abs_of_nonneg (Real.arcosh_nonneg hx)]; exact hc)
  rw [Real.cosh_arcosh hx] at this
  linarith only [this, h]

set_option maxHeartbeats 400000 in
/-- **A passing cell check**: `F(x) ± t` lie strictly between the cell's midpoints. -/
private theorem cellOK_sound {sg : Bool} {c : HCell} {xn xd bn bd : ℕ}
    (h : cellOK sg c xn xd bn bd = true) {t : ℝ} (ht : t ≤ (bn : ℝ) / bd) :
    (cellLo c.Ng c.kk : ℝ) / 2 ^ 48 < finv sg ((xn : ℝ) / xd) - t ∧
      finv sg ((xn : ℝ) / xd) + t < (cellHi c.Ng c.kk : ℝ) / 2 ^ 48 := by
  unfold cellOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN1, hN2⟩, hk1⟩, hk30⟩, hbb⟩, hxd⟩, hbd⟩, hp⟩, hq⟩, hp'⟩, hq'⟩, hcmp⟩ := h
  have ep := expOK_enc hp
  have eq := expOK_enc hq
  have ep' := expOK_enc hp'
  have eq' := expOK_enc hq'
  have h97 : (2 : ℕ) ^ 97 = 2 * 2 ^ 96 := by norm_num
  rw [h97] at hcmp
  generalize hS : (2 : ℕ) ^ 96 = S at hcmp
  have hSr : (S : ℝ) = 2 ^ 96 := by rw [← hS]; norm_cast
  rw [← hSr] at ep eq ep' eq'
  have hs0 : (0 : ℝ) < S := by rw [hSr]; positivity
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at ep eq ep' eq'
  have hbd' : (0 : ℝ) < bd := by exact_mod_cast hbd
  have hxd' : (0 : ℝ) < xd := by exact_mod_cast hxd
  have hbn : bn * bd ≤ bd * bd := Nat.mul_le_mul_right _ (by omega)
  have hB0 : (0 : ℝ) ≤ (bn : ℝ) / bd := by positivity
  have hB1 : (bn : ℝ) / bd ≤ 1 / 2 := by
    rw [div_le_iff₀ hbd']
    have : ((2 * bn : ℕ) : ℝ) ≤ bd := by exact_mod_cast hbb
    push_cast at this; linarith only [this]
  have hμl : (0 : ℝ) < (cellLo c.Ng c.kk : ℝ) / 2 ^ 48 := by
    have : 0 < cellLo c.Ng c.kk := by
      unfold cellLo; split_ifs
      · exact Nat.mul_pos (by norm_num) (Nat.two_pow_pos _)
      · exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    positivity
  set μl : ℝ := (cellLo c.Ng c.kk : ℝ) / 2 ^ 48
  set μh : ℝ := (cellHi c.Ng c.kk : ℝ) / 2 ^ 48
  set B : ℝ := (bn : ℝ) / bd
  set x : ℝ := (xn : ℝ) / xd
  suffices hs : μl + B < finv sg x ∧ finv sg x < μh - B by
    constructor <;> linarith only [hs.1, hs.2, ht]
  have e1 : 0 ≤ 1 - B := by linarith only [hB1]
  have e2 : 0 ≤ 1 + B + B ^ 2 := by positivity
  cases sg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at hcmp
    obtain ⟨c1, c2⟩ := hcmp
    have c1' : ((c.ph * (bd * bd + bn * bd + bn * bn) * xd : ℕ) : ℝ) <
        ((2 * S * xn * (bd * bd) + c.ql * (bd * bd - bn * bd) * xd : ℕ) : ℝ) := by exact_mod_cast c1
    have c2' : ((2 * S * xn * (bd * bd) + c.qh' * (bd * bd + bn * bd + bn * bn) * xd : ℕ) : ℝ) <
        ((c.pl' * (bd * bd - bn * bd) * xd : ℕ) : ℝ) := by exact_mod_cast c2
    push_cast [Nat.cast_sub hbn] at c1' c2'
    have l := cmp_sinh_lo hs0 hbd' hxd' c1'
    have u := cmp_sinh_hi hs0 hbd' hxd' c2'
    unfold finv; simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · apply lt_arsinh
      calc Real.sinh (μl + B) ≤ (Real.exp μl * (1 + B + B ^ 2) - Real.exp (-μl) * (1 - B)) / 2 :=
            sinh_add_le hB0 (by linarith only [hB1])
        _ ≤ ((c.ph : ℝ) / S * (1 + B + B ^ 2) - (c.ql : ℝ) / S * (1 - B)) / 2 := by
            have := mul_le_mul_of_nonneg_right ep.2 e2
            have := mul_le_mul_of_nonneg_right eq.1 e1
            linarith
        _ < x := l
    · apply arsinh_lt
      calc x < ((c.pl' : ℝ) / S * (1 - B) - (c.qh' : ℝ) / S * (1 + B + B ^ 2)) / 2 := u
        _ ≤ (Real.exp μh * (1 - B) - Real.exp (-μh) * (1 + B + B ^ 2)) / 2 := by
            have := mul_le_mul_of_nonneg_right ep'.1 e1
            have := mul_le_mul_of_nonneg_right eq'.2 e2
            linarith
        _ ≤ Real.sinh (μh - B) := sinh_sub_ge hB0 (by linarith only [hB1])
  | true =>
    simp only [↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at hcmp
    obtain ⟨c1, c2⟩ := hcmp
    have c1' : (((c.ph * (bd * bd + bn * bd + bn * bn) + c.qh * (bd * bd)) * xd : ℕ) : ℝ) <
        ((2 * S * xn * (bd * bd) : ℕ) : ℝ) := by exact_mod_cast c1
    have c2' : ((2 * S * xn * (bd * bd) : ℕ) : ℝ) <
        (((c.pl' * (bd * bd - bn * bd) + c.ql' * (bd * bd)) * xd : ℕ) : ℝ) := by exact_mod_cast c2
    push_cast [Nat.cast_sub hbn] at c1' c2'
    have l := cmp_cosh_lo hs0 hbd' hxd' c1'
    have u := cmp_cosh_hi hs0 hbd' hxd' c2'
    have hlo : Real.cosh (μl + B) < x := by
      calc Real.cosh (μl + B) ≤ (Real.exp μl * (1 + B + B ^ 2) + Real.exp (-μl)) / 2 :=
            cosh_add_le hB0 (by linarith only [hB1])
        _ ≤ ((c.ph : ℝ) / S * (1 + B + B ^ 2) + (c.qh : ℝ) / S) / 2 := by
            have := mul_le_mul_of_nonneg_right ep.2 e2
            linarith [eq.2]
        _ < x := l
    have hhi : x < Real.cosh (μh - B) := by
      calc x < ((c.pl' : ℝ) / S * (1 - B) + (c.ql' : ℝ) / S) / 2 := u
        _ ≤ (Real.exp μh * (1 - B) + Real.exp (-μh)) / 2 := by
            have := mul_le_mul_of_nonneg_right ep'.1 e1
            linarith [eq'.1]
        _ ≤ Real.cosh (μh - B) := cosh_sub_ge hB0
    have hx1 : 1 ≤ x := le_trans (Real.one_le_cosh _) hlo.le
    have a1 := lt_arcosh (by linarith only [hμl, hB0]) hlo
    have a2 := arcosh_lt hx1 hhi
    unfold finv; simp only [↓reduceIte]
    refine ⟨a1, ?_⟩
    rcases le_or_gt 0 (μh - B) with hh | hh
    · rwa [abs_of_nonneg hh] at a2
    · have hμh : (0 : ℝ) ≤ μh := by positivity
      rw [abs_of_neg hh] at a2; linarith only [a1, a2, hμl, hμh]

/-- The parameters of a passing cell check. -/
private theorem cellOK_facts {sg : Bool} {c : HCell} {xn xd bn bd : ℕ} (h : cellOK sg c xn xd bn bd = true) :
    2 ^ 23 ≤ c.Ng ∧ c.Ng < 2 ^ 24 ∧ 1 ≤ c.kk := by
  unfold cellOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN1, hN2⟩, hk1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact ⟨hN1, hN2, hk1⟩

/-- **A hard case**, checked directly: `RN(F(x))` is the listed word. -/
theorem hard_cell {sg : Bool} {hard : List (ℕ × ℕ)} {c : HCell} (h : hardCellOK sg hard c = true)
    {y : ℕ} (hy : hard.lookup c.w = some y) :
    Model.roundAt fmt (finv sg (val (ExecFloat.Binary.ofNatBits c.w : Binary32))) =
      val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  simp only [hardCellOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hw, hc⟩, hl⟩, hd⟩ := h
  have hy' : y = cellWord false c.Ng c.kk := Option.some.inj (hy.symm.trans hl)
  obtain ⟨h1, h2, hk⟩ := cellOK_facts hc
  obtain ⟨hs1, hs2⟩ := cellOK_sound hc (t := 0) (by simp)
  rw [hy', (val_wordOK hw).2, (Mathri.F32.of_decodes hd).2,
    round_cell h1 h2 hk (by linarith only [hs1]) (by linarith only [hs2])]
  unfold cellQ; push_cast
  rw [zpow_sub₀ (by norm_num), zpow_natCast]; ring

/-- **Any other input near an excepted lane**, checked directly. -/
theorem good_cell {sg : Bool} {c : HCell} (h : goodCellOK sg c = true) :
    Good sg (val (ExecFloat.Binary.ofNatBits c.w : Binary32)) := by
  simp only [goodCellOK, Bool.and_eq_true] at h
  obtain ⟨hw, hc⟩ := h
  obtain ⟨h1, h2, hk⟩ := cellOK_facts hc
  rw [Good, (val_wordOK hw).2]
  obtain ⟨h01, h02⟩ := cellOK_sound hc (t := 0) (by positivity)
  rw [sub_zero] at h01
  rw [add_zero] at h02
  set F := finv sg (((wordQ c.w).1 : ℝ) / (wordQ c.w).2)
  have hF : 0 < F := lt_trans (by
    have : 0 < cellLo c.Ng c.kk := by
      unfold cellLo; split_ifs
      · exact Nat.mul_pos (by norm_num) (Nat.two_pow_pos _)
      · exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    positivity) h01
  rw [abs_of_pos hF]
  have hb : 16 / 2 ^ 53 * F ≤ ((16 * cellHi c.Ng c.kk : ℕ) : ℝ) / ((2 ^ 101 : ℕ) : ℝ) := by
    push_cast
    have := h02
    calc 16 / 2 ^ 53 * F ≤ 16 / 2 ^ 53 * ((cellHi c.Ng c.kk : ℝ) / 2 ^ 48) := by gcongr
      _ = _ := by ring
  have hs := cellOK_sound hc hb
  rw [round_cell h1 h2 hk hs.1 (by linarith only [hs.2, hF]),
    round_cell h1 h2 hk (by linarith only [hs.1, hF]) hs.2]

end Mathri.Asinh.F32.CR
