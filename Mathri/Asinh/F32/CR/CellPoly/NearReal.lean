/-
What the direct checks of `Mathri.Asinh.F32.CR.CellPoly.NearDefs` say about real numbers.

* `dcell_sound`: `F(x) ± t`, `0 ≤ t ≤ bn/bd`, lie strictly between the cell's ends.
* `listed_sound`: a listed input lies in its listed cell.
* `good_sound`: any other checked input `x` has `F(x) ± 3·2^-50·F(x)` in one cell.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.NearDefs
public import Mathri.Asinh.F32.CR.CellPoly.TMD
public import Mathri.F32.ExpEncReal
import Mathri.Log.F32.CR.TMDCell

@[expose] public section

namespace Mathri.Asinh.F32.CR.CellPoly

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log.F32.CR (wordQ wordOK exp_le_sq val_wordOK wordQ_pos)

/-- `arsinh` (`fn = 0`), `arcosh` (`1`) or `artanh`. -/
noncomputable def fF (fn : ℕ) (x : ℝ) : ℝ :=
  match fn with
  | 0 => Real.arsinh x
  | 1 => Real.arcosh x
  | _ => Real.artanh x

/-! ## Exponentials and the inverse functions -/

private theorem exp_neg_ge (B : ℝ) : 1 - B ≤ Real.exp (-B) := by
  have := Real.add_one_le_exp (-B); linarith only [this]

private theorem expOK_enc {n pl ph : ℕ} {neg : Bool} (h : expOK 96 neg n 0 0 pl ph = true) :
    (pl : ℝ) / 2 ^ 96 ≤ Real.exp ((if neg then -1 else 1) * ((n : ℝ) / 2 ^ 48)) ∧
      Real.exp ((if neg then -1 else 1) * ((n : ℝ) / 2 ^ 48)) ≤ (ph : ℝ) / 2 ^ 96 := by
  have := expOK_sound h
  simp only [pow_zero, mul_one, div_one] at this
  unfold expArg at this
  constructor
  · rw [div_le_iff₀ (by norm_num)]; linarith only [this.1]
  · rw [le_div_iff₀ (by norm_num)]; linarith only [this.2]

private theorem sinh_add_le {μ B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 1) :
    Real.sinh (μ + B) ≤ (Real.exp μ * (1 + B + B ^ 2) - Real.exp (-μ) * (1 - B)) / 2 := by
  rw [Real.sinh_eq, Real.exp_add, show -(μ + B) = -μ + -B by ring, Real.exp_add]
  have a := exp_le_sq B h0 h1
  have b := exp_neg_ge B
  have e1 := Real.exp_pos μ
  have e2 := Real.exp_pos (-μ)
  have c1 : Real.exp μ * Real.exp B ≤ Real.exp μ * (1 + B + B ^ 2) := by gcongr
  have c2 : Real.exp (-μ) * (1 - B) ≤ Real.exp (-μ) * Real.exp (-B) := by gcongr
  linarith only [c1, c2]

private theorem sinh_sub_ge {μ B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 1) :
    (Real.exp μ * (1 - B) - Real.exp (-μ) * (1 + B + B ^ 2)) / 2 ≤ Real.sinh (μ - B) := by
  rw [Real.sinh_eq, show μ - B = μ + -B by ring, Real.exp_add, show -(μ + -B) = -μ + B by ring,
    Real.exp_add]
  have a := exp_le_sq B h0 h1
  have b := exp_neg_ge B
  have e1 := Real.exp_pos μ
  have e2 := Real.exp_pos (-μ)
  have c1 : Real.exp μ * (1 - B) ≤ Real.exp μ * Real.exp (-B) := by gcongr
  have c2 : Real.exp (-μ) * Real.exp B ≤ Real.exp (-μ) * (1 + B + B ^ 2) := by gcongr
  linarith only [c1, c2]

private theorem exp_neg_le {B : ℝ} (h0 : 0 ≤ B) : Real.exp (-B) ≤ 1 - B + B ^ 2 := by
  have a := Real.add_one_le_exp B
  have e : Real.exp (-B) * Real.exp B = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-B)
  have m : Real.exp (-B) * (B + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left a hp.le; linarith only [this, e]
  have b3 : 0 ≤ B ^ 3 := by positivity
  have hB : 0 < B + 1 := by linarith only [h0]
  rw [← mul_le_mul_iff_of_pos_right hB]
  nlinarith [m, b3]

private theorem cosh_add_le {μ B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 1) :
    Real.cosh (μ + B) ≤ (Real.exp μ * (1 + B + B ^ 2) + Real.exp (-μ) * (1 - B + B ^ 2)) / 2 := by
  rw [Real.cosh_eq, Real.exp_add, show -(μ + B) = -μ + -B by ring, Real.exp_add]
  have a := exp_le_sq B h0 h1
  have b := exp_neg_le h0
  have e1 := Real.exp_pos μ
  have e2 := Real.exp_pos (-μ)
  have c1 : Real.exp μ * Real.exp B ≤ Real.exp μ * (1 + B + B ^ 2) := by gcongr
  have c2 : Real.exp (-μ) * Real.exp (-B) ≤ Real.exp (-μ) * (1 - B + B ^ 2) := by gcongr
  linarith only [c1, c2]

private theorem cosh_sub_ge {μ B : ℝ} :
    (Real.exp μ * (1 - B) + Real.exp (-μ) * (1 + B)) / 2 ≤ Real.cosh (μ - B) := by
  rw [Real.cosh_eq, show μ - B = μ + -B by ring, Real.exp_add, show -(μ + -B) = -μ + B by ring,
    Real.exp_add]
  have b := exp_neg_ge B
  have c : B + 1 ≤ Real.exp B := Real.add_one_le_exp B
  have e1 := Real.exp_pos μ
  have e2 := Real.exp_pos (-μ)
  have c1 : Real.exp μ * (1 - B) ≤ Real.exp μ * Real.exp (-B) := by gcongr
  have c2 : Real.exp (-μ) * (1 + B) ≤ Real.exp (-μ) * Real.exp B := by gcongr; linarith only [c]
  linarith only [c1, c2]

private theorem lt_arsinh {a x : ℝ} (h : Real.sinh a < x) : a < Real.arsinh x := by
  rw [← Real.arsinh_sinh a]; exact Real.arsinh_lt_arsinh.2 h

private theorem arsinh_lt {a x : ℝ} (h : x < Real.sinh a) : Real.arsinh x < a := by
  rw [← Real.arsinh_sinh a]; exact Real.arsinh_lt_arsinh.2 h

private theorem lt_arcosh {a x : ℝ} (ha : 0 ≤ a) (h : Real.cosh a < x) : a < Real.arcosh x := by
  have hx : 1 ≤ x := le_trans (Real.one_le_cosh a) h.le
  by_contra hc
  push Not at hc
  have := Real.cosh_le_cosh.2 (show |Real.arcosh x| ≤ |a| by
    rw [abs_of_nonneg (Real.arcosh_nonneg hx), abs_of_nonneg ha]; exact hc)
  rw [Real.cosh_arcosh hx] at this
  linarith only [this, h]

private theorem arcosh_lt {a x : ℝ} (hx : 1 ≤ x) (h : x < Real.cosh a) : Real.arcosh x < |a| := by
  by_contra hc
  push Not at hc
  have := Real.cosh_le_cosh.2 (show |a| ≤ |Real.arcosh x| by
    rw [abs_of_nonneg (Real.arcosh_nonneg hx)]; exact hc)
  rw [Real.cosh_arcosh hx] at this
  linarith only [this, h]

private theorem tanh_eq_exp (μ : ℝ) : Real.tanh μ = 1 - 2 / (Real.exp (2 * μ) + 1) := by
  have h := Real.exp_pos μ
  have e2 : Real.exp (2 * μ) = Real.exp μ * Real.exp μ := by rw [← Real.exp_add]; ring_nf
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, e2]
  field_simp
  ring

private theorem one_sub_le {E A : ℝ} (hE : 0 < E) (h : E ≤ A) : 1 - 2 / (E + 1) ≤ 1 - 2 / (A + 1) := by
  have : 2 / (A + 1) ≤ 2 / (E + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith only [hE]) (by linarith only [h])
  linarith only [this]

private theorem lt_artanh {a x : ℝ} (h : Real.tanh a < x) (hx : x < 1) : a < Real.artanh x := by
  rw [← Real.artanh_tanh a]
  exact Real.artanh_lt_artanh (Real.neg_one_lt_tanh a) hx h

private theorem artanh_lt {a x : ℝ} (hx : -1 < x) (h : x < Real.tanh a) : Real.artanh x < a := by
  rw [← Real.artanh_tanh a]
  exact Real.artanh_lt_artanh hx (Real.tanh_lt_one a) h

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
    (c : (p * (bd * bd + bn * bd + bn * bn) + q * (bd * bd + bn * bn - bn * bd)) * xd <
      2 * s * xn * (bd * bd)) :
    (p / s * (1 + bn / bd + (bn / bd) ^ 2) + q / s * (1 - bn / bd + (bn / bd) ^ 2)) / 2 < xn / xd := by
  have e : (p / s * (1 + bn / bd + (bn / bd) ^ 2) + q / s * (1 - bn / bd + (bn / bd) ^ 2)) / 2 =
      (p * (bd * bd + bn * bd + bn * bn) + q * (bd * bd + bn * bn - bn * bd)) / (2 * s * (bd * bd)) := by
    field_simp
    ring
  rw [e, div_lt_div_iff₀ (by positivity) hxd]; linarith only [c]

private theorem cmp_cosh_hi
    (c : 2 * s * xn * (bd * bd) < (p * (bd * bd - bn * bd) + q * (bd * bd + bn * bd)) * xd) :
    xn / xd < (p / s * (1 - bn / bd) + q / s * (1 + bn / bd)) / 2 := by
  have e : (p / s * (1 - bn / bd) + q / s * (1 + bn / bd)) / 2 =
      (p * (bd * bd - bn * bd) + q * (bd * bd + bn * bd)) / (2 * s * (bd * bd)) := by
    field_simp
  rw [e, div_lt_div_iff₀ hxd (by positivity)]; linarith only [c]

end Cmp

/-! ## The checks -/

set_option maxHeartbeats 400000 in
/-- **A passing check of `sinh` or `cosh`**: `F(x) ± t` lie strictly between the cell's ends. -/
private theorem hcellOK_sound {sg : Bool} {c : DCell} {xn xd bn bd : ℕ}
    (h : hcellOK sg c xn xd bn bd = true) {t : ℝ} (ht : t ≤ (bn : ℝ) / bd) :
    (c.lo : ℝ) / 2 ^ 48 < fF (if sg then 1 else 0) ((xn : ℝ) / xd) - t ∧
      fF (if sg then 1 else 0) ((xn : ℝ) / xd) + t < (c.hi : ℝ) / 2 ^ 48 := by
  unfold hcellOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hbb, hxd⟩, hbd⟩, hlo⟩, hp⟩, hq⟩, hp'⟩, hq'⟩, hcmp⟩ := h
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
  have hμl : (0 : ℝ) < (c.lo : ℝ) / 2 ^ 48 := by
    have : (0 : ℝ) < c.lo := by exact_mod_cast hlo
    positivity
  set μl : ℝ := (c.lo : ℝ) / 2 ^ 48
  set μh : ℝ := (c.hi : ℝ) / 2 ^ 48
  set B : ℝ := (bn : ℝ) / bd
  set x : ℝ := (xn : ℝ) / xd
  suffices hs : μl + B < fF (if sg then 1 else 0) x ∧ fF (if sg then 1 else 0) x < μh - B by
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
    simp only [Bool.false_eq_true, ↓reduceIte, fF]
    constructor
    · apply lt_arsinh
      calc Real.sinh (μl + B) ≤ (Real.exp μl * (1 + B + B ^ 2) - Real.exp (-μl) * (1 - B)) / 2 :=
            sinh_add_le hB0 (by linarith only [hB1])
        _ ≤ ((c.ph : ℝ) / S * (1 + B + B ^ 2) - (c.ql : ℝ) / S * (1 - B)) / 2 := by
            have m1 := mul_le_mul_of_nonneg_right ep.2 e2
            have m2 := mul_le_mul_of_nonneg_right eq.1 e1
            linarith only [m1, m2]
        _ < x := l
    · apply arsinh_lt
      calc x < ((c.pl' : ℝ) / S * (1 - B) - (c.qh' : ℝ) / S * (1 + B + B ^ 2)) / 2 := u
        _ ≤ (Real.exp μh * (1 - B) - Real.exp (-μh) * (1 + B + B ^ 2)) / 2 := by
            have m1 := mul_le_mul_of_nonneg_right ep'.1 e1
            have m2 := mul_le_mul_of_nonneg_right eq'.2 e2
            linarith only [m1, m2]
        _ ≤ Real.sinh (μh - B) := sinh_sub_ge hB0 (by linarith only [hB1])
  | true =>
    simp only [↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at hcmp
    obtain ⟨c1, c2⟩ := hcmp
    have hbn2 : bn * bd ≤ bd * bd + bn * bn := le_trans hbn (Nat.le_add_right _ _)
    have c1' : (((c.ph * (bd * bd + bn * bd + bn * bn) + c.qh * (bd * bd + bn * bn - bn * bd)) * xd :
        ℕ) : ℝ) < ((2 * S * xn * (bd * bd) : ℕ) : ℝ) := by exact_mod_cast c1
    have c2' : ((2 * S * xn * (bd * bd) : ℕ) : ℝ) <
        (((c.pl' * (bd * bd - bn * bd) + c.ql' * (bd * bd + bn * bd)) * xd : ℕ) : ℝ) := by
      exact_mod_cast c2
    push_cast [Nat.cast_sub hbn, Nat.cast_sub hbn2] at c1' c2'
    have l := cmp_cosh_lo hs0 hbd' hxd' c1'
    have u := cmp_cosh_hi hs0 hbd' hxd' c2'
    have hlo : Real.cosh (μl + B) < x := by
      calc Real.cosh (μl + B) ≤
            (Real.exp μl * (1 + B + B ^ 2) + Real.exp (-μl) * (1 - B + B ^ 2)) / 2 :=
            cosh_add_le hB0 (by linarith only [hB1])
        _ ≤ ((c.ph : ℝ) / S * (1 + B + B ^ 2) + (c.qh : ℝ) / S * (1 - B + B ^ 2)) / 2 := by
            have m1 := mul_le_mul_of_nonneg_right ep.2 e2
            have m2 := mul_le_mul_of_nonneg_right eq.2 (show 0 ≤ 1 - B + B ^ 2 by nlinarith only [e1])
            linarith only [m1, m2]
        _ < x := l
    have hhi : x < Real.cosh (μh - B) := by
      calc x < ((c.pl' : ℝ) / S * (1 - B) + (c.ql' : ℝ) / S * (1 + B)) / 2 := u
        _ ≤ (Real.exp μh * (1 - B) + Real.exp (-μh) * (1 + B)) / 2 := by
            have m1 := mul_le_mul_of_nonneg_right ep'.1 e1
            have m2 := mul_le_mul_of_nonneg_right eq'.1 (show 0 ≤ 1 + B by linarith only [hB0])
            linarith only [m1, m2]
        _ ≤ Real.cosh (μh - B) := cosh_sub_ge
    have hx1 : 1 ≤ x := le_trans (Real.one_le_cosh _) hlo.le
    have a1 := lt_arcosh (by linarith only [hμl, hB0]) hlo
    have a2 := arcosh_lt hx1 hhi
    simp only [↓reduceIte, fF]
    refine ⟨a1, ?_⟩
    rcases le_or_gt 0 (μh - B) with hh | hh
    · rwa [abs_of_nonneg hh] at a2
    · have hμh : (0 : ℝ) ≤ μh := by positivity
      rw [abs_of_neg hh] at a2; linarith only [a1, a2, hμl, hμh]

set_option maxHeartbeats 400000 in
/-- **A passing check of `tanh`**: `artanh x ± t` lie strictly between the cell's ends. -/
private theorem tcellOK_sound {c : DCell} {xn xd bn bd : ℕ} (h : tcellOK c xn xd bn bd = true) {t : ℝ}
    (ht : t ≤ (bn : ℝ) / bd) :
    (c.lo : ℝ) / 2 ^ 48 < Real.artanh ((xn : ℝ) / xd) - t ∧
      Real.artanh ((xn : ℝ) / xd) + t < (c.hi : ℝ) / 2 ^ 48 := by
  unfold tcellOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hbb, hxx⟩, hbd⟩, -⟩, hp⟩, hp'⟩, c1⟩, c2⟩ := h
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
  set μl : ℝ := (c.lo : ℝ) / 2 ^ 48
  set μh : ℝ := (c.hi : ℝ) / 2 ^ 48
  set x : ℝ := (xn : ℝ) / xd
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    rw [div_lt_one hxd']; exact_mod_cast hxx
  have e2l : (((2 * c.lo : ℕ) : ℝ) / 2 ^ 48) = 2 * μl := by push_cast; ring
  have e2h : (((2 * c.hi : ℕ) : ℝ) / 2 ^ 48) = 2 * μh := by push_cast; ring
  rw [e2l] at ep
  rw [e2h] at ep'
  have hxs : ((xd - xn : ℕ) : ℝ) = xd * (1 - x) := by
    rw [Nat.cast_sub hxx.le]; simp only [x]; field_simp
  have c1' : ((xd - xn : ℕ) : ℝ) * (c.ph * (bd * bd + 2 * bn * bd + 4 * bn * bn) + S * (bd * bd)) <
      2 * S * (bd * bd) * xd := by exact_mod_cast c1
  have c2' : 2 * S * (bd * bd) * xd <
      ((xd - xn : ℕ) : ℝ) * (c.pl' * ((bd * bd - 2 * bn * bd : ℕ) : ℝ) + S * (bd * bd)) := by
    exact_mod_cast c2
  push_cast [Nat.cast_sub hbn] at c2'
  rw [hxs] at c1' c2'
  have eU : (bd : ℝ) * bd + 2 * bn * bd + 4 * bn * bn = bd * bd * (1 + 2 * B + (2 * B) ^ 2) := by
    simp only [B]; field_simp; ring
  have eD : (bd : ℝ) * bd - 2 * bn * bd = bd * bd * (1 - 2 * B) := by
    simp only [B]; field_simp
  rw [eU] at c1'
  rw [eD] at c2'
  set A : ℝ := (c.ph : ℝ) / S * (1 + 2 * B + (2 * B) ^ 2)
  set A' : ℝ := (c.pl' : ℝ) / S * (1 - 2 * B)
  have hK : (0 : ℝ) < xd * S * (bd * bd) := by positivity
  have k1 : (1 - x) * (A + 1) < 2 := by
    have e : xd * (1 - x) * (c.ph * (bd * bd * (1 + 2 * B + (2 * B) ^ 2)) + S * (bd * bd)) =
        xd * S * (bd * bd) * ((1 - x) * (A + 1)) := by simp only [A]; field_simp
    rw [e] at c1'
    have : (xd * S * (bd * bd) : ℝ) * ((1 - x) * (A + 1)) < (xd * S * (bd * bd) : ℝ) * 2 := by
      linarith only [c1']
    exact lt_of_mul_lt_mul_left this hK.le
  have k2 : 2 < (1 - x) * (A' + 1) := by
    have e : xd * (1 - x) * (c.pl' * (bd * bd * (1 - 2 * B)) + S * (bd * bd)) =
        xd * S * (bd * bd) * ((1 - x) * (A' + 1)) := by simp only [A']; field_simp
    rw [e] at c2'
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
      calc Real.exp (2 * μl) * Real.exp (2 * B) ≤ (c.ph : ℝ) / S * (1 + 2 * B + (2 * B) ^ 2) :=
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
      calc A' = (c.pl' : ℝ) / S * (1 - 2 * B) := rfl
        _ ≤ Real.exp (2 * μh) * Real.exp (-(2 * B)) :=
            mul_le_mul ep'.1 this (by linarith only [hB1]) (Real.exp_pos _).le
    have hA0 : 0 < A' + 1 := by
      have h1 : 2 / (1 - x) < A' + 1 := by rw [div_lt_iff₀ hx1']; linarith only [k2]
      have h2 : 0 < 2 / (1 - x) := by positivity
      linarith only [h1, h2]
    have hA'0 : 0 < A' := by
      have : (1 - x) * (A' + 1) ≤ 1 * (A' + 1) :=
        mul_le_mul_of_nonneg_right (by linarith only [hx0]) hA0.le
      linarith only [k2, this]
    calc x < 1 - 2 / (A' + 1) := by
          have : 2 / (A' + 1) < 1 - x := by rw [div_lt_iff₀ hA0]; linarith only [k2]
          linarith only [this]
      _ ≤ 1 - 2 / (Real.exp (2 * (μh - B)) + 1) := one_sub_le hA'0 hE
      _ = Real.tanh (μh - B) := (tanh_eq_exp _).symm

/-- **A passing check**: `F(x) ± t` lie strictly between the cell's ends, `0 ≤ t ≤ bn/bd`. -/
theorem dcell_sound {fn : ℕ} {c : DCell} {xn xd bn bd : ℕ} (h : dcellOK fn c xn xd bn bd = true)
    {t : ℝ} (ht : t ≤ (bn : ℝ) / bd) :
    (c.lo : ℝ) / 2 ^ 48 < fF fn ((xn : ℝ) / xd) - t ∧ fF fn ((xn : ℝ) / xd) + t < (c.hi : ℝ) / 2 ^ 48 := by
  match fn, h with
  | 0, h => exact hcellOK_sound (sg := false) h ht
  | 1, h => exact hcellOK_sound (sg := true) h ht
  | n + 2, h => exact tcellOK_sound h ht

/-! ## The cells -/

private theorem g25s_eq (n : ℕ) : (g25s n : ℝ) = g25 n * 2 ^ 200 := by
  unfold g25s g25
  split_ifs with h
  · push_cast
    rw [mul_assoc, ← zpow_natCast (2 : ℝ) 200, ← zpow_add₀ (by norm_num)]; norm_num
  · push_cast
    rw [mul_assoc, ← zpow_natCast (2 : ℝ) 200, ← zpow_add₀ (by norm_num), ← zpow_natCast]
    congr 2; push_cast; ring

/-- The ends of a checked cell are those of the 25-bit grid. -/
theorem cellAt_g25 {c : DCell} (h : cellAt c = true) :
    g25 c.c = (c.lo : ℝ) / 2 ^ 48 ∧ g25 (c.c + 1) = (c.hi : ℝ) / 2 ^ 48 := by
  simp only [cellAt, Bool.and_eq_true, beq_iff_eq] at h
  have e : ∀ (a n : ℕ), a * 2 ^ 152 = g25s n → g25 n = (a : ℝ) / 2 ^ 48 := fun a n ha => by
    have := g25s_eq n
    rw [← ha] at this
    push_cast at this
    rw [eq_div_iff (by norm_num)]
    have e2 : (2 : ℝ) ^ 200 = 2 ^ 152 * 2 ^ 48 := by norm_num
    rw [e2] at this
    have h0 : (0 : ℝ) < 2 ^ 152 := by positivity
    nlinarith only [this, h0]
  exact ⟨e _ _ h.1, e _ _ h.2⟩

/-- **A listed input** lies strictly inside its listed cell. -/
theorem listed_sound {fn : ℕ} {near : List (ℕ × ℕ)} {c : DCell} (h : listedOK fn near c = true) :
    near.lookup c.w = some c.c ∧
      g25 c.c < fF fn (val (ExecFloat.Binary.ofNatBits c.w : Binary32)) ∧
      fF fn (val (ExecFloat.Binary.ofNatBits c.w : Binary32)) < g25 (c.c + 1) := by
  simp only [listedOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hw, ha⟩, hl⟩, hc⟩ := h
  obtain ⟨g1, g2⟩ := cellAt_g25 ha
  obtain ⟨s1, s2⟩ := dcell_sound hc (t := 0) (by simp)
  rw [(val_wordOK hw).2, g1, g2]
  exact ⟨hl, by linarith only [s1], by linarith only [s2]⟩

/-- **Any other checked input**: `F(x) ± 3·2^-50·F(x)` lie in one cell. -/
theorem good_sound {fn : ℕ} {c : DCell} (h : goodOK fn c = true) :
    ∃ n : ℕ, g25 n < fF fn (val (ExecFloat.Binary.ofNatBits c.w : Binary32)) -
        Mathri.TMD.asinhfCellB (fF fn (val (ExecFloat.Binary.ofNatBits c.w : Binary32))) ∧
      fF fn (val (ExecFloat.Binary.ofNatBits c.w : Binary32)) +
        Mathri.TMD.asinhfCellB (fF fn (val (ExecFloat.Binary.ofNatBits c.w : Binary32))) < g25 (n + 1) := by
  simp only [goodOK, Bool.and_eq_true] at h
  obtain ⟨⟨hw, ha⟩, hc⟩ := h
  obtain ⟨g1, g2⟩ := cellAt_g25 ha
  rw [(val_wordOK hw).2]
  set F := fF fn (((wordQ c.w).1 : ℝ) / (wordQ c.w).2)
  obtain ⟨h01, h02⟩ := dcell_sound hc (t := 0) (by positivity)
  rw [sub_zero] at h01
  rw [add_zero] at h02
  have hF : 0 ≤ F := le_trans (by positivity) h01.le
  have hb : Mathri.TMD.asinhfCellB F ≤ ((3 * c.hi : ℕ) : ℝ) / ((2 ^ 98 : ℕ) : ℝ) := by
    unfold Mathri.TMD.asinhfCellB
    push_cast
    calc 3 / 2 ^ 50 * F ≤ 3 / 2 ^ 50 * ((c.hi : ℝ) / 2 ^ 48) := by gcongr
      _ = _ := by ring
  have hs := dcell_sound hc hb
  exact ⟨c.c, by rw [g1]; exact hs.1, by rw [g2]; exact hs.2⟩

end Mathri.Asinh.F32.CR.CellPoly
