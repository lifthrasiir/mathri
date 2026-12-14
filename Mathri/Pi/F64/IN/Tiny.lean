/-
`RZ(πx)` of a binary64 `x` below `2^-60` in magnitude: the model of the tiny path of `sinpi_in`
and `tanpi_in`.

As the correctly rounded path (`Mathri.Pi.F64.CR.Tiny`): with `|x| = m·2^(E-1075)` and
`C = ⌊π·2^126⌋`, `v = (2P + 1)·2^(E-1202)` for `P = m·C` is within `2^-126·π|x|` of `π|x|`. With
`R = ⌊P/2^125⌋` and `k` the number of the bits `2^179`, `2^180` that `P` reaches, the word
`(E - 1 + k)·2^52 + ⌊R/2^(k+1)⌋` (`tinyWordZ`) is `RZ(v)`. Under the axiom
`Mathri.TMD.pix_in_tmd` no binary64 lies within `2^-118·π|x|` of `π|x|`, so `RZ(v) = RZ(π|x|)`,
and `sin(π|x|)` and `tan(π|x|)`, within `2^-118·π|x|` of `π|x|`, lie strictly between it and the
next binary64 (`tinyZ_trunc`).
-/
module

public import Mathri.Pi.F64.CR.Tiny
public import Mathri.Pi.F64.IN.TMD
public import Mathri.F64.EndsZ
import Mathri.Tan.F64.Fn

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.TMD FloatLib.Floats Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The model -/

/-- The word of `RZ(πx)` below `2^-60`. -/
def tinyWordZ (X : ℕ) : ℕ :=
  X / 2 ^ 63 * 2 ^ 63 + (tEE X - 1 + tK X) * 2 ^ 52 + tR X / 2 ^ (tK X + 1)

private theorem piC_lo' : 2 ^ 127 ≤ piC := by unfold piC; norm_num

/-- At `±0` the word is `±0`. -/
theorem tinyWordZ_zero {X : ℕ} (h : X % 2 ^ 63 = 0) : tinyWordZ X = X / 2 ^ 63 * 2 ^ 63 := by
  have hE : tE X = 0 := by unfold tE; omega
  have hM : tM X = 0 := by unfold tM; simp only [hE, ↓reduceIte]; omega
  have hR : tR X = 0 := by unfold tR; rw [hM]; simp
  have hK : tK X = 0 := by unfold tK; rw [hR]; norm_num
  have hEE : tEE X = 1 := by unfold tEE; simp only [hE, ↓reduceIte]
  unfold tinyWordZ
  rw [hK, hR, hEE]
  norm_num

/-- The truncation on numbers: `Q = ⌊R/2^(k+1)⌋` at the exponent `E` brackets `2P + 1`. -/
private theorem tinyZ_nat {X : ℕ} (hE : tE X ≤ 962) (hm : tM X ≠ 0) :
    tR X / 2 ^ (tK X + 1) < 2 ^ 53 ∧ tEE X - 1 + tK X + 2 < 2047 ∧
      (tEE X - 1 + tK X = 0 ∨ 2 ^ 52 ≤ tR X / 2 ^ (tK X + 1)) ∧
      1 ≤ (tEE X - 1 + tK X) * 2 ^ 52 + tR X / 2 ^ (tK X + 1) ∧
      tR X / 2 ^ (tK X + 1) * 2 ^ (127 + tK X) ≤ 2 * (tM X * piC) + 1 ∧
      2 * (tM X * piC) + 1 < (tR X / 2 ^ (tK X + 1) + 1) * 2 ^ (127 + tK X) := by
  obtain ⟨hm53, hn, hz, -⟩ := tM_facts X
  have hC1 := piC_lo'
  have hC2 := piC_hi
  have hEE1 : 1 ≤ tEE X := by unfold tEE; split_ifs <;> omega
  have hEE2 : tEE X ≤ 962 := by unfold tEE; split_ifs <;> omega
  have hm1 : 1 ≤ tM X := Nat.one_le_iff_ne_zero.2 hm
  set m := tM X
  set P := m * piC with hP
  have hP1 : P < 2 ^ 181 := by
    have : m * piC < 2 ^ 53 * 2 ^ 128 := Nat.mul_lt_mul'' hm53 hC2
    rw [hP]; simpa using this
  have hP0 : 2 ^ 127 ≤ P := by
    have : 1 * 2 ^ 127 ≤ m * piC := Nat.mul_le_mul hm1 hC1
    rw [hP]; simpa using this
  have hR : tR X = P / 2 ^ 125 := rfl
  have hK : tK X = (if 2 ^ 54 ≤ P / 2 ^ 125 then 1 else 0) + (if 2 ^ 55 ≤ P / 2 ^ 125 then 1 else 0) := by
    unfold tK; rw [hR]
  rw [hR, hK]
  clear_value P
  rcases (by omega : P < 2 ^ 179 ∨ (2 ^ 179 ≤ P ∧ P < 2 ^ 180) ∨ 2 ^ 180 ≤ P) with h | ⟨h1, h2⟩ | h
  · have hE0 : tE X = 0 := by
      by_contra h0
      have := hn h0
      have : 2 ^ 52 * 2 ^ 127 ≤ m * piC := Nat.mul_le_mul this hC1
      rw [← pow_add] at this
      omega
    have hE1 := (hz hE0).2
    rw [hE1, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    norm_num
    omega
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    norm_num
    omega
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    norm_num
    omega

/-- `|sin y - y| ≤ 2^-118·y` on `0 < y < π·2^-60`. -/
theorem tiny_sin118 {y : ℝ} (h0 : 0 < y) (hs : y < Real.pi / 2 ^ 60) :
    |Real.sin y - y| ≤ y / 2 ^ 118 := by
  have hpi := Real.pi_lt_d2
  have hy : y < 315 / 100 / 2 ^ 60 := by linarith
  have h1 := Real.sin_lt h0
  have h2 := Real.sin_gt_sub_cube h0
  have hy2 : y ^ 2 ≤ (315 / 100 / 2 ^ 60) ^ 2 := pow_le_pow_left₀ h0.le hy.le 2
  have h3 : y ^ 3 / 6 ≤ y / 2 ^ 118 := by
    have : y ^ 3 = y ^ 2 * y := by ring
    rw [this]; nlinarith
  rw [abs_of_neg (by linarith), neg_sub]
  linarith

/-- `|tan y - y| ≤ 2^-118·y` on `0 < y < π·2^-60`. -/
theorem tiny_tan118 {y : ℝ} (h0 : 0 < y) (hs : y < Real.pi / 2 ^ 60) :
    |Real.tan y - y| ≤ y / 2 ^ 118 := by
  have hpi := Real.pi_lt_d2
  have hy : y < 315 / 100 / 2 ^ 60 := by linarith
  have ha : |y| = y := abs_of_pos h0
  obtain ⟨hb, -⟩ := Mathri.Tan.tan_sub_le (x := y) (by rw [ha]; linarith)
  rw [ha] at hb
  have hy2 : y ^ 2 ≤ (315 / 100 / 2 ^ 60) ^ 2 := pow_le_pow_left₀ h0.le hy.le 2
  have : 7 / 20 * y ^ 3 ≤ y / 2 ^ 118 := by
    have e : y ^ 3 = y ^ 2 * y := by ring
    rw [e]; nlinarith
  linarith

private theorem adj_bounds {E Q : ℕ} (hE : E + 2 < 2047) (hQ : Q < 2 ^ 53) :
    E * 2 ^ 52 + Q < 2 ^ 63 ∧ E * 2 ^ 52 + Q + 1 < 0x7ff0000000000000 := by
  omega

set_option maxHeartbeats 1000000 in
/-- **The word `tinyWordZ` is a strict truncation of `F(πx)`** below `2^-60`, off zero (axiom
`Mathri.TMD.pix_in_tmd`), for an odd `F` within `2^-118·y` of `y` on `0 < y < π·2^-60`. -/
theorem tinyZ_trunc {x : Binary64} (hx : Fin64 x)
    (ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52) (hs : |val x| < 1 / 2 ^ 60)
    (h0 : val x ≠ 0) {F : ℝ → ℝ} (hodd : ∀ y, F (-y) = -F y)
    (hF : ∀ y : ℝ, 0 < y → y < Real.pi / 2 ^ 60 → |F y - y| ≤ y / 2 ^ 118) :
    TruncOK (ExecFloat.Binary.ofNatBits (tinyWordZ (ExecFloat.Binary.toNatBits x)) : Binary64)
      (F (Real.pi * val x)) := by
  have hd := val_tM hx
  set X := ExecFloat.Binary.toNatBits x
  have hw : X < 2 ^ 64 := toNatBits_lt64 x
  have hE : tE X ≤ 962 := by unfold tE; omega
  have hm0 : tM X ≠ 0 := by
    intro h; apply h0; rw [hd, h]; simp
  obtain ⟨hQ, hE2, hEQ, h1, hlo, hhi⟩ := tinyZ_nat hE hm0
  have hEE1 : 1 ≤ tEE X := by unfold tEE; split_ifs <;> omega
  set k := tK X
  set Q := tR X / 2 ^ (k + 1)
  set E := tEE X - 1 + k with hEd
  have hk2 : k ≤ 2 := by
    show tK X ≤ 2
    unfold tK; split_ifs <;> omega
  -- `|x| = a`
  set a : ℝ := (tM X : ℝ) * (2 : ℝ) ^ ((tEE X : ℤ) - 1075) with ha
  have hapos : 0 < a := by
    have : (0 : ℝ) < tM X := by exact_mod_cast Nat.pos_of_ne_zero hm0
    positivity
  set sg : ℝ := if X / 2 ^ 63 = 1 then -1 else 1 with hsg
  have hxa : val x = sg * a := by rw [hd, ha]; ring
  have hsg1 : |sg| = 1 := by rw [hsg]; split_ifs <;> simp
  have hal : a < 1 / 2 ^ 60 := by
    have : |val x| = a := by rw [hxa, abs_mul, hsg1, one_mul, abs_of_pos hapos]
    rw [← this]; exact hs
  obtain ⟨y, hy, hya⟩ : ∃ y : Binary64, Fin64 y ∧ val y = a := by
    by_cases h : X / 2 ^ 63 = 1
    · refine ⟨-x, neg_fin hx, ?_⟩
      rw [val_neg hx, hxa, hsg, ite_eq_left_of_eq_true _ _ (eq_true h)]; ring
    · refine ⟨x, hx, ?_⟩
      rw [hxa, hsg, ite_eq_right_of_eq_false _ _ (eq_false h)]; ring
  have hfar := pix_in_tmd y hy (by rw [hya]; exact hapos) (by rw [hya]; exact hal)
  rw [hya] at hfar
  have hn := (tiny_near X).resolve_right hm0
  rw [← ha] at hn
  set A := Real.pi * a with hA
  have hA0 : 0 < A := mul_pos Real.pi_pos hapos
  -- the two binary64 numbers around `v`
  obtain ⟨fc, vc⟩ := val_ofNatBits_grid false E Q hQ.le hE2 hEQ
  obtain ⟨fc1, vc1⟩ := val_ofNatBits_grid false E (Q + 1) (by omega) hE2 (hEQ.imp_right (by omega))
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, one_mul] at fc vc fc1 vc1
  set g : ℝ := (2 : ℝ) ^ ((E : ℤ) - 1074) with hg
  have hg0 : 0 < g := by positivity
  set v : ℝ := ((2 * (tM X * piC) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((tEE X : ℤ) - 1202) with hv
  have hge : g = (2 : ℝ) ^ ((tEE X : ℤ) - 1202) * ((2 ^ (127 + k) : ℕ) : ℝ) := by
    rw [hg, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1; rw [hEd]; push_cast [hEE1]; ring
  have hp : (0 : ℝ) < (2 : ℝ) ^ ((tEE X : ℤ) - 1202) := by positivity
  have hvlo : (Q : ℝ) * g ≤ v := by
    have h : ((Q * 2 ^ (127 + k) : ℕ) : ℝ) ≤ ((2 * (tM X * piC) + 1 : ℕ) : ℝ) := by exact_mod_cast hlo
    rw [hge, hv, show (Q : ℝ) * ((2 : ℝ) ^ ((tEE X : ℤ) - 1202) * ((2 ^ (127 + k) : ℕ) : ℝ)) =
      ((Q * 2 ^ (127 + k) : ℕ) : ℝ) * (2 : ℝ) ^ ((tEE X : ℤ) - 1202) by push_cast; ring]
    exact mul_le_mul_of_nonneg_right h hp.le
  have hvhi : v < ((Q + 1 : ℕ) : ℝ) * g := by
    have h : ((2 * (tM X * piC) + 1 : ℕ) : ℝ) < (((Q + 1) * 2 ^ (127 + k) : ℕ) : ℝ) := by exact_mod_cast hhi
    rw [hge, hv, show ((Q + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ ((tEE X : ℤ) - 1202) * ((2 ^ (127 + k) : ℕ) : ℝ)) =
      (((Q + 1) * 2 ^ (127 + k) : ℕ) : ℝ) * (2 : ℝ) ^ ((tEE X : ℤ) - 1202) by push_cast; ring]
    exact mul_lt_mul_of_pos_right h hp
  have hc := hfar _ fc
  have hc1 := hfar _ fc1
  rw [vc] at hc
  rw [vc1] at hc1
  have hB : A / 2 ^ 126 ≤ A / 2 ^ 118 := div_le_div_of_nonneg_left hA0.le (by positivity) (by norm_num)
  -- `Q·g < A < (Q + 1)·g`, each farther than `2^-118·A`
  have hlt : (Q : ℝ) * g < A - A / 2 ^ 118 := by
    rcases le_or_gt A ((Q : ℝ) * g) with h | h
    · exfalso
      have : |(Q : ℝ) * g - A| ≤ A / 2 ^ 118 := by
        rw [abs_of_nonneg (by linarith)]
        have := (abs_le.1 hn).2
        linarith
      linarith
    · rw [abs_of_neg (by linarith)] at hc; linarith
  have hgt : A + A / 2 ^ 118 < ((Q + 1 : ℕ) : ℝ) * g := by
    rcases le_or_gt (((Q + 1 : ℕ) : ℝ) * g) A with h | h
    · exfalso
      have : |((Q + 1 : ℕ) : ℝ) * g - A| ≤ A / 2 ^ 118 := by
        rw [abs_of_nonpos (by linarith)]
        have := (abs_le.1 hn).1
        linarith
      linarith
    · rw [abs_of_pos (by linarith)] at hc1; linarith
  have hFA := hF A hA0 (by
    rw [hA, div_eq_mul_one_div Real.pi (2 ^ 60)]; exact mul_lt_mul_of_pos_left hal Real.pi_pos)
  have hF1 : (Q : ℝ) * g < F A := by linarith [(abs_le.1 hFA).1]
  have hF2 : F A < ((Q + 1 : ℕ) : ℝ) * g := by linarith [(abs_le.1 hFA).2]
  obtain ⟨a1, a2⟩ := adj_bounds hE2 hQ
  have hadj : adjW (E * 2 ^ 52 + Q) (E * 2 ^ 52 + Q + 1) = true := by
    unfold adjW
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact Or.inl ⟨⟨⟨a1, h1⟩, trivial⟩, a2⟩
  have htr := truncOK_of_adjW hadj (v := F A) (by rw [vc]; exact hF1)
    (by rw [show E * 2 ^ 52 + Q + 1 = E * 2 ^ 52 + (Q + 1) by ring, vc1]; exact hF2)
  have hz : zW (E * 2 ^ 52 + Q) (E * 2 ^ 52 + Q + 1) = E * 2 ^ 52 + Q := by
    unfold zW; rw [ite_eq_left_of_eq_true _ _ (eq_true a1)]
  rw [hz] at htr
  have hX2 : X / 2 ^ 63 < 2 := by omega
  by_cases hsx : X / 2 ^ 63 = 1
  · -- negative: the negation
    have hxv : val x = -a := by rw [hxa, hsg, ite_eq_left_of_eq_true _ _ (eq_true hsx)]; ring
    have hw' : tinyWordZ X = 2 ^ 63 + E * 2 ^ 52 + Q := by
      unfold tinyWordZ; rw [hsx]; ring
    obtain ⟨fn', vn'⟩ := val_ofNatBits_grid true E Q hQ.le hE2 hEQ
    simp only [↓reduceIte] at fn' vn'
    rw [hw']
    have hneg := truncOK_neg htr
    rw [hxv, mul_neg, hodd]
    refine truncOK_congr hneg fn' ?_
    rw [vn', val_neg fc, vc]
    simp [hg]
  · have hs0 : X / 2 ^ 63 = 0 := by omega
    have hxv : val x = a := by rw [hxa, hsg, ite_eq_right_of_eq_false _ _ (eq_false hsx)]; ring
    have hw' : tinyWordZ X = E * 2 ^ 52 + Q := by
      unfold tinyWordZ; rw [hs0]; ring
    rw [hw', hxv]
    exact htr

/-- **`RZ(sin(πx))`** below `2^-60`, off zero (axiom `Mathri.TMD.pix_in_tmd`). -/
theorem tinyZ_sin {x : Binary64} (hx : Fin64 x)
    (ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52) (hs : |val x| < 1 / 2 ^ 60)
    (h0 : val x ≠ 0) :
    TruncOK (ExecFloat.Binary.ofNatBits (tinyWordZ (ExecFloat.Binary.toNatBits x)) : Binary64)
      (Real.sin (Real.pi * val x)) :=
  tinyZ_trunc hx ht hs h0 Real.sin_neg fun _ h0 hs => tiny_sin118 h0 hs

/-- **`RZ(tan(πx))`** below `2^-60`, off zero (axiom `Mathri.TMD.pix_in_tmd`). -/
theorem tinyZ_tan {x : Binary64} (hx : Fin64 x)
    (ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52) (hs : |val x| < 1 / 2 ^ 60)
    (h0 : val x ≠ 0) :
    TruncOK (ExecFloat.Binary.ofNatBits (tinyWordZ (ExecFloat.Binary.toNatBits x)) : Binary64)
      (Real.tan (Real.pi * val x)) :=
  tinyZ_trunc hx ht hs h0 Real.tan_neg fun _ h0 hs => tiny_tan118 h0 hs

end Mathri.Pi
