/-
The kernel of the binary64 `dawson` (`Mathri.Special.Dawson.kerM`) below `2^30`: within `2^-49·F(a)`. The
certificates are those of `dawsonf` (`Mathri.Special.Dawson.F32.Cert`), whose cells hold for every binary64
offset; new here are the cell's index and offset from a binary64 `a` and the rounding of `a·a`.
-/
module

public import Mathri.Special.Dawson.F64.Fn
public import Mathri.Special.Dawson.F32.Data
public import Mathri.Special.Dawson.Spec
import Mathri.Special.Dawson.F32.Kernel
import Mathri.Special.Dawson.F32.Poly
import Mathri.Special.Dawson.F32.Cert
import Mathri.Special.Erfcx.F64.Rel
import Mathri.Special.Erfcx.F32.Asym
import Mathri.Erf.F32.Kernel
import Mathri.F64.Word
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Special.Dawson

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerM hornerR hornerE)
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv erfIdx erfTab erfIdx_toNat div_bracket)
open Mathri.Erfc (erfcTabM erfcTabG)
open Mathri.Special.Erfcx (pvL c32_spec w32 mulN divN)
open Mathri.Special.Dawson.F32.Data (V W Q words)

-- below 1075, so that `norm_num` leaves `η = 2^-1075` alone
set_option exponentiation.threshold 1074

private theorem h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
private theorem hu : u = 1 / 2 ^ 53 := by norm_num [u]
private theorem hη : η ≤ 1 / 2 ^ 200 := Erfcx.hη1000.trans (by norm_num)

/-! ## The cells -/

private theorem cell_at {i : ℕ} (hi : i < 154) :
    (words.T.map fun T => erfTab T (BitVec.ofNat 32 i)) = W.getD i [] ∧
      isFinW (erfTab words.C (BitVec.ofNat 32 i)) = true ∧
      dq (erfTab words.C (BitVec.ofNat 32 i)) = ctr i := by
  have t := List.all_eq_true.1 F32.Cert.tables i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t
  exact ⟨t.1.1, t.1.2, t.2⟩

set_option maxRecDepth 100000 in
/-- The index, from the word `A` of `a`: `q = ⌊16a⌋`. -/
private theorem idx_nat {A : ℕ} (h1 : w716 ≤ A) (h2 : A < wCells) :
    ∃ s q : ℕ, 1021 ≤ A / 2 ^ 52 ∧ A / 2 ^ 52 ≤ 1026 ∧ s + A / 2 ^ 52 = 1071 ∧
      q = (2 ^ 52 + A % 2 ^ 52) / 2 ^ s ∧ 7 ≤ q ∧ q ≤ 160 ∧
      erfIdx (idxW (BitVec.ofNat 64 A)) = BitVec.ofNat 32 (q - 7) := by
  unfold w716 at h1; unfold wCells at h2
  set w := A / 2 ^ 29 - 7516192768 with hw
  have hI : idxW (BitVec.ofNat 64 A) = BitVec.ofNat 32 w := by
    apply BitVec.eq_of_toNat_eq
    unfold idxW
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hE1 : 1021 ≤ A / 2 ^ 52 := by omega
  have hE2 : A / 2 ^ 52 ≤ 1026 := by omega
  have e1 : w / 2 ^ 23 = A / 2 ^ 52 - 896 := by omega
  have e2 : w % 2 ^ 23 = A % 2 ^ 52 / 2 ^ 29 := by omega
  have hq : (w % 2 ^ 23 + 2 ^ 23) / 2 ^ (146 - w / 2 ^ 23) =
      (2 ^ 52 + A % 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) := by
    rw [e1, e2]
    have e3 : A % 2 ^ 52 / 2 ^ 29 + 2 ^ 23 = (2 ^ 52 + A % 2 ^ 52) / 2 ^ 29 := by omega
    rw [e3, Nat.div_div_eq_div_mul, ← pow_add,
      show 29 + (146 - (A / 2 ^ 52 - 896)) = 1071 - A / 2 ^ 52 by omega]
  have hq7 : 7 ≤ (2 ^ 52 + A % 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) ∧
      (2 ^ 52 + A % 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) ≤ 160 := by
    obtain ⟨E, hE⟩ : ∃ E, E = A / 2 ^ 52 := ⟨_, rfl⟩
    rw [← hE] at hE1 hE2 ⊢
    have hm : A % 2 ^ 52 = A - E * 2 ^ 52 := by omega
    rw [hm]
    interval_cases E <;> constructor <;> norm_num <;> omega
  refine ⟨1071 - A / 2 ^ 52, _, hE1, hE2, by omega, rfl, hq7.1, hq7.2, ?_⟩
  rw [hI]
  apply BitVec.eq_of_toNat_eq
  rw [erfIdx_toNat w (by omega) (by omega) (by omega) (by rw [hq]; exact hq7.1), hq,
    BitVec.toNat_ofNat]
  omega

/-- **The cells**: within `2^-50·F(a)`. -/
theorem cells64_spec {a : Binary64} (fa : Fin64 a) {A : ℕ} (hA : val a = wordAbs A) (h1 : w716 ≤ A)
    (h2 : A < wCells) :
    Fin64 (erfcTabM .nearest words a (erfIdx (idxW (BitVec.ofNat 64 A)))) ∧
      |val (erfcTabM .nearest words a (erfIdx (idxW (BitVec.ofNat 64 A)))) - dawsonR (val a)| ≤
        1 / 2 ^ 50 * dawsonR (val a) := by
  obtain ⟨s, q, hE1, hE2, hs, hq, hq7, hq160, hidx⟩ := idx_nat h1 h2
  unfold erfcTabM erfcTabG
  rw [hidx]
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ 52 + A % 2 ^ 52 := ⟨_, rfl⟩
  rw [← hM] at hq
  have h16 : 16 * val a = (M : ℝ) / 2 ^ s := by
    rw [hA]; unfold wordAbs
    rw [← hM, show (((A / 2 ^ 52 : ℕ) : ℤ) - 1075) = -(s : ℤ) + -4 by omega,
      zpow_add₀ (by norm_num), zpow_neg, zpow_natCast]
    norm_num; field_simp
  obtain ⟨b1, b2⟩ := div_bracket M s
  rw [← hq, ← h16] at b1 b2
  obtain ⟨n, hn⟩ : ∃ n : ℤ, val a = n * 2 ^ (-54 : ℤ) := by
    refine ⟨M * 2 ^ (A / 2 ^ 52 - 1021), ?_⟩
    rw [hA]; unfold wordAbs
    rw [← hM, show (((A / 2 ^ 52 : ℕ) : ℤ) - 1075) = ((A / 2 ^ 52 - 1021 : ℕ) : ℤ) + -54 by omega,
      zpow_add₀ (by norm_num), zpow_natCast]
    push_cast; ring
  set x := val a
  obtain ⟨hws, cf0, hcq⟩ := cell_at (i := q - 7) (by omega)
  rw [hws]
  obtain ⟨cf, cv⟩ := of_decodes (Erf.decodes_dq cf0)
  set cw := erfTab words.C (BitVec.ofNat 32 (q - 7))
  have hcv : val (f64w cw) = (2 * q + 1) / 32 := by
    show val (ExecFloat.Binary.ofNatBits cw : Binary64) = _
    rw [cv, hcq]; unfold ctr; push_cast [Nat.cast_sub hq7]; ring
  have hh : |x - (2 * q + 1) / 32| ≤ 1 / 32 := by
    rw [abs_le]; constructor <;> linarith only [b1, b2]
  have hk : x - (2 * q + 1) / 32 = ((n - (2 * q + 1) * 2 ^ 49 : ℤ) : ℝ) * 2 ^ (-54 : ℤ) := by
    rw [hn]; push_cast; ring
  have hkb : |n - (2 * (q : ℤ) + 1) * 2 ^ 49| < 2 ^ 53 := by
    have g1 : |((n - (2 * q + 1) * 2 ^ 49 : ℤ) : ℝ)| * 2 ^ (-54 : ℤ) ≤ 1 / 32 := by
      rw [← abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-54 : ℤ)), ← abs_mul, ← hk]; exact hh
    have g2 : |((n - (2 * q + 1) * 2 ^ 49 : ℤ) : ℝ)| ≤ 2 ^ 49 := by
      rw [show (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 by norm_num] at g1
      have := mul_le_mul_of_nonneg_right g1 (by norm_num : (0 : ℝ) ≤ 2 ^ 54)
      field_simp at this ⊢; linarith only [this]
    have g3 : ((|n - (2 * q + 1) * 2 ^ 49| : ℤ) : ℝ) ≤ 2 ^ 49 := by exact_mod_cast g2
    have g4 : |n - (2 * (q : ℤ) + 1) * 2 ^ 49| ≤ 2 ^ 49 := by exact_mod_cast g3
    exact lt_of_le_of_lt g4 (by norm_num)
  obtain ⟨hf, hv⟩ := subM_exact (m := .nearest) fa cf
    (by rw [hcv]; exact hh.trans (by norm_num))
    (by rw [hcv, hk]; exact onGrid_of_int _ _ hkb (by norm_num))
  rw [hcv] at hv
  obtain ⟨rf, re, -⟩ := poly_spec (by omega : q - 7 < 154)
    (fun j hj => (F32.Cert.cells_ok (by omega)).1) (F32.Cert.cells_ok (by omega)).2 .nearest hf
    (by rw [hv]; exact hh)
  have hca : (ctr (q - 7) : ℝ) + val (ExecFloat.Binary.sub a (f64w cw) .nearest) = x := by
    rw [hv]; unfold ctr; push_cast [Nat.cast_sub hq7]; ring
  rw [hca] at re
  exact ⟨rf, re⟩

/-! ## The small path -/

private theorem Q_fin : Q.all isFinW = true := by decide +kernel

private theorem small_enc : hornerE (1 / 5) (Q.map dq) +
    pabs (padd (Q.map dq) (psmul (-1) (smallL 13))) (1 / 5) +
    2 * |smallC 12| * (7 / 16) ^ (2 * 12 + 2) ≤ 2 / 2 ^ 52 := by decide +kernel

private theorem small_low : pvL (1 / 5) (Q.map dq) ≤ 6 / 7 := by decide +kernel

/-- **`2^-27 ≤ a ≤ 7/16`.** -/
theorem small64_spec {a : Binary64} (fa : Fin64 a) (hlo : 1 / 2 ^ 27 ≤ val a) (hhi : val a ≤ 7 / 16) :
    Fin64 (mul64M .nearest a (hornerM .nearest (mul64M .nearest a a) Q)) ∧
      |val (mul64M .nearest a (hornerM .nearest (mul64M .nearest a a) Q)) - dawsonR (val a)| ≤
        1 / 2 ^ 49 * dawsonR (val a) := by
  set A := val a with hA
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hlo
  have hw0 : 0 ≤ A * A := mul_self_nonneg A
  have hw1 : A * A ≤ 49 / 256 := by nlinarith only [hhi, hA0]
  have hη := hη
  obtain ⟨wf, we⟩ := mulN fa fa (by
    rw [← hA, abs_of_nonneg hw0]; exact (hw1.trans (by norm_num)).trans big_le_posMax)
  rw [← hA, abs_of_nonneg hw0, hu] at we
  set w := ExecFloat.Binary.mul a a .nearest
  have we' : |val w - A * A| ≤ 1 / 2 ^ 55 := by
    have : (1 : ℝ) / 2 ^ 53 * (49 / 256) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 55 := by norm_num
    linarith only [we, hw1, hη, this]
  have hwR : |val w| ≤ ((1 / 5 : ℚ) : ℝ) := by
    have := abs_sub_abs_le_abs_sub (val w) (A * A)
    rw [abs_of_nonneg hw0] at this
    push_cast; linarith only [this, we', hw1, show (1 : ℝ) / 2 ^ 55 ≤ 1 / 1000 by norm_num]
  have hAR : |A * A| ≤ ((1 / 5 : ℚ) : ℝ) := by
    rw [abs_of_nonneg hw0]; push_cast; linarith only [hw1]
  obtain ⟨Sf, Se⟩ := Erf.hornerM_HornerErr .nearest (R := 1 / 5) (by norm_num) (by norm_num) wf hwR
    (forall₂_dq Q_fin) (by decide +kernel) (by decide)
  rw [hornerR_eq_pv] at Se
  have hser := abs_small_sub_le 12 (X := 7 / 16) hA0.le (by push_cast; exact hhi)
  rw [pow_two] at hser
  have hc := abs_pv_le hAR (padd (Q.map dq) (psmul (-1) (smallL 13)))
  rw [pv_padd, pv_psmul] at hc
  have he := (Rat.cast_le (K := ℝ)).2 small_enc
  have hl := (Rat.cast_le (K := ℝ)).2 small_low
  have hl0 : (0 : ℝ) ≤ (pvL (1 / 5) (Q.map dq) : ℚ) := by
    exact_mod_cast (show (0 : ℚ) ≤ pvL (1 / 5) (Q.map dq) by decide +kernel)
  have hL := Mathri.Special.Erfcx.abs_pv_sub_le (R := 1 / 5) hwR hAR (Q.map dq)
  have hL2 := mul_le_mul we' hl hl0 (by positivity)
  have hQ := Mathri.Special.Erfcx.abs_pv_sub_le (R := 1 / 5) (a := A * A) (b := 0) hAR
    (by rw [abs_zero]; push_cast; norm_num) (Q.map dq)
  have e0 : pv (Q.map dq) 0 = 1 := by
    have : (Q.map dq).headD 0 = 1 := by decide +kernel
    obtain ⟨c, l, hc⟩ : ∃ c l, Q.map dq = c :: l := ⟨_, _, rfl⟩
    rw [hc] at this ⊢
    simp only [List.headD_cons] at this
    simp [this]
  rw [e0, sub_zero, abs_of_nonneg hw0] at hQ
  have hQ2 := mul_le_mul hw1 hl hl0 (by norm_num)
  have hhE : (0 : ℝ) ≤ pabs (padd (Q.map dq) (psmul (-1) (smallL 13))) (1 / 5) := by
    have : (0 : ℚ) ≤ pabs (padd (Q.map dq) (psmul (-1) (smallL 13))) (1 / 5) :=
      pabs_nonneg (by norm_num) _
    exact_mod_cast this
  have hc12 : (0 : ℝ) ≤ 2 * |(smallC 12 : ℝ)| * (7 / 16) ^ (2 * 12 + 2) := by positivity
  push_cast at he hser hc Se hL2 hQ2
  rw [neg_one_mul, ← sub_eq_add_neg] at hc
  set S := hornerM .nearest w Q
  set F := dawsonR A
  have h1 : |A * val S - F| ≤ A * (9 / 4 / 2 ^ 52) := by
    have t1 := abs_sub_le (A * val S) (A * pv (smallL (12 + 1)) (A * A)) F
    have t2 : |A * val S - A * pv (smallL (12 + 1)) (A * A)| ≤
        A * (hornerE (1 / 5) (Q.map dq) + 1 / 2 ^ 55 +
          pabs (padd (Q.map dq) (psmul (-1) (smallL 13))) (1 / 5)) := by
      rw [← mul_sub, abs_mul, abs_of_pos hA0]
      refine mul_le_mul_of_nonneg_left ?_ hA0.le
      have t3 := abs_sub_le (val S) (pv (Q.map dq) (val w)) (pv (smallL (12 + 1)) (A * A))
      have t4 := abs_sub_le (pv (Q.map dq) (val w)) (pv (Q.map dq) (A * A))
        (pv (smallL (12 + 1)) (A * A))
      norm_num at hL2 ⊢
      linarith only [t3, t4, Se, hc, hL, hL2]
    have t4 := mul_le_mul_of_nonneg_left he hA0.le
    norm_num at t2 t4 hser t1 ⊢
    linarith only [t1, t2, t4, hser, hA0]
  have hS : |val S - 1| ≤ 1 / 5 := by
    have t3 := abs_sub_le (val S) (pv (Q.map dq) (val w)) 1
    have t4 := abs_sub_le (pv (Q.map dq) (val w)) (pv (Q.map dq) (A * A)) 1
    norm_num at hL2 hQ2 he ⊢
    linarith only [t3, t4, Se, hL, hL2, hQ, hQ2, he, hhE, hc12]
  obtain ⟨s1, s2⟩ := abs_le.1 hS
  have hAS0 : 4 / 5 * A ≤ A * val S := by
    have := mul_le_mul_of_nonneg_left (show 4 / 5 ≤ val S by linarith only [s1]) hA0.le
    linarith only [this]
  have hAS1 : A * val S ≤ 6 / 5 * A := by
    have := mul_le_mul_of_nonneg_left (show val S ≤ 6 / 5 by linarith only [s2]) hA0.le
    linarith only [this]
  have hASa : |A * val S| = A * val S := abs_of_nonneg (by linarith only [hAS0, hA0])
  obtain ⟨yf, ye⟩ := mulN fa Sf (by
    rw [← hA, hASa]
    exact le_trans (by linarith only [hAS1, hhi])
      ((by norm_num : (1 : ℝ) ≤ 2 ^ (1023 : ℤ)).trans big_le_posMax))
  rw [← hA, hASa, hu] at ye
  refine ⟨yf, ?_⟩
  have t := abs_sub_le (val (mul64M .nearest a S)) (A * val S) F
  have hF : 3 / 4 * A ≤ F := by
    have := (abs_le.1 h1).2; norm_num at this; linarith only [this, hAS0, hA0]
  have hη2 : η ≤ 1 / 2 ^ 60 * A := by
    have h3 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 27) := by norm_num
    have h4 := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
    linarith only [h3, h4, hη]
  generalize η = z at *
  norm_num at ye h1 hη2 ⊢
  linarith only [t, ye, h1, hη2, hAS1, hF, hA0]

/-! ## Large `a` -/

private theorem asymP_fin : asymP.all isFinW = true := by decide +kernel

private theorem far_enc : hornerE (318 / 1000) (asymP.map dq) +
    pabs (padd (asymP.map dq) (psmul (-1) (asymL 13))) (318 / 1000) ≤ 5 / 2 / 2 ^ 52 := by
  decide +kernel

private theorem half_spec : Fin64 (f64w wHalf) ∧ val (f64w wHalf) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; push_cast; ring⟩

private theorem far_low : pvL (318 / 1000) (asymL 13) ≤ 6 / 100 := by decide +kernel

private theorem far_low0 : (0 : ℝ) ≤ (pvL (318 / 1000) (asymL 13) : ℚ) := by
  exact_mod_cast (show (0 : ℚ) ≤ pvL (318 / 1000) (asymL 13) by decide +kernel)

/-- The expansion against 1. -/
private theorem far_one {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ 317 / 1000) :
    |pv (asymL 13) r - 1| ≤ r * (6 / 100) := by
  have h := Mathri.Special.Erfcx.abs_pv_sub_le (R := 318 / 1000) (a := r) (b := 0)
    (by rw [abs_of_nonneg h0]; push_cast; linarith only [h])
    (by rw [abs_zero]; push_cast; norm_num) (asymL 13)
  have e0 : pv (asymL 13) 0 = 1 := by
    have : (asymL 13).headD 0 = 1 := by decide +kernel
    obtain ⟨c, l, hc⟩ : ∃ c l, asymL 13 = c :: l := ⟨_, _, rfl⟩
    rw [hc] at this ⊢
    simp only [List.headD_cons] at this
    simp [this]
  have hl := (Rat.cast_le (K := ℝ)).2 far_low
  push_cast at hl
  rw [e0, sub_zero, abs_of_nonneg h0] at h
  exact h.trans (mul_le_mul_of_nonneg_left hl h0)

/-- `(1/2)/a`. -/
private theorem half_div {a : Binary64} (fa : Fin64 a) (h : 1 ≤ val a) :
    Fin64 (div64M .nearest (f64w wHalf) a) ∧
      |val (div64M .nearest (f64w wHalf) a) - 1 / 2 / val a| ≤ 1 / 2 ^ 53 * (1 / 2 / val a) + η := by
  obtain ⟨pf, pv'⟩ := half_spec
  have ha0 : 0 < val a := by linarith only [h]
  have hq : 0 < 1 / 2 / val a := by positivity
  have hq1 : 1 / 2 / val a ≤ 1 := by rw [div_le_one ha0]; linarith only [h]
  obtain ⟨f, e⟩ := divN pf fa ha0.ne' (by
    rw [pv', abs_of_pos hq, h1023]; exact hq1.trans (by norm_num))
  rw [pv', abs_of_pos hq, hu] at e
  exact ⟨f, e⟩

/-- **`10.0625 ≤ a ≤ 2^30`.** -/
theorem far64_spec {x : Binary64} (fx : Fin64 x) (hlo : 161 / 16 ≤ val x) (hhi : val x ≤ 2 ^ 30) :
    Fin64 (farM .nearest x) ∧
      |val (farM .nearest x) - dawsonR (val x)| ≤ 1 / 2 ^ 49 * dawsonR (val x) := by
  obtain ⟨tf, te⟩ := half_div fx (by linarith only [hlo])
  have hη := hη
  unfold farM
  set a := val x with ha
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) hlo
  have hsq : 0 < a * a := by positivity
  have hs1 : 101 ≤ a * a := by nlinarith only [hlo]
  have hs2 : a * a ≤ 2 ^ 60 := by
    have := mul_le_mul hhi hhi ha0.le (by positivity); norm_num at this ⊢; linarith only [this]
  obtain ⟨sf, se⟩ := mulN fx fx (by
    rw [← ha, abs_of_pos hsq]; exact (hs2.trans (by norm_num)).trans big_le_posMax)
  rw [← ha, abs_of_pos hsq, hu] at se
  set s := ExecFloat.Binary.mul x x .nearest
  have se' : |val s - a * a| ≤ 101 / 100 / 2 ^ 53 * (a * a) := by
    norm_num at se hη ⊢; linarith only [se, hη, hs1]
  obtain ⟨p1, p2⟩ := abs_le.1 se'
  have hs3 : 10095 / 100 ≤ val s := by norm_num at p1 ⊢; linarith only [p1, hs1]
  have hs0 : 0 < val s := by linarith only [hs3]
  obtain ⟨cf, cv⟩ := c32_spec
  have hv1 : 32 / (a * a) ≤ 317 / 1000 := by
    rw [div_le_iff₀ hsq]; nlinarith only [hlo]
  have hv0 : 0 < 32 / (a * a) := by positivity
  have hq0 : 0 < 32 / val s := by positivity
  have hq1 : 32 / val s ≤ 3171 / 10000 := by
    rw [div_le_iff₀ hs0]; linarith only [hs3]
  have hd : |32 / val s - 32 / (a * a)| ≤ 101 / 100 / 2 ^ 53 * (3171 / 10000) := by
    have e : 32 / val s - 32 / (a * a) = -(val s - a * a) / (a * a) * (32 / val s) := by
      field_simp; ring
    rw [e, abs_mul, abs_div, abs_neg, abs_of_pos hsq, abs_of_pos hq0]
    refine mul_le_mul ?_ hq1 hq0.le (by positivity)
    rw [div_le_iff₀ hsq]; exact se'
  obtain ⟨vf, ve⟩ := divN cf sf hs0.ne' (by
    rw [cv, abs_of_pos hq0, h1023]; exact hq1.trans (by norm_num))
  rw [cv, abs_of_pos hq0, hu] at ve
  set v := ExecFloat.Binary.div (f64w w32) s .nearest
  have ve' : |val v - 32 / (a * a)| ≤ 1 / 2 ^ 53 := by
    have h3 := abs_sub_le (val v) (32 / val s) (32 / (a * a))
    norm_num at h3 hd ve hη ⊢; linarith only [h3, hd, ve, hη, hq1]
  have hvR : |val v| ≤ ((318 / 1000 : ℚ) : ℝ) := by
    have := abs_sub_abs_le_abs_sub (val v) (32 / (a * a))
    rw [abs_of_pos hv0] at this
    push_cast; linarith only [this, ve', hv1, show (1 : ℝ) / 2 ^ 53 ≤ 1 / 1000 by norm_num]
  have hVR : |32 / (a * a)| ≤ ((318 / 1000 : ℚ) : ℝ) := by
    rw [abs_of_pos hv0]; push_cast; linarith only [hv1]
  obtain ⟨Sf, Se⟩ := Erf.hornerM_HornerErr .nearest (R := 318 / 1000) (by norm_num) (by norm_num) vf
    hvR (forall₂_dq asymP_fin) (by decide +kernel) (by decide)
  rw [hornerR_eq_pv] at Se
  have hc := abs_pv_le hvR (padd (asymP.map dq) (psmul (-1) (asymL 13)))
  rw [pv_padd, pv_psmul] at hc
  have he := (Rat.cast_le (K := ℝ)).2 far_enc
  have hL := Mathri.Special.Erfcx.abs_pv_sub_le (R := 318 / 1000) hvR hVR (asymL 13)
  have hLb := (Rat.cast_le (K := ℝ)).2 far_low
  have hL2 := mul_le_mul ve' hLb far_low0 (by positivity)
  have hser := far_series hlo
  rw [pow_two] at hser
  set S := hornerM .nearest v asymP
  set G := 2 * a * dawsonR a with hG
  have hSG : |val S - G| ≤ 3 / 2 ^ 52 := by
    have t1 := abs_sub_le (val S) (pv (asymL 13) (val v)) G
    have t2 := abs_sub_le (val S) (pv (asymP.map dq) (val v)) (pv (asymL 13) (val v))
    have t3 := abs_sub_le (pv (asymL 13) (val v)) (pv (asymL 13) (32 / (a * a))) G
    push_cast at he hc hL2
    rw [neg_one_mul, ← sub_eq_add_neg] at hc
    norm_num at he hL2 hser ⊢
    linarith only [t1, t2, t3, Se, hc, he, hL, hL2, hser]
  have hP1 := far_one hv0.le hv1
  obtain ⟨q1, q2⟩ := abs_le.1 hser
  obtain ⟨q3, q4⟩ := abs_le.1 hP1
  norm_num at q1 q2
  have hG1 : 97 / 100 ≤ G := by linarith only [q2, q3, hv1]
  have hG2 : G ≤ 103 / 100 := by linarith only [q1, q4, hv1]
  have hG0 : 0 < G := by linarith only [hG1]
  have hSrel : |val S - G| ≤ 31 / 10 / 2 ^ 52 * G := by
    have := mul_le_mul_of_nonneg_left hG1 (by positivity : (0 : ℝ) ≤ 31 / 10 / 2 ^ 52)
    exact hSG.trans (le_trans (by norm_num) this)
  -- t
  have hT0 : 0 < 1 / 2 / a := by positivity
  have hTlo : 1 / 2 ^ 31 ≤ 1 / 2 / a := by
    calc (1 : ℝ) / 2 ^ 31 = 1 / 2 / 2 ^ 30 := by norm_num
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) ha0 hhi
  have hT1 : 1 / 2 / a ≤ 1 := by rw [div_le_one ha0]; linarith only [hlo]
  have te' : |val (div64M .nearest (f64w wHalf) x) - 1 / 2 / a| ≤ 1 / 2 ^ 52 * (1 / 2 / a) := by
    generalize 1 / 2 / a = T at *
    norm_num at te hη hTlo ⊢; linarith only [te, hη, hTlo]
  set t := div64M .nearest (f64w wHalf) x
  have hTG : 1 / 2 ^ 1000 ≤ 1 / 2 / a * G := by
    have := mul_le_mul hTlo hG1 (by norm_num) hT0.le
    exact le_trans (by norm_num) this
  have hpn := Erfcx.prod_near hT0 hG0 (by positivity) (by positivity) (by norm_num) (by norm_num) te'
    hSrel
  obtain ⟨yf, ye⟩ := mulN tf Sf (by
    have h3 := abs_sub_abs_le_abs_sub (val t * val S) (1 / 2 / a * G)
    rw [abs_of_pos (mul_pos hT0 hG0)] at h3
    have h4 : 1 / 2 / a * G ≤ 1 * 2 := mul_le_mul hT1 (by linarith only [hG2]) hG0.le (by norm_num)
    have h5 : (1 / 2 ^ 52 + 31 / 10 / 2 ^ 52 + 1 / 2 ^ 98) * (1 / 2 / a * G) ≤ 1 * (1 * 2) :=
      mul_le_mul (by norm_num) h4 (mul_pos hT0 hG0).le (by norm_num)
    exact le_trans (by linarith only [h3, h4, h5, hpn])
      (le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ (1023 : ℤ)) big_le_posMax))
  have hy := Erfcx.mul_rel hT0 hG0 (by positivity) (by positivity) (by norm_num) (by norm_num) te'
    hSrel ye hTG
  have e : 1 / 2 / a * G = dawsonR a := by rw [hG]; field_simp
  rw [e] at hy
  exact ⟨yf, hy.trans (mul_le_mul_of_nonneg_right (by norm_num) (dawsonR_pos ha0).le)⟩

/-- **`2^30 ≤ a`**, where the result may be subnormal. -/
theorem huge64_spec {x : Binary64} (fx : Fin64 x) (h : 2 ^ 30 ≤ val x) :
    Fin64 (div64M .nearest (f64w wHalf) x) ∧
      |val (div64M .nearest (f64w wHalf) x) - dawsonR (val x)| ≤
        2 ^ (4 : ℤ) * ulp (dawsonR (val x)) := by
  obtain ⟨tf, te⟩ := half_div fx (le_trans (by norm_num) h)
  refine ⟨tf, ?_⟩
  set a := val x
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) h
  have hser := far_series (x := a) (le_trans (by norm_num) h)
  have hr0 : 0 < 32 / a ^ 2 := by positivity
  have hr : 32 / a ^ 2 ≤ 1 / 2 ^ 55 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rw [div_le_iff₀ (by positivity)]; norm_num at this ⊢; linarith only [this]
  have h1 := far_one hr0.le (hr.trans (by norm_num))
  have hF := dawsonR_pos ha0
  set F := dawsonR a
  have hT0 : 0 < 1 / 2 / a := by positivity
  have hG : |2 * a * F - 1| ≤ 1 / 2 ^ 54 := by
    have t := abs_sub_le (2 * a * F) (pv (asymL 13) (32 / a ^ 2)) 1
    rw [abs_sub_comm (2 * a * F) (pv (asymL 13) (32 / a ^ 2))] at t
    norm_num at t hser h1 hr ⊢; linarith only [t, hser, h1, hr]
  have hTF : |1 / 2 / a - F| ≤ 1 / 2 ^ 54 * (1 / 2 / a) := by
    have e : 1 / 2 / a - F = -(2 * a * F - 1) * (1 / 2 / a) := by field_simp; ring
    rw [e, abs_mul, abs_neg, abs_of_pos hT0]
    exact mul_le_mul_of_nonneg_right hG hT0.le
  have h2 := (abs_le.1 hTF).2
  have hU := ulp_ge F
  rw [abs_of_pos hF, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hU
  have u2 := ulp64_ge_min F
  have hη2 : 2 * η = 2 ^ (-1074 : ℤ) := by
    rw [show η = 2 ^ (-1075 : ℤ) from rfl, show (-1074 : ℤ) = -1075 + 1 by norm_num,
      zpow_add₀ (by norm_num)]; ring
  rw [← hη2] at u2
  have t := abs_sub_le (val (div64M .nearest (f64w wHalf) x)) (1 / 2 / a) F
  rw [show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num]
  have hη0 : 0 ≤ η := by positivity
  generalize η = z at *
  generalize 1 / 2 / a = T at *
  norm_num at te hTF h2 hU ⊢
  linarith only [te, hTF, h2, hU, u2, t, hF, hη0, hT0]

end Mathri.Special.Dawson
