/-
The cells of the accurate path of the binary64 `erf_cr` (`Mathri.Erf.eaCell`) against `erf`:

* `hS`: Horner's scheme on signed coefficients `A_k`, every product floored, in `v = Zt/2^68`; it is
  within `16/15` of `Σ A_k·v^k` for `v < 1/16` (`hS_err`) and at most `hB` in magnitude (`hS_le`);
* `eaHor_eq`: the scheme modulo `2^128` (`Mathri.Erf.eaHor`) is `hS` modulo `2^128`, when every
  partial sum stays below `2^127` (`horOK`);
* `ACell64.ok`: a cell `i` whose polynomial `Σ A_k·v^k/2^126` is within `2^-126` of
  `erf(i/16 + v)` on `0 ≤ v ≤ 1/16` (`erfCellErrK`, on `h = v - 1/32` around `(2i + 1)/32`),
  with the bounds of `horOK` (`ACell64.ok_spec`).
-/
module

public import Mathri.Real.ErfK
public import Mathri.Erf.F64.CR.Acc

@[expose] public section

namespace Mathri.Erf

open Mathri.Real FloatLib.Numerics

set_option exponentiation.threshold 2000

/-! ## Horner's scheme on signed coefficients -/

/-- `A₀ + ⌊Zt·(A₁ + ⌊Zt·(…)/2^68⌋)/2^68⌋`. -/
def hS (Zt : ℕ) : List ℤ → ℤ
  | [] => 0
  | [a] => a
  | a :: a' :: as => a + (Zt : ℤ) * hS Zt (a' :: as) / 2 ^ 68

/-- A bound on `|hS Zt as|` for `Zt < 2^64`. -/
def hB : List ℤ → ℕ
  | [] => 0
  | [a] => a.natAbs
  | a :: a' :: as => a.natAbs + hB (a' :: as) / 16 + 1

/-- Every partial sum's bound is below `2^127`. -/
def horOK : List ℤ → Bool
  | [] => true
  | a :: as => decide (hB (a :: as) < 2 ^ 127) && horOK as

/-- The floor of a product by `Zt/2^68`, within `1`. -/
private theorem floor_mul_bounds (Zt : ℕ) (H : ℤ) :
    ((Zt : ℤ) * H / 2 ^ 68 : ℤ) * 2 ^ 68 ≤ (Zt : ℤ) * H ∧
      (Zt : ℤ) * H < ((Zt : ℤ) * H / 2 ^ 68 + 1) * 2 ^ 68 := by
  constructor
  · exact Int.ediv_mul_le _ (by norm_num)
  · exact Int.lt_ediv_add_one_mul_self _ (by norm_num : (0 : ℤ) < 2 ^ 68)

theorem hS_le {Zt : ℕ} (hZ : Zt < 2 ^ 64) : ∀ as : List ℤ, |hS Zt as| ≤ (hB as : ℤ)
  | [] => by simp [hS, hB]
  | [a] => by simp [hS, hB]
  | a :: a' :: as => by
      have ih := hS_le hZ (a' :: as)
      simp only [hS, hB]
      set H := hS Zt (a' :: as)
      set B := hB (a' :: as)
      obtain ⟨f1, f2⟩ := floor_mul_bounds Zt H
      set q := (Zt : ℤ) * H / 2 ^ 68
      have hZ' : (Zt : ℤ) < 2 ^ 64 := by exact_mod_cast hZ
      have hZ0 : (0 : ℤ) ≤ Zt := Int.natCast_nonneg _
      rw [abs_le] at ih
      have hB16 : (B : ℤ) < 16 * ((B / 16 : ℕ) : ℤ) + 16 := by
        have : B < 16 * (B / 16) + 16 := by omega
        exact_mod_cast this
      have pa : |(Zt : ℤ) * H| ≤ 2 ^ 64 * B := by
        rw [abs_mul, abs_of_nonneg hZ0]
        exact mul_le_mul hZ'.le (abs_le.2 ih) (abs_nonneg _) (by norm_num)
      obtain ⟨p2, p1⟩ := abs_le.1 pa
      have haa : |a| = (a.natAbs : ℤ) := Int.abs_eq_natAbs a
      have ha1 : -(a.natAbs : ℤ) ≤ a := by rw [← haa]; exact neg_abs_le a
      have ha2 : a ≤ (a.natAbs : ℤ) := by rw [← haa]; exact le_abs_self a
      rw [abs_le]
      push_cast
      generalize (Zt : ℤ) * H = X at f1 f2 p1 p2
      constructor <;> omega

/-- The exact sum `Σ A_k·v^k` of integer coefficients. -/
noncomputable def pvZ (as : List ℤ) (v : ℝ) : ℝ := pv (as.map fun a : ℤ => (a : ℚ)) v

theorem pvZ_cons (a : ℤ) (as : List ℤ) (v : ℝ) : pvZ (a :: as) v = a + v * pvZ as v := by
  simp [pvZ]

/-- **Horner's scheme with floors** is within `16/15` of the sum, for `v = Zt/2^68 ≤ 1/16`. -/
theorem hS_err {Zt : ℕ} (hZ : Zt < 2 ^ 64) : ∀ as : List ℤ,
    |(hS Zt as : ℝ) - pvZ as ((Zt : ℝ) / 2 ^ 68)| ≤ 16 / 15
  | [] => by simp [hS, pvZ]; norm_num
  | [a] => by simp [hS, pvZ]; norm_num
  | a :: a' :: as => by
      have ih := hS_err hZ (a' :: as)
      simp only [hS]
      rw [pvZ_cons]
      set H := hS Zt (a' :: as)
      set S := pvZ (a' :: as) ((Zt : ℝ) / 2 ^ 68)
      obtain ⟨f1, f2⟩ := floor_mul_bounds Zt H
      set q := (Zt : ℤ) * H / 2 ^ 68
      have g1 : (q : ℝ) * 2 ^ 68 ≤ (Zt : ℝ) * H := by exact_mod_cast f1
      have g2 : (Zt : ℝ) * H < ((q : ℝ) + 1) * 2 ^ 68 := by exact_mod_cast f2
      have hv0 : (0 : ℝ) ≤ (Zt : ℝ) / 2 ^ 68 := by positivity
      have hv1 : (Zt : ℝ) / 2 ^ 68 ≤ 1 / 16 := by
        rw [div_le_iff₀ (by norm_num)]
        have : (Zt : ℝ) < 2 ^ 64 := by exact_mod_cast hZ
        linarith only [this]
      have e1 : |(q : ℝ) - (Zt : ℝ) / 2 ^ 68 * H| ≤ 1 := by
        rw [abs_le]; constructor
        · have : (Zt : ℝ) / 2 ^ 68 * H < q + 1 := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num)]; exact g2
          linarith only [this]
        · have : (q : ℝ) ≤ (Zt : ℝ) / 2 ^ 68 * H := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; exact g1
          linarith only [this]
      have e2 : |(Zt : ℝ) / 2 ^ 68 * (H - S)| ≤ 1 / 16 * (16 / 15) := by
        rw [abs_mul, abs_of_nonneg hv0]
        exact mul_le_mul hv1 ih (abs_nonneg _) (by norm_num)
      have hsplit : ((a + q : ℤ) : ℝ) - (a + (Zt : ℝ) / 2 ^ 68 * S) =
          ((q : ℝ) - (Zt : ℝ) / 2 ^ 68 * H) + (Zt : ℝ) / 2 ^ 68 * (H - S) := by push_cast; ring
      rw [hsplit]
      calc _ ≤ |(q : ℝ) - (Zt : ℝ) / 2 ^ 68 * H| + |(Zt : ℝ) / 2 ^ 68 * (H - S)| := abs_add_le _ _
        _ ≤ 16 / 15 := by linarith only [e1, e2]

/-! ## The scheme modulo `2^128` -/

private theorem horOK_cons {a : ℤ} {as : List ℤ} :
    horOK (a :: as) = true ↔ hB (a :: as) < 2 ^ 127 ∧ horOK as = true := by simp [horOK]

/-- One step modulo `2^128`, from the signed one. -/
private theorem step_mod {Zt : ℕ} (hZ : Zt < 2 ^ 64) {a H : ℤ} (hH : |H| < 2 ^ 127) :
    (((a % 2 ^ 128).toNat + Zt * (H % 2 ^ 128).toNat / 2 ^ 68 +
        (if 2 ^ 127 ≤ (H % 2 ^ 128).toNat then (2 ^ 128 - Zt * 2 ^ 60) % 2 ^ 128 else 0)) % 2 ^ 128 : ℕ) =
      ((a + (Zt : ℤ) * H / 2 ^ 68) % 2 ^ 128).toNat := by
  have hZ60 : Zt * 2 ^ 60 < 2 ^ 128 := by
    calc Zt * 2 ^ 60 < 2 ^ 64 * 2 ^ 60 := Nat.mul_lt_mul_of_pos_right hZ (by positivity)
      _ ≤ 2 ^ 128 := by norm_num
  rw [abs_lt] at hH
  have hAn : (((a % 2 ^ 128).toNat : ℕ) : ℤ) = a % 2 ^ 128 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  -- the sum before the residue, as an integer
  have key : ∃ k : ℤ, (((a % 2 ^ 128).toNat + Zt * (H % 2 ^ 128).toNat / 2 ^ 68 +
      (if 2 ^ 127 ≤ (H % 2 ^ 128).toNat then (2 ^ 128 - Zt * 2 ^ 60) % 2 ^ 128 else 0) : ℕ) : ℤ) =
      a % 2 ^ 128 + (Zt : ℤ) * H / 2 ^ 68 + k * 2 ^ 128 := by
    rcases le_or_gt 0 H with h0 | h0
    · have hHm : H % 2 ^ 128 = H := Int.emod_eq_of_lt h0 (by linarith only [hH.2])
      have hHn : ((H.toNat : ℕ) : ℤ) = H := Int.toNat_of_nonneg h0
      have hlt : ¬ (2 ^ 127 ≤ H.toNat) := by
        intro h; have : (2 ^ 127 : ℤ) ≤ H := by rw [← hHn]; exact_mod_cast h
        linarith only [this, hH.2]
      refine ⟨0, ?_⟩
      rw [hHm, ite_eq_right_iff.2 (fun h => absurd h hlt), Nat.add_zero, Nat.cast_add,
        Int.natCast_div, Nat.cast_mul, hAn, hHn]
      norm_num
    · have hp : (0 : ℤ) ≤ H + 2 ^ 128 := by linarith only [hH.1]
      have hHm : H % 2 ^ 128 = H + 2 ^ 128 := by
        rw [← Int.add_mul_emod_self_right H 1, one_mul]
        exact Int.emod_eq_of_lt hp (by linarith only [h0])
      have hHn : (((H + 2 ^ 128).toNat : ℕ) : ℤ) = H + 2 ^ 128 := Int.toNat_of_nonneg hp
      have hge : 2 ^ 127 ≤ (H + 2 ^ 128).toNat := by
        have : (2 ^ 127 : ℤ) ≤ (((H + 2 ^ 128).toNat : ℕ) : ℤ) := by rw [hHn]; linarith only [hH.1]
        exact_mod_cast this
      rw [hHm]
      simp only [hge, ↓reduceIte]
      rcases Nat.eq_zero_or_pos Zt with hz | hz
      · refine ⟨0, ?_⟩
        subst hz
        simp only [Nat.zero_div, Nat.sub_zero, Nat.mod_self, Nat.cast_zero,
          zero_mul, Int.zero_ediv, add_zero]
        exact hAn
      refine ⟨1, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega : 2 ^ 128 - Zt * 2 ^ 60 < 2 ^ 128), Nat.cast_add, Nat.cast_add,
        Int.natCast_div, Nat.cast_mul, hAn, hHn, Nat.cast_sub hZ60.le]
      have hd : (Zt : ℤ) * (H + 2 ^ 128) / 2 ^ 68 = (Zt : ℤ) * H / 2 ^ 68 + Zt * 2 ^ 60 := by
        rw [show (Zt : ℤ) * (H + 2 ^ 128) = Zt * H + (Zt * 2 ^ 60) * 2 ^ 68 by ring,
          Int.add_mul_ediv_right _ _ (by norm_num)]
      simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]
      rw [hd]; ring
  obtain ⟨k, hk⟩ := key
  have h2 : ((((a % 2 ^ 128).toNat + Zt * (H % 2 ^ 128).toNat / 2 ^ 68 +
      (if 2 ^ 127 ≤ (H % 2 ^ 128).toNat then (2 ^ 128 - Zt * 2 ^ 60) % 2 ^ 128 else 0)) % 2 ^ 128 : ℕ) : ℤ) =
      (a + (Zt : ℤ) * H / 2 ^ 68) % 2 ^ 128 := by
    rw [Int.natCast_emod, hk]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [Int.add_mul_emod_self_right]
    rw [Int.add_comm (a % 2 ^ 128), Int.add_emod_emod, Int.add_comm]
  have := congrArg Int.toNat h2
  rwa [Int.toNat_natCast] at this

/-- **The scheme modulo `2^128` is the signed one** modulo `2^128`. -/
theorem eaHor_eq {Zt : ℕ} (hZ : Zt < 2 ^ 64) : ∀ as : List ℤ, horOK as = true →
    eaHor Zt (as.map fun a : ℤ => (a % 2 ^ 128).toNat) = (hS Zt as % 2 ^ 128).toNat
  | [], _ => by simp [eaHor, hS]
  | [a], _ => by simp [eaHor, hS]
  | a :: a' :: as, h => by
      obtain ⟨-, h'⟩ := horOK_cons.1 h
      have ih := eaHor_eq hZ (a' :: as) h'
      have hb := hS_le hZ (a' :: as)
      have hb' : hB (a' :: as) < 2 ^ 127 := (horOK_cons.1 h').1
      have hH : |hS Zt (a' :: as)| < 2 ^ 127 :=
        lt_of_le_of_lt hb (by exact_mod_cast hb')
      simp only [List.map_cons] at ih ⊢
      simp only [eaHor, hS]
      rw [ih]
      exact step_mod hZ hH

/-- `hS` is below `2^127` in magnitude, so its residue is itself when it is not negative. -/
theorem hS_mod {Zt : ℕ} (hZ : Zt < 2 ^ 64) {as : List ℤ} (h : horOK as = true)
    (h0 : 0 ≤ hS Zt as) : ((hS Zt as % 2 ^ 128).toNat : ℤ) = hS Zt as := by
  have hb := hS_le hZ as
  have hlt : hS Zt as < 2 ^ 128 := by
    cases as with
    | nil => simp [hS]
    | cons a as =>
        have := (horOK_cons.1 h).1
        have : (hB (a :: as) : ℤ) < 2 ^ 127 := by exact_mod_cast this
        linarith only [this, le_abs_self (hS Zt (a :: as)), hb]
  rw [Int.emod_eq_of_lt h0 hlt, Int.toNat_of_nonneg h0]

/-! ## The cells -/

/-- A cell of the accurate path: its index `i`, its coefficients `A_k` (`P(v) = Σ A_k·v^k/2^126`)
and the parameters of its check (`erfCellErrK`). -/
structure ACell64 where
  i : ℕ
  A : List ℤ
  M : ℕ
  n : ℕ
  m : ℕ

namespace ACell64

/-- `P` in `v`, as rationals. -/
def P (e : ACell64) : List ℚ := e.A.map fun a : ℤ => (a : ℚ) / 2 ^ 126

/-- The bound on `|P(v) - erf(i/16 + v)|`, `0 ≤ v ≤ 1/16`. -/
def err (e : ACell64) : ℚ :=
  erfCellErrK 160 ((2 * e.i + 1) / 32) (1 / 32) (pshift e.P (1 / 32)) e.M e.n e.m

/-- `2^-126`. -/
def eB : ℚ := 1 / 2 ^ 126

/-- The checks of a cell. -/
def ok (e : ACell64) : Bool :=
  decide (0 < e.M) && decide (0 < e.m) &&
    decide (pabs (erfU ((2 * e.i + 1) / 32)) (1 / 32) ≤ 1) && decide (e.err ≤ eB) && horOK e.A

end ACell64

private theorem pv_div (as : List ℤ) (v : ℝ) :
    pv (as.map fun a : ℤ => (a : ℚ) / 2 ^ 126) v = pvZ as v / 2 ^ 126 := by
  induction as with
  | nil => simp [pvZ]
  | cons a as ih =>
      rw [List.map_cons, pv_cons, ih, pvZ_cons]; push_cast; ring

/-- **A cell**: `Σ A_k·v^k` is within `2^-126·2^126 = 1` of `erf(i/16 + v)·2^126`. -/
theorem ACell64.ok_spec {e : ACell64} (hok : e.ok = true) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 16) :
    |pvZ e.A v - erf ((e.i : ℝ) / 16 + v) * 2 ^ 126| ≤ 1 := by
  simp only [ACell64.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hM, hm⟩, hU⟩, hE⟩, -⟩ := hok
  have hh : |v - 1 / 32| ≤ ((1 / 32 : ℚ) : ℝ) := by
    rw [abs_le]; push_cast; constructor <;> linarith only [hv0, hv1]
  have h := abs_sub_erf_le_cellErrK 160 hM hm hU hh (P := pshift e.P (1 / 32)) (n := e.n)
  rw [pv_pshift] at h
  have e1 : (((1 / 32 : ℚ)) : ℝ) + (v - 1 / 32) = v := by push_cast; ring
  have e2 : (((2 * e.i + 1) / 32 : ℚ) : ℝ) + (v - 1 / 32) = (e.i : ℝ) / 16 + v := by push_cast; ring
  rw [e1, e2, ACell64.P, pv_div] at h
  have hE' : ((e.err : ℚ) : ℝ) ≤ 1 / 2 ^ 126 := by
    have := (Rat.cast_le (K := ℝ)).2 hE
    simpa [ACell64.eB] using this
  have h' : |pvZ e.A v / 2 ^ 126 - erf ((e.i : ℝ) / 16 + v)| ≤ 1 / 2 ^ 126 := h.trans hE'
  have : pvZ e.A v - erf ((e.i : ℝ) / 16 + v) * 2 ^ 126 =
      (pvZ e.A v / 2 ^ 126 - erf ((e.i : ℝ) / 16 + v)) * 2 ^ 126 := by ring
  rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 126)]
  calc _ ≤ 1 / 2 ^ 126 * 2 ^ 126 := mul_le_mul_of_nonneg_right h' (by norm_num)
    _ = 1 := by norm_num

end Mathri.Erf
