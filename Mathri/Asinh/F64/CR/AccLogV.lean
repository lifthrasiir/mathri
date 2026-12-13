/-
**The logarithm of a long number** in the accurate path of the binary64 `asinh_cr`: for
`2^376 ≤ V < 2^381`, `S1 - S2` of `asLogV D K V` is within `2^-123·log2 v·2^256` of
`(K + log2 v)·2^256`, `v = V/2^376` (`asLogV_err`).

As in `log2`'s kernel (`Mathri.Log2.l64AccKer_err`): the table contributes at most `2^6` units
(none at the interval of `1`), the polynomial `|w|·2^132 + 2^66` (`asM_spec`); against `log2 v ≥ 0.46`
for `k ≠ 0`, `≥ (1.39/1.5)·|w|` away from the interval of `1`, and `≥ 1.39·|w|` in it. There the
`2^66` needs `w = 0` or `w ≥ 2^-26`, hence the hypothesis `V = 2^376 ∨ V ≥ 2^376 + 2^350`.
-/
module

public import Mathri.Asinh.F64.CR.AccLogM
public import Mathri.Asinh.F64.CR.AccLogRed
public import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `wf = ⌊|w|·2^192⌋` and the sign of `w`, from `P = (1 + w)·2^424`. -/
theorem asWf_spec (P : ℕ) :
    (asWf P : ℝ) ≤ |(P : ℝ) / 2 ^ 424 - 1| * 2 ^ 192 ∧
      |(P : ℝ) / 2 ^ 424 - 1| * 2 ^ 192 < (asWf P : ℝ) + 1 ∧
      (decide (P < 2 ^ 424) = true ↔ (P : ℝ) / 2 ^ 424 - 1 < 0) := by
  have key : ∀ D : ℕ, (D : ℝ) / 2 ^ 232 = |(P : ℝ) / 2 ^ 424 - 1| * 2 ^ 192 →
      ((D / 2 ^ 232 : ℕ) : ℝ) ≤ |(P : ℝ) / 2 ^ 424 - 1| * 2 ^ 192 ∧
        |(P : ℝ) / 2 ^ 424 - 1| * 2 ^ 192 < ((D / 2 ^ 232 : ℕ) : ℝ) + 1 := by
    intro D hD
    rw [← hD]
    have h1 : ((D / 2 ^ 232 : ℕ) : ℝ) * 2 ^ 232 ≤ D := by exact_mod_cast Nat.div_mul_le_self D _
    have h2 : (D : ℝ) < ((D / 2 ^ 232 : ℕ) + 1) * 2 ^ 232 := by
      have : D < (D / 2 ^ 232 + 1) * 2 ^ 232 := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (by positivity)
      exact_mod_cast this
    exact ⟨(le_div_iff₀ (by positivity)).2 h1, (div_lt_iff₀ (by positivity)).2 h2⟩
  unfold asWf
  split_ifs with h
  · have h' : (P : ℝ) < 2 ^ 424 := by exact_mod_cast h
    have hn : (P : ℝ) / 2 ^ 424 - 1 < 0 := by
      rw [sub_neg, div_lt_one (by positivity)]; exact h'
    have hk : ((2 ^ 424 - P : ℕ) : ℝ) / 2 ^ 232 = |(P : ℝ) / 2 ^ 424 - 1| * 2 ^ 192 := by
      rw [Nat.cast_sub h.le, abs_of_neg hn]; push_cast; field_simp; ring
    refine ⟨(key _ hk).1, (key _ hk).2, ?_⟩
    simp only [h, decide_true, true_iff]; exact hn
  · have h' : (2 : ℝ) ^ 424 ≤ P := by exact_mod_cast not_lt.1 h
    have hn : 0 ≤ (P : ℝ) / 2 ^ 424 - 1 := by
      rw [sub_nonneg, le_div_iff₀ (by positivity), one_mul]; exact h'
    have hk : ((P - 2 ^ 424 : ℕ) : ℝ) / 2 ^ 232 = |(P : ℝ) / 2 ^ 424 - 1| * 2 ^ 192 := by
      rw [Nat.cast_sub (not_lt.1 h), abs_of_nonneg hn]; push_cast; field_simp; ring
    refine ⟨(key _ hk).1, (key _ hk).2, ?_⟩
    simp only [h, decide_false, Bool.false_eq_true, false_iff, not_lt]; exact hn

set_option maxHeartbeats 1000000 in
/-- **The logarithm of `v = V/2^376`**: `S1 - S2` within `2^-123·log2 v·2^256` of
`(K + log2 v)·2^256`. -/
theorem asLogV_err {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (K : ℕ) {V : ℕ} (hV0 : 2 ^ 376 ≤ V) (hV1 : V < 2 ^ 381)
    (hVn : V = 2 ^ 376 ∨ 2 ^ 376 + 2 ^ 350 ≤ V) :
    |((asLogV D K V).1 : ℝ) - (asLogV D K V).2 - (K + Real.logb 2 ((V : ℝ) / 2 ^ 376)) * 2 ^ 256| ≤
      Real.logb 2 ((V : ℝ) / 2 ^ 376) * 2 ^ 256 / 2 ^ 123 := by
  obtain ⟨hq1, hq2, hj, z, hzlo, hzhi, hzv, hZ⟩ := asRed_spec hV0 hV1
  set q := asQ V with hqd
  set j := asJ V with hjd
  set v : ℝ := (V : ℝ) / 2 ^ 376 with hvd
  have hv1 : 1 ≤ v := by
    rw [hvd, le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hV0
  have hy0 : 0 ≤ Real.logb 2 v := Real.logb_nonneg (by norm_num) hv1
  -- the tables
  obtain ⟨hRl, -, -, hT⟩ := l2TabP_spec hI.tab
  obtain ⟨r, lh, ll, -, vR, -, -, -, -, hE⟩ := hT j hj
  obtain ⟨zl7, -, hr0, -, -, -, hlh, hll, hwb, hlam, hone, hother⟩ := l2EntryG_spec hE
  push_cast at hll hlam
  obtain ⟨-, -, -, -, hEnt, -, -⟩ := L64AccOK_spec hD
  obtain ⟨r', vR', hRn, hLam1, hLam2⟩ := l64AccEntry_spec (hEnt j hj)
  have hrr : (r' : ℝ) = r := by rw [← vR', ← vR]
  rw [hrr] at hRn hLam2
  set Rn := D.Rn.getD j 0 with hRnd
  set Lam := D.Lam.getD j 0 with hLamd
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hwb' := hwb z hzlo hzhi
  -- `P = z·R·2^424`
  have hP : ((asP D V : ℕ) : ℝ) / 2 ^ 424 = z * r := by
    unfold asP; rw [Nat.cast_mul, hZ, ← hRnd, hRn]; field_simp
  obtain ⟨hwf1, hwf2, hneg⟩ := asWf_spec (asP D V)
  rw [hP] at hwf1 hwf2 hneg
  set w := z * r - 1 with hwd
  set neg := decide (asP D V < 2 ^ 424) with hnegd
  have hM := asM_spec hD hwb' hwf1 hwf2 neg hneg
  rw [show 1 + w = z * r by rw [hwd]; ring] at hM
  set Ms : ℝ := if neg then -(asM D (asWf (asP D V)) neg : ℝ) else (asM D (asWf (asP D V)) neg : ℝ)
    with hMsd
  -- `S1 - S2`
  have hS : ((asLogV D K V).1 : ℝ) - (asLogV D K V).2 = ((K : ℝ) + q - 1025) * 2 ^ 256 + Lam + Ms := by
    simp only [asLogV, ← hnegd, ← hqd, ← hjd, ← hLamd, hMsd]
    cases neg <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> push_cast <;> ring
  rw [hS]
  -- `log2 v = k + λ + log2 (z·R)`
  have hdec := l2_decomp hz0 hr0' (k := (q : ℤ) - 1024) hzv (w := w) rfl
  rw [show 1 + w = z * r by rw [hwd]; ring] at hdec
  set lam := -Real.log r / Real.log 2 with hlamd
  set ell := Real.logb 2 (z * r) with hell
  set k : ℝ := (q : ℝ) - 1024 with hkd
  have hyk : Real.logb 2 v = k + lam + ell := by rw [hdec, hkd]; push_cast; ring
  rw [hyk]
  have e : ((K : ℝ) + q - 1025) * 2 ^ 256 + Lam + Ms - (K + (k + lam + ell)) * 2 ^ 256 =
      (Lam - (1 + lam) * 2 ^ 256) + (Ms - 2 ^ 256 * ell) := by rw [hkd]; ring
  rw [e]
  have hW0 := abs_nonneg w
  rw [← hyk]
  -- the table's error
  have hLamE : |(Lam : ℝ) - (1 + lam) * 2 ^ 256| ≤ 64 ∧
      (j = iOne → (Lam : ℝ) - (1 + lam) * 2 ^ 256 = 0) := by
    constructor
    · by_cases hjo : j = iOne
      · obtain ⟨hr1, -, -⟩ := hone hjo
        rw [hLam1 hjo, hlamd, show (r : ℝ) = 1 by rw [hr1]; norm_num, Real.log_one]; norm_num
      · have := hLam2 hjo
        have e2 : (Lam : ℝ) - (1 + lam) * 2 ^ 256 = 2 ^ 256 * ((Lam : ℝ) / 2 ^ 256 - 1 - lam) := by
          field_simp; ring
        rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)]
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 ^ 256)
        linarith only [this]
    · intro hjo
      obtain ⟨hr1, -, -⟩ := hone hjo
      rw [hLam1 hjo, hlamd, show (r : ℝ) = 1 by rw [hr1]; norm_num, Real.log_one]; norm_num
  have hsum := abs_add_le ((Lam : ℝ) - (1 + lam) * 2 ^ 256) (Ms - 2 ^ 256 * ell)
  have hlam' : |lam| ≤ 53 / 100 := by
    have e3 : lam = (lh + ll) - (lh + ll - lam) := by ring
    rw [e3]; have := abs_sub ((lh : ℝ) + ll) (lh + ll - lam); have := abs_add_le (lh : ℝ) ll
    linarith
  have hell' : |ell| ≤ 1449 / 1000 * |w| := by
    have := Mathri.Real.abs_logb2_one_add_le hwb'
    rwa [show 1 + (z * r - 1) = z * r by ring] at this
  have hMw : |Ms - 2 ^ 256 * ell| ≤ |w| * 2 ^ 132 + 2 ^ 66 := hM
  have hR : Real.logb 2 v * 2 ^ 256 / 2 ^ 123 = Real.logb 2 v * 2 ^ 133 := by
    rw [mul_div_assoc]; norm_num
  rw [hR]
  have hwb2 : |w| * 2 ^ 132 ≤ 2 ^ 124 := by
    have := mul_le_mul_of_nonneg_right hwb' (by positivity : (0 : ℝ) ≤ 2 ^ 132)
    linarith only [this]
  by_cases hk0 : q = 1024
  · have hk : k = 0 := by rw [hkd, hk0]; norm_num
    have hyz : Real.logb 2 v = Real.logb 2 z := by
      rw [hyk, hk, zero_add, hlamd, hell, Real.logb_mul hz0.ne' hr0'.ne', Mathri.Real.logb2_eq r]
      ring
    have hzv' : z = v := by rw [← hzv, hk0]; norm_num
    rw [hyz] at hy0 ⊢
    by_cases hjo : j = iOne
    · obtain ⟨hr1, -, -⟩ := hone hjo
      have hR1 : (r : ℝ) = 1 := by rw [hr1]; norm_num
      have hwz : w = z - 1 := by rw [hwd, hR1, mul_one]
      rw [hLamE.2 hjo, zero_add]
      rcases hVn with hV | hV
      · -- `v = 1`: every term is `0`
        have hz1 : z = 1 := by rw [hzv', hvd, hV]; norm_num
        have hw0 : w = 0 := by rw [hwz, hz1]; ring
        have hPv : asP D V = 2 ^ 424 := by
          have : ((asP D V : ℕ) : ℝ) = 2 ^ 424 := by
            have := hP; rw [hz1, hR1] at this; field_simp at this; linarith
          exact_mod_cast this
        have hM0 : asM D (asWf (asP D V)) neg = 0 := by
          unfold asM asWf; rw [hPv]; simp
        rw [hMsd, hM0, hz1, Real.logb_one, hell, hz1, hR1]
        simp
      · have hw26 : 1 / 2 ^ 26 ≤ w := by
          rw [hwz, hzv', hvd, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
          have : ((2 ^ 376 + 2 ^ 350 : ℕ) : ℝ) ≤ V := by exact_mod_cast hV
          push_cast at this; linarith only [this]
        have hwa : |w| = w := abs_of_nonneg (by linarith only [hw26])
        have hzn := Mathri.Real.logb2_near hz0 (by
          have := (abs_le.1 hwb').2; rw [hwz] at this; linarith only [this])
        rw [abs_of_nonneg hy0, ← hwz, hwa] at hzn
        rw [hwa] at hMw
        have : w * 2 ^ 132 + 2 ^ 66 ≤ Real.logb 2 z * 2 ^ 133 := by
          have h1 : (139 / 100) * w * 2 ^ 133 ≤ Real.logb 2 z * 2 ^ 133 :=
            mul_le_mul_of_nonneg_right hzn (by positivity)
          have h2 : (2 : ℝ) ^ 66 ≤ 1 / 2 ^ 26 * 2 ^ 132 * (78 / 100) := by norm_num
          have h3 : 1 / 2 ^ 26 * 2 ^ 132 * (78 / 100) ≤ w * 2 ^ 132 * (78 / 100) := by
            have := mul_le_mul_of_nonneg_right hw26 (by positivity : (0 : ℝ) ≤ 2 ^ 132 * (78 / 100))
            linarith only [this]
          nlinarith only [h1, h2, h3]
        exact hMw.trans this
    · obtain ⟨hwz, h2⟩ := hother hjo z hzlo hzhi
      by_cases hn : |z - 1| ≤ 1 / 32
      · have hzn := Mathri.Real.logb2_near hz0 (by linarith [(abs_le.1 hn).2])
        rw [abs_of_nonneg hy0] at hzn
        have h3 : |w| ≤ 3 / 2 * |z - 1| := by rw [hwd]; exact hwz
        have h4 : (64 : ℝ) + 2 ^ 66 ≤ (1 / 512) * (139 / 100) * 2 ^ 120 := by norm_num
        have h5 : (1 / 512) * (139 / 100) * 2 ^ 120 ≤ Real.logb 2 z * 2 ^ 120 := by
          have : (1 / 512) * (139 / 100) ≤ Real.logb 2 z := by nlinarith only [hzn, h2]
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have h6 : |w| * 2 ^ 132 ≤ Real.logb 2 z * (3 / 2 * (100 / 139)) * 2 ^ 132 := by
          have : |w| ≤ Real.logb 2 z * (3 / 2 * (100 / 139)) := by nlinarith only [h3, hzn]
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have h7 : Real.logb 2 z * (3 / 2 * (100 / 139)) * 2 ^ 132 + Real.logb 2 z * 2 ^ 120 ≤
            Real.logb 2 z * 2 ^ 133 := by nlinarith only [hy0]
        linarith only [hsum, hLamE.1, hMw, h4, h5, h6, h7]
      · have hf := Mathri.Real.logb2_far hz0 (le_of_lt (not_le.1 hn))
        rw [abs_of_nonneg hy0] at hf
        have h3 : (1 / 32 : ℝ) * 2 ^ 133 ≤ Real.logb 2 z * 2 ^ 133 :=
          mul_le_mul_of_nonneg_right hf (by positivity)
        have h4 : (64 : ℝ) + (2 ^ 124 + 2 ^ 66) ≤ 1 / 32 * 2 ^ 133 := by norm_num
        linarith only [hsum, hLamE.1, hMw, hwb2, h3, h4]
  · have hk1 : 1 ≤ k := by
      rw [hkd]; have : (1025 : ℝ) ≤ q := by exact_mod_cast (show 1025 ≤ q by omega)
      linarith only [this]
    have hy46 : 46 / 100 ≤ Real.logb 2 v := by
      rw [hyk]
      have := abs_add_le lam ell
      linarith [(abs_le.1 hlam').1, (abs_le.1 hell').1, (abs_le.1 hwb').2, hW0]
    have h3 : (46 / 100 : ℝ) * 2 ^ 133 ≤ Real.logb 2 v * 2 ^ 133 :=
      mul_le_mul_of_nonneg_right hy46 (by positivity)
    have h4 : (64 : ℝ) + (2 ^ 124 + 2 ^ 66) ≤ 46 / 100 * 2 ^ 133 := by norm_num
    linarith only [hsum, hLamE.1, hMw, hwb2, h3, h4]

end Mathri.Asinh
