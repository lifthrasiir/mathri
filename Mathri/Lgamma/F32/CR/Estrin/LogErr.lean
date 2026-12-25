/-
The error of `L - log v` as `mathri_lgammaf_cr`'s cells compute it (`Mathri.Lgamma.lgfOut`), from the
checks of its table and polynomial: `(5·|log v| + 2·|L| + 3)/2^53`.
-/
module

public import Mathri.Lgamma.F32.CR.Estrin.Log
import Mathri.F64.Err
import Mathri.F64.Ops
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Erf Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The result -/

private theorem ln2w_err : Fin64 (f64w wLN2) ∧ |val (f64w wLN2) - Real.log 2| ≤ 1 / 2 ^ 55 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLN2) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  refine ⟨f, ?_⟩
  obtain ⟨h1, h2⟩ := ln2_mem
  unfold f64w; rw [v]
  unfold ln2Lo at h1
  unfold ln2Hi at h2
  push_cast at h1 h2 ⊢
  rw [abs_le]; constructor <;> linarith only [h1, h2]

/-- The sum of the errors of the steps, `a = |L|`, `b = |log v|`. -/
private theorem err_sum (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    1 / 2 ^ 53 * (a + b + 1 / 8) + 1 / 1000 / 2 ^ 53 + 1 / 100 / 2 ^ 53 +
      (1 / 2 ^ 53 * (a + b + 1 / 15) + 1 / 1000 / 2 ^ 53) +
      (1 / 2 ^ 53 * (b + 1 / 20) + 1 / 1000 / 2 ^ 53) +
      (1 / 2 ^ 53 * (b + 1 / 50) + 1 / 1000 / 2 ^ 53) + (3 / 8 * b + 3 / 4) / 2 ^ 53 +
      1 / 2 ^ 53 ≤ (5 * b + 2 * a + 3) / 2 ^ 53 := by
  rw [le_div_iff₀ (by norm_num)]
  ring_nf
  linarith only [hb]

/-- `r²·q` from its rounded factors `P` and `Q`. -/
private theorem err_mul {r P Q q t : ℝ} (hrsq : r ^ 2 ≤ 1 / 3969) (hrs0 : 0 ≤ r ^ 2)
    (hη : t ≤ 1 / 2 ^ 200) (pe : |P - r ^ 2| ≤ 1 / 2 ^ 53 * r ^ 2 + t) (q1 : |q| ≤ 1)
    (qe : |Q - q| ≤ 1 / 2 ^ 50) :
    |P| ≤ 1 / 3000 ∧ |Q| ≤ 2 ∧ |P * Q - r ^ 2 * q| ≤ 1 / 100 / 2 ^ 53 := by
  have p1 : |P - r ^ 2| ≤ 1 / 1000 / 2 ^ 53 := by
    have h4 : (1 : ℝ) / 2 ^ 53 * r ^ 2 ≤ 1 / 2 ^ 53 * (1 / 3969) :=
      mul_le_mul_of_nonneg_left hrsq (by norm_num)
    have h5 : (1 : ℝ) / 2 ^ 53 * (1 / 3969) + 1 / 2 ^ 200 ≤ 1 / 1000 / 2 ^ 53 := by norm_num
    linarith only [pe, h4, h5, hη]
  have p2 : |P| ≤ 1 / 3000 := by
    have h3 := abs_sub_abs_le_abs_sub (P) (r ^ 2)
    rw [abs_of_nonneg hrs0] at h3
    have h5 : (1 : ℝ) / 1000 / 2 ^ 53 + 1 / 3969 ≤ 1 / 3000 := by norm_num
    linarith only [h3, h5, p1, hrsq]
  have q2 : |Q| ≤ 2 := by
    have h3 := abs_sub_abs_le_abs_sub (Q) q
    have h5 : (1 : ℝ) / 2 ^ 50 ≤ 1 := by norm_num
    linarith only [h3, h5, qe, q1]
  refine ⟨p2, q2, ?_⟩
  have e : P * Q - r ^ 2 * q = (P - r ^ 2) * Q + r ^ 2 * (Q - q) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hrs0]
  have h3 := mul_le_mul p1 q2 (abs_nonneg _) (by norm_num)
  have h4 := mul_le_mul hrsq qe (abs_nonneg _) (by norm_num)
  have h5 : (1 : ℝ) / 1000 / 2 ^ 53 * 2 + 1 / 3969 * (1 / 2 ^ 50) ≤ 1 / 100 / 2 ^ 53 := by norm_num
  linarith only [h3, h4, h5]

/-- **`L - log v`** as computed. -/
theorem lgfOut_spec {T : List (BitVec 64)} {Q : List ℕ} (h : LgOK T Q) {v : Binary32}
    (hv : F32.Fin32 v) (h1 : 1 / 2 ^ 18 ≤ F32.val v) (h2 : F32.val v ≤ 1) {L : Binary64}
    (hL : Fin64 L) (hL4 : |val L| ≤ 4) :
    Fin64 (lgfOut T Q (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits v)) L) ∧
      |val (lgfOut T Q (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits v)) L) -
        (val L - Real.log (F32.val v))| ≤
          (5 * |Real.log (F32.val v)| + 2 * |val L| + 3) / 2 ^ 53 := by
  obtain ⟨j, hj, ic, lc, ic0, hlc, hlc2, kf, kv, bf, bv, rf, rr, hvr⟩ := lg_red h hv h1 h2
  obtain ⟨qf, q, q1, qe, hlog⟩ := lgQ_spec h.q rf rr
  obtain ⟨cf, ce⟩ := ln2w_err
  set w := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits v)
  have hv0 : 0 < F32.val v := lt_of_lt_of_le (by norm_num) h1
  have hlc2' : |(lc : ℝ)| ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hlc2; push_cast at this; exact this
  have hic : |Real.log ic| ≤ 1 / 2 + 1 / 2 ^ 54 := by
    have e : Real.log ic = (lc + Real.log ic) + -(lc : ℝ) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_neg]; linarith only [hlc, hlc2']
  set R := lgfR T w with hR
  set r := val R with hrd
  set qh := lgQ.flt R Q
  obtain ⟨r1, r2⟩ := abs_le.1 rr
  -- the logarithm
  have hlogv : Real.log (F32.val v) = -(j * Real.log 2) + Real.log (1 + r) - Real.log ic := by
    have h1r : 0 < 1 + r := by linarith only [r1]
    have h3 := congrArg Real.log hvr
    rw [Real.log_mul hv0.ne' (by exact_mod_cast ic0.ne'), Real.log_div h1r.ne' (by positivity),
      Real.log_pow] at h3
    linarith only [h3]
  set ℓ := Real.log (F32.val v)
  set c := val (f64w wLN2)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj18 : (j : ℝ) ≤ 18 := by exact_mod_cast hj
  have hu : u = 1 / 2 ^ 53 := u_val
  have hη : η ≤ 1 / 2 ^ 200 := η_le
  have hrsq : r ^ 2 ≤ 1 / 3969 := by
    have := pow_le_pow_left₀ (abs_nonneg r) rr 2
    rw [sq_abs] at this; norm_num at this ⊢; exact this
  have hrs0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hrq : |r ^ 2 * q| ≤ 1 / 3969 := by
    rw [abs_mul, abs_of_nonneg hrs0]
    calc r ^ 2 * |q| ≤ 1 / 3969 * 1 := mul_le_mul hrsq q1 (abs_nonneg _) (by norm_num)
      _ = 1 / 3969 := mul_one _
  -- `log (1 + r)` is small
  have hl1 : |Real.log (1 + r)| ≤ 1 / 60 := by
    have h3 := abs_sub_abs_le_abs_sub (Real.log (1 + r)) (r + r ^ 2 * q)
    rw [abs_sub_comm] at h3
    have h4 := abs_add_le r (r ^ 2 * q)
    have h5 : (1 : ℝ) / 2 ^ 53 + 1 / 63 + 1 / 3969 ≤ 1 / 60 := by norm_num
    linarith only [h3, h4, h5, hlog, rr, hrq]
  -- the head
  set S := -(j : ℝ) * c + lc with hS
  have hSe : |S - (ℓ - Real.log (1 + r))| ≤ (j / 4 + 1 / 2) / 2 ^ 53 := by
    have e : S - (ℓ - Real.log (1 + r)) = -(j * (c - Real.log 2)) + (lc + Real.log ic) := by
      rw [hS, hlogv]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg hj0]
    have h3 := mul_le_mul_of_nonneg_left ce hj0
    have e2 : ((j : ℝ) / 4 + 1 / 2) / 2 ^ 53 = j * (1 / 2 ^ 55) + 1 / 2 ^ 54 := by ring
    rw [e2]; linarith only [h3, hlc]
  have hjl : (j : ℝ) ≤ 3 / 2 * |ℓ| + 1 := by
    have h3 : (69 : ℝ) / 100 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
    have h4 : |j * Real.log 2| ≤ |ℓ| + |Real.log (1 + r)| + |Real.log ic| := by
      have e : (j : ℝ) * Real.log 2 = -ℓ + Real.log (1 + r) + -Real.log ic := by rw [hlogv]; ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      rw [abs_neg, abs_neg]
    rw [abs_of_nonneg (mul_nonneg hj0 (by linarith only [h3]))] at h4
    have h7 := mul_le_mul_of_nonneg_left h3 hj0
    have h8 : (1 : ℝ) / 2 ^ 54 ≤ 1 / 1000 := by norm_num
    linarith only [h4, hic, h7, h8, hl1, abs_nonneg ℓ]
  have hℓ : |ℓ| ≤ 14 := by
    have h3 : Real.log 2 ≤ 7 / 10 := by have := Real.log_two_lt_d9; linarith only [this]
    have h5 : |Real.log ic| ≤ 1 := hic.trans (by norm_num)
    have h2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h7 : (j : ℝ) * Real.log 2 ≤ 18 * (7 / 10) := mul_le_mul hj18 h3 h2' (by norm_num)
    rw [hlogv]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_neg, abs_of_nonneg (mul_nonneg hj0 h2')]
    linarith only [h7, hl1, h5]
  have hSa : |S| ≤ |ℓ| + 1 / 50 := by
    have h3 := abs_sub_abs_le_abs_sub S (ℓ - Real.log (1 + r))
    have h4 := abs_sub ℓ (Real.log (1 + r))
    have h5 : ((j : ℝ) / 4 + 1 / 2) / 2 ^ 53 ≤ 1 / 1000 := by
      have : ((j : ℝ) / 4 + 1 / 2) / 2 ^ 53 ≤ 5 / 2 ^ 53 :=
        div_le_div_of_nonneg_right (by linarith only [hj18]) (by norm_num)
      exact this.trans (by norm_num)
    linarith only [h3, h4, h5, hl1, hSe]
  have ha0 := abs_nonneg ℓ
  have hLa := abs_nonneg (val L)
  -- `fma(k, LN2, lc)`
  have c1 : |c| ≤ 1 := by
    have h3 := abs_sub_abs_le_abs_sub c (Real.log 2)
    have h4 : |Real.log 2| ≤ 7 / 10 := by
      rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]
      have := Real.log_two_lt_d9; linarith only [this]
    have h5 : (1 : ℝ) / 2 ^ 55 ≤ 1 / 10 := by norm_num
    linarith only [h3, h4, h5, ce]
  obtain ⟨s1f, s1e, -⟩ := rn_fma kf cf bf (A := 18) (B := 1) (C := 1)
    (by rw [kv, abs_neg, abs_of_nonneg hj0]; exact hj18) c1 (by rw [bv]; linarith only [hlc2'])
    (by norm_num)
  set s1 := ExecFloat.Binary.fma (lgK w) (f64w wLN2) (f64w (lgTab T w 1)) with hs1
  rw [kv, bv, ← hS, hu] at s1e
  have s1a : |val s1| ≤ |ℓ| + 1 / 40 := by
    have h3 := abs_sub_abs_le_abs_sub (val s1) S
    have h4 : (1 : ℝ) / 2 ^ 53 * |S| ≤ 1 / 2 ^ 53 * 15 :=
      mul_le_mul_of_nonneg_left (by linarith only [hSa, hℓ]) (by norm_num)
    have h5 : (1 : ℝ) / 2 ^ 53 * 15 + 1 / 2 ^ 200 ≤ 1 / 1000 := by norm_num
    linarith only [h3, h4, h5, s1e, hη, hSa]
  -- `+ r`
  obtain ⟨s2f, s2e, -⟩ := rn_add s1f rf (A := 15) (B := 1) (by linarith only [s1a, hℓ])
    (rr.trans (by norm_num)) (by norm_num)
  set s2 := s1 + R with hs2
  rw [← hrd, hu] at s2e
  have s12 : |val s1 + r| ≤ |ℓ| + 1 / 20 := by
    have := abs_add_le (val s1) r; linarith only [this, s1a, rr]
  have s2a : |val s2| ≤ |ℓ| + 1 / 15 := by
    have h3 := abs_sub_abs_le_abs_sub (val s2) (val s1 + r)
    have h4 : (1 : ℝ) / 2 ^ 53 * |val s1 + r| ≤ 1 / 2 ^ 53 * 15 :=
      mul_le_mul_of_nonneg_left (by linarith only [s12, hℓ]) (by norm_num)
    have h5 : (1 : ℝ) / 2 ^ 53 * 15 + 1 / 2 ^ 200 ≤ 1 / 1000 := by norm_num
    linarith only [h3, h4, h5, s2e, hη, s12]
  -- `L -`
  obtain ⟨xf, xe, -⟩ := rn_sub hL s2f (A := 4) (B := 15) hL4 (by linarith only [s2a, hℓ]) (by norm_num)
  set X := L - s2 with hX
  rw [hu] at xe
  have x1 : |val L - val s2| ≤ |val L| + |ℓ| + 1 / 15 := by
    have := abs_sub (val L) (val s2); linarith only [this, s2a]
  have x2 : |val X| ≤ |val L| + |ℓ| + 1 / 10 := by
    have h3 := abs_sub_abs_le_abs_sub (val X) (val L - val s2)
    have h4 : (1 : ℝ) / 2 ^ 53 * |val L - val s2| ≤ 1 / 2 ^ 53 * 19 :=
      mul_le_mul_of_nonneg_left (by linarith only [x1, hℓ, hL4]) (by norm_num)
    have h5 : (1 : ℝ) / 2 ^ 53 * 19 + 1 / 2 ^ 200 ≤ 1 / 1000 := by norm_num
    linarith only [h3, h4, h5, xe, hη, x1]
  -- `r²`
  obtain ⟨pf, pe, -⟩ := rn_mul rf rf (A := 1) (B := 1) (rr.trans (by norm_num))
    (rr.trans (by norm_num)) (by norm_num)
  have hrr : r * r = r ^ 2 := (sq r).symm
  rw [← hrd, hu, hrr, abs_of_nonneg hrs0] at pe
  set P := R * R with hP
  obtain ⟨p2, q2, pq⟩ := err_mul hrsq hrs0 hη pe q1 qe
  -- the last step
  obtain ⟨yf, ye, -⟩ := rn_fma (neg_fin pf) qf xf (A := 1) (B := 2) (C := 19)
    (by rw [val_neg pf, abs_neg]; exact p2.trans (by norm_num)) q2
    (by linarith only [x2, hL4, hℓ]) (by norm_num)
  rw [val_neg pf, hu] at ye
  have hy : lgfOut T Q w L = ExecFloat.Binary.fma (-P) qh X := rfl
  rw [hy]
  refine ⟨yf, ?_⟩
  set y := ExecFloat.Binary.fma (-P) qh X
  have y1 : |-val P * val qh + val X| ≤ |val L| + |ℓ| + 1 / 8 := by
    have h3 := abs_add_le (-val P * val qh) (val X)
    rw [abs_mul, abs_neg] at h3
    have h4 := mul_le_mul p2 q2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 3000)
    linarith only [h3, h4, x2]
  have e : val y - (val L - ℓ) = (val y - (-val P * val qh + val X)) +
      -(val P * val qh - r ^ 2 * q) + (val X - (val L - val s2)) + -(val s2 - (val s1 + r)) +
      -(val s1 - S) + -(S - (ℓ - Real.log (1 + r))) + -(r + r ^ 2 * q - Real.log (1 + r)) := by ring
  have k1 := mul_le_mul_of_nonneg_left y1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have k2 := mul_le_mul_of_nonneg_left x1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have k3 := mul_le_mul_of_nonneg_left s12 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have k4 := mul_le_mul_of_nonneg_left hSa (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have k5 := div_le_div_of_nonneg_right (show (j : ℝ) / 4 + 1 / 2 ≤ 3 / 8 * |ℓ| + 3 / 4 by
    linarith only [hjl]) (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
  have hη' : η ≤ 1 / 1000 / 2 ^ 53 := hη.trans (by norm_num)
  rw [e]
  have a6 : ∀ a b c d f g i : ℝ, |a + b + c + d + f + g + i| ≤
      |a| + |b| + |c| + |d| + |f| + |g| + |i| := fun a b c d f g i =>
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add4 _ _ _ _) le_rfl)) le_rfl)) le_rfl)
  refine (a6 _ _ _ _ _ _ _).trans ?_
  rw [abs_neg, abs_neg, abs_neg, abs_neg, abs_neg]
  have t1 := ye.trans (add_le_add k1 hη')
  have t2 := xe.trans (add_le_add k2 hη')
  have t3 := s2e.trans (add_le_add k3 hη')
  have t4 := s1e.trans (add_le_add k4 hη')
  have t5 := hSe.trans k5
  have tot := err_sum (|val L|) (abs_nonneg ℓ)
  linarith only [t1, t2, t3, t4, t5, pq, hlog, tot]

end Mathri.Lgamma
