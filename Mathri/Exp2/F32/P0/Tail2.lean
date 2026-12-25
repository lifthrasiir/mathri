/-
The end of the binary32 `exp2f_p0`, `expf_p0` and `exp10f_p0` on the table of `2^(j/256)`
(`Mathri.FastM.teF`), a quadratic where `_cr` has a quartic (`Mathri.FastM.tail8F`):

    y = fma(te·r, fma(r, c1, c0), te)          te·(1 + r·(c0 + c1·r)), c0 ≈ L, c1 ≈ L²/2

For `|L·r| ≤ 2.72·10^-3` it is within `2^-27` of `2^(k/256)·e^(L·r)`, relatively, in any rounding mode
(`tail2_spec`): a quarter of what a faithful rounding to binary32 allows (`fastP0_close`).
-/
module

public import Mathri.Exp2.F32.CR.FastM
public import Mathri.Exp2.F32.CR.Tail8
import Mathri.F32.Cvt
import Mathri.F32.EFT
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.FastM

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel's end. -/
noncomputable def tail2F (m : Mode) (w0 w1 : ℕ) (te r : Binary64) : Binary64 :=
  fma64M m (mul64M m te r) (fma64M m r (f64w w1) (f64w w0)) te

/-- The MathriIR of the end, `te` in `v# 0` and `r` in `v# 1`. -/
def tail2IR {Γ : List Ty} (w0 w1 : ℕ) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .fma64 (.mul64 (v# 0) (v# 1)) (.fma64 (v# 1) (.f64 w1) (.f64 w0)) (v# 0)

theorem tail2IR_evalM {Γ : List Ty} (m : Mode) (pool : ℕ → Binary32) (w0 w1 : ℕ) (te r : Binary64)
    (ρ : Env Γ) : (tail2IR w0 w1).evalM m pool (.cons te (.cons r ρ)) = tail2F m w0 w1 te r := (rfl)

/-- The operations against `A·(1 + r·(c0 + c1·r))`. -/
private theorem tail2_real {A r c0 c1 q p y H : ℝ} (hA : 0 < A) (hH : H ≤ A / 2 ^ 400)
    (hH' : H ≤ 1 / 2 ^ 1000) (hr : |r| ≤ 1 / 255) (h0 : |c0| ≤ 3) (h1 : |c1| ≤ 3)
    (eq : |q - (r * c1 + c0)| ≤ 1 / 2 ^ 52 * |r * c1 + c0| + H)
    (ep : |p - A * r| ≤ 1 / 2 ^ 52 * |A * r| + H)
    (ey : |y - (p * q + A)| ≤ 1 / 2 ^ 52 * |p * q + A| + H) :
    |y - A * (1 + r * (c0 + c1 * r))| ≤ 1 / 2 ^ 51 * A := by
  have hHA : H ≤ A * (1 / 10 ^ 9 / 2 ^ 52) := by
    refine hH.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by norm_num) hA.le
  have hQ : |r * c1 + c0| ≤ 302 / 100 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [pm hr h1, h0]
  have eq' : |q - (r * c1 + c0)| ≤ 303 / 100 / 2 ^ 52 := by
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 100 / 2 ^ 52 := by norm_num
    linarith only [eq, hQ, hH', n]
  have hAr : |A * r| ≤ A * (1 / 255) := by
    rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hr hA.le
  have ep' : |p - A * r| ≤ A * (1 / 254 / 2 ^ 52) := by linarith only [ep, hAr, hHA, hA]
  have hp : |p| ≤ A * (1 / 254) := by
    have := abs_le_of_sub ep'; linarith only [this, hAr, hA]
  have hd : |p * q - A * (r * (c0 + c1 * r))| ≤ A * (3 / 100 / 2 ^ 52) := by
    have e : p * q - A * (r * (c0 + c1 * r)) =
        p * (q - (r * c1 + c0)) + (p - A * r) * (r * c1 + c0) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [pm hp eq', pm ep' hQ, hA]
  have hrQ : |A * (r * (c0 + c1 * r))| ≤ A * (12 / 1000) := by
    rw [abs_mul, abs_of_pos hA, add_comm c0, mul_comm c1]
    exact mul_le_mul_of_nonneg_left ((pm hr hQ).trans (by norm_num)) hA.le
  have hs : |p * q + A| ≤ A * (1013 / 1000) := by
    have h1 := abs_le_of_sub hd
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hA]
    linarith only [h1, hrQ, hA]
  have e : y - A * (1 + r * (c0 + c1 * r)) =
      (y - (p * q + A)) + (p * q - A * (r * (c0 + c1 * r))) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [ey, hs, hd, hHA, hA]

/-- The quadratic against `e^(L·r)`. -/
private theorem tail2_poly {r c0 c1 L : ℝ} (hr : |r| ≤ 1 / 255) (hLr : |L * r| ≤ 272 / 10 ^ 5)
    (h0 : |c0 - L| ≤ 1 / 2 ^ 38) (h1 : |c1 - L ^ 2 / 2| ≤ 1 / 2 ^ 38) :
    |1 + r * (c0 + c1 * r) - Real.exp (L * r)| ≤ 46 / 10 ^ 10 := by
  have hT := Real.exp_bound (x := L * r) (hLr.trans (by norm_num)) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hT
  norm_num at hT
  have h3 : |L * r| ^ 3 ≤ (272 / 10 ^ 5) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hLr 3
  rw [abs_mul] at h3
  have hrr : |r * r| ≤ 1 / 255 * (1 / 255) := pm hr hr
  have m0 := pm hr h0
  have m1 := pm hrr h1
  have e : 1 + r * (c0 + c1 * r) - Real.exp (L * r) =
      r * (c0 - L) + r * r * (c1 - L ^ 2 / 2) -
        (Real.exp (L * r) - (1 + L * r + (L * r) ^ 2 / 2)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) hT).trans ?_)
  norm_num at m0 m1 h3 ⊢
  linarith only [m0, m1, h3]

/-- **The end in any mode**: within `2^-27` of `2^(k/256)·e^(L·r)`, relatively. -/
theorem tail2_spec (m : Mode) {T : List (BitVec 64)} {ε : ℚ} (hT : tabOK T 8 ε = true)
    (hε : ε ≤ 1 / 2 ^ 52) {w0 w1 : ℕ} {q0 q1 : ℚ} (hd : (decodes w0 q0 && decodes w1 q1) = true)
    (hb : |q0| ≤ 3 ∧ |q1| ≤ 3) {L : ℝ} (h0 : |(q0 : ℝ) - L| ≤ 1 / 2 ^ 38)
    (h1 : |(q1 : ℝ) - L ^ 2 / 2| ≤ 1 / 2 ^ 38) {s : Binary32} {k : ℤ}
    (hs : (ExecFloat.Binary.toNatBits s : ℤ) = wBig 8 + k) (hk1 : -51200 ≤ k) (hk2 : k ≤ 51200)
    {r : Binary64} (hr : Fin64 r) (hra : |val r| ≤ 1 / 255) (hLr : |L * val r| ≤ 272 / 10 ^ 5) :
    Fin64 (tail2F m w0 w1 (teF T 44 s) r) ∧
      |val (tail2F m w0 w1 (teF T 44 s) r) -
          (2 : ℝ) ^ ((k : ℝ) / (2 ^ 8 : ℕ)) * Real.exp (L * val r)| ≤
        1 / 2 ^ 27 * ((2 : ℝ) ^ ((k : ℝ) / (2 ^ 8 : ℕ)) * Real.exp (L * val r)) := by
  simp only [Bool.and_eq_true] at hd
  obtain ⟨f0, v0⟩ := of_decodes hd.1
  obtain ⟨f1, v1⟩ := of_decodes hd.2
  have c : ∀ q : ℚ, |q| ≤ 3 → |(q : ℝ)| ≤ 3 := by
    intro q h; have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
  have b0 := c _ hb.1
  have b1 := c _ hb.2
  have he1 : -200 ≤ k / 2 ^ 8 := by norm_num; omega
  have he2 : k / 2 ^ 8 ≤ 200 := by norm_num; omega
  obtain ⟨tf, tv⟩ := te_spec hT (.inr rfl) hs (by omega) (by omega)
  have hj : (k % 2 ^ 8).toNat < 2 ^ 8 := by norm_num; omega
  obtain ⟨V1, V2⟩ := tabV_mem hT hj
  have hV := tab_err hT hj
  obtain ⟨z1, z2⟩ := two_zpow_mem he1 he2
  rw [two_rpow_split 8 k]
  set V := tabV T 8 (k % 2 ^ 8).toNat with hVd
  set Z := (2 : ℝ) ^ (k / 2 ^ 8 : ℤ) with hZd
  set S := (2 : ℝ) ^ (((k % 2 ^ 8).toNat : ℝ) / (2 ^ 8 : ℕ))
  have hZ0 : 0 < Z := by positivity
  rw [show (52 : ℕ) - 8 = 44 from rfl] at tf tv
  unfold tail2F
  set te := teF T 44 s with hte
  have hA : 0 < V * Z := by positivity
  have hAl : 1 / 2 ^ 200 ≤ V * Z := by
    have := mul_le_mul V1 z1 (by positivity) (by linarith only [V1])
    linarith only [this]
  have hAu : V * Z ≤ 2 ^ (201 : ℤ) := by
    have := mul_le_mul V2.le z2 hZ0.le (by norm_num)
    rwa [show (2 : ℝ) * 2 ^ (200 : ℤ) = 2 ^ (201 : ℤ) by norm_num] at this
  obtain ⟨qf, qe, qa⟩ := rm_fma m hr f1 f0 hra (v1 ▸ b1) (v0 ▸ b0) (by norm_num)
  rw [v1, v0, two_u] at qe
  set q := ExecFloat.Binary.fma r (f64w w1) (f64w w0) m
  have qb : |val q| ≤ 8 := qa.trans (by norm_num)
  have big : (2 : ℝ) ^ (210 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨pf, pe⟩ := mulM_err m tf hr (by
    rw [tv, abs_mul, abs_of_pos hA]
    have := mul_le_mul hAu hra (abs_nonneg _) (by positivity)
    refine (this.trans ?_).trans big
    norm_num)
  rw [tv, two_u] at pe
  have hHA : 2 * η ≤ V * Z / 2 ^ 400 := by
    have : (2 : ℝ) * η ≤ 1 / 2 ^ 200 / 2 ^ 400 := by norm_num
    refine this.trans ?_
    exact div_le_div_of_nonneg_right hAl (by positivity)
  have pb : |val (mul64M m te r)| ≤ 2 ^ (202 : ℤ) := by
    have h1 := abs_le_of_sub pe
    have h2 : |V * Z * val r| ≤ 2 ^ (201 : ℤ) * (1 / 255) := by
      rw [abs_mul, abs_of_pos hA]
      exact mul_le_mul hAu hra (abs_nonneg _) (by positivity)
    have h3 := two_η
    have n : (2 : ℝ) ^ (201 : ℤ) * (1 / 255) + (1 / 2 ^ 52 * (2 ^ (201 : ℤ) * (1 / 255)) +
      1 / 2 ^ 1000) ≤ 2 ^ (202 : ℤ) := by norm_num
    linarith only [h1, h2, h3, n]
  have yb : |val (mul64M m te r) * val q + val te| ≤ 2 ^ (1023 : ℤ) := by
    refine ((abs_add_le _ _).trans ?_).trans big
    rw [tv, abs_of_pos hA]
    have := pm pb qb
    have n : (2 : ℝ) ^ (202 : ℤ) * 8 + 2 ^ (201 : ℤ) ≤ 2 ^ (210 : ℤ) := by norm_num
    linarith only [this, hAu, n]
  obtain ⟨yf, ye⟩ := fmaM_err' m pf qf tf yb
  rw [tv, two_u] at ye
  refine ⟨yf, ?_⟩
  have key := tail2_real hA hHA two_η hra b0 b1 qe pe ye
  have hP := tail2_poly hra hLr h0 h1
  have hAX : |V * Z - S * Z| ≤ 1 / 2 ^ 52 * (V * Z) := by
    rw [← sub_mul, abs_mul, abs_of_pos hZ0, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (hV.trans ?_) hZ0.le
    refine mul_le_mul_of_nonneg_right ?_ (by linarith only [V1])
    have := (Rat.cast_le (K := ℝ)).2 hε; push_cast at this; exact this
  -- together
  set y := val (ExecFloat.Binary.fma (mul64M m te r) q te m)
  set A := V * Z
  set X := S * Z
  set E := Real.exp (L * val r)
  have hE : |E - 1| ≤ 1 / 300 := by
    have h := Real.abs_exp_sub_one_le (x := L * val r) (hLr.trans (by norm_num))
    have hE1 := Real.norm_exp_sub_one_sub_id_le (x := L * val r) (hLr.trans (by norm_num))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at hE1
    have h2 : (L * val r) ^ 2 ≤ (272 / 10 ^ 5) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hLr 2
    have h3 := abs_add_le (E - 1 - L * val r) (L * val r)
    rw [sub_add_cancel] at h3
    have n : (272 / 10 ^ 5 : ℝ) ^ 2 + 272 / 10 ^ 5 ≤ 1 / 300 := by norm_num
    linarith only [hE1, h2, h3, hLr, n]
  obtain ⟨E1, E2⟩ := abs_le.1 hE
  have g1 : |A * (1 + val r * (q0 + q1 * val r) - E)| ≤ A * (46 / 10 ^ 10) := by
    rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hP hA.le
  have g2 : |(A - X) * E| ≤ 1 / 2 ^ 52 * A * (301 / 300) :=
    pm hAX (abs_le.2 ⟨by linarith only [E1], by linarith only [E2]⟩)
  have hXl : A * (999 / 1000) ≤ X := by
    have := (abs_le.1 hAX).2; linarith only [this, hA]
  have hG : A * (995 / 1000) ≤ X * E := by
    have h3 : A * (999 / 1000) * (299 / 300) ≤ X * E :=
      mul_le_mul hXl (by linarith only [E1]) (by norm_num) (by linarith only [hXl, hA])
    linarith only [h3, hA]
  have e : y - X * E = (y - A * (1 + val r * (q0 + q1 * val r))) +
      A * (1 + val r * (q0 + q1 * val r) - E) + (A - X) * E := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  linarith only [key, g1, g2, hG, hA]

/-- **The rounding to binary32 is faithful** for a kernel value within `2^-26` of `Y`. -/
theorem fastP0_close {y : Binary64} {Y : ℝ} (fy : Fin64 y) (hY0 : 0 < Y) (hY : Y ≤ 2 ^ (126 : ℤ))
    (h : |val y - Y| ≤ 1 / 2 ^ 26 * Y) :
    F32.Fin32 (rndM .nearest y) ∧ |F32.val (rndM .nearest y) - Y| ≤ F32.ulp Y := by
  rw [show rndM .nearest y = rndF y from rfl]
  have hr : |val y| ≤ 2 ^ (127 : ℤ) := by
    have h1 := abs_le_of_sub h
    rw [abs_of_pos hY0] at h1
    have n : (2 : ℝ) ^ (127 : ℤ) = 2 * 2 ^ (126 : ℤ) := by norm_num
    rw [n]; linarith only [h1, hY, hY0]
  obtain ⟨f, v⟩ := rnd_spec fy hr
  refine ⟨f, ?_⟩
  rw [v]
  refine F32.faithful (h.trans ?_)
  have h2 := F32.half_ulp_rel Y
  rw [abs_of_pos hY0] at h2
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hY0.le) h2
  norm_num

/-- A reduced argument within `2^-46` of the exact one keeps `2^-26`. -/
theorem tail2_shift {X y t t' : ℝ} (hX : 0 < X) (ht : |t - t'| ≤ 1 / 2 ^ 46)
    (hy : |y - X * Real.exp t| ≤ 1 / 2 ^ 27 * (X * Real.exp t)) :
    |y - X * Real.exp t'| ≤ 1 / 2 ^ 26 * (X * Real.exp t') := by
  have h := Real.abs_exp_sub_one_le (x := t - t') (ht.trans (by norm_num))
  have hG : 0 < X * Real.exp t' := by positivity
  have e : X * Real.exp t = X * Real.exp t' * Real.exp (t - t') := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [e] at hy
  set G := X * Real.exp t'
  set d := Real.exp (t - t')
  have hd : |G * (d - 1)| ≤ G * (1 / 2 ^ 45) := by
    rw [abs_mul, abs_of_pos hG]
    exact mul_le_mul_of_nonneg_left (h.trans (by linarith only [ht])) hG.le
  have h2 := (abs_le.1 hd).2
  have h3 := abs_add_le (y - G * d) (G * (d - 1))
  rw [show y - G * d + G * (d - 1) = y - G by ring] at h3
  linarith only [h3, hd, hy, h2, hG]

end Mathri.FastM
