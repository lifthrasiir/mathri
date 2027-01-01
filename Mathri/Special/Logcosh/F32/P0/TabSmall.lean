/-
The kernel of `mathri_logcoshf_p0` with FMA below `1/8` (`Mathri.Special.Logcosh.Tab.smallM`), in every rounding
mode: within `x²·2^-28` of `log(cosh x)` (`small_ok`).
-/
module

public import Mathri.Special.Logcosh.F32.P0.TabKer
import Mathri.F32.Dual
import Mathri.F32.Grid
import Mathri.F64.Mode
import Mathri.F64.TwoSum
import Mathri.Log.F32.CR.LK.Err
import Mathri.Special.Logcosh.F32.P0.TabReal

@[expose] public section

namespace Mathri.Special.Logcosh.Tab

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Log.LK (rnd_le)

set_option exponentiation.threshold 2000

/-- One fused step on `|t| ≤ 1/32`: `a·t + c` of an `a` near `A` and a `c` near `C`. -/
private theorem step (m : Mode) {t a c : Binary64} {A C e e' : ℝ} (ft : Fin64 t) (fa : Fin64 a) (fc : Fin64 c)
    (ht : |val t| ≤ 1 / 32) (hA : |A| ≤ 1) (hC : |C| ≤ 1) (ha : |val a - A| ≤ e)
    (hc : |val c - C| ≤ e') (he : e ≤ 1) (he' : e' ≤ 1) :
    Fin64 (fma64M m t a c) ∧
      |val (fma64M m t a c) - (val t * A + C)| ≤ e / 32 + e' + 1 / 2 ^ 50 := by
  have sub {r z b B : ℝ} (h : |r - z| ≤ b) (hz : |z| ≤ B) : |r| ≤ b + B := by
    have := abs_sub_abs_le_abs_sub r z; linarith only [this, h, hz]
  have pm {p q P Q : ℝ} (hp : |p| ≤ P) (hq : |q| ≤ Q) : |p * q| ≤ P * Q := by
    rw [abs_mul]; exact mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)
  have a1 : |val a| ≤ 2 := (sub ha hA).trans (by linarith only [he])
  have c1 : |val c| ≤ 2 := (sub hc hC).trans (by linarith only [he'])
  obtain ⟨f, r, -⟩ := rm_fma m ft fa fc ht a1 c1 (by norm_num)
  have hz : |val t * val a + val c| ≤ 3 :=
    ((abs_add_le _ _).trans (add_le_add (pm ht a1) c1)).trans (by norm_num)
  have r' := rnd_le r hz
  refine ⟨f, ?_⟩
  have e1 := pm ht ha
  have e2 : val (fma64M m t a c) - (val t * A + C) = (val (fma64M m t a c) - (val t * val a + val c)) +
      (val t * (val a - A) + (val c - C)) := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ((add_le_add r' ((abs_add_le _ _).trans (add_le_add e1 hc))).trans ?_)
  have k : (3 : ℝ) / 2 ^ 52 + 1 / 2 ^ 190 ≤ 1 / 2 ^ 50 := by norm_num
  linarith only [k]

private theorem c_near {w : Nat} {q : ℚ} (q' : ℝ) (h : decodes w q = true)
    (h' : |((q : ℚ) : ℝ) - q'| ≤ 1 / 2 ^ 54) : Fin64 (f64w w) ∧ |val (f64w w) - q'| ≤ 1 / 2 ^ 54 := by
  obtain ⟨f, v⟩ := of_decodes h
  exact ⟨f, by rw [v]; exact h'⟩

/-- **Below `1/8`**, for `x ≠ 0`: within `x²·2^-28`. -/
theorem small_ok (m : Mode) {x : Binary32} {X : Binary64} (hx : F32.Fin32 x) (fX : Fin64 X)
    (vX : val X = |F32.val x|) (h0 : F32.val x ≠ 0) (h1 : |F32.val x| ≤ 1 / 8) :
    Fin64 (smallM m X) ∧ |val (smallM m X) - logcosh (F32.val x)| ≤ 1 / 2 ^ 28 * F32.val x ^ 2 := by
  have hT := lc_taylor h1
  have hxx : val X * val X = F32.val x ^ 2 := by rw [vX, ← sq, sq_abs]
  have hsq : |F32.val x| ^ 2 ≤ 1 / 64 := (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (by norm_num)
  rw [sq_abs] at hsq
  -- the square is exact
  obtain ⟨fz, vz⟩ : Fin64 (mul64M m X X) ∧ val (mul64M m X X) = F32.val x ^ 2 := by
    rw [← hxx]
    refine mulM_exact m fX fX ?_ ?_
    · rw [hxx, abs_of_nonneg (sq_nonneg _)]
      have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact (hsq.trans (by norm_num : (1 : ℝ) / 64 ≤ 2 ^ (0 : ℤ))).trans this
    · obtain ⟨M, e, hMe, hM, he⟩ := F32.onGrid_val hx
      rw [hxx, hMe]
      refine ⟨M * M, e + e, ?_, ?_, by omega⟩
      · push_cast; rw [zpow_add₀ (by norm_num)]; ring
      · rw [abs_mul]
        calc |M| * |M| ≤ (2 ^ 24) * (2 ^ 24) :=
              mul_le_mul (by omega) (by omega) (abs_nonneg _) (by norm_num)
          _ < 2 ^ 53 := by norm_num
  -- it does not underflow
  have hlow : 1 / 2 ^ 298 ≤ F32.val x ^ 2 := by
    have h := F32.min_le_abs_val hx h0
    have h2 := pow_le_pow_left₀ (by positivity) h 2
    rw [sq_abs] at h2
    refine le_trans (le_of_eq ?_) h2
    norm_num
  unfold smallM
  dsimp only
  set zz := mul64M m X X
  set z := F32.val x ^ 2 with hz
  have z0 : 0 ≤ z := sq_nonneg _
  have az : |val zz| ≤ 1 / 64 := by rw [vz, abs_of_nonneg z0]; exact hsq
  have az' : |val zz| ≤ 1 / 32 := az.trans (by norm_num)
  have qz : z * z ≤ 1 / 64 * (1 / 64) := mul_le_mul hsq hsq z0 (by norm_num)
  have qz0 : 0 ≤ z * z := mul_nonneg z0 z0
  obtain ⟨fw, ew⟩ := mulM_err m fz fz (by
    rw [vz, abs_of_nonneg qz0]
    have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact (qz.trans (by norm_num : (1 : ℝ) / 64 * (1 / 64) ≤ 2 ^ (0 : ℤ))).trans this)
  rw [vz] at ew
  have ew' := rnd_le ew (B := 1 / 2 ^ 12) (by rw [abs_of_nonneg qz0]; exact qz.trans (by norm_num))
  change Fin64 (mul64M m zz zz) at fw
  change |val (mul64M m zz zz) - _| ≤ _ at ew'
  set w := mul64M m zz zz
  have aw : |val w| ≤ 1 / 32 := by
    obtain ⟨a, b⟩ := abs_le.1 ew'
    have k : (1 : ℝ) / 2 ^ 12 / 2 ^ 52 + 1 / 2 ^ 190 ≤ 1 / 64 := by norm_num
    rw [abs_le]; constructor <;> linarith only [a, b, k, qz, qz0]
  obtain ⟨f0, e0⟩ := c_near (w := wC0) (q := 1 / 2) (1 / 2) (by decide +kernel) (by norm_num)
  obtain ⟨f1, e1⟩ := c_near (w := wC1) (q := -6004799503160661 / 72057594037927936) (-1 / 12) (by decide +kernel)
    (by norm_num [abs_le])
  obtain ⟨f2, e2⟩ := c_near (w := wC2) (q := 6405119470038039 / 288230376151711744) (1 / 45) (by decide +kernel)
    (by norm_num [abs_le])
  obtain ⟨f3, e3⟩ := c_near (w := wC3) (q := -1944411267690119 / 288230376151711744) (-17 / 2520)
    (by decide +kernel) (by norm_num [abs_le])
  obtain ⟨g1, k1⟩ := step m fz f3 f2 az' (by norm_num [abs_le]) (by norm_num [abs_le]) e3 e2 (by norm_num) (by norm_num)
  obtain ⟨g2, k2⟩ := step m fz f1 f0 az' (by norm_num [abs_le]) (by norm_num [abs_le]) e1 e0 (by norm_num) (by norm_num)
  have l1 : |val zz * (-17 / 2520) + 1 / 45| ≤ 1 := by
    rw [vz, abs_le]; constructor <;> linarith only [z0, hsq]
  have l2 : |val zz * (-1 / 12) + 1 / 2| ≤ 1 := by
    rw [vz, abs_le]; constructor <;> linarith only [z0, hsq]
  obtain ⟨g3, k3⟩ := step m fw g1 g2 aw l1 l2 k1 k2 (by norm_num) (by norm_num)
  set p := fma64M m w (fma64M m zz (f64w wC3) (f64w wC2)) (fma64M m zz (f64w wC1) (f64w wC0))
  have hp : |val p - (1 / 2 - z / 12 + z ^ 2 / 45 - 17 * z ^ 3 / 2520)| ≤ 1 / 2 ^ 48 := by
    have e : val p - (1 / 2 - z / 12 + z ^ 2 / 45 - 17 * z ^ 3 / 2520) =
        (val p - (val w * (val zz * (-17 / 2520) + 1 / 45) + (val zz * (-1 / 12) + 1 / 2))) +
          (val w - z * z) * (val zz * (-17 / 2520) + 1 / 45) := by
      simp only [vz]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (val w - z * z)]
    have := mul_le_mul ew' l1 (abs_nonneg _) (by positivity)
    exact (add_le_add k3 this).trans (by norm_num)
  have z2 : 0 ≤ z ^ 2 := by positivity
  have z2' : z ^ 2 ≤ 1 / 64 * z := by rw [sq]; exact mul_le_mul_of_nonneg_right hsq z0
  have z3 : 0 ≤ z ^ 3 := by positivity
  have z3' : z ^ 3 ≤ 1 / 64 * z ^ 2 := by
    rw [show z ^ 3 = z * z ^ 2 by ring]; exact mul_le_mul_of_nonneg_right hsq z2
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  have bp : |val p| ≤ 1 := by
    have k : (1 : ℝ) / 2 ^ 48 ≤ 1 / 100 := by norm_num
    rw [abs_le]; constructor <;> linarith only [p1, p2, k, z0, hsq, z2, z2', z3, z3']
  have bb : |val zz * val p| ≤ z * 1 := by
    rw [vz, abs_mul, abs_of_nonneg z0]; exact mul_le_mul_of_nonneg_left bp z0
  obtain ⟨gy, ky⟩ := mulM_err m fz g3 (by
    have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact (bb.trans (show z * 1 ≤ 2 ^ (0 : ℤ) by norm_num; linarith only [hsq])).trans this)
  refine ⟨gy, ?_⟩
  change |val (mul64M m zz p) - _| ≤ _ at ky
  have hη := η_le'
  have kη : η ≤ 1 / 2 ^ 60 * z :=
    (hη.trans (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 298))).trans
      (mul_le_mul_of_nonneg_left hlow (by norm_num))
  have ky' : |val (mul64M m zz p) - z * val p| ≤ 1 / 2 ^ 50 * z := by
    rw [vz] at ky bb
    refine ky.trans ?_
    have t := mul_le_mul_of_nonneg_left bb (show 0 ≤ 2 * u by rw [u_val]; norm_num)
    rw [u_val] at t ⊢
    linarith only [t, kη, z0]
  have hP : |z * val p - lcP z| ≤ z * (1 / 2 ^ 48) := by
    unfold lcP
    rw [← mul_sub, abs_mul, abs_of_nonneg z0]
    exact mul_le_mul_of_nonneg_left hp z0
  have z5 : z ^ 5 ≤ 1 / 2 ^ 24 * z := by
    rw [show z ^ 5 = z ^ 4 * z by ring]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ z0 hsq 4).trans (by norm_num)) z0
  have e : val (mul64M m zz p) - logcosh (F32.val x) = (val (mul64M m zz p) - z * val p) +
    ((z * val p - lcP z) + (lcP z - logcosh (F32.val x))) := by ring
  rw [e]
  rw [abs_sub_comm] at hT
  refine (abs_add_le _ _).trans ((add_le_add ky' ((abs_add_le _ _).trans (add_le_add hP hT))).trans ?_)
  linarith only [z5, z0]

/-- `log(cosh x)` for `|x| ≤ 1/8`. -/
theorem lc_small_bounds {x : ℝ} (h1 : |x| ≤ 1 / 8) :
    x ^ 2 * (1 / 2 - x ^ 2 / 11) ≤ logcosh x ∧ logcosh x ≤ x ^ 2 / 2 := by
  have hT := lc_taylor h1
  have hsq : |x| ^ 2 ≤ 1 / 64 := (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (by norm_num)
  rw [sq_abs] at hsq
  set z := x ^ 2
  have z0 : 0 ≤ z := sq_nonneg _
  have z2 : 0 ≤ z ^ 2 := by positivity
  have z3 : 0 ≤ z ^ 3 := by positivity
  have z3' : z ^ 3 ≤ 1 / 64 * z ^ 2 := by
    rw [show z ^ 3 = z * z ^ 2 by ring]; exact mul_le_mul_of_nonneg_right hsq z2
  have z4 : 0 ≤ z ^ 4 := by positivity
  have z4' : z ^ 4 ≤ 1 / 64 * z ^ 3 := by
    rw [show z ^ 4 = z * z ^ 3 by ring]; exact mul_le_mul_of_nonneg_right hsq z3
  have z5' : z ^ 5 ≤ 1 / 64 * z ^ 4 := by
    rw [show z ^ 5 = z * z ^ 4 by ring]; exact mul_le_mul_of_nonneg_right hsq z4
  have e : lcP z = z / 2 - z ^ 2 / 12 + z ^ 3 / 45 - 17 * z ^ 4 / 2520 := by unfold lcP; ring
  rw [e] at hT
  obtain ⟨t1, t2⟩ := abs_le.1 hT
  have e2 : z * (1 / 2 - z / 11) = z / 2 - z ^ 2 / 11 := by ring
  rw [e2]
  constructor <;> linarith only [t1, t2, z2, z3, z3', z4, z4', z5']

end Mathri.Special.Logcosh.Tab
