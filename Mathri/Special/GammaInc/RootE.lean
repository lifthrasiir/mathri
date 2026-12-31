/-
The square root of the exponent as a pair, `z + zl` (`zRoot`), and `1/(3 + √W)` as a pair (`vInv`), in both forms.
-/
module

public import Mathri.Special.GammaInc.Quot
public import Mathri.Special.GammaInc.ExpA
public import Mathri.F64.TwoSum
public import Mathri.IR.SL
import Mathri.F64.Exact
import Mathri.F64.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `n - h·a` is rounded once where it is small against `n`. -/
theorem resid_round (b : Bool) {h a n : Binary64} (fh : Fin64 h) (fa : Fin64 a) (fn : Fin64 n) (h0 : 1 / 2 ^ 400 ≤ val h) (h1 : val h ≤ 2 ^ 500)
    (a0 : 1 / 2 ^ 400 ≤ val a) (a1 : val a ≤ 2 ^ 500) (H : |val n - val h * val a| ≤ 1 / 2 ^ 50 * val n) :
    Fin64 (resid b h a n) ∧ val (resid b h a n) = Model.roundAt fmt (val n - val h * val a) := by
  have hp : 0 < val h := lt_of_lt_of_le (by positivity) h0
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have B : val h * val a ≤ 2 ^ 1000 := (mul_le_mul h1 a1 ap.le (by positivity)).trans (le_of_eq (by rw [← pow_add]))
  have N : val n ≤ 2 ^ 1001 := by have := (abs_le.1 H).2; linarith only [this, B]
  have S : |val n - val h * val a| ≤ 2 ^ 960 := H.trans (by linarith only [N])
  cases b
  · have z484 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 400 := by norm_num
    have z500 : (2 : ℝ) ^ 500 ≤ 2 ^ (500 : ℤ) := by norm_num
    obtain ⟨g1, g2, v2⟩ := dkP_spec fh fa (by rw [abs_of_pos hp]; exact z484.trans h0) (by rw [abs_of_pos hp]; exact h1.trans z500)
      (by rw [abs_of_pos ap]; exact z484.trans a0) (by rw [abs_of_pos ap]; exact a1.trans z500)
      (by rw [abs_of_pos (mul_pos hp ap)]; exact B.trans (by norm_num))
    obtain ⟨-, v1, e1⟩ := op_mul fh fa (by rw [abs_of_pos (mul_pos hp ap)]; exact B.trans (by norm_num))
    rw [abs_of_pos (mul_pos hp ap)] at e1
    have L : 1 / 2 ^ 800 ≤ val h * val a := by
      have := mul_le_mul h0 a0 (by positivity) hp.le; exact le_trans (by norm_num) this
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (val h * val a) := le_trans (by norm_num) (mul_le_mul_of_nonneg_left L (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100))
    have c := abs_le.1 H; have d := abs_le.1 e1
    have st := sterbenz (onGrid_val fn) (onGrid_val g1) (by linarith only [c.1, c.2, d.1, d.2, t]) (by linarith only [c.1, c.2, d.1, d.2, t])
    have g3 := sub_fin fn g1 (le_trans (abs_le.2 ⟨by linarith only [c.1, c.2, d.1, d.2, t], by linarith only [c.1, c.2, d.1, d.2, t]⟩ : |val n - val (h * a)| ≤ val n)
      (N.trans (by norm_num)))
    have v3 := (sub_val g3).trans st
    have e : val (n - h * a) - val (dkP h a (h * a)) = val n - val h * val a := by rw [v2, v3]; ring
    have g4 := sub_fin g3 g2 (by rw [e]; exact S.trans (by norm_num))
    simp only [resid, mulE, Bool.false_eq_true, ite_false]
    exact ⟨g4, by rw [sub_val g4, e]⟩
  · have vn : val (-h) = -val h := val_neg fh
    have e : val (-h) * val a + val n = val n - val h * val a := by rw [vn]; ring
    have f := fma_fin (neg_fin fh) fa fn (by rw [e]; exact S.trans (by norm_num))
    simp only [resid, ite_true]
    exact ⟨f, by rw [fma_val f, e]⟩

/-- The correction of the square root `z` of `E` for `E + El`. -/
def zRoot (b : Bool) (z E El : Binary64) : Binary64 := (resid b z z E + El) * Mathri.IR.SL.word 4602678819172646912 / z

private theorem half_val : Fin64 (Mathri.IR.SL.word 4602678819172646912) ∧ val (Mathri.IR.SL.word 4602678819172646912) = 1 / 2 := by
  have h := of_decodes (w := 4602678819172646912) (q := 1 / 2) (by decide +kernel)
  push_cast at h; exact h

/-- From squares to roots. -/
private theorem root_of_sq {y s ε : ℝ} (s0 : 0 < s) (h1 : (1 - 1 / 2 ^ 40) * s ≤ y) (h : |y ^ 2 - s ^ 2| ≤ ε * s ^ 2) : |y - s| ≤ (1 / 2 + 1 / 2 ^ 40) * ε * s := by
  have p : (2 - 1 / 2 ^ 40) * s ≤ y + s := by linarith only [h1]
  have a := abs_nonneg (y - s)
  have e : |y ^ 2 - s ^ 2| = |y - s| * (y + s) := by
    rw [show y ^ 2 - s ^ 2 = (y - s) * (y + s) by ring, abs_mul, abs_of_pos (a := y + s) (lt_of_lt_of_le (mul_pos (by norm_num) s0) p)]
  rw [e] at h
  have k := mul_le_mul_of_nonneg_left p a
  have k2 : |y - s| * (2 - 1 / 2 ^ 40) * s ≤ ε * s * s := by linarith only [k, h]
  have k3 := le_of_mul_le_mul_right k2 s0
  have k4 : 0 ≤ ε * s := le_trans (mul_nonneg a (by norm_num)) k3
  have n : (1 : ℝ) ≤ (2 - 1 / 2 ^ 40) * (1 / 2 + 1 / 2 ^ 40) := by norm_num
  have k5 := mul_le_mul_of_nonneg_left n a
  have k6 := mul_le_mul_of_nonneg_right k3 (by norm_num : (0 : ℝ) ≤ 1 / 2 + 1 / 2 ^ 40)
  linarith only [k5, k6]

/-- **The root as a pair.** -/
theorem zRoot_near (b : Bool) {E El : Binary64} {W : ℝ} (fE : Fin64 E) (fl : Fin64 El) (w1 : 1 / 2 ^ 112 ≤ W) (w2 : W ≤ 2 ^ 10)
    (h1 : |val E + val El - W| ≤ (1 / 2 ^ 62 + 1 / 2 ^ 67) * W) (h2 : |val E - W| ≤ 101 / 100 * (1 / 2 ^ 53) * W) (h3 : |val El| ≤ 101 / 100 * (1 / 2 ^ 53) * W) :
    let z : Binary64 := ExecFloat.Binary.sqrt E
    let zl : Binary64 := zRoot b z E El
    Fin64 z ∧ Fin64 zl ∧ |val z - Real.sqrt W| ≤ 203 / 100 * (1 / 2 ^ 53) * Real.sqrt W ∧ |val zl| ≤ 2 * (1 / 2 ^ 53) * Real.sqrt W ∧
      |val z + val zl - Real.sqrt W| ≤ (1 / 2 ^ 63 + 1 / 2 ^ 67) * Real.sqrt W := by
  intro z zl
  have W0 : 0 < W := lt_of_lt_of_le (by positivity) w1
  have E1 := abs_le.1 h2
  have E0 : 0 < val E := by linarith only [E1.1, W0]
  have fz : Fin64 z := sqrt_fin fE E0.le
  have ez := sqrt_err fE E0.le
  change |val z - _| ≤ _ at ez
  have hs : Real.sqrt W ^ 2 = W := Real.sq_sqrt W0.le
  have hr : Real.sqrt (val E) ^ 2 = val E := Real.sq_sqrt E0.le
  have s0 : 0 < Real.sqrt W := Real.sqrt_pos.2 W0
  have r0 : 0 < Real.sqrt (val E) := Real.sqrt_pos.2 E0
  have s1 : 1 / 2 ^ 56 ≤ Real.sqrt W := Real.le_sqrt_of_sq_le (le_trans (le_of_eq (by norm_num)) w1)
  have s2 : Real.sqrt W ≤ 2 ^ 5 := Real.sqrt_le_iff.2 ⟨by norm_num, w2.trans (by norm_num)⟩
  have t : η ≤ 1 / 2 ^ 900 * Real.sqrt W := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 900)); unfold η; norm_num
  have eu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  rw [eu] at ez
  have tW : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 * W := le_trans (by norm_num) (mul_le_mul_of_nonneg_left w1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 800))
  generalize Real.sqrt W = s at *
  generalize Real.sqrt (val E) = r at *
  -- `r` against `s`
  have rs : |r - s| ≤ 101 / 100 * (1 / 2 ^ 53) * s := by
    have e : |r ^ 2 - s ^ 2| = |r - s| * (r + s) := by rw [show r ^ 2 - s ^ 2 = (r - s) * (r + s) by ring, abs_mul, abs_of_pos (a := r + s) (by linarith only [r0, s0])]
    rw [hr, hs] at e
    rw [e, ← hs] at h2
    have k := mul_le_mul_of_nonneg_left (show s ≤ r + s by linarith only [r0]) (abs_nonneg (r - s))
    exact le_of_mul_le_mul_right (by linarith only [k, h2]) s0
  have r1 := abs_le.1 rs
  have ez' : |val z - r| ≤ 1001 / 1000 * (1 / 2 ^ 53) * s := by linarith only [ez, r1.2, t, s0]
  have zs : |val z - s| ≤ 203 / 100 * (1 / 2 ^ 53) * s := by
    have := abs_add_le (val z - r) (r - s); rw [sub_add_sub_cancel] at this; linarith only [this, ez', rs, s0]
  have z1 := abs_le.1 zs
  have z0 : 0 < val z := by linarith only [z1.1, s0]
  -- the residual
  have R1 : |val E - val z * val z| ≤ 201 / 100 * (1 / 2 ^ 53) * W := by
    rw [← hr, show r ^ 2 - val z * val z = (r - val z) * (r + val z) by ring, abs_mul, abs_of_pos (a := r + val z) (by linarith only [r0, z0]), abs_sub_comm, ← hs]
    have k := mul_le_mul ez' (show r + val z ≤ 2002 / 1000 * s by linarith only [r1.2, z1.2, s0]) (by linarith only [r0, z0]) (by positivity)
    have k2 := mul_le_mul_of_nonneg_right (by norm_num : (1001 : ℝ) / 1000 * (1 / 2 ^ 53) * (2002 / 1000) ≤ 201 / 100 * (1 / 2 ^ 53)) (sq_nonneg s)
    linarith only [k, k2]
  obtain ⟨f1, v1⟩ := resid_round b fz fz fE (by have : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 * (1 / 2 ^ 56) := by norm_num
                                                linarith only [this, s1, z1.1, s0]) (by linarith only [s2, z1.2, s0])
    (by have : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 * (1 / 2 ^ 56) := by norm_num
        linarith only [this, s1, z1.1, s0]) (by linarith only [s2, z1.2, s0]) (by linarith only [R1, E1.1, W0])
  have e1 := rerr (val E - val z * val z)
  rw [← v1] at e1
  obtain ⟨fh, vh⟩ := half_val
  have ezl : zl = (resid b z z E + El) * Mathri.IR.SL.word 4602678819172646912 / z := rfl
  generalize resid b z z E = R at *
  generalize Mathri.IR.SL.word 4602678819172646912 = hf at *
  have R2 : |val R| ≤ 202 / 100 * (1 / 2 ^ 53) * W := by have := abs_le_of_sub e1; linarith only [this, R1, tW, W0]
  have m1 : |val R + val El| ≤ 304 / 100 * (1 / 2 ^ 53) * W := (abs_add_le _ _).trans (by linarith only [R2, h3, W0])
  obtain ⟨f2, -, e2⟩ := op_add f1 fl (m1.trans (by linarith only [w2, W0]))
  generalize R + El = m at *
  have m2 : |val m| ≤ 305 / 100 * (1 / 2 ^ 53) * W := by have := abs_le_of_sub e2; linarith only [this, m1, tW, W0]
  have m3 : |val m * val hf| ≤ 153 / 100 * (1 / 2 ^ 53) * W := by rw [vh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [m2, W0]
  obtain ⟨f3, -, e3⟩ := op_mul f2 fh (m3.trans (by linarith only [w2, W0]))
  generalize m * hf = h at *
  have m4 : |val h| ≤ 154 / 100 * (1 / 2 ^ 53) * W := by have := abs_le_of_sub e3; linarith only [this, m3, tW, W0]
  have d1 : |val h / val z| ≤ 155 / 100 * (1 / 2 ^ 53) * s := by
    rw [abs_div, abs_of_pos z0, div_le_iff₀ z0]
    rw [← hs] at m4
    have k := mul_le_mul_of_nonneg_left (show 999 / 1000 * s ≤ val z by linarith only [z1.1, s0]) (by positivity : 0 ≤ 155 / 100 * (1 / 2 ^ 53) * s)
    have k2 := mul_le_mul_of_nonneg_right (by norm_num : (154 : ℝ) / 100 * (1 / 2 ^ 53) ≤ 155 / 100 * (1 / 2 ^ 53) * (999 / 1000)) (sq_nonneg s)
    linarith only [k, k2, m4]
  have f4 := div_fin f3 fz z0.ne' (d1.trans (le_trans (by linarith only [s2, s0] : _ ≤ (2 : ℝ) ^ 1000) big900))
  have v4 := div_val fz f4
  have e4 := rerr (val h / val z)
  rw [← v4, ← ezl] at e4
  rw [← ezl] at f4
  have d2 : |val zl| ≤ 156 / 100 * (1 / 2 ^ 53) * s := by
    have := abs_le_of_sub e4
    have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * s := le_trans (by norm_num) (mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 900))
    linarith only [this, d1, t2, s0]
  -- the square
  have q1 : |2 * val z * val zl - (val E + val El - val z * val z)| ≤ 1 / 2 ^ 101 * W := by
    have a1 : |2 * val z * (val zl - val h / val z)| ≤ 1 / 2 ^ 103 * W := by
      rw [abs_mul, abs_of_pos (by linarith only [z0] : 0 < 2 * val z)]
      have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * s := le_trans (by norm_num) (mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 900))
      have k := mul_le_mul (show 2 * val z ≤ 201 / 100 * s by linarith only [z1.2, s0]) (show |val zl - val h / val z| ≤ 156 / 100 * (1 / 2 ^ 106) * s by linarith only [e4, d1, t2, s0])
        (abs_nonneg _) (by positivity)
      rw [← hs]
      have k2 := mul_le_mul_of_nonneg_right (by norm_num : (201 : ℝ) / 100 * (156 / 100 * (1 / 2 ^ 106)) ≤ 1 / 2 ^ 103) (sq_nonneg s)
      linarith only [k, k2]
    have a2 := abs_add_le (2 * val z * (val zl - val h / val z)) (2 * (val h - val m * val hf))
    have a3 := abs_add_le (2 * val z * (val zl - val h / val z) + 2 * (val h - val m * val hf)) (val m - (val R + val El))
    have a4 := abs_add_le (2 * val z * (val zl - val h / val z) + 2 * (val h - val m * val hf) + (val m - (val R + val El))) (val R - (val E - val z * val z))
    rw [show 2 * val z * (val zl - val h / val z) + 2 * (val h - val m * val hf) + (val m - (val R + val El)) + (val R - (val E - val z * val z)) =
      2 * val z * val zl - (val E + val El - val z * val z) by rw [vh]; field_simp; ring] at a4
    rw [abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at a2
    linarith only [a1, a2, a3, a4, e1, e2, e3, R1, m1, m3, tW, W0]
  have q2 : val zl ^ 2 ≤ 1 / 2 ^ 104 * W := by
    rw [← sq_abs, ← hs]
    have k := pow_le_pow_left₀ (abs_nonneg _) d2 2
    have k2 := mul_le_mul_of_nonneg_right (by norm_num : ((156 : ℝ) / 100 * (1 / 2 ^ 53)) ^ 2 ≤ 1 / 2 ^ 104) (sq_nonneg s)
    linarith only [k, k2]
  have q3 : |(val z + val zl) ^ 2 - s ^ 2| ≤ (1 / 2 ^ 62 + 1 / 2 ^ 67 + 1 / 2 ^ 100) * s ^ 2 := by
    have a1 := abs_add_le (2 * val z * val zl - (val E + val El - val z * val z)) (val E + val El - W)
    have a2 := abs_add_le (2 * val z * val zl - (val E + val El - val z * val z) + (val E + val El - W)) (val zl ^ 2)
    rw [show 2 * val z * val zl - (val E + val El - val z * val z) + (val E + val El - W) + val zl ^ 2 = (val z + val zl) ^ 2 - W by ring, abs_of_nonneg (sq_nonneg (val zl))] at a2
    rw [hs]; linarith only [a1, a2, q1, q2, h1, W0]
  refine ⟨fz, f4, zs, by linarith only [d2, s0], (root_of_sq s0 (by linarith only [z1.1, (abs_le.1 d2).1, s0]) q3).trans (mul_le_mul_of_nonneg_right (by norm_num) s0.le)⟩

end Mathri.Special.GammaInc
