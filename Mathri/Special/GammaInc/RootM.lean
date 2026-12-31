/-
`√a` as a pair from `1/a` rounded (`rootM`, its low part), and `√a/x` (`rxPair`).
-/
module

public import Mathri.Special.GammaInc.RootE
public import Mathri.Special.GammaInc.Pair
import Mathri.F64.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `√a - s`, `s = √a` rounded. -/
def rootM (b : Bool) (a ia s : Binary64) : Binary64 := s * (resid b s s a * ia * Mathri.IR.SL.word 4602678819172646912)

/-- `√a/x`. -/
def rxPair (b : Bool) (a ia x ix s : Binary64) : Binary64 × Binary64 := quot2 b s (rootM b a ia s) x ix

private theorem half_val' : Fin64 (Mathri.IR.SL.word 4602678819172646912) ∧ val (Mathri.IR.SL.word 4602678819172646912) = 1 / 2 := by
  have h := of_decodes (w := 4602678819172646912) (q := 1 / 2) (by decide +kernel)
  push_cast at h; exact h

/-- In units of `r = √a`: `s = 1 + p`, `ia·a = 1 + q`. -/
private theorem real {p q e d n : ℝ} (hp : |p| ≤ 1001 / 1000 * (1 / 2 ^ 53)) (hq : |q| ≤ 1001 / 1000 * (1 / 2 ^ 53)) (he : |e - (1 - (1 + p) ^ 2)| ≤ 1 / 2 ^ 104)
    (hd : |d - e * (1 + q) / 2| ≤ 1 / 2 ^ 103) (hn : |n - (1 + p) * d| ≤ 1 / 2 ^ 103) : |1 + p + n - 1| ≤ 1 / 2 ^ 101 ∧ |n| ≤ 1002 / 1000 * (1 / 2 ^ 53) := by
  have mm : ∀ {x y A B : ℝ}, |x| ≤ A → |y| ≤ B → |x * y| ≤ A * B := fun hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have pp := abs_le.1 (mm hp hp)
  have p' := abs_le.1 hp
  have e' := abs_le.1 he
  have n1 : (1001 : ℝ) / 1000 * (1 / 2 ^ 53) * (1001 / 1000 * (1 / 2 ^ 53)) ≤ 1003 / 1000 * (1 / 2 ^ 106) := by norm_num
  have E : |e| ≤ 201 / 100 * (1 / 2 ^ 53) := by
    have n : (1003 : ℝ) / 1000 * (1 / 2 ^ 106) + 1 / 2 ^ 104 ≤ 1 / 1000 * (1 / 2 ^ 53) := by norm_num
    rw [abs_le]; constructor <;> linarith only [e'.1, e'.2, p'.1, p'.2, pp.1, pp.2, n1, n]
  have eq := abs_le.1 (mm E hq)
  have d' := abs_le.1 hd
  have D : |d| ≤ 1006 / 1000 * (1 / 2 ^ 53) := by
    have E' := abs_le.1 E
    have n : (201 : ℝ) / 100 * (1 / 2 ^ 53) * (1001 / 1000 * (1 / 2 ^ 53)) + 1 / 2 ^ 103 ≤ 1 / 1000 * (1 / 2 ^ 53) := by norm_num
    rw [abs_le]; constructor <;> linarith only [d'.1, d'.2, eq.1, eq.2, E'.1, E'.2, n]
  have pd := abs_le.1 (mm hp D)
  have n' := abs_le.1 hn
  have m1 : (201 : ℝ) / 100 * (1 / 2 ^ 53) * (1001 / 1000 * (1 / 2 ^ 53)) ≤ 202 / 100 * (1 / 2 ^ 106) := by norm_num
  have m2 : (1001 : ℝ) / 1000 * (1 / 2 ^ 53) * (1006 / 1000 * (1 / 2 ^ 53)) ≤ 101 / 100 * (1 / 2 ^ 106) := by norm_num
  have R : |1 + p + n - 1| ≤ 1 / 2 ^ 101 := by
    rw [abs_le]; constructor <;> linarith only [e'.1, e'.2, d'.1, d'.2, n'.1, n'.2, eq.1, eq.2, pd.1, pd.2, pp.1, pp.2, n1, m1, m2]
  refine ⟨R, ?_⟩
  have r' := abs_le.1 R
  have n : (1 : ℝ) / 2 ^ 101 ≤ 1 / 1000 * (1 / 2 ^ 53) := by norm_num
  rw [abs_le]; constructor <;> linarith only [r'.1, r'.2, p'.1, p'.2, n]

theorem rootM_near (b : Bool) {a ia : Binary64} (fa : Fin64 a) (fi : Fin64 ia) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) :
    let s : Binary64 := ExecFloat.Binary.sqrt a
    Fin64 s ∧ Fin64 (rootM b a ia s) ∧ |val s - √(val a)| ≤ 1001 / 1000 * (1 / 2 ^ 53) * √(val a) ∧ |val (rootM b a ia s)| ≤ 1002 / 1000 * (1 / 2 ^ 53) * √(val a) ∧
      |val s + val (rootM b a ia s) - √(val a)| ≤ 1 / 2 ^ 101 * √(val a) := by
  intro s
  obtain ⟨fh, vh⟩ := half_val'
  have a0 : 0 < val a := by linarith only [a1]
  have fs : Fin64 s := sqrt_fin fa a0.le
  have es := sqrt_err fa a0.le
  change |val s - _| ≤ _ at es
  have sq := Real.sq_sqrt a0.le
  have r1 : 1 ≤ √(val a) := Real.one_le_sqrt.2 a1
  have r2 : √(val a) ≤ 2 ^ 249 := Real.sqrt_le_iff.2 ⟨by positivity, a2.trans (le_of_eq (by rw [← pow_mul]))⟩
  have eu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by unfold η; norm_num
  rw [eu] at es
  rw [← sq] at hi
  unfold rootM
  generalize Mathri.IR.SL.word 4602678819172646912 = hf at *
  clear_value s
  generalize √(val a) = r at *
  have r0 : 0 < r := by linarith only [r1]
  have rr : 0 < r ^ 2 := by positivity
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 600 * r := le_trans (by norm_num) (mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 600))
  have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 600 * r ^ 2 := le_trans (by norm_num) (mul_le_mul_of_nonneg_left (one_le_pow₀ r1 (n := 2)) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 600))
  have hs : |val s - r| ≤ 1001 / 1000 * (1 / 2 ^ 53) * r := by linarith only [es, hη, t1, r0]
  have hi' : |val ia * r ^ 2 - 1| ≤ 1001 / 1000 * (1 / 2 ^ 53) := hi.trans (by norm_num)
  have s1 := abs_le.1 hs
  have s0 : 0 < val s := by linarith only [s1.1, r0]
  have s2 : val s ≤ (1 + 1 / 2 ^ 50) * r := by linarith only [s1.2, r0]
  have s3 : (1 - 1 / 2 ^ 50) * r ≤ val s := by linarith only [s1.1, r0]
  have A2 : |val a - val s * val s| ≤ 3 * (1 / 2 ^ 53) * r ^ 2 := by
    rw [← sq, show r ^ 2 - val s * val s = -((val s - r) * (val s + r)) by ring, abs_neg, abs_mul, abs_of_pos (a := val s + r) (by linarith only [s0, r0])]
    refine (mul_le_mul hs (by linarith only [s2] : val s + r ≤ (2 + 1 / 2 ^ 50) * r) (by linarith only [s0, r0]) (by positivity)).trans ?_
    rw [show 1001 / 1000 * (1 / 2 ^ 53) * r * ((2 + 1 / 2 ^ 50) * r) = 1001 / 1000 * (1 / 2 ^ 53) * (2 + 1 / 2 ^ 50) * r ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) rr.le
  have s500 : val s ≤ 2 ^ 500 := s2.trans (le_trans (mul_le_mul_of_nonneg_left r2 (by norm_num)) (by norm_num))
  have s400 : 1 / 2 ^ 400 ≤ val s := le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left r1 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 50))) s3
  obtain ⟨g3, v3⟩ := resid_round b fs fs fa s400 s500 s400 s500 (A2.trans (by rw [← sq]; exact mul_le_mul_of_nonneg_right (by norm_num) rr.le))
  have w3 := rerr (val a - val s * val s)
  rw [← v3] at w3
  generalize resid b s s a = x2 at *
  rw [← sq] at A2 w3
  have w3' : |val x2 - (r ^ 2 - val s * val s)| ≤ 1 / 2 ^ 104 * r ^ 2 := by linarith only [w3, A2, t2, rr]
  have x2a : |val x2| ≤ 4 * (1 / 2 ^ 53) * r ^ 2 := by have := abs_le_of_sub w3'; linarith only [this, A2, rr]
  have i1 := abs_le.1 hi'
  have ia1 : |val ia * r ^ 2| ≤ 1 + 1 / 2 ^ 50 := by
    have n : (1001 : ℝ) / 1000 * (1 / 2 ^ 53) ≤ 1 / 2 ^ 50 := by norm_num
    rw [abs_le]; constructor <;> linarith only [i1.1, i1.2, n]
  have y2 : |val x2 * val ia| ≤ 5 * (1 / 2 ^ 53) := by
    have e : val x2 * val ia = val x2 / r ^ 2 * (val ia * r ^ 2) := by field_simp
    have k : |val x2 / r ^ 2| ≤ 4 * (1 / 2 ^ 53) := by rw [abs_div, abs_of_pos rr, div_le_iff₀ rr]; exact x2a
    rw [e, abs_mul]; exact (mul_le_mul k ia1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨g5, -, e5⟩ := op_mul g3 fi (y2.trans (by norm_num))
  generalize x2 * ia = k at *
  have ka : |val k| ≤ 6 * (1 / 2 ^ 53) := by
    have := abs_le_of_sub e5
    have n : 5 * (1 / 2 ^ 53) + (1 / 2 ^ 53 * (5 * (1 / 2 ^ 53)) + 1 / 2 ^ 1000) ≤ (6 : ℝ) * (1 / 2 ^ 53) := by norm_num
    linarith only [this, y2, n]
  have y3 : |val k * val hf| ≤ 3 * (1 / 2 ^ 53) := by rw [vh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [ka]
  obtain ⟨g6, -, e6⟩ := op_mul g5 fh (y3.trans (by norm_num))
  generalize k * hf = d at *
  have da : |val d| ≤ 4 * (1 / 2 ^ 53) := by
    have := abs_le_of_sub e6
    have n : 3 * (1 / 2 ^ 53) + (1 / 2 ^ 53 * (3 * (1 / 2 ^ 53)) + 1 / 2 ^ 1000) ≤ (4 : ℝ) * (1 / 2 ^ 53) := by norm_num
    linarith only [this, y3, n]
  have y4 : |val s * val d| ≤ 5 * (1 / 2 ^ 53) * r := by
    rw [abs_mul, abs_of_pos s0]; refine (mul_le_mul s2 da (abs_nonneg _) (by positivity)).trans ?_
    rw [show (1 + 1 / 2 ^ 50) * r * (4 * (1 / 2 ^ 53)) = (1 + 1 / 2 ^ 50) * (4 * (1 / 2 ^ 53)) * r by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) r0.le
  obtain ⟨g7, -, e7⟩ := op_mul fs g6 (y4.trans ((mul_le_mul_of_nonneg_left r2 (by norm_num)).trans (by norm_num)))
  generalize s * d = n at *
  have un : ∀ {z c : ℝ}, |z| ≤ c * r → |z / r| ≤ c := fun h => by rw [abs_div, abs_of_pos r0, div_le_iff₀ r0]; exact h
  obtain ⟨R1, R2⟩ := real (p := val s / r - 1) (q := val ia * r ^ 2 - 1) (e := val x2 / r ^ 2) (d := val d) (n := val n / r)
    (by rw [show val s / r - 1 = (val s - r) / r by field_simp]; exact un hs) hi'
    (by
      rw [show val x2 / r ^ 2 - (1 - (1 + (val s / r - 1)) ^ 2) = (val x2 - (r ^ 2 - val s * val s)) / r ^ 2 by field_simp; ring, abs_div, abs_of_pos rr, div_le_iff₀ rr]; exact w3')
    (by
      rw [show val x2 / r ^ 2 * (1 + (val ia * r ^ 2 - 1)) / 2 = val x2 * val ia / 2 by field_simp; ring]
      have := abs_add_le (val d - val k * val hf) ((val k - val x2 * val ia) * (1 / 2))
      rw [show val d - val k * val hf + (val k - val x2 * val ia) * (1 / 2) = val d - val x2 * val ia / 2 by rw [vh]; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      have n : 1 / 2 ^ 53 * (3 * (1 / 2 ^ 53)) + 1 / 2 ^ 1000 + (1 / 2 ^ 53 * (5 * (1 / 2 ^ 53)) + 1 / 2 ^ 1000) * (1 / 2) ≤ (1 : ℝ) / 2 ^ 103 := by norm_num
      linarith only [this, e5, e6, y2, y3, n])
    (by
      rw [show val n / r - (1 + (val s / r - 1)) * val d = (val n - val s * val d) / r by field_simp; ring]
      refine un (e7.trans ?_); linarith only [y4, t1, r0])
  refine ⟨fs, g7, hs, ?_, ?_⟩
  · rw [abs_div, abs_of_pos r0, div_le_iff₀ r0] at R2; exact R2
  · rw [show 1 + (val s / r - 1) + val n / r - 1 = (val s + val n - r) / r by field_simp; ring, abs_div, abs_of_pos r0, div_le_iff₀ r0] at R1; exact R1

/-- **`√a/x`.** -/
theorem rxPair_near (b : Bool) {a ia x ix : Binary64} (fa : Fin64 a) (fi : Fin64 ia) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400)
    (fx : Fin64 x) (fix : Fin64 ix) (x1 : 1 ≤ val x) (x2 : val x ≤ 2 ^ 58) (hx : val ix = Model.roundAt fmt (1 / val x)) :
    let g := rxPair b a ia x ix (ExecFloat.Binary.sqrt a)
    PNear g.1 g.2 (√(val a) / val x) (1 / 2 ^ 100 * (√(val a) / val x)) := by
  intro g
  obtain ⟨f1, f2, e1, e2, e3⟩ := rootM_near b fa fi a1 a2 hi
  have a0 : 0 < val a := by linarith only [a1]
  have x0 : 0 < val x := by linarith only [x1]
  have r1 : 1 ≤ √(val a) := Real.one_le_sqrt.2 a1
  have r2 : √(val a) ≤ 2 ^ 249 := Real.sqrt_le_iff.2 ⟨by positivity, a2.trans (le_of_eq (by rw [← pow_mul]))⟩
  have hg : g = quot2 b (ExecFloat.Binary.sqrt a) (rootM b a ia (ExecFloat.Binary.sqrt a)) x ix := rfl
  clear_value g
  generalize (ExecFloat.Binary.sqrt a : Binary64) = s at *
  generalize rootM b a ia s = m at *
  generalize √(val a) = r at *
  have r0 : 0 < r := by linarith only [r1]
  have s1 := abs_le.1 e1
  have n0 : (1001 : ℝ) / 1000 * (1 / 2 ^ 53) ≤ 1 / 10000 := by norm_num
  have n0' := mul_le_mul_of_nonneg_right n0 r0.le
  have s0 : 0 < val s := by linarith only [s1.1, n0', r0]
  have s3 : (1 - 1002 / 1000 * (1 / 2 ^ 53)) * r ≤ val s := by linarith only [s1.1, r0]
  obtain ⟨g1, g2, h1, h2, h3⟩ := quot2_near b f1 f2 fx fix x1 (x2.trans (by norm_num)) hx (by
      rw [abs_of_pos s0]
      have := mul_le_mul_of_nonneg_left x2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 480)
      have n : (1 : ℝ) / 2 ^ 480 * 2 ^ 58 ≤ 1 / 2 := by norm_num
      linarith only [this, n, s1.1, n0', r1]) (by
      rw [abs_of_pos s0]
      have : (102 / 100 : ℝ) * 2 ^ 249 ≤ 2 ^ 499 := by norm_num
      linarith only [this, s1.2, n0', r2]) (by
      rw [abs_of_pos s0]
      have := mul_le_mul_of_nonneg_left s3 (by norm_num : (0 : ℝ) ≤ 101 / 100 * (1 / 2 ^ 53))
      have n := mul_le_mul_of_nonneg_right (by norm_num : (1002 : ℝ) / 1000 * (1 / 2 ^ 53) ≤ 101 / 100 * (1 / 2 ^ 53) * (1 - 1002 / 1000 * (1 / 2 ^ 53))) r0.le
      linarith only [this, n, e2])
  rw [← hg] at g1 g2 h1 h2 h3
  have R0 : 0 < r / val x := by positivity
  have q1 : |val s / val x| ≤ 1001 / 1000 * (r / val x) := by
    rw [abs_of_pos (by positivity), ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith only [s1.2, n0', r0]) x0.le
  refine ⟨g1, g2, ?_, ?_⟩
  · rw [abs_of_pos R0]
    have n := mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) / 2 ^ 53 * (1001 / 1000) ≤ 1 / 2 ^ 49) R0.le
    have := mul_le_mul_of_nonneg_left q1 (by positivity : (0 : ℝ) ≤ 4 / 2 ^ 53)
    linarith only [h3, n, this]
  · have t := abs_add_le (val g.2 - ((val s + val m) / val x - val g.1)) ((val s + val m) / val x - r / val x)
    rw [show val g.2 - ((val s + val m) / val x - val g.1) + ((val s + val m) / val x - r / val x) = val g.1 + val g.2 - r / val x by ring] at t
    have e : |(val s + val m) / val x - r / val x| ≤ 1 / 2 ^ 101 * (r / val x) := by
      rw [← sub_div, abs_div, abs_of_pos x0, ← mul_div_assoc]; exact div_le_div_of_nonneg_right e3 x0.le
    have := mul_le_mul_of_nonneg_left q1 (by positivity : (0 : ℝ) ≤ 7 / 8 * (1 / 2 ^ 102))
    have n := mul_le_mul_of_nonneg_right (by norm_num : (7 : ℝ) / 8 * (1 / 2 ^ 102) * (1001 / 1000) + 1 / 2 ^ 101 ≤ 1 / 2 ^ 100) R0.le
    linarith only [t, h2, e, this, n]

end Mathri.Special.GammaInc
