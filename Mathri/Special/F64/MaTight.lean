/-
The error of `a·b + c` in any rounding mode, fused or not, with the factors of its two parts (`ma_tight`), and the change of a
polynomial with its argument (`pvF_lip`).
-/
module

public import Mathri.Special.RiemannZeta.Estrin
public import Mathri.F64.MulAddM
import Mathri.F64.ModeDD
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `a·b + c`, fused or not. -/
theorem ma_tight (m : Mode) (fma : Bool) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (h : |val a * val b| + |val c| ≤ 2 ^ 900) : Fin64 (maM m fma a b c) ∧
      |val (maM m fma a b c) - (val a * val b + val c)| ≤
        1 / 2 ^ 51 * (1 + 1 / 2 ^ 50) * |val a * val b| + 1 / 2 ^ 52 * |val c| + 1 / 2 ^ 250 := by
  have hb : (2 : ℝ) ^ 902 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e9 : (2 : ℝ) ^ 902 = 4 * 2 ^ 900 := by rw [show 902 = 900 + 2 from rfl, pow_add]; ring
  have o1 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  have c0 := abs_nonneg (val c)
  have p0 := abs_nonneg (val a * val b)
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 260 := by norm_num [η]
  have t2 : (1 : ℝ) / 2 ^ 260 ≤ 1 := by norm_num
  have hz := abs_add_le (val a * val b) (val c)
  cases fma with
  | true =>
    obtain ⟨f, v⟩ := fmaM_val m fa fb fc (by linarith only [hz, h, hb, e9, o1])
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.fma a b c m) - _| ≤ _
    rw [v]
    have := roundAtM_err m (val a * val b + val c)
    rw [hu] at this
    norm_num [-abs_mul] at this hz hη ⊢; linarith only [this, hz, c0, p0, hη]
  | false =>
    obtain ⟨f1, e1⟩ := mulM_err m fa fb (by linarith only [h, hb, e9, o1, c0])
    rw [hu] at e1
    change Fin64 (mul64M m a b) at f1
    change |val (mul64M m a b) - val a * val b| ≤ _ at e1
    have q2 := abs_le_of_sub e1
    have q3 := abs_add_le (val (mul64M m a b)) (val c)
    obtain ⟨f2, e2⟩ := addM_err m f1 fc (by
      norm_num [-abs_mul] at q2 hη
      linarith only [q2, q3, t2, h, hb, e9, o1, c0, p0, hη])
    rw [hu] at e2
    refine ⟨f2, ?_⟩
    change |val (add64M m (mul64M m a b) c) - _| ≤ _
    change |val (add64M m (mul64M m a b) c) - (val (mul64M m a b) + val c)| ≤ _ at e2
    have t := abs_sub_le (val (add64M m (mul64M m a b) c)) (val (mul64M m a b) + val c) (val a * val b + val c)
    rw [show val (mul64M m a b) + val c - (val a * val b + val c) = val (mul64M m a b) - val a * val b by ring] at t
    norm_num [-abs_mul] at t e1 e2 q2 q3 hη ⊢
    linarith only [t, e1, e2, q2, q3, c0, p0, hη]

/-- A polynomial at two points of `[-1, 1]`. -/
theorem pvF_lip {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : ∀ cs : List Binary64,
    |pvF cs x - pvF cs y| ≤ cs.length * absF cs * |x - y|
  | [] => by simp [pvF, absF]
  | c :: cs => by
    have ih := pvF_lip hx hy cs
    have hP := abs_pvF_le hx cs
    have A0 := absF_nonneg cs
    have d0 := abs_nonneg (x - y)
    have e : pvF (c :: cs) x - pvF (c :: cs) y = (x - y) * pvF cs x + y * (pvF cs x - pvF cs y) := by
      simp only [pvF, List.foldr_cons]; ring
    have e' : absF (c :: cs) = |val c| + absF cs := rfl
    rw [e, e', List.length_cons]
    have a1 : |(x - y) * pvF cs x| ≤ |x - y| * absF cs := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hP d0
    have a2 : |y * (pvF cs x - pvF cs y)| ≤ cs.length * absF cs * |x - y| := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hy).trans ih
    refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans ?_)
    have a3 : 0 ≤ ((cs.length : ℝ) + 1) * |val c| * |x - y| := by positivity
    push_cast
    linarith only [a3]

end Mathri.Special.F64
