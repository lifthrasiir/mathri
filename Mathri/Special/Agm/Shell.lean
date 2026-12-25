/-
The special inputs of `agm` around a kernel `K` for two positive finite numbers (`shellV`,
`shellIR`), and the clamp of the kernel's result to the larger argument (`clampV`): the mean is at
most that, so the clamp loses nothing and keeps the result finite.
-/
module

public import Mathri.Special.Agm.Spec
public import Mathri.Special.IR.Call1
import Mathri.F64.Class
import Mathri.Special.F32.Via64
import Mathri.Special.F64.NearU
import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.Special.Agm

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The results where an argument is not positive: `+0` for two finite `x, y ≥ 0`, else NaN. -/
def endV (x y : Binary64) : Binary64 :=
  if d64 0x8000000000000001 < x then
    if d64 0x8000000000000001 < y then
      if d64 0x7fefffffffffffff < x then d64 0x7ff8000000000000
      else if d64 0x7fefffffffffffff < y then d64 0x7ff8000000000000
      else d64 0
    else d64 0x7ff8000000000000
  else d64 0x7ff8000000000000

/-- `K` inside the special inputs. -/
def shellV (K : Binary64 → Binary64 → Binary64) (x y : Binary64) : Binary64 :=
  if d64 0 < x then
    if d64 0 < y then
      if d64 0x7fefffffffffffff < x then d64 0x7ff0000000000000
      else if d64 0x7fefffffffffffff < y then d64 0x7ff0000000000000
      else K x y
    else endV x y
  else endV x y

/-- The larger of `x`, `y`. -/
def maxV (x y : Binary64) : Binary64 := if x < y then y else x

/-- The smaller of `r`, `m`. -/
def minV (r m : Binary64) : Binary64 := if r < m then r else m

/-- `r`, at most the larger of `x`, `y`. -/
def clampV (r x y : Binary64) : Binary64 := minV r (maxV x y)

/-- `endV` of `x`, `y`. -/
def endIR {Γ : List Ty} (x y : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (.lt64 (.f64 0x8000000000000001) x)
    (.ite (.lt64 (.f64 0x8000000000000001) y)
      (.ite (.lt64 (.f64 0x7fefffffffffffff) x) (nan64 y)
        (.ite (.lt64 (.f64 0x7fefffffffffffff) y) (nan64 x) (.f64 0)))
      (nan64 y))
    (nan64 x)

/-- `shellV` on `[y, x, …]`, of the kernel `K` on the same variables. -/
def shellIR {Γ : List Ty} (K : Exp (.f64 :: .f64 :: Γ) .f64) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .ite (.lt64 (.f64 0) (v# 1))
    (.ite (.lt64 (.f64 0) (v# 0))
      (.ite (.lt64 (.f64 0x7fefffffffffffff) (v# 1)) (.ofBits64 (.word 0x7ff0000000000000#64))
        (.ite (.lt64 (.f64 0x7fefffffffffffff) (v# 0)) (.ofBits64 (.word 0x7ff0000000000000#64)) K))
      (endIR (v# 1) (v# 0)))
    (endIR (v# 1) (v# 0))

/-- `clampV r x y`, with `x`, `y` in the context of `r` (`[r, …]`) and `r` in that of the maximum. -/
def clampIR {Γ : List Ty} (r : Exp Γ .f64) (x y : Exp (.f64 :: Γ) .f64) : Exp Γ .f64 :=
  .let_ "" r (.let_ "" (.ite (.lt64 x y) y x) (.ite (.lt64 (v# 1) (v# 0)) (v# 1) (v# 0)))

theorem clampIR_eval (pool : Nat → Binary32) {Γ : List Ty} (r : Exp Γ .f64)
    (x y : Exp (.f64 :: Γ) .f64) (ρ : Env Γ) {a b : Binary64}
    (hx : x.evalP pool (.cons (r.evalP pool ρ) ρ) = a)
    (hy : y.evalP pool (.cons (r.evalP pool ρ) ρ) = b) :
    (clampIR r x y).evalP pool ρ = clampV (r.evalP pool ρ) a b := by
  unfold clampIR clampV minV maxV
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hx, hy]

theorem shellIR_eval (pool : Nat → Binary32) {Γ : List Ty} (K : Exp (.f64 :: .f64 :: Γ) .f64)
    (x y : Binary64) (ρ : Env Γ) (k : Binary64 → Binary64 → Binary64)
    (h : K.evalP pool (.cons y (.cons x ρ)) = k x y) :
    (shellIR K).evalP pool (.cons y (.cons x ρ)) = shellV k x y := by
  unfold shellIR shellV endIR endV
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h]
  rfl

private theorem wm : Fin64 (d64 0x8000000000000001) ∧
    val (d64 0x8000000000000001) = -2 ^ (-1074 : ℤ) := by
  have := of_decodes (w := 0x8000000000000001) (q := -(1 / 2 ^ 1074)) (by decide +kernel)
  refine ⟨this.1, this.2.trans ?_⟩
  push_cast; rw [zpow_neg, one_div]; rfl

private theorem w0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := zero64_spec

private theorem wM : Fin64 (d64 0x7fefffffffffffff) ∧
    val (d64 0x7fefffffffffffff) = (Model.posMaxFinite fmt).toReal := by
  have := of_decodes (w := 0x7fefffffffffffff) (q := 9007199254740991 * 2 ^ 971) (by decide +kernel)
  refine ⟨this.1, this.2.trans ?_⟩
  rw [posMax_eq]; push_cast; rfl

/-- A finite number is at most the largest. -/
private theorem lt_inf {x : Binary64} (hx : Fin64 x) : ¬ d64 0x7fefffffffffffff < x := by
  rw [lt_iff wM.1 hx, wM.2]
  exact not_lt.2 ((le_abs_self _).trans (abs_val_le_max hx))

/-- A finite number is above `-2^-1074` when it is `≥ 0`. -/
private theorem m_lt {x : Binary64} (hx : Fin64 x) : d64 0x8000000000000001 < x ↔ 0 ≤ val x := by
  rw [lt_iff wm.1 hx, wm.2]
  have hp : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  constructor
  · intro h
    by_contra hc
    rw [not_le] at hc
    obtain ⟨m, k, hv, -, hk⟩ := onGrid_val hx
    have p : (0 : ℝ) < 2 ^ k := by positivity
    have hm : m < 0 := by
      by_contra h'
      have : (0 : ℝ) ≤ m := by exact_mod_cast not_lt.1 h'
      rw [hv] at hc; exact absurd (mul_nonneg this p.le) (not_le.2 hc)
    have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    have h1 := mul_le_mul_of_nonneg_right hm' p.le
    have h2 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk
    rw [hv] at h; linarith only [h, h1, h2]
  · intro h; linarith only [h, hp]

private theorem nan_out : ExecFloat.Binary.isNaN (d64 0x7ff8000000000000) = true := by decide +kernel

/-- A bad argument fails the first test, on either side. -/
private theorem bad_m {x : Binary64} (h : Bad64 x) : ¬ d64 0x8000000000000001 < x := by
  rcases h with ⟨f, h⟩ | rfl | h
  · rw [m_lt f]; exact not_le.2 h
  · decide +kernel
  · exact lt_nan_right h

private theorem bad_0 {x : Binary64} (h : Bad64 x) : ¬ d64 0 < x := by
  rcases h with ⟨f, h⟩ | rfl | h
  · rw [lt_iff w0.1 f, w0.2]; exact not_lt.2 h.le
  · decide +kernel
  · exact lt_nan_right h

private theorem inf_f : d64 0x7fefffffffffffff < d64 0x7ff0000000000000 := by decide +kernel

private theorem inf_p : d64 0 < d64 0x7ff0000000000000 := by decide +kernel

private theorem pos_t {x : Binary64} (f : Fin64 x) : d64 0 < x ↔ 0 < val x := by
  rw [lt_iff w0.1 f, w0.2]

/-- On positive finite arguments the shell is `K`. -/
theorem shell_pos (K : Binary64 → Binary64 → Binary64) {x y : Binary64} (hx : Fin64 x)
    (hy : Fin64 y) (h1 : 0 < val x) (h2 : 0 < val y) : shellV K x y = K x y := by
  unfold shellV
  rw [ite_eq_left ((pos_t hx).2 h1), ite_eq_left ((pos_t hy).2 h2), ite_eq_right (lt_inf hx),
    ite_eq_right (lt_inf hy)]

/-- **The special inputs of the shell.** -/
theorem shell_ends (K : Binary64 → Binary64 → Binary64) : AgmEnds64 (shellV K) := by
  have hi : (inf64 : Binary64) = d64 0x7ff0000000000000 := rfl
  refine ⟨fun x y fx fy h1 h2 h => ?_, fun x y h => ?_, fun x y h => ?_, fun x y h => ?_⟩
  · have e : shellV K x y = endV x y := by
      unfold shellV
      rcases h with h | h
      · rw [ite_eq_right (by rw [pos_t fx, h]; exact lt_irrefl _)]
      · by_cases hc : d64 0 < x
        · rw [ite_eq_left hc, ite_eq_right (by rw [pos_t fy, h]; exact lt_irrefl _)]
        · rw [ite_eq_right hc]
    rw [e]; unfold endV
    rw [ite_eq_left ((m_lt fx).2 h1), ite_eq_left ((m_lt fy).2 h2), ite_eq_right (lt_inf fx),
      ite_eq_right (lt_inf fy)]
    rfl
  · rw [hi]; unfold shellV
    rcases h with ⟨rfl, rfl | ⟨fy, h⟩⟩ | ⟨rfl, fx, h⟩
    · rw [hi, ite_eq_left inf_p, ite_eq_left inf_p, ite_eq_left inf_f]
    · rw [hi, ite_eq_left inf_p, ite_eq_left ((pos_t fy).2 h), ite_eq_left inf_f]
    · rw [hi, ite_eq_left ((pos_t fx).2 h), ite_eq_left inf_p, ite_eq_right (lt_inf fx),
        ite_eq_left inf_f]
  · unfold shellV endV
    rcases h with ⟨rfl, fy, h⟩ | ⟨rfl, fx, h⟩
    · rw [hi, ite_eq_left inf_p, ite_eq_right (by rw [pos_t fy, h]; exact lt_irrefl _),
        ite_eq_left inf_f]
      split_ifs <;> exact nan_out
    · rw [hi, ite_eq_right (by rw [pos_t fx, h]; exact lt_irrefl _), ite_eq_left inf_f]
      split_ifs <;> exact nan_out
  · have e : shellV K x y = endV x y := by
      unfold shellV
      rcases h with h | h
      · rw [ite_eq_right (bad_0 h)]
      · rw [ite_eq_right (bad_0 h)]; split_ifs <;> rfl
    rw [e]; unfold endV
    rcases h with h | h
    · rw [ite_eq_right (bad_m h)]; exact nan_out
    · rw [ite_eq_right (bad_m h)]; split_ifs <;> exact nan_out

theorem max_ok {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) :
    Fin64 (maxV x y) ∧ val (maxV x y) = max (val x) (val y) := by
  unfold maxV
  split_ifs with h
  · exact ⟨fy, (max_eq_right ((lt_iff fx fy).1 h).le).symm⟩
  · exact ⟨fx, (max_eq_left (not_lt.1 (mt (lt_iff fx fy).2 h))).symm⟩

/-- A minimum with a bound `m` of `F` keeps the error against `F`. -/
theorem min_ok {r m : Binary64} (fr : Fin64 r) (fm : Fin64 m) {F : ℝ} (hF : F ≤ val m) :
    Fin64 (minV r m) ∧ |val (minV r m) - F| ≤ |val r - F| ∧ val (minV r m) ≤ val m := by
  unfold minV
  split_ifs with h
  · exact ⟨fr, le_rfl, ((lt_iff fr fm).1 h).le⟩
  · have := not_lt.1 (mt (lt_iff fr fm).2 h)
    refine ⟨fm, ?_, le_rfl⟩
    rw [abs_of_nonneg (by linarith only [hF]), abs_of_nonneg (by linarith only [hF, this])]
    linarith only [this]

/-- The clamp keeps the error against a real at most the larger argument. -/
theorem clamp_ok {r x y : Binary64} (fr : Fin64 r) (fx : Fin64 x) (fy : Fin64 y) {F : ℝ}
    (hF : F ≤ max (val x) (val y)) :
    Fin64 (clampV r x y) ∧ |val (clampV r x y) - F| ≤ |val r - F| ∧
      val (clampV r x y) ≤ max (val x) (val y) := by
  obtain ⟨fm, vm⟩ := max_ok fx fy
  rw [← vm] at hF ⊢
  exact min_ok fr fm hF

end Mathri.Special.Agm
