/-
Binary64 operations in any rounding mode, with absolute error bounds from bounds on the operands:
one rounding of a value of magnitude at most `M` errs by at most `M/2^52 + 2^-1000`
(`Mathri.F64.roundAtM_err`). The division and the square root in a mode `m` are taken as
hypotheses (`DivMOK`, `SqrtMOK`: finite, and the rounding in `m` of the exact value), so that the
proofs do not depend on how they are proved; `roundM_isMul`: a rounding in any mode keeps a
multiple of `2^K`.
-/
import Mathri.F64.Mode
import Mathri.F64.Split
import Mathri.Exp2.F32.AnyMode.Fn

namespace Mathri.Asinh

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- Binary64 division in any mode: finite, and the rounding in the mode of the exact quotient. -/
def DivMOK : Prop :=
  ∀ (m : Mode) {a b : Binary64}, Fin64 a → Fin64 b → val b ≠ 0 →
    |val a / val b| ≤ 2 ^ (1023 : ℤ) →
    Fin64 (ExecFloat.Binary.div a b m) ∧
      val (ExecFloat.Binary.div a b m) = Model.roundAt fmt (val a / val b) m

/-- Binary64 square root in any mode: finite, and the rounding in the mode of the exact root. -/
def SqrtMOK : Prop :=
  ∀ (m : Mode) {a : Binary64}, Fin64 a → 0 ≤ val a →
    Fin64 (ExecFloat.Binary.sqrt a m) ∧
      val (ExecFloat.Binary.sqrt a m) = Model.roundAt fmt (Real.sqrt (val a)) m

/-- One rounding in any mode of a value of magnitude at most `M`. -/
theorem rM (m : Mode) {X M : ℝ} (hX : |X| ≤ M) :
    |Model.roundAt fmt X m - X| ≤ M / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |Model.roundAt fmt X m| ≤ M + M / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have h := roundAtM_err m X
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
  rw [hu] at h
  have h1 : 1 / 2 ^ 52 * |X| ≤ M / 2 ^ 52 := by linarith only [hX]
  have e1 : |Model.roundAt fmt X m - X| ≤ M / 2 ^ 52 + 1 / 2 ^ 1000 := by
    linarith only [h, h1, hη]
  refine ⟨e1, ?_⟩
  have := abs_le_of_sub' e1
  linarith only [this, hX]

theorem h64_1023 {B : ℝ} (h : B ≤ 2 ^ 1000) : B ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

theorem pmA {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

section
variable (m : Mode) {a b : Binary64} {A B : ℝ}

theorem mulB (fa : Fin64 a) (fb : Fin64 b) (hA : |val a| ≤ A) (hB : |val b| ≤ B)
    (hAB : A * B ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧
      |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤ A * B / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |val (ExecFloat.Binary.mul a b m)| ≤ A * B + A * B / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have hp := pmA hA hB
  obtain ⟨f, v⟩ := mulM_spec m fa fb (hp.trans (h64_1023 hAB))
  rw [v]; exact ⟨f, rM m hp⟩

theorem addB (fa : Fin64 a) (fb : Fin64 b) (hA : |val a| ≤ A) (hB : |val b| ≤ B)
    (hAB : A + B ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.add a b m) ∧
      |val (ExecFloat.Binary.add a b m) - (val a + val b)| ≤ (A + B) / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |val (ExecFloat.Binary.add a b m)| ≤ (A + B) + (A + B) / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have hp : |val a + val b| ≤ A + B := (abs_add_le _ _).trans (add_le_add hA hB)
  obtain ⟨f, v⟩ := addM_spec m fa fb (hp.trans (h64_1023 hAB))
  rw [v]; exact ⟨f, rM m hp⟩

theorem subB (fa : Fin64 a) (fb : Fin64 b) (hA : |val a| ≤ A) (hB : |val b| ≤ B)
    (hAB : A + B ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.sub a b m) ∧
      |val (ExecFloat.Binary.sub a b m) - (val a - val b)| ≤ (A + B) / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |val (ExecFloat.Binary.sub a b m)| ≤ (A + B) + (A + B) / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have hp : |val a - val b| ≤ A + B := (abs_sub _ _).trans (add_le_add hA hB)
  obtain ⟨f, v⟩ := subM_spec m fa fb (hp.trans (h64_1023 hAB))
  rw [v]; exact ⟨f, rM m hp⟩

/-- A sum within a tighter bound `S` than the sum of the bounds. -/
theorem addS (fa : Fin64 a) (fb : Fin64 b) {S : ℝ} (hS : |val a + val b| ≤ S) (h64 : S ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.add a b m) ∧
      |val (ExecFloat.Binary.add a b m) - (val a + val b)| ≤ S / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |val (ExecFloat.Binary.add a b m)| ≤ S + S / 2 ^ 52 + 1 / 2 ^ 1000 := by
  obtain ⟨f, v⟩ := addM_spec m fa fb (hS.trans (h64_1023 h64))
  rw [v]; exact ⟨f, rM m hS⟩

theorem subS (fa : Fin64 a) (fb : Fin64 b) {S : ℝ} (hS : |val a - val b| ≤ S) (h64 : S ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.sub a b m) ∧
      |val (ExecFloat.Binary.sub a b m) - (val a - val b)| ≤ S / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |val (ExecFloat.Binary.sub a b m)| ≤ S + S / 2 ^ 52 + 1 / 2 ^ 1000 := by
  obtain ⟨f, v⟩ := subM_spec m fa fb (hS.trans (h64_1023 h64))
  rw [v]; exact ⟨f, rM m hS⟩

theorem mulS (fa : Fin64 a) (fb : Fin64 b) {S : ℝ} (hS : |val a * val b| ≤ S) (h64 : S ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧
      |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤ S / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |val (ExecFloat.Binary.mul a b m)| ≤ S + S / 2 ^ 52 + 1 / 2 ^ 1000 := by
  obtain ⟨f, v⟩ := mulM_spec m fa fb (hS.trans (h64_1023 h64))
  rw [v]; exact ⟨f, rM m hS⟩

theorem divS (hD : DivMOK) (fa : Fin64 a) (fb : Fin64 b) (hb : val b ≠ 0) {S : ℝ}
    (hS : |val a / val b| ≤ S) (h64 : S ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.div a b m) ∧
      |val (ExecFloat.Binary.div a b m) - val a / val b| ≤ S / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |val (ExecFloat.Binary.div a b m)| ≤ S + S / 2 ^ 52 + 1 / 2 ^ 1000 := by
  obtain ⟨f, v⟩ := hD m fa fb hb (hS.trans (h64_1023 h64))
  rw [v]; exact ⟨f, rM m hS⟩

theorem sqrtS (hQ : SqrtMOK) (fa : Fin64 a) (ha : 0 ≤ val a) {S : ℝ}
    (hS : Real.sqrt (val a) ≤ S) :
    Fin64 (ExecFloat.Binary.sqrt a m) ∧
      |val (ExecFloat.Binary.sqrt a m) - Real.sqrt (val a)| ≤ S / 2 ^ 52 + 1 / 2 ^ 1000 := by
  obtain ⟨f, v⟩ := hQ m fa ha
  rw [v]
  exact ⟨f, (rM m (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hS)).1⟩

/-- An exact sum (on the grid) is exact in any mode. -/
theorem addE (fa : Fin64 a) (fb : Fin64 b) (hr : |val a + val b| ≤ 2 ^ 1000)
    (hg : OnGrid (val a + val b)) :
    Fin64 (ExecFloat.Binary.add a b m) ∧ val (ExecFloat.Binary.add a b m) = val a + val b := by
  obtain ⟨f, v⟩ := addM_spec m fa fb (hr.trans (h64_1023 le_rfl))
  exact ⟨f, by rw [v]; exact roundAtM_of_onGrid m hg⟩

theorem subE (fa : Fin64 a) (fb : Fin64 b) (hr : |val a - val b| ≤ 2 ^ 1000)
    (hg : OnGrid (val a - val b)) :
    Fin64 (ExecFloat.Binary.sub a b m) ∧ val (ExecFloat.Binary.sub a b m) = val a - val b := by
  obtain ⟨f, v⟩ := subM_spec m fa fb (hr.trans (h64_1023 le_rfl))
  exact ⟨f, by rw [v]; exact roundAtM_of_onGrid m hg⟩

theorem mulE (fa : Fin64 a) (fb : Fin64 b) (hr : |val a * val b| ≤ 2 ^ 1000)
    (hg : OnGrid (val a * val b)) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧ val (ExecFloat.Binary.mul a b m) = val a * val b := by
  obtain ⟨f, v⟩ := mulM_spec m fa fb (hr.trans (h64_1023 le_rfl))
  exact ⟨f, by rw [v]; exact roundAtM_of_onGrid m hg⟩

/-! ## Operations on approximations -/

theorem addA (fa : Fin64 a) (fb : Fin64 b) {ea eb S : ℝ} (ha : |val a - A| ≤ ea)
    (hb : |val b - B| ≤ eb) (hS : |A| + |B| + ea + eb ≤ S) (h64 : S ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.add a b m) ∧
      |val (ExecFloat.Binary.add a b m) - (A + B)| ≤ ea + eb + S / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have h1 : |val a| ≤ |A| + ea := by
    have := abs_sub_abs_le_abs_sub (val a) A; linarith only [this, ha]
  have h2 : |val b| ≤ |B| + eb := by
    have := abs_sub_abs_le_abs_sub (val b) B; linarith only [this, hb]
  have hs : |val a + val b| ≤ S := by
    have := abs_add_le (val a) (val b); linarith only [this, h1, h2, hS]
  obtain ⟨f, e, -⟩ := addS m fa fb hs h64
  refine ⟨f, ?_⟩
  have k := abs_add_le (val (ExecFloat.Binary.add a b m) - (val a + val b))
    ((val a - A) + (val b - B))
  have k2 := abs_add_le (val a - A) (val b - B)
  rw [show val (ExecFloat.Binary.add a b m) - (val a + val b) + (val a - A + (val b - B)) =
    val (ExecFloat.Binary.add a b m) - (A + B) by ring] at k
  linarith only [k, k2, e, ha, hb]

theorem subA (fa : Fin64 a) (fb : Fin64 b) {ea eb S : ℝ} (ha : |val a - A| ≤ ea)
    (hb : |val b - B| ≤ eb) (hS : |A| + |B| + ea + eb ≤ S) (h64 : S ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.sub a b m) ∧
      |val (ExecFloat.Binary.sub a b m) - (A - B)| ≤ ea + eb + S / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have h1 : |val a| ≤ |A| + ea := by
    have := abs_sub_abs_le_abs_sub (val a) A; linarith only [this, ha]
  have h2 : |val b| ≤ |B| + eb := by
    have := abs_sub_abs_le_abs_sub (val b) B; linarith only [this, hb]
  have hs : |val a - val b| ≤ S := by
    have := abs_sub (val a) (val b); linarith only [this, h1, h2, hS]
  obtain ⟨f, e, -⟩ := subS m fa fb hs h64
  refine ⟨f, ?_⟩
  have k := abs_add_le (val (ExecFloat.Binary.sub a b m) - (val a - val b))
    ((val a - A) - (val b - B))
  have k2 := abs_sub (val a - A) (val b - B)
  rw [show val (ExecFloat.Binary.sub a b m) - (val a - val b) + (val a - A - (val b - B)) =
    val (ExecFloat.Binary.sub a b m) - (A - B) by ring] at k
  linarith only [k, k2, e, ha, hb]

theorem mulA (fa : Fin64 a) (fb : Fin64 b) {ea eb MA MB S : ℝ} (ha : |val a - A| ≤ ea)
    (hA : |A| ≤ MA) (hb : |val b - B| ≤ eb) (hB : |B| ≤ MB) (hS : (MA + ea) * (MB + eb) ≤ S)
    (h64 : S ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧
      |val (ExecFloat.Binary.mul a b m) - A * B| ≤
        ea * (MB + eb) + MA * eb + S / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have h1 : |val a| ≤ MA + ea := by
    have := abs_sub_abs_le_abs_sub (val a) A; linarith only [this, ha, hA]
  have h2 : |val b| ≤ MB + eb := by
    have := abs_sub_abs_le_abs_sub (val b) B; linarith only [this, hb, hB]
  have hs : |val a * val b| ≤ S := (pmA h1 h2).trans hS
  obtain ⟨f, e, -⟩ := mulS m fa fb hs h64
  refine ⟨f, ?_⟩
  have p1 : |(val a - A) * val b| ≤ ea * (MB + eb) := pmA ha h2
  have p2 : |A * (val b - B)| ≤ MA * eb := pmA hA hb
  have k := abs_add_le (val (ExecFloat.Binary.mul a b m) - val a * val b)
    ((val a - A) * val b + A * (val b - B))
  have k2 := abs_add_le ((val a - A) * val b) (A * (val b - B))
  rw [show val (ExecFloat.Binary.mul a b m) - val a * val b + ((val a - A) * val b +
    A * (val b - B)) = val (ExecFloat.Binary.mul a b m) - A * B by ring] at k
  linarith only [k, k2, e, p1, p2]

theorem ex0 (a : Binary64) : |val a - val a| ≤ 0 := by rw [sub_self, abs_zero]

end

/-- A rounding in any mode is on the grid. -/
theorem onGrid_roundAtM (m : Mode) (z : ℝ) : OnGrid (Model.roundAt fmt z m) :=
  (onGrid_iff _).1 (Model.genericFormat_roundAt fmt z m)

set_option maxRecDepth 10000 in
/-- **A rounding in any mode keeps a multiple of `2^K`** (`K ≥ -1074`). -/
theorem roundM_isMul (m : Mode) {K : ℤ} (hK : -1074 ≤ K) {x : ℝ} (hx : IsMul K x) :
    IsMul K (Model.roundAt fmt x m) := by
  obtain ⟨n, rfl⟩ := hx
  by_cases hn : |n| < 2 ^ 53
  · exact ⟨n, roundAtM_of_onGrid m (onGrid_of_int n K hn hK)⟩
  push Not at hn
  have hp := zpow_pos (by norm_num : (0 : ℝ) < 2) K
  have hB : (2 : ℝ) ^ (K + 53) = 2 ^ 53 * 2 ^ K := by
    rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have hBg : OnGrid ((2 : ℝ) ^ (K + 53)) := ⟨1, K + 53, by simp, by norm_num, by omega⟩
  have hn' : (2 : ℝ) ^ 53 ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hn
  have hx : (2 : ℝ) ^ (K + 53) ≤ |(n : ℝ) * 2 ^ K| := by
    rw [hB, abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_right hn' hp.le
  have hr : (2 : ℝ) ^ (K + 53) ≤ |Model.roundAt fmt ((n : ℝ) * 2 ^ K) m| := by
    rcases le_abs'.1 hx with h | h
    · have := Model.roundAt_mono fmt h m
      rw [roundAtM_of_onGrid m (onGrid_neg hBg)] at this
      rw [abs_of_neg (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (K + 53)])]
      linarith
    · have := Model.roundAt_mono fmt h m
      rw [roundAtM_of_onGrid m hBg] at this
      exact this.trans (le_abs_self _)
  obtain ⟨M, e, hMe, hM, -⟩ := onGrid_roundAtM m ((n : ℝ) * 2 ^ K)
  have he : K < e := by
    by_contra hc
    push Not at hc
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ K := zpow_le_zpow_right₀ (by norm_num) hc
    have hM' : |(M : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hM
    have : |Model.roundAt fmt ((n : ℝ) * 2 ^ K) m| < 2 ^ (K + 53) := by
      rw [hMe, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e), hB]
      calc |(M : ℝ)| * 2 ^ e ≤ |(M : ℝ)| * 2 ^ K := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ < 2 ^ 53 * 2 ^ K := mul_lt_mul_of_pos_right hM' hp
    linarith
  rw [hMe]
  exact IsMul.mono ⟨M, rfl⟩ he.le

end Mathri.Asinh
