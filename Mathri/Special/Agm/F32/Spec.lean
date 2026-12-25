/-
**The binary32 `agm` is faithful** (`agmfF_spec`), with no axiom: in binary64 the kernel is within
`2^-29`, relative, of the mean (`Mathri.Special.Agm.it_ok` on the bounds `ch32` of the ratio, from `2^277`),
and it is rounded once.
-/
module

public import Mathri.Special.Agm.F32.Fn
import Mathri.Special.F32.Via64
import Mathri.F32.LastRnd
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Special.Agm

open Mathri.F32 Mathri.Real FloatLib.Floats

/-- The bounds of the ratio after each step. -/
private noncomputable def ch32 : List ℝ :=
  [2 ^ 138, 2 ^ 69, 2 ^ 34, 65537, 129, 6, 23 / 16, 521 / 512, 131077 / 131072]

set_option exponentiation.threshold 600 in
private theorem ch32_ok : Chain (1 / 2 ^ 30) ch32 (2 ^ 277) := by
  unfold ch32
  simp only [Chain]
  norm_num

/-- The kernel on binary32 values. -/
private theorem ker_ok {x y : Binary64} (fx : F64.Fin64 x) (fy : F64.Fin64 y)
    (hx : 1 / 2 ^ 149 ≤ F64.val x ∧ F64.val x ≤ 2 ^ 128)
    (hy : 1 / 2 ^ 149 ≤ F64.val y ∧ F64.val y ≤ 2 ^ 128) :
    F64.Fin64 (ker32 x y) ∧ |F64.val (ker32 x y) - agmR (F64.val x) (F64.val y)| ≤
      1 / 2 ^ 29 * agmR (F64.val x) (F64.val y) ∧
      F64.val (ker32 x y) ≤ max (F64.val x) (F64.val y) := by
  have p : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
  have px := p.trans_le hx.1
  have py := p.trans_le hy.1
  have e1 : (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 := by norm_num
  have e2 : (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 := by norm_num
  have e3 : (2 : ℝ) ^ 277 * (1 / 2 ^ 149) = 2 ^ 128 := by
    rw [mul_one_div, div_eq_iff (by positivity), ← pow_add]
  have q : ∀ {a b : ℝ}, a ≤ 2 ^ 128 → 1 / 2 ^ 149 ≤ b → a ≤ 2 ^ 277 * b := fun ha hb =>
    (ha.trans e3.symm.le).trans (mul_le_mul_of_nonneg_left hb (by positivity))
  obtain ⟨f, h⟩ := it_ok (s := false) (τ := 1 / 2 ^ 30) (by positivity) (by norm_num) ch32 (2 ^ 277)
    149 128 x y (by simp [ch32]) ch32_ok (by simp [ch32, Lim]) (by norm_num) (by norm_num)
    ⟨fx, by rw [e1]; exact hx.1, by rw [e2]; exact hx.2⟩
    ⟨fy, by rw [e1]; exact hy.1, by rw [e2]; exact hy.2⟩
    (q hx.2 hy.1) (q hy.2 hx.1)
  obtain ⟨g, k, m⟩ := clamp_ok f fx fy (agmR_le_max px.le py.le)
  refine ⟨g, k.trans (h.trans (mul_le_mul_of_nonneg_right ?_ (NNReal.coe_nonneg _))), m⟩
  simp only [ch32, List.length_cons, List.length_nil, stepErr, Bool.false_eq_true, ite_false]
  norm_num

/-- **`agmf`** is faithful. -/
theorem agmfF_spec : AgmSpec32 agmfF 0 := by
  obtain ⟨e1, e2, e3, e4⟩ := shell_ends ker32
  have i1 : F64.extF inf32 = F64.inf64 := by decide +kernel
  have i2 : F64.extF ninf32 = F64.ninf64 := by decide +kernel
  have hbad : ∀ {x : Binary32}, Bad32 x → Bad64 (F64.extF x) := by
    rintro x (⟨f, h⟩ | rfl | h)
    · obtain ⟨g, v⟩ := F64.ext_spec f
      exact .inl ⟨g, by rw [v]; exact h⟩
    · exact .inr (.inl i2)
    · exact .inr (.inr (extF_nan h))
  refine ⟨fun x y fx fy hx hy => ?_, fun x y fx fy hx hy h => ?_, fun x y h => ?_, fun x y h => ?_,
    fun x y h => ?_⟩
  · obtain ⟨gx, vx⟩ := F64.ext_spec fx
    obtain ⟨gy, vy⟩ := F64.ext_spec fy
    have bx := abs_bounds32 fx hx.ne'
    have bY := abs_bounds32 fy hy.ne'
    rw [abs_of_pos hx] at bx
    rw [abs_of_pos hy] at bY
    obtain ⟨f, k, m⟩ := ker_ok gx gy (by rw [vx]; exact bx) (by rw [vy]; exact bY)
    unfold agmfF
    rw [shell_pos _ gx gy (by rw [vx]; exact hx) (by rw [vy]; exact hy), zpow_zero, one_mul]
    rw [vx, vy] at k m
    have hF : 0 ≤ agmR (val x) (val y) := NNReal.coe_nonneg _
    have mx := (le_abs_self _).trans (Formats.BinaryInterchange.Model.abs_toReal_le_posMaxFinite_of_isFinite _ fx)
    have my := (le_abs_self _).trans (Formats.BinaryInterchange.Model.abs_toReal_le_posMaxFinite_of_isFinite _ fy)
    have hm := m.trans (max_le mx my)
    refine rndF_near.faithful f ?_ ?_
    · rw [abs_of_nonneg (by linarith only [(abs_le.1 k).1, hF]), ← posMax_eq]; exact hm
    · rw [abs_of_nonneg hF, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
      linarith only [k, hF]
  · obtain ⟨gx, vx⟩ := F64.ext_spec fx
    obtain ⟨gy, vy⟩ := F64.ext_spec fy
    unfold agmfF
    rw [e1 _ _ gx gy (by rw [vx]; exact hx) (by rw [vy]; exact hy) (by rw [vx, vy]; exact h)]
    decide +kernel
  · unfold agmfF
    rw [e2 _ _ ?_]
    · decide +kernel
    rcases h with ⟨rfl, rfl | ⟨f, h⟩⟩ | ⟨rfl, f, h⟩
    · exact .inl ⟨i1, .inl i1⟩
    · obtain ⟨g, v⟩ := F64.ext_spec f
      exact .inl ⟨i1, .inr ⟨g, by rw [v]; exact h⟩⟩
    · obtain ⟨g, v⟩ := F64.ext_spec f
      exact .inr ⟨i1, g, by rw [v]; exact h⟩
  · refine rndF_nan (e3 _ _ ?_)
    rcases h with ⟨rfl, f, h⟩ | ⟨rfl, f, h⟩ <;> obtain ⟨g, v⟩ := F64.ext_spec f
    · exact .inl ⟨i1, g, by rw [v]; exact h⟩
    · exact .inr ⟨i1, g, by rw [v]; exact h⟩
  · exact rndF_nan (e4 _ _ (h.imp hbad hbad))

end Mathri.Special.Agm
