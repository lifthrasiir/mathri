/-
The polynomial path of the binary32 `sinhf_p2`, on `|x| < 1.25`, in binary32 with FMA:

    a2 = x·x
    q  = fma(a2, fma(a2, fma(a2, S9, S7), S5), S3)
    y  = fma(x·a2, q, x)                   -- x + x³·q

with `S3 … S9` fitted to `sinh` on `[0, 1.25]` (relative error `2^-30.2`). `spF_err` bounds the
rounding error by the explicit function `spEY` of `x`; the certificates
(`Mathri.Sinh.F32.P2.PolyBound`) bound the total relative error by `3·2^-24` from `|x| ≥ 2^-12`,
and below `shPoly_tiny` bounds it by hand.
-/
module

public import Mathri.Sinh.F32.P2.Err
public import Mathri.Sinh.F32.P2.Taylor
public import Mathri.F32.Grid
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 FloatLib.Floats

/-! ## The program -/

/-- The coefficient words `S3 … S9`. -/
def wS3 : Nat := 0x3e2aaaaa
def wS5 : Nat := 0x3c0888ca
def wS7 : Nat := 0x394fec57
def wS9 : Nat := 0x363f4d22

/-- Their values. -/
noncomputable abbrev qS3 : ℝ := 5592405 / 33554432
noncomputable abbrev qS5 : ℝ := 4473957 / 536870912
noncomputable abbrev qS7 : ℝ := 13626455 / 68719476736
noncomputable abbrev qS9 : ℝ := 6268561 / 2199023255552

/-- The polynomial path. -/
def spF (x : Binary32) : Binary32 :=
  ExecFloat.Binary.fma (x * (x * x))
    (ExecFloat.Binary.fma (x * x)
      (ExecFloat.Binary.fma (x * x)
        (ExecFloat.Binary.fma (x * x) (ExecFloat.Binary.ofNatBits wS9) (ExecFloat.Binary.ofNatBits wS7))
        (ExecFloat.Binary.ofNatBits wS5))
      (ExecFloat.Binary.ofNatBits wS3)) x

theorem dS3 : Fin32 (ExecFloat.Binary.ofNatBits wS3 : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits wS3 : Binary32) = qS3 := by
  have h := Mathri.F32.of_decodes (w := wS3) (q := 5592405 / 33554432) (by decide +kernel)
  push_cast at h; exact h
theorem dS5 : Fin32 (ExecFloat.Binary.ofNatBits wS5 : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits wS5 : Binary32) = qS5 := by
  have h := Mathri.F32.of_decodes (w := wS5) (q := 4473957 / 536870912) (by decide +kernel)
  push_cast at h; exact h
theorem dS7 : Fin32 (ExecFloat.Binary.ofNatBits wS7 : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits wS7 : Binary32) = qS7 := by
  have h := Mathri.F32.of_decodes (w := wS7) (q := 13626455 / 68719476736) (by decide +kernel)
  push_cast at h; exact h
theorem dS9 : Fin32 (ExecFloat.Binary.ofNatBits wS9 : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits wS9 : Binary32) = qS9 := by
  have h := Mathri.F32.of_decodes (w := wS9) (q := 6268561 / 2199023255552) (by decide +kernel)
  push_cast at h; exact h

/-! ## The exact values and the errors -/

section
variable (X : ℝ)

/-- The inner values `q1`, `q2`, `q` in exact arithmetic. -/
noncomputable def spQ1 : ℝ := X * X * qS9 + qS7
noncomputable def spQ2 : ℝ := X * X * spQ1 X + qS5
noncomputable def spQ : ℝ := X * X * spQ2 X + qS3

/-- The errors of `a2`, `q1`, `q2`, `q`, `x·a2` and `y`. -/
noncomputable def spEA2 : ℝ := fe X 0 X 0 0 0
noncomputable def spE1 : ℝ := fe (X * X) (spEA2 X) qS9 0 qS7 0
noncomputable def spE2 : ℝ := fe (X * X) (spEA2 X) (spQ1 X) (spE1 X) qS5 0
noncomputable def spEQ : ℝ := fe (X * X) (spEA2 X) (spQ2 X) (spE2 X) qS3 0
noncomputable def spEXA : ℝ := fe X 0 (X * X) (spEA2 X) 0 0
noncomputable def spEY : ℝ := fe (X * (X * X)) (spEXA X) (spQ X) (spEQ X) X 0

/-- `x + x³·q` less the Taylor polynomial of degree 13 of `sinh x`. -/
noncomputable def spRes : ℝ :=
  X ^ 3 * ((qS3 - 1 / 6) + X ^ 2 * ((qS5 - 1 / 120) + X ^ 2 * ((qS7 - 1 / 5040) +
    X ^ 2 * ((qS9 - 1 / 362880) - X ^ 2 * (1 / 39916800 + X ^ 2 / 6227020800)))))

theorem spRes_eq : X * (X * X) * spQ X + X - sP15 X = spRes X := by
  simp only [spQ, spQ2, spQ1, sP15, spRes]; ring

end

/-! ## The rounding errors -/

/-- **The polynomial path's rounding error**, on `|x| ≤ 1.25`. -/
theorem spF_err {x : Binary32} (hx : Fin32 x) (h : |val x| ≤ 5 / 4) :
    Fin32 (spF x) ∧
      |val (spF x) - (val x * (val x * val x) * spQ (val x) + val x)| ≤ spEY (val x) ∧
      spEQ (val x) ≤ 1 / 2 ^ 4 ∧ |spQ (val x)| ≤ 4 := by
  obtain ⟨f3, v3⟩ := dS3; obtain ⟨f5, v5⟩ := dS5; obtain ⟨f7, v7⟩ := dS7; obtain ⟨f9, v9⟩ := dS9
  set X := val x with hXd
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have hX' := abs_le.1 h
  have mX : |X| ≤ 4 := h.trans (by norm_num)
  have m0 : |(0 : ℝ)| ≤ 4 := by norm_num
  have hS0 : 0 ≤ X * X := mul_self_nonneg X
  have hS1 : X * X ≤ 25 / 16 := by nlinarith only [hX'.1, hX'.2]
  have mS : |X * X| ≤ 4 := by rw [abs_of_nonneg hS0]; linarith only [hS1]
  have m3 : |qS3| ≤ 4 := by norm_num [abs_le]
  have m5 : |qS5| ≤ 4 := by norm_num [abs_le]
  have m7 : |qS7| ≤ 4 := by norm_num [abs_le]
  have m9 : |qS9| ≤ 4 := by norm_num [abs_le]
  have mQ1 : |spQ1 X| ≤ 4 := by
    unfold spQ1
    have : X * X * qS9 ≤ 25 / 16 * qS9 := mul_le_mul_of_nonneg_right hS1 (by norm_num)
    have : 0 ≤ X * X * qS9 := mul_nonneg hS0 (by norm_num)
    rw [abs_le]; constructor <;> norm_num <;> linarith
  have mQ2 : |spQ2 X| ≤ 4 := by
    unfold spQ2 spQ1
    have hu : X * X * (X * X * qS9 + qS7) ≤ 25 / 16 * (25 / 16 * qS9 + qS7) :=
      mul_le_mul hS1 (by nlinarith only [hS1, hS0]) (by positivity) (by norm_num)
    have hl : 0 ≤ X * X * (X * X * qS9 + qS7) := mul_nonneg hS0 (by positivity)
    generalize X * X * (X * X * qS9 + qS7) = K at hu hl ⊢
    norm_num at hu ⊢
    rw [abs_le]; constructor <;> linarith only [hu, hl]
  have mQ : |spQ X| ≤ 4 := by
    unfold spQ spQ2 spQ1
    have hq : X * X * (X * X * qS9 + qS7) + qS5 ≤ 25 / 16 * (25 / 16 * qS9 + qS7) + qS5 := by
      have := mul_le_mul hS1 (show X * X * qS9 + qS7 ≤ 25 / 16 * qS9 + qS7 by
        nlinarith only [hS1, hS0]) (by positivity) (by norm_num)
      linarith only [this]
    have hu : X * X * (X * X * (X * X * qS9 + qS7) + qS5) ≤
        25 / 16 * (25 / 16 * (25 / 16 * qS9 + qS7) + qS5) :=
      mul_le_mul hS1 hq (by positivity) (by norm_num)
    have hl : 0 ≤ X * X * (X * X * (X * X * qS9 + qS7) + qS5) := mul_nonneg hS0 (by positivity)
    generalize X * X * (X * X * (X * X * qS9 + qS7) + qS5) = K at hu hl ⊢
    norm_num at hu ⊢
    rw [abs_le]; constructor <;> linarith only [hu, hl]
  have mXS : |X * (X * X)| ≤ 4 := by
    rw [abs_mul, abs_of_nonneg hS0]
    nlinarith only [h, hS1, hS0, abs_nonneg X]
  -- levels
  have L1a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 20 := le_rfl
  have L1b : (1 : ℝ) / 2 ^ 20 ≤ 1 / 16 := by norm_num
  have L2a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 16 := by norm_num
  have L2b : (1 : ℝ) / 2 ^ 16 ≤ 1 / 16 := by norm_num
  have L3a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 12 := by norm_num
  have L3b : (1 : ℝ) / 2 ^ 12 ≤ 1 / 16 := by norm_num
  have L4a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 8 := by norm_num
  have L4b : (1 : ℝ) / 2 ^ 8 ≤ 1 / 16 := by norm_num
  have L5a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 4 := by norm_num
  have L5b : (1 : ℝ) / 2 ^ 4 ≤ 1 / 16 := by norm_num
  have z20 : (0 : ℝ) ≤ 1 / 2 ^ 20 := by norm_num
  have z16 : (0 : ℝ) ≤ 1 / 2 ^ 16 := by norm_num
  have z12 : (0 : ℝ) ≤ 1 / 2 ^ 12 := by norm_num
  have z8 : (0 : ℝ) ≤ 1 / 2 ^ 8 := by norm_num
  have q16 : (16 : ℝ) * (1 / 2 ^ 20) = 1 / 2 ^ 16 := by norm_num
  have q12 : (16 : ℝ) * (1 / 2 ^ 16) = 1 / 2 ^ 12 := by norm_num
  have q8 : (16 : ℝ) * (1 / 2 ^ 12) = 1 / 2 ^ 8 := by norm_num
  have q4 : (16 : ℝ) * (1 / 2 ^ 8) = 1 / 2 ^ 4 := by norm_num
  -- `a2`
  obtain ⟨lA, sA⟩ := fe_lvl mX mX m0 z20 z20 z20 h0 h0 L1a L1b
  obtain ⟨fA, eA⟩ := mul_step hx hx (exact_le rfl) (exact_le rfl) sA
  have eA' : |val (x * x) - X * X| ≤ spEA2 X := eA
  have pA : 0 ≤ spEA2 X := fe_nonneg h0 h0 h0
  have lA' : spEA2 X ≤ 1 / 2 ^ 16 := by rw [← q16]; exact lA
  -- `q1`
  obtain ⟨l1, s1⟩ := fe_lvl mS m9 m7 lA' z16 z16 pA h0 L2a L2b
  obtain ⟨f1, e1⟩ := fma_step fA f9 f7 eA' (exact_le v9) (exact_le v7) s1
  have e1' : |val _ - spQ1 X| ≤ spE1 X := e1
  have p1 : 0 ≤ spE1 X := fe_nonneg pA h0 h0
  have l1' : spE1 X ≤ 1 / 2 ^ 12 := by rw [← q12]; exact l1
  -- `q2`
  obtain ⟨l2, s2⟩ := fe_lvl mS mQ1 m5 (lA'.trans (by norm_num)) l1' z12 pA p1 L3a L3b
  obtain ⟨f2, e2⟩ := fma_step fA f1 f5 eA' e1' (exact_le v5) s2
  have e2' : |val _ - spQ2 X| ≤ spE2 X := e2
  have p2 : 0 ≤ spE2 X := fe_nonneg pA p1 h0
  have l2' : spE2 X ≤ 1 / 2 ^ 8 := by rw [← q8]; exact l2
  -- `q`
  obtain ⟨lq, sq⟩ := fe_lvl mS mQ2 m3 (lA'.trans (by norm_num)) l2' z8 pA p2 L4a L4b
  obtain ⟨fq, eq⟩ := fma_step fA f2 f3 eA' e2' (exact_le v3) sq
  have eq' : |val _ - spQ X| ≤ spEQ X := eq
  have pq : 0 ≤ spEQ X := fe_nonneg pA p2 h0
  have lq' : spEQ X ≤ 1 / 2 ^ 4 := by rw [← q4]; exact lq
  -- `x·a2`
  obtain ⟨lxa, sxa⟩ := fe_lvl mX mS m0 z12 (lA'.trans (by norm_num)) z12 h0 pA L3a L3b
  obtain ⟨fxa, exa⟩ := mul_step hx fA (exact_le rfl) eA' sxa
  have pxa : 0 ≤ spEXA X := fe_nonneg h0 pA h0
  have lxa' : spEXA X ≤ 1 / 2 ^ 8 := by rw [← q8]; exact lxa
  -- `y`
  have z4 : (0 : ℝ) ≤ 1 / 2 ^ 4 := by norm_num
  obtain ⟨-, sy⟩ := fe_lvl mXS mQ mX (lxa'.trans (by norm_num)) lq' z4 pxa pq L5a L5b
  obtain ⟨fy, ey⟩ := fma_step fxa fq hx exa eq' (exact_le rfl) sy
  exact ⟨fy, ey, lq', mQ⟩

end Mathri.Sinh
