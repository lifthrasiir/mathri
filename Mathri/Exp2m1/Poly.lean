/-
The polynomial shared by the binary32 and binary64 `exp2m1` programs: the coefficients (`Cᵢ` the
binary64 values nearest to `(log 2)^i/i!`, `C1H + C1L` a double-double of `log 2` whose `C1H` has 28
bits), Horner's `P2(z) = C2 + z·(C3 + … + z·C7)` as a model in any rounding mode (`p2M`) and a
program (`p2IR`), and its error on `|z| ≤ 1/64` (`p2M_spec`); the coefficients against Taylor's
(`poly_main`, `poly_tiny`).
-/
module

public import Mathri.Exp2m1.PolyErr
public import Mathri.F64.Mode
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The words -/

def wC1 : Nat := 0x3fe62e42fefa39ef
def wC2 : Nat := 0x3fcebfbdff82c58f
def wC3 : Nat := 0x3fac6b08d704a0c0
def wC4 : Nat := 0x3f83b2ab6fba4e77
def wC5 : Nat := 0x3f55d87fe78a6731
def wC6 : Nat := 0x3f2430912f86c787
def wC7 : Nat := 0x3eeffcbfc588b0c7
/-- `log 2` truncated to 28 bits: `d·C1H` is exact for a binary32 `d`, and `C1L > 0` keeps the sign of
`d = ±0` through the tiny path in every mode. -/
def wC1H : Nat := 0x3fe62e42fe000000
/-- `RN(log 2 - C1H)`. -/
def wC1L : Nat := 0x3e1f473de6af278f

/-- `-1`. -/
def wM1 : Nat := 0xbff0000000000000

section
variable (m : Mode)

/-- `P2(z) = C2 + z·(C3 + z·(C4 + z·(C5 + z·(C6 + z·C7))))`. -/
noncomputable def p2M (z : Binary64) : Binary64 :=
  add64M m (f64w wC2) (mul64M m z (add64M m (f64w wC3) (mul64M m z (add64M m (f64w wC4)
    (mul64M m z (add64M m (f64w wC5) (mul64M m z (add64M m (f64w wC6)
      (mul64M m z (f64w wC7))))))))))

end

/-- `P2(z)`, `z` in `v# 0`. -/
def p2IR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .add64 (.f64 wC2) (.mul64 (v# 0) (.add64 (.f64 wC3) (.mul64 (v# 0) (.add64 (.f64 wC4)
    (.mul64 (v# 0) (.add64 (.f64 wC5) (.mul64 (v# 0) (.add64 (.f64 wC6)
      (.mul64 (v# 0) (.f64 wC7))))))))))


theorem p2IR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (z : Binary64)
    (ρ : Env Γ) : (p2IR (Γ := Γ)).evalM m pool (.cons z ρ) = p2M m z := by
  simp only [p2IR, Exp.evalM, Env.get]; rfl

theorem p2IR_evalP (pool : Nat → Binary32) {Γ : List Ty} (z : Binary64) (ρ : Env Γ) :
    (p2IR (Γ := Γ)).evalP pool (.cons z ρ) = p2M .nearest z := by
  simp only [p2IR, Exp.evalP, Env.get]; rfl

/-! ## The coefficients -/

def qC1 : ℚ := 6243314768165359 / 9007199254740992
def qC2 : ℚ := 8655072057804175 / 36028797018963968
def qC3 : ℚ := 124984141550211 / 2251799813685248
def qC4 : ℚ := 5544473941134967 / 576460752303423488
def qC5 : ℚ := 6149018367977265 / 4611686018427387904
def qC6 : ℚ := 5682899659966343 / 36893488147419103232
def qC7 : ℚ := 9003624861053127 / 590295810358705651712
def qC1H : ℚ := 372130558 / 536870912
def qC1L : ℚ := 8804055466846095 / 4835703278458516698824704

theorem vC1 : Fin64 (f64w wC1) ∧ val (f64w wC1) = qC1 := of_decodes (by decide +kernel)
theorem vC2 : Fin64 (f64w wC2) ∧ val (f64w wC2) = qC2 := of_decodes (by decide +kernel)
theorem vC3 : Fin64 (f64w wC3) ∧ val (f64w wC3) = qC3 := of_decodes (by decide +kernel)
theorem vC4 : Fin64 (f64w wC4) ∧ val (f64w wC4) = qC4 := of_decodes (by decide +kernel)
theorem vC5 : Fin64 (f64w wC5) ∧ val (f64w wC5) = qC5 := of_decodes (by decide +kernel)
theorem vC6 : Fin64 (f64w wC6) ∧ val (f64w wC6) = qC6 := of_decodes (by decide +kernel)
theorem vC7 : Fin64 (f64w wC7) ∧ val (f64w wC7) = qC7 := of_decodes (by decide +kernel)
theorem vC1H : Fin64 (f64w wC1H) ∧ val (f64w wC1H) = qC1H := of_decodes (by decide +kernel)
theorem vC1L : Fin64 (f64w wC1L) ∧ val (f64w wC1L) = qC1L := of_decodes (by decide +kernel)

theorem bC1 : |(qC1 : ℝ)| ≤ 7 / 10 := by unfold qC1; norm_num [abs_of_pos]
theorem bC2 : |(qC2 : ℝ)| ≤ 961 / 4000 := by unfold qC2; norm_num [abs_of_pos]
theorem bC3 : |(qC3 : ℝ)| ≤ 1 / 16 := by unfold qC3; norm_num [abs_of_pos]
theorem bC4 : |(qC4 : ℝ)| ≤ 1 / 100 := by unfold qC4; norm_num [abs_of_pos]
theorem bC5 : |(qC5 : ℝ)| ≤ 1 / 500 := by unfold qC5; norm_num [abs_of_pos]
theorem bC6 : |(qC6 : ℝ)| ≤ 1 / 5000 := by unfold qC6; norm_num [abs_of_pos]
theorem bC7 : |(qC7 : ℝ)| ≤ 1 / 50000 := by unfold qC7; norm_num [abs_of_pos]
theorem bC1L : |(qC1L : ℝ)| ≤ 1 / 2 ^ 28 := by unfold qC1L; norm_num [abs_of_pos]

/-- `P2` with the program's coefficients. -/
noncomputable abbrev P2 (z : ℝ) : ℝ := p2R qC2 qC3 qC4 qC5 qC6 qC7 z

/-- The size of `P2`. -/
theorem P2_le {z : ℝ} (hz : |z| ≤ 1 / 64) : |P2 z| ≤ 1 / 4 + 1 / 2 ^ 10 :=
  p2R_le hz bC2 bC3 bC4 bC5 bC6 bC7

/-- The coefficients against Taylor's, for the main path. -/
theorem poly_main : Poly7OK qC1 qC2 qC3 qC4 qC5 qC6 qC7 (1 / 2 ^ 55) = true := by decide +kernel

/-- The coefficients against Taylor's, for the tiny path (`C1H + C1L` for `log 2`). -/
theorem poly_tiny : Poly7OK (qC1H + qC1L) qC2 qC3 qC4 qC5 qC6 qC7 (1 / 2 ^ 62) = true := by
  decide +kernel

/-! ## Horner's `P2` -/

private theorem h1023 : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

set_option maxHeartbeats 1000000 in
/-- **`P2` in any mode** on `|z| ≤ 1/64`: within `2^-54` of the exact one. -/
theorem p2M_spec (m : Mode) {z : Binary64} (hz : Fin64 z) (hza : |val z| ≤ 1 / 64) :
    Fin64 (p2M m z) ∧ |val (p2M m z) - P2 (val z)| ≤ 1 / 2 ^ 54 := by
  obtain ⟨f2, v2⟩ := vC2
  obtain ⟨f3, v3⟩ := vC3
  obtain ⟨f4, v4⟩ := vC4
  obtain ⟨f5, v5⟩ := vC5
  obtain ⟨f6, v6⟩ := vC6
  obtain ⟨f7, v7⟩ := vC7
  have b2 : |val (f64w wC2)| ≤ 961 / 4000 := by rw [v2]; exact bC2
  have b3 : |val (f64w wC3)| ≤ 1 / 16 := by rw [v3]; exact bC3
  have b4 : |val (f64w wC4)| ≤ 1 / 100 := by rw [v4]; exact bC4
  have b5 : |val (f64w wC5)| ≤ 1 / 500 := by rw [v5]; exact bC5
  have b6 : |val (f64w wC6)| ≤ 1 / 5000 := by rw [v6]; exact bC6
  have b7 : |val (f64w wC7)| ≤ 1 / 50000 := by rw [v7]; exact bC7
  have l1 : ∀ c : ℝ, |c| ≤ 1 / 4 → |c| ≤ 1 := fun c h => h.trans (by norm_num)
  obtain ⟨g7, e7, n7⟩ := rm_mul m hz f7 hza (l1 _ (b7.trans (by norm_num))) (by norm_num)
  obtain ⟨g6, e6, n6⟩ := rm_add m f6 g7 (l1 _ (b6.trans (by norm_num))) n7 (by norm_num)
  obtain ⟨g6', e6', n6'⟩ := rm_mul m hz g6 hza n6 (by norm_num)
  obtain ⟨g5, e5, n5⟩ := rm_add m f5 g6' (l1 _ (b5.trans (by norm_num))) n6' (by norm_num)
  obtain ⟨g5', e5', n5'⟩ := rm_mul m hz g5 hza n5 (by norm_num)
  obtain ⟨g4, e4, n4⟩ := rm_add m f4 g5' (l1 _ (b4.trans (by norm_num))) n5' (by norm_num)
  obtain ⟨g4', e4', n4'⟩ := rm_mul m hz g4 hza n4 (by norm_num)
  obtain ⟨g3, e3, n3⟩ := rm_add m f3 g4' (l1 _ (b3.trans (by norm_num))) n4' (by norm_num)
  obtain ⟨g3', e3', n3'⟩ := rm_mul m hz g3 hza n3 (by norm_num)
  obtain ⟨g2, e2, -⟩ := rm_add m f2 g3' (l1 _ (b2.trans (by norm_num))) n3' (by norm_num)
  refine ⟨g2, ?_⟩
  have h := p2_real hza b2 b3 b4 b5 b6 b7 e7 e6 e6' e5 e5' e4 e4' e3 e3' e2
  rw [v2, v3, v4, v5, v6, v7] at h
  exact h

end Mathri.Exp2m1
