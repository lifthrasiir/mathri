/-
`mathri_atan2pi_p0`, with FMA and without (docs/atan2pi.md): the compensated kernel
`Mathri.Atanpi.F64.P0.Atan2RowFn` on the rows of `mathri_atan2pif_cr`, and the program of
`Mathri.Atanpi.F64.P0.Atan2Gen`, inlined, for the far quotients. Faithful with no axiom.
-/
module

public import Mathri.Atanpi.F32.CR.Atan2Row.Rows
public import Mathri.Atan2.F64.P0.RowEnd
public import Mathri.Atanpi.F64.P0.Atan2RowSpec
public import Mathri.Atanpi.F64.P0.Atan2Gen
public import Mathri.Atanpi.F64.Atan2Far

@[expose] public section

namespace Mathri.Atanpi.F64.P0.Atan2Row

open Mathri.IR Mathri.Atan2 Mathri.Atan2.Row Mathri.Atanpi Mathri.F64 FloatLib.Floats

/-- The program with the far quotients `rest`. -/
def fn (fm : Bool) (rest : Exp Flat .f64) : Fn2D :=
  ⟨"mathri_atan2pi_p0", flatIR (rowNearIR Mathri.Atanpi.F32.CR.Atan2Row.Data.K (kcPiIR kcW fm)) rest⟩

theorem fn_cases (fm : Bool) {rest : Exp Flat .f64} {f : Binary64 → Binary64 → Binary64}
    (hr : ∀ y x, rest.eval (flatEnv y x) = f y x) (y x : Binary64) :
    (fn fm rest).run y x = f y x ∨ (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧
      Fin64 ((fn fm rest).run y x) ∧
      |val ((fn fm rest).run y x) - 1 / Real.pi * Mathri.Real.atan2R (val y) (val x)| ≤
        ulp (1 / Real.pi * Mathri.Real.atan2R (val y) (val x))) := by
  refine rowP0_cases Mathri.Atanpi.F32.CR.Atan2Row.tab (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun a b c t C g ρ => kcPiIR_eval kcW fm a b c t C g ρ)
    (fun {F H A₀ C₀ a b c t j} hj hq A => ?_) hr _ y x
  refine kcPiF_close A hq (kcW_poly fm) ?_
  obtain ⟨n, h0, h1⟩ := oct_const Mathri.Atanpi.F32.CR.Atan2Row.octs Mathri.Atanpi.F32.CR.Atan2Row.h_close hj A
  rw [h1, h0, show 1 / Real.pi * (Real.pi / 2) = 1 / 2 by field_simp]
  unfold Mathri.Atanpi.F32.CR.Atan2Row.h
  norm_num

/-- **The promise**, from that of the program for the far quotients. -/
theorem sound (fm : Bool) {rest : Exp Flat .f64} {c : CertifiedAtan2pi} (h0 : c.p = 0)
    (hr : ∀ y x, rest.eval (flatEnv y x) = c.fn.run y x) : Atan2piSpec64 (fn fm rest).run 0 := by
  have h := fn_cases fm hr
  obtain ⟨s1, s2⟩ := c.sound
  rw [h0] at s1
  refine ⟨fun y x hy hx hy0 hx0 => ?_, ends_of_slow64 (fun y x => (h y x).imp id
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) s2⟩
  rcases h y x with h | ⟨-, -, -, -, h1, h2⟩
  · rw [h]; exact s1 y x hy hx hy0 hx0
  · rw [one_div_mul_eq_div] at h2; rw [zpow_zero, one_mul]; exact ⟨h1, h2⟩

/-- The far quotients: those of the former programs. -/
def rest (fm : Bool) : Exp Flat .f64 :=
  farIR wHalf64 wOne64 (a2pTinyIR fm) (Atan2Gen.cert fm "").fn.body
    (if fm then "atan2pi_p0_rest" else "atan2pi_p0_rest_nf")

theorem rest_ok (fm : Bool) (y x : Binary64) :
    (rest fm).eval (flatEnv y x) = (Atan2Gen.cert fm "").fn.run y x :=
  farIR_atan2pi (a2pTinyIR_ok fm) (a2pTailIR_ok _ fm _) _ _ y x

/-- `mathri_atan2pi_p0` with FMA. -/
def p0 : CertifiedAtan2pi where
  fn := fn true (rest true)
  p := 0
  theorem_ := "Mathri.Atanpi.F64.P0.Atan2Row.p0"
  sound := sound true (c := Atan2Gen.cert true "") rfl (rest_ok true)

/-- `mathri_atan2pi_p0` without FMA. -/
def p0NoFma : CertifiedAtan2pi where
  fn := fn false (rest false)
  p := 0
  theorem_ := "Mathri.Atanpi.F64.P0.Atan2Row.p0NoFma"
  sound := sound false (c := Atan2Gen.cert false "") rfl (rest_ok false)

end Mathri.Atanpi.F64.P0.Atan2Row
