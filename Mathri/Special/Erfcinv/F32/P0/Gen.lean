/-
`mathri_erfcinvf_p0`: the binary32 `erfc⁻¹` within one ulp, with no axiom and no FMA (the same program in
both ladders): the binary64 `mathri_erfcinv_p2` between `ext` and `rnd`, so that one rounding matters.
-/
module

public import Mathri.Special.Erfcinv.F64.P2.Gen
public import Mathri.Special.Erfinv.F64.Cast
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Erfcinv.F32.P0.Gen

open Mathri.IR Mathri.Special.Erfinv Mathri.F64 FloatLib.Floats FloatLib.Numerics

/-- The model. -/
def F (x : Binary32) : Binary32 := rndF (Erfcinv.F64.P2.Gen.F (extF x))

theorem F_close {x : Binary32} (fx : F32.Fin32 x) (h0 : 0 < F32.val x) (h2 : F32.val x < 2) :
    F32.Fin32 (F x) ∧ |F32.val (F x) - erfcInv (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (erfcInv (F32.val x)) := by
  obtain ⟨f1, v1⟩ := ext_spec fx
  have h := Erfcinv.F64.P2.Gen.F_close f1 (by rw [v1]; exact h0) (by rw [v1]; exact h2)
  rw [v1] at h
  refine close32 (p := 2) (by norm_num) h.1 ?_ h.2
  rw [← v1]; exact (erfcInv_abs_le f1 (by rw [v1]; exact h0) (by rw [v1]; exact h2)).trans (by norm_num)

theorem F_ends : ErfcinvEnds32 F := by
  obtain ⟨a, b, c, d, e, f, g⟩ := Erfcinv.F64.P2.Gen.F_ends
  refine ⟨fun x fx h => ?_, fun x fx h => ?_, fun x fx h => ?_, fun x fx h => ?_, ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨f1, v1⟩ := ext_spec fx
    unfold F; rw [a _ f1 (v1.trans h)]; exact rnd_zero64
  · obtain ⟨f1, v1⟩ := ext_spec fx
    unfold F; rw [b _ f1 (v1.trans h)]; exact rnd_inf64
  · obtain ⟨f1, v1⟩ := ext_spec fx
    unfold F; rw [c _ f1 (v1.trans h)]; exact rnd_ninf64
  · obtain ⟨f1, v1⟩ := ext_spec fx
    exact rnd_nan (d _ f1 (by rw [v1]; exact h))
  · unfold F; rw [ext_inf]; exact rnd_nan e
  · unfold F; rw [ext_ninf]; exact rnd_nan f
  · exact rnd_nan (g _ (ext_nan hx))

/-- The program's term. -/
def body : Exp [.f32] .f32 :=
  .rnd (.call (ps := [.f64]) "erfcinvf_core" .dontCare Erfcinv.F64.P2.Gen.body (.tcons (.ext (v# 0)) .tnil))

theorem run_eq (x : Binary32) : (⟨"mathri_erfcinvf_p0", body⟩ : Fn1).run x = F x :=
  congrArg rndF (Erfcinv.F64.P2.Gen.run_eq (extF x))

/-- `mathri_erfcinvf_p0`. -/
def p0 : CertifiedErfcinvf where
  fn := ⟨"mathri_erfcinvf_p0", body⟩
  p := 0
  theorem_ := "Mathri.Special.Erfcinv.F32.P0.Gen.p0"
  sound := by
    rw [show (⟨"mathri_erfcinvf_p0", body⟩ : Fn1).run = F from funext run_eq]
    exact ⟨fun _ fx h0 h2 => F_close fx h0 h2, F_ends⟩

end Mathri.Special.Erfcinv.F32.P0.Gen
