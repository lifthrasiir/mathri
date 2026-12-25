/-
The program `nearE` of `Mathri.Complex.Log.F64.Near` computes `nearF`.
-/
module

public import Mathri.Complex.Log.F64.Near

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR Mathri.F64

theorem nearIR_eval (d b : Binary64) (pool : ℕ → Binary32)
    (hp : pool = fun w => ExecFloat.Binary.ofNatBits w) :
    nearIR.evalP pool (.cons b (.cons d .nil)) = nearF d b := by
  have h5 : ∀ (n : ℕ) {Γ : List Ty} (q1 q2 q3 q4 q5 : Exp Γ .f64) (ρ : Env Γ),
      (sum5E n q1 q2 q3 q4 q5).evalP pool ρ = sum5F n (q1.evalP pool ρ) (q2.evalP pool ρ)
        (q3.evalP pool ρ) (q4.evalP pool ρ) (q5.evalP pool ρ) := by
    subst hp
    exact fun n Γ q1 q2 q3 q4 q5 ρ => sum5E_eval n q1 q2 q3 q4 q5 ρ
  have h3 : ∀ {Γ : List Ty} (q1 q2 q3 : Exp Γ .f64) (ρ : Env Γ),
      (sum3E q1 q2 q3).evalP pool ρ = sum3F (q1.evalP pool ρ) (q2.evalP pool ρ) (q3.evalP pool ρ) := by
    subst hp
    exact fun q1 q2 q3 ρ => sum3E_eval q1 q2 q3 ρ
  unfold nearIR nearF
  simp only [Exp.evalP, dkCall_eval, h5, h3, absE, Env.get]
  rfl

theorem nearE_eval {Γ : List Ty} (d b : Exp Γ .f64) (ρ : Env Γ) :
    (nearE d b).eval ρ = nearF (d.eval ρ) (b.eval ρ) :=
  nearIR_eval _ _ _ rfl

end Mathri.Complex.Log
