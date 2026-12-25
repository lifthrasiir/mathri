/-
The far quotients of the binary64 `atan2pi` with FMA (`Mathri.Atan2.farIR` with the constants `1/2` and
`1`): they are the program's own.
-/
module

public import Mathri.Atan2.F64.Far
public import Mathri.Atanpi.F64.Atan2Shell

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan2 FloatLib.Floats

theorem farIR_atan2pi {tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64}
    {tnF : Binary64 → Binary64 → Binary64}
    (htn : Tiny64OK (fun w => ExecFloat.Binary.ofNatBits w) tn tnF)
    {tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') .f64}
    {tF : Binary64 → Binary64 → Bool → Bool → Binary64}
    (htl : Tail64OK (fun w => ExecFloat.Binary.ofNatBits w) tl tF) (name nm : String) (y x : Binary64) :
    (farIR wHalf64 wOne64 tn (atan2pFn tn tl nm).body name).eval (flatEnv y x) =
      (atan2pFn tn tl nm).run y x := by
  rw [farIR_eval htn]
  split_ifs with h
  swap
  · rfl
  rw [atan2pFn_run htn htl]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := far_words h
  have e : a2pMag (a2GenK a2pK tnF tF) (bits64 x) (absW x) (absW y) =
      farMag (d64 wHalf64) (d64 wOne64) tnF y x := by
    unfold a2pMag
    rw [ite_eq_left h3, ite_eq_left h4, ite_eq_right h5, ite_eq_right h6, a2GenK_far a2pK tnF tF h,
      a2pK_pi2, a2pK_pi]
    rfl
  unfold atan2pG
  dsimp only
  rw [ite_eq_left h1, ite_eq_left h2, e]
  rfl

end Mathri.Atanpi
