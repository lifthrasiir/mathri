/-
The programs of `Mathri.Special.Sech.F64.Fn` run as their models (`sechFn64_run`, `cschFn64_run`,
`cothFn64_run`), around any kernel program `k` that evaluates to the kernel `ker`.
-/
module

public import Mathri.Special.Sech.F64.Fn

@[expose] public section

namespace Mathri.Special.Sech

open Mathri.IR Mathri.Exp Mathri.Exp2 Mathri.Sinh FloatLib.Floats
open Mathri.F64 (d64 wOne64 bits64 absW a64Sgn dkP dkPCall dkPCall_eval)

/-! ## The programs run as the models -/

section
variable {k : Ker64IR} {ker : Ker64} (hk : k.Eval ker) (pool : Nat → Binary32) {Γ : List Ty}

theorem quotIR_eval (n nl S L c : Exp Γ .f64) (ρ : Env Γ) :
    (quotIR n nl S L c).evalP pool ρ = quotF (n.evalP pool ρ) (nl.evalP pool ρ)
      (S.evalP pool ρ) (L.evalP pool ρ) (c.evalP pool ρ) := by
  simp only [quotIR, Exp.evalP, Env.pushT, List.reverseAux, dkPCall_eval]
  rfl

theorem hornIR_eval (z : Exp Γ .f64) (ρ : Env Γ) :
    ∀ P : List ℕ, (hornIR z P).evalP pool ρ = hornF (z.evalP pool ρ) P
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    simp only [hornIR, hornF, Exp.evalP, hornIR_eval z ρ (c' :: cs)]

theorem polIR_eval (P : List ℕ) (a : Binary64) (ρ : Env Γ) :
    (polIR P).evalP pool (.cons a ρ) = polF P a := by
  simp only [polIR, Exp.evalP, quotIR_eval, hornIR_eval, Env.get]
  rfl

include hk

theorem sechMidIR_eval (a : Binary64) (ρ : Env Γ) :
    (sechMidIR k).evalP pool (.cons a ρ) = recF (chPairK ker a) := by
  unfold Ker64IR.Eval at hk
  simp only [sechMidIR, hypIR, chNormIR, f2sIR, scaleIR, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get,
    quotIR_eval, decide_eq_true_eq]
  rfl

theorem cschMidIR_eval (a : Binary64) (ρ : Env Γ) :
    (cschMidIR k).evalP pool (.cons a ρ) = recF (shPairK ker a) := by
  unfold Ker64IR.Eval at hk
  simp only [cschMidIR, hypIR, shNormIR, f2sIR, scaleIR, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get,
    quotIR_eval]
  rfl

theorem cothMidIR_eval (a : Binary64) (ρ : Env Γ) :
    (cothMidIR k).evalP pool (.cons a ρ) = cothMidK ker a := by
  unfold Ker64IR.Eval at hk
  simp only [cothMidIR, hypIR, chNormIR, shNormIR, f2sIR, scaleIR, Exp.evalP, hk, Env.pushT, List.reverseAux,
    Env.get, quotIR_eval, decide_eq_true_eq]
  rfl

theorem bigKerIR_Eval : Ker64IR.Eval (bigKerIR k) (bigKer ker) := by
  intro pool Γ x ρ
  unfold Ker64IR.Eval at hk
  simp only [bigKerIR, bigKer, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get]

set_option maxRecDepth 100000 in
theorem bigIR_eval (nm : String) (a : Binary64) (ρ : Env Γ) :
    (bigIR nm k).evalP pool (.cons a ρ) = bigK ker a := by
  simp only [bigIR, Exp.evalP, Env.pushT, List.reverseAux, Env.get]
  exact e64MainIRG_eval wSubS (bigKerIR_Eval hk) pool a _

theorem cschBigIR_eval (nm : String) (a : Binary64) (ρ : Env Γ) :
    (cschBigIR nm k).evalP pool (.cons a ρ) = cschBigK ker a := by
  simp only [cschBigIR, Exp.evalP, bigIR_eval hk, decide_eq_true_eq, Env.get]
  rfl

end

theorem sechIRG_eval {mid big : Exp [.f64, .u64, .f64] .f64} {midF bigF : Binary64 → Binary64}
    (hm : ∀ (pool : Nat → Binary32) (a : Binary64) (ρ : Env [.u64, .f64]),
      mid.evalP pool (.cons a ρ) = midF a)
    (hb : ∀ (pool : Nat → Binary32) (a : Binary64) (ρ : Env [.u64, .f64]),
      big.evalP pool (.cons a ρ) = bigF a) (x : Binary64) :
    (sechIRG mid big).eval (.cons x .nil) = sechG midF bigF x := by
  unfold sechIRG sechG Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hm, hb]
  rfl

theorem poleIRG_eval {pol mid big : Exp [.f64, .u64, .u64, .f64] .f64}
    {polF midF bigF : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      pol.evalP pool (.cons a ρ) = polF a)
    (hm : ∀ (pool : Nat → Binary32) (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      mid.evalP pool (.cons a ρ) = midF a)
    (hb : ∀ (pool : Nat → Binary32) (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      big.evalP pool (.cons a ρ) = bigF a) (x : Binary64) :
    (poleIRG pol mid big).eval (.cons x .nil) = poleG polF midF bigF x := by
  unfold poleIRG poleG Exp.eval
  simp only [Exp.evalP, Env.get, thSgnIR, decide_eq_true_eq, hp, hm, hb, ite_self]
  rfl

section
variable {k : Ker64IR} {ker : Ker64} (hk : k.Eval ker) (nm name : String) (x : Binary64)
include hk

theorem sechFn64_run : (sechFn64 k nm name).run x = sechK64 ker x :=
  sechIRG_eval (fun pool a ρ => sechMidIR_eval hk pool a ρ) (fun pool a ρ => bigIR_eval hk pool nm a ρ) x

theorem cschFn64_run : (cschFn64 k nm name).run x = cschK64 ker x :=
  poleIRG_eval (fun pool a ρ => polIR_eval pool wCsP a ρ)
    (fun pool a ρ => cschMidIR_eval hk pool a ρ) (fun pool a ρ => cschBigIR_eval hk pool nm a ρ) x

theorem cothFn64_run : (cothFn64 k name).run x = cothK64 ker x :=
  poleIRG_eval (big := .f64 wOne64) (bigF := fun _ => d64 wOne64)
    (fun pool a ρ => polIR_eval pool wCtP a ρ) (fun pool a ρ => cothMidIR_eval hk pool a ρ)
    (fun _ _ _ => rfl) x

end

end Mathri.Special.Sech
