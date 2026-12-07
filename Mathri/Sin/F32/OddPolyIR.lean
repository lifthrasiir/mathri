/-
The odd polynomial kernel as a MathriIR program, and the proof that the program computes
`oddPolyF` at every constant pool.
-/
import Mathri.IR
import Mathri.Sin.F32.OddPoly

namespace Mathri.Kernel

open Mathri.IR FloatLib.Floats

/-- Horner's rule in `s` (variable 0), from the coefficient words, lowest degree first. -/
def hornerIR {Γ : List Ty} : Nat → List Nat → Exp (.f32 :: Γ) .f32
  | c, [] => .f32 c
  | c, d :: ds => .fma (.var .zero) (hornerIR d ds) (.f32 c)

/-- The kernel on `r` (variable 0): `s = r·r`, then `fma(s·r, Q(s), r)`. -/
def oddPolyIR {Γ : List Ty} (c : Nat) (cs : List Nat) : Exp (.f32 :: Γ) .f32 :=
  .let_ (.mul (.var .zero) (.var .zero))
    (.fma (.mul (.var .zero) (.var (.succ .zero))) (hornerIR c cs) (.var (.succ .zero)))

theorem hornerIR_eval {Γ : List Ty} (pool : Nat → Binary32) (s : Binary32) (ρ : Env Γ) :
    ∀ (c : Nat) (cs : List Nat),
      (hornerIR c cs).evalP pool (.cons s ρ) = hornerF s (pool c) (cs.map pool)
  | _, [] => rfl
  | c, d :: ds => by
    simp only [hornerIR, Exp.evalP, Env.get, hornerF, List.map_cons]
    rw [hornerIR_eval pool s ρ d ds]

theorem oddPolyIR_eval {Γ : List Ty} (pool : Nat → Binary32) (r : Binary32) (ρ : Env Γ)
    (c : Nat) (cs : List Nat) :
    (oddPolyIR c cs).evalP pool (.cons r ρ) = oddPolyF (pool c) (cs.map pool) r := by
  simp only [oddPolyIR, Exp.evalP, Env.get, oddPolyF]
  rw [hornerIR_eval]

end Mathri.Kernel
