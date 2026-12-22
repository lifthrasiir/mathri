/-
The binary64 `asinpi` and `acospi` pN programs around a polynomial evaluation `pe`
(`pnAsinpiF`, `pnAcospiF`): the cores of the `asin` and `acos` pN programs
(`Mathri.Atan.pnAsinK`, `pnAcosK`) times `RN(1/π)`, in the shells of `asinpi` and `acospi`
(`aspGF`, `acpGF`).

`pnAsinpiF_spec`, `pnAcospiF_spec`: the core within `2^p` ulp (`Mathri.Atan.pn_asinK`,
`pn_acosK`) gives the function within `2^(p+1)` ulp (`asinpiCoreOK_mul`, `acospiCoreOK_mul`).
The programs are one path with selects, so the scalar and SPMD versions run the same program.
-/
module

public import Mathri.Atanpi.F64.PnAsinShell
public import Mathri.Atanpi.F64.PnAcosShell
public import Mathri.Atan.F64.PnAcosFn

@[expose] public section

namespace Mathri.Atanpi

open Mathri.Atan Mathri.IR Mathri.F64 FloatLib.Floats

/-- The core of `asinpi`: `RN(RN(arcsin a)·RN(1/π))`. -/
def pnAsinpiKG (nf : Bool) (pe : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  pnAsinKG nf pe a * d64 wIPh

/-- The core of `asinpi`, with FMA. -/
abbrev pnAsinpiK (pe : Binary64 → Binary64) (a : Binary64) : Binary64 := pnAsinpiKG false pe a

/-- `asinpi`, the model; `nf` for the program without FMA. -/
def pnAsinpiFG (nf : Bool) (pe : Binary64 → Binary64) : Binary64 → Binary64 :=
  aspGF (pnAsinpiKG nf pe)

/-- `asinpi` with FMA. -/
abbrev pnAsinpiF (pe : Binary64 → Binary64) : Binary64 → Binary64 := pnAsinpiFG false pe

/-- `asinpi`, the program: the tail a call `name`, the polynomial a call `pname`. -/
def pnAsinpiGIR (nf : Bool) (name pname : String) (pB : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  asp64IRk fun _ => .mul64 (pnAsinKGIR nf name pname pB) (.f64 wIPh)

/-- `asinpi`, the program with FMA. -/
abbrev pnAsinpiIR (name pname : String) (pB : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  pnAsinpiGIR false name pname pB

theorem pnAsinpiGIR_eval {nf : Bool} {name pname : String} {pB : Exp [.f64] .f64}
    {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w) (x : Binary64) :
    (pnAsinpiGIR nf name pname pB).eval (.cons x .nil) = pnAsinpiFG nf pe x :=
  asp64IRk_evalG _ (fun Γ a ρ => by
    change Exp.evalP _ (pnAsinKGIR nf name pname pB) (.cons a ρ) * _ = _
    rw [pnAsinKGIR_eval _ (hp _)]; rfl) x

theorem pnAsinpiIR_eval {name pname : String} {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w) (x : Binary64) :
    (pnAsinpiIR name pname pB).eval (.cons x .nil) = pnAsinpiF pe x :=
  pnAsinpiGIR_eval hp x

/-- **`asinpi` around the polynomial** within `2^(p+1)` ulp, `2 ≤ p ≤ 40`. -/
theorem pnAsinpiF_spec {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ}
    {p : ℤ}
    (hp : 2 ≤ p) (hp40 : p ≤ 40) (ok : AsinPolyOK pe P ε L EP MP nf)
    (hD : pnAsinD ε L EP MP ≤ 1 / 2 ^ 20)
    (h1 : pnAsinD ε L EP MP + 1 / 2 ^ 52 ≤ 2 ^ p / 2 ^ 53)
    (h2 : pnAsinD ε L EP MP + (2 + pnAsinD ε L EP MP) / 2 ^ 53 ≤ 2 ^ p / 2 ^ 53) :
    AsinpiSpec64 (pnAsinpiFG nf pe) (p + 1) :=
  aspGF_spec (by omega) (asinpiCoreOK_mul hp hp40 (pn_asinK ok hD h1 h2))

/-- The core of `acospi`: `RN(RN(arccos x)·RN(1/π))`. -/
def pnAcospiKG (nf : Bool) (pe : Binary64 → Binary64) (a : Binary64) (ux : BitVec 64) :
    Binary64 :=
  pnAcosKG nf pe a ux * d64 wIPh

/-- The core of `acospi`, with FMA. -/
abbrev pnAcospiK (pe : Binary64 → Binary64) (a : Binary64) (ux : BitVec 64) : Binary64 :=
  pnAcospiKG false pe a ux

/-- `acospi`, the model; `nf` for the program without FMA. -/
def pnAcospiFG (nf : Bool) (pe : Binary64 → Binary64) : Binary64 → Binary64 :=
  acpGF (pnAcospiKG nf pe)

/-- `acospi` with FMA. -/
abbrev pnAcospiF (pe : Binary64 → Binary64) : Binary64 → Binary64 := pnAcospiFG false pe

/-- `acospi`, the program: the tail a call `name`, the polynomial a call `pname`. -/
def pnAcospiGIR (nf : Bool) (name pname : String) (pB : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  acp64IRk fun _ => .mul64 (pnAcosKGIR nf name pname pB) (.f64 wIPh)

/-- `acospi`, the program with FMA. -/
abbrev pnAcospiIR (name pname : String) (pB : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  pnAcospiGIR false name pname pB

theorem pnAcospiGIR_eval {nf : Bool} {name pname : String} {pB : Exp [.f64] .f64}
    {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w) (x : Binary64) :
    (pnAcospiGIR nf name pname pB).eval (.cons x .nil) = pnAcospiFG nf pe x :=
  acp64IRk_evalG _ (fun Γ a ux ρ => by
    change Exp.evalP _ (pnAcosKGIR nf name pname pB) (.cons a (.cons ux ρ)) * _ = _
    rw [pnAcosKGIR_eval _ (hp _)]; rfl) x

theorem pnAcospiIR_eval {name pname : String} {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w) (x : Binary64) :
    (pnAcospiIR name pname pB).eval (.cons x .nil) = pnAcospiF pe x :=
  pnAcospiGIR_eval hp x

/-- **`acospi` around the polynomial** within `2^(p+1)` ulp, `2 ≤ p ≤ 40`. -/
theorem pnAcospiF_spec {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ}
    {p : ℤ}
    (hp : 2 ≤ p) (hp40 : p ≤ 40) (ok : AsinPolyOK pe P ε L EP MP nf)
    (hD : pnAsinD ε L EP MP ≤ 1 / 2 ^ 20)
    (h1 : pnAsinD ε L EP MP + 1 / 2 ^ 52 ≤ 2 ^ p / 2 ^ 53)
    (h2 : pnAsinD ε L EP MP + (2 + pnAsinD ε L EP MP) / 2 ^ 53 ≤ 2 ^ p / 2 ^ 53) :
    AcospiSpec64 (pnAcospiFG nf pe) (p + 1) :=
  acpGF_spec (by omega) (acospiCoreOK_mul hp hp40 (pn_acosK ok hD h1 h2))

end Mathri.Atanpi
