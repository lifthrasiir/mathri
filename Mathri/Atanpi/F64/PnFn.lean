/-
The binary64 `atanpi` pN programs around a polynomial evaluation `pe` (`pnAtanpiF`): the core of the
`atan` pN program (`Mathri.Atan.pnAtanK`, `arctan a` rounded) times `RN(1/π)`, in the shell of
`atanpi` (`atpGF`):

    atanpi x = sign(x) · RN(RN(arctan |x|) · RN(1/π))        for 2^-27 ≤ |x| < 2^54

`pnAtanpiF_spec`: the `atan` core within `2^p` ulp (`Mathri.Atan.pn_atanK`) gives `atanpi` within
`2^(p+1)` ulp (`atanpiCoreOK_mul`). The program is one path with selects, so the scalar and SPMD
versions run the same program.
-/
module

public import Mathri.Atanpi.F64.PnAtanShell
public import Mathri.Atan.F64.PnAtanFn

@[expose] public section

namespace Mathri.Atanpi

open Mathri.Atan Mathri.IR Mathri.F64 FloatLib.Floats

/-- The core of `atanpi`: `RN(RN(arctan a)·RN(1/π))`. -/
def pnAtanpiKG (nf : Bool) (pe : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  pnAtanKG nf pe a * d64 wIPh

/-- The core of `atanpi`, with FMA. -/
abbrev pnAtanpiK (pe : Binary64 → Binary64) (a : Binary64) : Binary64 := pnAtanpiKG false pe a

/-- `atanpi`, the model; `nf` for the program without FMA. -/
def pnAtanpiFG (nf : Bool) (pe : Binary64 → Binary64) : Binary64 → Binary64 :=
  atpGF (pnAtanpiKG nf pe)

/-- `atanpi` with FMA. -/
abbrev pnAtanpiF (pe : Binary64 → Binary64) : Binary64 → Binary64 := pnAtanpiFG false pe

/-- `atanpi`, the program: the tail a call `name`, the polynomial a call `pname`. -/
def pnAtanpiGIR (nf : Bool) (name pname : String) (pB : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  atp64IRk fun _ => .mul64 (pnAtanKGIR nf name pname pB) (.f64 wIPh)

/-- `atanpi`, the program with FMA. -/
abbrev pnAtanpiIR (name pname : String) (pB : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  pnAtanpiGIR false name pname pB

theorem pnAtanpiGIR_eval {nf : Bool} {name pname : String} {pB : Exp [.f64] .f64}
    {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w) (x : Binary64) :
    (pnAtanpiGIR nf name pname pB).eval (.cons x .nil) = pnAtanpiFG nf pe x :=
  atp64IRk_evalG _ (fun Γ a ρ => by
    change Exp.evalP _ (pnAtanKGIR nf name pname pB) (.cons a ρ) * _ = _
    rw [pnAtanKGIR_eval _ (hp _)]; rfl) x

theorem pnAtanpiIR_eval {name pname : String} {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w) (x : Binary64) :
    (pnAtanpiIR name pname pB).eval (.cons x .nil) = pnAtanpiF pe x :=
  pnAtanpiGIR_eval hp x

/-- **`atanpi` around the polynomial** within `2^(p+1)` ulp, `2 ≤ p ≤ 40`. -/
theorem pnAtanpiF_spec {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ}
    {p : ℤ}
    (hp : 2 ≤ p) (hp40 : p ≤ 40) (ok : AtanPolyOK pe P ε L EP MP nf)
    (hD : pnAtanD ε L EP MP ≤ 1 / 2 ^ 20)
    (hlo : 3 / 2 * pnAtanD ε L EP MP + 1 / 2 ^ 52 ≤ 2 ^ p / 2 ^ 53)
    (hhi : pnAtanD ε L EP MP + 1 / 2 ^ 52 + (2 + pnAtanD ε L EP MP) / 2 ^ 53 ≤ 2 ^ p / 2 ^ 53) :
    AtanpiSpec64 (pnAtanpiFG nf pe) (p + 1) :=
  atpGF_spec (by omega) (atanpiCoreOK_mul hp hp40 (pn_atanK ok hD hlo hhi))

end Mathri.Atanpi
