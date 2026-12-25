/-
The MathriIR of the FMA head and tail of a cell: `hddFIR` computes `Mathri.Erf.hddF`, and
`hornerFTIR` the scheme `Mathri.Exp10m1.hornerFM` with the coefficients read from tables at `i`.
-/
module

public import Mathri.Erf.F64.Fma.Head
public import Mathri.Erf.F64.Fma.Poly
public import Mathri.Erf.F32.Fn

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp10m1 (hornerFM)

/-- The MathriIR of `hddF`, in the context `[r, z, c1h, c0l, c0h, …]`. -/
def hddFIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- p1: [p1, r, z, c1h, c0l, c0h, …]
  .note (.rem "Double-double head s + l of c0h + c0l + z*c1h + z*r. pe is the exact rounding\nerror of p1 = z*c1h (by FMA), and s = c0h + p1.") <|
  .let_ "p1" (.mul64 (v# 1) (v# 2)) <|
  -- pe: [pe, p1, r, z, c1h, c0l, c0h, …]
  .let_ "pe" (.fma64 (v# 2) (v# 3) (.neg64 (v# 0))) <|
  -- s: [s, pe, p1, r, z, c1h, c0l, c0h, …]
  .let_ "s" (.add64 (v# 6) (v# 1)) <|
  .tcons (v# 0) (.tcons
    (.add64 (.add64 (.add64 (.add64 (.sub64 (v# 7) (v# 0)) (v# 2)) (v# 6)) (v# 1))
      (.mul64 (v# 4) (v# 3))) .tnil)

theorem hddFIR_evalM (m : Mode) (pool : Nat →
    Binary32) {Γ : List Ty} (c0h c0l c1h z r : Binary64)
    (ρ : Env Γ) :
    (hddFIR (Γ := Γ)).evalM m pool (.cons r (.cons z (.cons c1h (.cons c0l (.cons c0h ρ))))) =
      ((hddF m c0h c0l c1h z r).1, (hddF m c0h c0l c1h z r).2, ()) := by rfl

/-- Horner's scheme with FMA, the coefficients read from tables at `i`. -/
def hornerFTIR {Γ : List Ty} (r : Exp Γ .f64) (i : Exp Γ .u32) : List (List (BitVec 64)) →
  Exp Γ .f64
  | [] => .f64 0
  | [T] => .ofBits64 (.table "" T i)
  | T :: T' :: Ts => .fma64 r (hornerFTIR r i (T' :: Ts)) (.ofBits64 (.table "" T i))

theorem hornerFTIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (r : Exp Γ .f64)
    (i : Exp Γ .u32) (ρ : Env Γ) : ∀ Ts : List (List (BitVec 64)),
    (hornerFTIR r i Ts).evalM m pool ρ =
      hornerFM m (r.evalM m pool ρ) (Ts.map fun T => erfTab T (i.evalM m pool ρ))
  | [] => rfl
  | [_] => rfl
  | T :: T' :: Ts => by
    simp only [hornerFTIR, List.map_cons, hornerFM, Exp.evalM, hornerFTIR_evalM m pool r i ρ (T' ::
      Ts)]
    rfl

end Mathri.Erf
