/-
Horner's scheme with one FMA per step (`Mathri.Exp10m1.hornerFM`) in erf's cells: on table
coefficients (`hornerTFIR`). The FMA scheme has the bound of `Mathri.Exp10m1.hornerM_err`
(`hornerFM_HornerErr`), so the cells' certificates (`Mathri.Erf.ECell.ok`) apply as they are
(`ECell.ok_specG`).
-/
module

public import Mathri.Erf.F32.Poly
public import Mathri.Erf.F32.Fn
public import Mathri.F64.Horner
public import Mathri.Exp10m1.HornerFma
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerM hornerR hornerE hornerB hornerBE_le hornerB_nonneg hornerE_nonneg
  hornerR_le hU hH hornerFM hornerFM_err)

set_option exponentiation.threshold 2000

/-- `hornerFM` on the coefficients of tables read at `i`: `hornerTFIR`. -/
def hornerTFIR {Γ : List Ty} (r : Exp Γ .f64) (i : Exp Γ .u32) :
    List (List (BitVec 64)) → Exp Γ .f64
  | [] => .f64 0
  | [T] => .ofBits64 (.table "" T i)
  | T :: T' :: Ts => .fma64 r (hornerTFIR r i (T' :: Ts)) (.ofBits64 (.table "" T i))

theorem hornerTFIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (r : Exp Γ .f64)
    (i : Exp Γ .u32) (ρ : Env Γ) : ∀ Ts : List (List (BitVec 64)),
    (hornerTFIR r i Ts).evalM m pool ρ =
      hornerFM m (r.evalM m pool ρ) (Ts.map fun T => erfTab T (i.evalM m pool ρ))
  | [] => rfl
  | [_] => rfl
  | T :: T' :: Ts => by
    simp only [hornerTFIR, List.map_cons, hornerFM, Exp.evalM,
      hornerTFIR_evalM m pool r i ρ (T' :: Ts)]
    rfl

theorem hornerFM_HornerErr : HornerErr hornerFM :=
  fun m _ hR hR2 _ hr hrR _ _ hw hb hne => hornerFM_err m hR hR2 hr hrR hw hb hne

end Mathri.Erf
