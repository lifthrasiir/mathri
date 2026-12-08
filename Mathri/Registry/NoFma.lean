/-
The FMA-free variants of the certified functions: the C prints the original under `#if MATHRI_FMA`
and the variant under `#else` (`MathriEmit`). A function with an FMA and no variant here exists only
on targets with hardware FMA; one without an FMA needs none.

Each variant has the original's name and promise (domain and accuracy), with its own proof.
-/
import Mathri.Sin.F32.NoFma
import Mathri.Cos.F32.NoFma
import Mathri.Sin.F64.NoFma
import Mathri.Cos.F64.NoFma
import Mathri.Cos.F64.CR.NoFma
import Mathri.Tan.F64.NoFma
import Mathri.Registry

namespace Mathri.NoFma

open Mathri.Sin

def forSin (c : CertifiedSin) : Option CertifiedSin := sinfOf c

def forSinFull (c : CertifiedSinFull) : Option CertifiedSinFull := sinfFullOf c

def forSinCR (_ : CertifiedSinCR) : Option CertifiedSinCR := none

def forCos (c : Mathri.Cos.CertifiedCos) : Option Mathri.Cos.CertifiedCos := cosfOf c

def forCosFull (c : Mathri.Cos.CertifiedCosFull) : Option Mathri.Cos.CertifiedCosFull :=
  cosfFullOf c

def forCosCR (_ : Mathri.Cos.CertifiedCosCR) : Option Mathri.Cos.CertifiedCosCR := none

def forSin64 (c : CertifiedSin64) : Option CertifiedSin64 :=
  if c.fn.body.hasFma then sinOf c else none

def forSin64CR (c : CertifiedSin64CR) : Option CertifiedSin64CR :=
  if c.fn.body.hasFma then some (sinCROf c) else none

def forCos64 (c : Mathri.Cos.CertifiedCos64) : Option Mathri.Cos.CertifiedCos64 :=
  if c.fn.body.hasFma then Mathri.Cos.cosOf c else none

def forCos64CR (c : Mathri.Cos.CertifiedCos64CR) : Option Mathri.Cos.CertifiedCos64CR :=
  if c.fn.body.hasFma then some (Mathri.Cos.cosCROf c) else none

def forTan64 (c : Mathri.Tan.CertifiedTan64) : Option Mathri.Tan.CertifiedTan64 :=
  if c.fn.body.hasFma then Mathri.Tan.tanOf c else none

/-- Without FMA the fast path's quotient is too loose for a useful test (`nfTanPair_spec`, `2^-56`):
the correctly rounded `tan` runs its accurate path alone, which has no FMA. -/
def forTan64CR (c : Mathri.Tan.CertifiedTan64CR) : Option Mathri.Tan.CertifiedTan64CR :=
  if c.fn.body.hasFma then
    some ⟨Mathri.Tan.tanAccFn c.fn.name, "Mathri.Tan.tanAccFn_spec", Mathri.Tan.tanAccFn_spec c.fn.name⟩
  else none

/-- What a target without FMA runs for one function: its variant, the function itself when it has
no FMA, or nothing. -/
def pick {F : Type} (f : F) (v : Option F) (hasFma : F → Bool) : Option F :=
  match v with
  | some g => some g
  | none => if hasFma f then none else some f

/-- Every binary32 function a target without FMA has, as it runs there (`Mathri.Registry.fns`). -/
def fns : List Mathri.IR.Fn1 :=
  (Mathri.Registry.all.filterMap fun c => (pick c (forSin c) (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allFull.filterMap fun c => (pick c (forSinFull c) (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allCR.filterMap fun c => (pick c (forSinCR c) (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allCos.filterMap fun c => (pick c (forCos c) (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allCosFull.filterMap fun c => (pick c (forCosFull c) (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allCosCR.filterMap fun c => (pick c (forCosCR c) (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allTanFull.filterMap fun c => (pick c none (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allTanCR.filterMap fun c => (pick c none (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allPi32.filterMap fun c => (pick c none (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allExp2f.filterMap fun c => (pick c none (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allExp2fCR.filterMap fun c => (pick c none (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allExpf.filterMap fun c => (pick c none (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allExpfCR.filterMap fun c => (pick c none (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allLog2f.filterMap fun c => (pick c none (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allLog2fCR.filterMap fun c => (pick c none (·.fn.body.hasFma)).map (·.fn))

/-- Every binary64 function a target without FMA has, as it runs there (`Mathri.Registry.fns64`). -/
def fns64 : List Mathri.IR.Fn1D :=
  (Mathri.Registry.all64.filterMap fun c => (pick c (forSin64 c) (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allCR64.filterMap fun c => (pick c (forSin64CR c) (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allCos64.filterMap fun c => (pick c (forCos64 c) (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allCosCR64.filterMap fun c => (pick c (forCos64CR c) (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allTan64.filterMap fun c => (pick c (forTan64 c) (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allTanCR64.filterMap fun c => (pick c (forTan64CR c) (·.fn.body.hasFma)).map (·.fn)) ++
  (Mathri.Registry.allPi64.filterMap fun c => (pick c none (·.fn.body.hasFma)).map (·.fn))

end Mathri.NoFma
