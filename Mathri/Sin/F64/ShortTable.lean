/-
The shared `sin`/`cos` table of the binary64 family passes what the fast `pN` kernels ask of it
(`Mathri.Sin.ShTab`).
-/
module

public import Mathri.Sin.F64.ShortRow
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable

@[expose] public section

namespace Mathri.Sin.F64.TableData

open Mathri.Sin

set_option maxRecDepth 100000 in
theorem T_sh : ShTab T := ⟨T_ok, d1TabCR_ok, by decide +kernel⟩

end Mathri.Sin.F64.TableData
