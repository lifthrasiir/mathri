/-
The families registered in modules of their own (`Mathri.Registry.<Func>`), which `Mathri.Registry`
puts after those it lists itself.
-/
module

public import Mathri.Registry.Base
public import Mathri.Registry.Acoth
public import Mathri.Registry.Acsch
public import Mathri.Registry.Asech
public import Mathri.Registry.Cosm1
public import Mathri.Registry.Sinc
public import Mathri.Registry.Sinhc

@[expose] public section

namespace Mathri.Registry

/-- The registrations of the modules `Mathri.Registry.<Func>`. -/
def more : List Entries :=
  [acothEntries, acschEntries, asechEntries, cosm1Entries, sincEntries, sinhcEntries]

end Mathri.Registry
