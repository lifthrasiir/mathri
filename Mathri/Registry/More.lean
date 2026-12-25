/-
The families registered in modules of their own (`Mathri.Registry.<Func>`), which `Mathri.Registry`
puts after those it lists itself.
-/
module

public import Mathri.Registry.Base
public import Mathri.Registry.Acot
public import Mathri.Registry.Acoth
public import Mathri.Registry.Acsc
public import Mathri.Registry.Acsch
public import Mathri.Registry.Asec
public import Mathri.Registry.Asech
public import Mathri.Registry.Cosm1
public import Mathri.Registry.Erfcx
public import Mathri.Registry.Expmx2
public import Mathri.Registry.Expx2
public import Mathri.Registry.Npdf
public import Mathri.Registry.Sinc
public import Mathri.Registry.Sinhc

@[expose] public section

namespace Mathri.Registry

/-- The registrations of the modules `Mathri.Registry.<Func>`. -/
def more : List Entries :=
  [acotEntries, acothEntries, acscEntries, acschEntries, asecEntries, asechEntries, cosm1Entries,
   erfcxEntries, expmx2Entries, expx2Entries, npdfEntries, sincEntries, sinhcEntries]

end Mathri.Registry
