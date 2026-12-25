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
public import Mathri.Registry.Cot
public import Mathri.Registry.Csc
public import Mathri.Registry.Dawson
public import Mathri.Registry.Deg
public import Mathri.Registry.Deg64
public import Mathri.Registry.Erfcinv
public import Mathri.Registry.Erfcx
public import Mathri.Registry.Erfinv
public import Mathri.Registry.Expmx2
public import Mathri.Registry.Expx2
public import Mathri.Registry.Gelu
public import Mathri.Registry.LogNdtr
public import Mathri.Registry.Logaddexp
public import Mathri.Registry.Logistic
public import Mathri.Registry.Ndtr
public import Mathri.Registry.Ndtri
public import Mathri.Registry.Npdf
public import Mathri.Registry.Sec
public import Mathri.Registry.Sech
public import Mathri.Registry.Silu
public import Mathri.Registry.Sinc
public import Mathri.Registry.Sincpi
public import Mathri.Registry.Sinhc
public import Mathri.Registry.Softmax2

@[expose] public section

namespace Mathri.Registry

/-- The registrations of the modules `Mathri.Registry.<Func>`. -/
def more : List Entries :=
  [acotEntries, acothEntries, acscEntries, acschEntries, asecEntries, asechEntries, cosm1Entries,
   cotEntries, cscEntries, dawsonEntries, degEntries, deg64Entries, erfcinvEntries, erfcxEntries,
   erfinvEntries, expmx2Entries, expx2Entries, geluEntries, logNdtrEntries, logaddexpEntries,
   logisticEntries, ndtrEntries, ndtriEntries, npdfEntries, secEntries, sechEntries, siluEntries,
   sincEntries, sincpiEntries, sinhcEntries, softmax2Entries]

end Mathri.Registry
