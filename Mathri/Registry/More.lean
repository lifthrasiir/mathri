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
public import Mathri.Registry.Agm
public import Mathri.Registry.ArcDeg
public import Mathri.Registry.Asec
public import Mathri.Registry.Asech
public import Mathri.Registry.BesselI
public import Mathri.Registry.Beta
public import Mathri.Registry.CompEllint1
public import Mathri.Registry.CompEllint2
public import Mathri.Registry.Cosm1
public import Mathri.Registry.Cot
public import Mathri.Registry.Csc
public import Mathri.Registry.Dawson
public import Mathri.Registry.Deg
public import Mathri.Registry.Deg64
public import Mathri.Registry.Dilog
public import Mathri.Registry.Entr
public import Mathri.Registry.Erfcinv
public import Mathri.Registry.Erfcx
public import Mathri.Registry.Erfi
public import Mathri.Registry.Erfinv
public import Mathri.Registry.Expint
public import Mathri.Registry.ExpintE1
public import Mathri.Registry.Expmx2
public import Mathri.Registry.Exprel
public import Mathri.Registry.Expx2
public import Mathri.Registry.Fresnel
public import Mathri.Registry.Gd
public import Mathri.Registry.Gelu
public import Mathri.Registry.Invgd
public import Mathri.Registry.Lambertw0
public import Mathri.Registry.Lambertwm1
public import Mathri.Registry.LogNdtr
public import Mathri.Registry.Logaddexp
public import Mathri.Registry.Logcosh
public import Mathri.Registry.Logistic
public import Mathri.Registry.Ndtr
public import Mathri.Registry.Ndtri
public import Mathri.Registry.Npdf
public import Mathri.Registry.Rgamma
public import Mathri.Registry.Sec
public import Mathri.Registry.Sech
public import Mathri.Registry.Shi
public import Mathri.Registry.Silu
public import Mathri.Registry.Sinc
public import Mathri.Registry.Sincpi
public import Mathri.Registry.Sinhc
public import Mathri.Registry.Softmax2
public import Mathri.Registry.Trigamma
public import Mathri.Registry.Xlog1py
public import Mathri.Registry.Xlogy

@[expose] public section

namespace Mathri.Registry

/-- The registrations of the modules `Mathri.Registry.<Func>`. -/
def more : List Entries :=
  [acotEntries, acothEntries, acscEntries, acschEntries, agmEntries, arcDegEntries, asecEntries,
   asechEntries, besselIEntries, betaEntries, compEllint1Entries, compEllint2Entries,
   cosm1Entries, cotEntries, cscEntries, dawsonEntries, degEntries, deg64Entries, dilogEntries,
   entrEntries, erfcinvEntries, erfcxEntries, erfiEntries, erfinvEntries, expintEntries,
   expintE1Entries, expmx2Entries, exprelEntries, expx2Entries, fresnelEntries, gdEntries,
   geluEntries, invgdEntries, lambertw0Entries, lambertwm1Entries, logNdtrEntries,
   logaddexpEntries, logcoshEntries, logisticEntries, ndtrEntries, ndtriEntries, npdfEntries,
   rgammaEntries, secEntries, sechEntries, shiEntries, siluEntries, sincEntries, sincpiEntries,
   sinhcEntries, softmax2Entries, trigammaEntries, xlog1pyEntries, xlogyEntries]

end Mathri.Registry
