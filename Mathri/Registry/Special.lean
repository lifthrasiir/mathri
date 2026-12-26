/-
The families registered in modules of their own (`Mathri.Registry.Special.<Func>`): the special
functions, a library beside the one `Mathri.Registry` lists, printed by `MathriEmitSpecial.lean`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Registry.Special.Acot
public import Mathri.Registry.Special.Acoth
public import Mathri.Registry.Special.Acsc
public import Mathri.Registry.Special.Acsch
public import Mathri.Registry.Special.Agm
public import Mathri.Registry.Special.ArcDeg
public import Mathri.Registry.Special.Asec
public import Mathri.Registry.Special.Asech
public import Mathri.Registry.Special.BesselI
public import Mathri.Registry.Special.Beta
public import Mathri.Registry.Special.CompEllint1
public import Mathri.Registry.Special.CompEllint2
public import Mathri.Registry.Special.Cosm1
public import Mathri.Registry.Special.Cot
public import Mathri.Registry.Special.Csc
public import Mathri.Registry.Special.Dawson
public import Mathri.Registry.Special.Deg
public import Mathri.Registry.Special.Deg64
public import Mathri.Registry.Special.Dilog
public import Mathri.Registry.Special.Entr
public import Mathri.Registry.Special.Erfcinv
public import Mathri.Registry.Special.Erfcx
public import Mathri.Registry.Special.Erfi
public import Mathri.Registry.Special.Erfinv
public import Mathri.Registry.Special.Expint
public import Mathri.Registry.Special.ExpintE1
public import Mathri.Registry.Special.Expmx2
public import Mathri.Registry.Special.Exprel
public import Mathri.Registry.Special.Expx2
public import Mathri.Registry.Special.Fresnel
public import Mathri.Registry.Special.Gd
public import Mathri.Registry.Special.Gelu
public import Mathri.Registry.Special.Invgd
public import Mathri.Registry.Special.Lambertw0
public import Mathri.Registry.Special.Lambertwm1
public import Mathri.Registry.Special.LogNdtr
public import Mathri.Registry.Special.Logaddexp
public import Mathri.Registry.Special.Logcosh
public import Mathri.Registry.Special.Logistic
public import Mathri.Registry.Special.Ndtr
public import Mathri.Registry.Special.Ndtri
public import Mathri.Registry.Special.Npdf
public import Mathri.Registry.Special.Rgamma
public import Mathri.Registry.Special.Sec
public import Mathri.Registry.Special.Sech
public import Mathri.Registry.Special.Shi
public import Mathri.Registry.Special.Silu
public import Mathri.Registry.Special.Sinc
public import Mathri.Registry.Special.Sincpi
public import Mathri.Registry.Special.Sinhc
public import Mathri.Registry.Special.Softmax2
public import Mathri.Registry.Special.Trigamma
public import Mathri.Registry.Special.Xlog1py
public import Mathri.Registry.Special.Xlogy

@[expose] public section

namespace Mathri.Registry

/-- The registrations of the modules `Mathri.Registry.Special.<Func>`, which `MathriEmitSpecial.lean`
prints. -/
def special : Entries := .join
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
