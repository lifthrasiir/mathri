/-
The checks of `mathri_tgammaf_cr`'s cells outside round-to-nearest (`Mathri.Tgamma.TgDirOK`), on the rows
of `Mathri.Tgamma.F32.CR.Estrin.Data`; those of the polynomials are in `Mathri.Tgamma.F32.CR.Estrin.Cert`.
-/
module

public import Mathri.Tgamma.F32.CR.Estrin.DirSpec
public import Mathri.Tgamma.F32.CR.Estrin.DirX
public import Mathri.Tgamma.F32.CR.Estrin.DirCert.NearestAway
public import Mathri.Tgamma.F32.CR.Estrin.DirCert.TowardZero
public import Mathri.Tgamma.F32.CR.Estrin.DirCert.Up
public import Mathri.Tgamma.F32.CR.Estrin.DirCert.Down
public import Mathri.Tgamma.F32.CR.Estrin.DirCert.Away
public import Mathri.Tgamma.F32.CR.Estrin.Data
public import Mathri.Tgamma.F32.CR.Estrin.G
public import Mathri.Tgamma.F32.CR.GenFma

@[expose] public section

namespace Mathri.Tgamma.F32.CR.Estrin.DirGen

open Mathri.Tgamma

set_option maxRecDepth 100000 in
theorem cellsM : ∀ i < 44, gcellMOK G.lit (row16 Data.T 14 (BitVec.ofNat 32 i)) i = true := by
  decide +kernel

/-- The inputs the axiom lists give what the program of every mode gives, in each mode. -/
theorem same : ∀ m, m ≠ .nearest → (Mathri.TMD.tgammafCellNear.all fun p =>
    tgdSameOK Data.T X GenFma.fn p.1 m) = true
  | .nearest, h => absurd rfl h
  | .nearestAway, _ => DirCert.nearestAway
  | .towardZero, _ => DirCert.towardZero
  | .up, _ => DirCert.up
  | .down, _ => DirCert.down
  | .away, _ => DirCert.away

end Mathri.Tgamma.F32.CR.Estrin.DirGen
