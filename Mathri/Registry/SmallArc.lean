/-
Small arguments of asin, acos and acospi. In a vector with only a few ordinary inputs, use
the scalar fast path for those and the exact same arithmetic for small arguments.
-/
module

public import Mathri.Promise.Sparse64
public import Mathri.Atan.F64.AnyMode.NoFma.Pn.Inst
public import Mathri.Atan.F64.AnyMode.NoFma.ArcInst
public import Mathri.Atanpi.F64.AnyMode.NoFma.Pn.Inst
public import Mathri.Atanpi.F64.AnyMode.NoFma.Inst
public import Mathri.Atan.F64.P2.Inst
public import Mathri.Atan.F64.P10.Inst
public import Mathri.Atan.F64.P26.Inst

@[expose] public section

namespace Mathri.Registry.SmallArc

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atan.Geo Mathri.Atanpi
open Mathri.Atanpi.F64.AnyMode
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (quickShellF)
open Mathri.IR (Mode)

def acosShort (lanes : List Nat) : Sparse64 :=
  ⟨0x3c80000000000000#64, .addSub 0x3ff921fb54442d18#64 0x3c91a62633145c07#64, lanes⟩

def acospiShort (lanes : List Nat) : Sparse64 :=
  ⟨0x3c90000000000000#64, .sub 0x3fe0000000000000#64, lanes⟩

private theorem below (lo hi : BitVec 64) {x : Binary64} (hx : alt64Cond lo x)
    (h : lo.toNat ≤ hi.toNat) (f g : Binary64 → Binary64) :
    quickShellF lo hi f g x = g x := by
  unfold quickShellF
  apply ite_eq_right
  unfold alt64Cond at hx
  generalize (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) = t at *
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  omega

private theorem near (m : Mode) (x : Binary64) (hx : alt64Cond 0x3c90000000000000#64 x) :
    ancNear m x = (acospiShort []).expr.eval m x := by
  change (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c90000000000000#64).toNat at hx
  unfold ancNear
  rw [ite_eq_left hx]
  rfl

theorem acosEq (name : String) (m : Mode) (x : Binary64) (hx : alt64Cond 0x3c80000000000000#64 x) :
    (Atan.F64.AnyMode.NoFma.Pn.acosFn name).runM m x = (acosShort []).expr.eval m x := by
  rw [Atan.F64.AnyMode.NoFma.Pn.acosFn_runM, below wLoC wHiS hx (by decide)]
  unfold alt64Cond at hx
  rw [wLoC, ite_eq_left hx]
  rfl

theorem acospiEq (name : String) (m : Mode) (x : Binary64) (hx : alt64Cond 0x3c90000000000000#64 x) :
    (Atanpi.F64.AnyMode.NoFma.Pn.acospiFn name).runM m x = (acospiShort []).expr.eval m x := by
  have hh : alt64Cond Atanpi.F64.AnyMode.NoFma.Pn.wLoCP x :=
    Nat.lt_of_lt_of_le hx (by decide : (0x3c90000000000000#64).toNat ≤ Atanpi.F64.AnyMode.NoFma.Pn.wLoCP.toNat)
  rw [Atanpi.F64.AnyMode.NoFma.Pn.acospiFn_runM, below _ wHiS hh (by decide)]
  unfold alt64Cond at hh
  rw [ite_eq_left hh]
  exact near m x hx

theorem acosLoEq (name : String) (m : Mode) (x : Binary64) (hx : alt64Cond 0x3c80000000000000#64 x) :
    (Atan.F64.AnyMode.NoFma.Pn.acosLoFn name).runM m x = (acosShort []).expr.eval m x := by
  rw [Atan.F64.AnyMode.NoFma.Pn.acosLoFn_runM, below wLoC wHiS hx (by decide)]
  unfold alt64Cond at hx
  rw [wLoC, ite_eq_left hx]
  rfl

theorem acospiLoEq (name : String) (m : Mode) (x : Binary64) (hx : alt64Cond 0x3c90000000000000#64 x) :
    (Atanpi.F64.AnyMode.NoFma.Pn.acospiLoFn name).runM m x = (acospiShort []).expr.eval m x := by
  have hh : alt64Cond Atanpi.F64.AnyMode.NoFma.Pn.wLoCP x :=
    Nat.lt_of_lt_of_le hx (by decide : (0x3c90000000000000#64).toNat ≤ Atanpi.F64.AnyMode.NoFma.Pn.wLoCP.toNat)
  rw [Atanpi.F64.AnyMode.NoFma.Pn.acospiLoFn_runM, below _ wHiS hh (by decide)]
  unfold alt64Cond at hh
  rw [ite_eq_left hh]
  exact near m x hx

theorem acosCrEq (name : String) (m : Mode) (x : Binary64) (hx : alt64Cond 0x3c80000000000000#64 x) :
    (anfAcosCRFn name).runM m x = (acosShort []).expr.eval m x := by
  change (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c80000000000000#64).toNat at hx
  rw [anfAcosCRFn_runM, anfAcosCR, ite_eq_left hx]
  rfl

theorem acospiCrEq (name : String) (m : Mode) (x : Binary64) (hx : alt64Cond 0x3c90000000000000#64 x) :
    (ancCRFn name).runM m x = (acospiShort []).expr.eval m x := by
  have hh : alt64Cond 0x3ca0000000000000#64 x :=
    Nat.lt_of_lt_of_le hx (by decide : (0x3c90000000000000#64).toNat ≤ (0x3ca0000000000000#64).toNat)
  change (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ca0000000000000#64).toNat at hh
  rw [ancCRFn_runM, ancCR, ite_eq_left hh]
  exact near m x hx

def modes : List SparseMode64 := [
  ⟨Atan.F64.AnyMode.NoFma.Pn.acos_p0, acosShort [4, 8],
    ⟨rfl, by decide, acosEq "mathri_acos_p0_any_nf"⟩⟩,
  ⟨Atan.F64.AnyMode.NoFma.Pn.acos_p2, acosShort [4, 8],
    ⟨rfl, by decide, acosEq "mathri_acos_p2_any_nf"⟩⟩,
  ⟨Atanpi.F64.AnyMode.NoFma.Pn.acospi_p0, acospiShort [4, 8],
    ⟨rfl, by decide, acospiEq "mathri_acospi_p0_any_nf"⟩⟩,
  ⟨Atanpi.F64.AnyMode.NoFma.Pn.acospi_p3, acospiShort [4, 8],
    ⟨rfl, by decide, acospiEq "mathri_acospi_p3_any_nf"⟩⟩,
  ⟨Atan.F64.AnyMode.NoFma.Pn.acos_p26, acosShort [4, 8],
    ⟨rfl, by decide, acosLoEq "mathri_acos_p26_any_nf"⟩⟩,
  ⟨Atanpi.F64.AnyMode.NoFma.Pn.acospi_p27, acospiShort [4, 8],
    ⟨rfl, by decide, acospiLoEq "mathri_acospi_p27_any_nf"⟩⟩]

def dirs : List SparseDir64 := [
  ⟨Atan.F64.AnyMode.NoFma.ArcInst.acosDir, acosShort [2, 4, 8],
    ⟨rfl, by decide, acosCrEq "mathri_acos_cr_any_nf"⟩⟩,
  ⟨Atanpi.F64.AnyMode.NoFma.Inst.acospiDir, acospiShort [2, 4, 8],
    ⟨rfl, by decide, acospiCrEq "mathri_acospi_cr_any_nf"⟩⟩]

/-- When every lane is small, the FMA round-to-nearest entries need no floating-point
arithmetic and can return in the caller's mode. -/
theorem asinRnEq {name pname : String} {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w)
    (x : Binary64) (hx : alt64Cond 0x3e50000000000000#64 x) :
    (pnAsinIR name pname pB).eval (.cons x .nil) = x := by
  change (absW x).toNat < 0x3e50000000000000 at hx
  rw [pnAsinIR_eval hp, pnAsinF, pnAsinFG, asinGF, ite_eq_left (hx.trans (by decide)), ite_eq_left hx]

theorem acosRnEq {name pname : String} {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w)
    (x : Binary64) (hx : alt64Cond 0x3c80000000000000#64 x) :
    (pnAcosIR name pname pB).eval (.cons x .nil) = d64 wPI2h := by
  change (absW x).toNat < 0x3c80000000000000 at hx
  rw [pnAcosIR_eval hp, pnAcosF, pnAcosFG, acosGF, ite_eq_left (hx.trans (by decide)), ite_eq_left hx]

def smallRn : List SmallRn64 := [
  ⟨Atan.asin, Atan.ofAsin Atan.F64.P2.Inst.asin_p2, 0x3e50000000000000#64, none,
    asinRnEq (name := "asin_p2_tail") (pname := "asin_p2_poly") Atan.F64.P2.AsinPoly.peB_eval⟩,
  ⟨Atan.asin, Atan.ofAsin Atan.F64.P10.Inst.asin_p10, 0x3e50000000000000#64, none,
    asinRnEq (name := "asin_p10_tail") (pname := "asin_p10_poly") Atan.F64.P10.AsinPoly.peB_eval⟩,
  ⟨Atan.asin, Atan.ofAsin Atan.F64.P26.Inst.asin_p26, 0x3e50000000000000#64, none,
    asinRnEq (name := "asin_p26_tail") (pname := "asin_p26_poly") Atan.F64.P26.AsinPoly.peB_eval⟩,
  ⟨Atan.acos, Atan.ofAcos Atan.F64.P2.Inst.acos_p2, 0x3c80000000000000#64, some 0x3ff921fb54442d18#64,
    acosRnEq (name := "acos_p2_tail") (pname := "asin_p2_poly") Atan.F64.P2.AsinPoly.peB_eval⟩,
  ⟨Atan.acos, Atan.ofAcos Atan.F64.P10.Inst.acos_p10, 0x3c80000000000000#64, some 0x3ff921fb54442d18#64,
    acosRnEq (name := "acos_p10_tail") (pname := "asin_p10_poly") Atan.F64.P10.AsinPoly.peB_eval⟩,
  ⟨Atan.acos, Atan.ofAcos Atan.F64.P26.Inst.acos_p26, 0x3c80000000000000#64, some 0x3ff921fb54442d18#64,
    acosRnEq (name := "acos_p26_tail") (pname := "asin_p26_poly") Atan.F64.P26.AsinPoly.peB_eval⟩]

end Mathri.Registry.SmallArc
