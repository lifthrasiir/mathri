/-
The binary64 `asin_pN` and `acos_pN` without FMA outside round-to-nearest, by the programs on
`x·S(x²)` run in the caller's mode (`Mathri.AltMode64`): faithful for `p0`, `p2` and `p10` (`asin`) and
`p0` and `p2` (`acos`), within `2^18` (`asin_p18`, `asin_p26`) or `2^19` ulp (`acos_p19`, `acos_p26`)
for the loose tiers. They replace the entries of the same names of
`Mathri.Atan.F64.AnyMode.NoFma.ArcInst`.
-/
module

public import Mathri.Atan.F64.AnyMode.NoFma.Pn.Spec
public import Mathri.Atan.F64.AnyMode.NoFma.Pn.AsinCert
public import Mathri.Atan.F64.AnyMode.NoFma.Pn.AcosCert
public import Mathri.Atan.F64.AnyMode.NoFma.Pn.AsinLoCert
public import Mathri.Atan.F64.AnyMode.NoFma.Pn.AcosLoCert
public import Mathri.Atan.Promise
public import Mathri.Atan.F64.P0.GeoInst
public import Mathri.Atan.F64.P0.NoFma.GeoInst
public import Mathri.Atan.F64.P18.Gen
public import Mathri.Atan.F64.P19.Gen
public import Mathri.Atan.F64.P10.Inst
public import Mathri.Atan.F64.P18.NoFma.Gen
public import Mathri.Atan.F64.P19.NoFma.Gen
public import Mathri.Atan.F64.P2.Inst
public import Mathri.Atan.F64.P26.Inst
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Atan.F64.AnyMode.NoFma.Pn

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atan.Geo FloatLib.Floats
open Mathri.IR (Mode)

/-! ## The programs in the mode `m` -/

private theorem asin_shell (cs : List Col) (name : String) (m : Mode) (x : Binary64) :
    (shellTIR (wLoS + 1) wHiS cs asinOps (hlIR _ 20 0 fixDDIR) (v# 0) (anfAsinFn "mathri_asin_full_any_nf")
        "asin_full_any_nf" name).runM m x =
      Mathri.Exp2.quickShellF (wLoS + 1) wHiS
        (fun x => fixDD m ((kerM m cs asinOps x).getD 20 (SL.word 0)) ((kerM m cs asinOps x).getD 0 (SL.word 0)))
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          ((wLoS + 1)).toNat then x else anfAsinF m x) x := by
  rw [shellTIR_runM m (by decide)]
  congr 1
  · funext y
    obtain ⟨τ, h⟩ := kerNIR_hl (cs := cs) (os := asinOps) m 20 0 fixDDIR y
    rw [h, fixDDIR_evalM]
  · funext y
    rw [anfAsinFn_runM]
    simp only [Exp.evalM, Env.get]

theorem asinFn_runM (name : String) (m : Mode) (x : Binary64) :
    (asinFn name).runM m x =
      Mathri.Exp2.quickShellF (wLoS + 1) wHiS
        (fun x => fixDD m ((kerM m (cols8 P0.GeoAsinData.T P0.GeoAsinData.U) asinOps x).getD 20 (SL.word 0))
          ((kerM m (cols8 P0.GeoAsinData.T P0.GeoAsinData.U) asinOps x).getD 0 (SL.word 0)))
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          ((wLoS + 1)).toNat then x else anfAsinF m x) x :=
  asin_shell _ name m x

private theorem acos_shell (cs : List Col) (name : String) (m : Mode) (x : Binary64) :
    (shellTIR wLoC wHiS cs acosOps (hlIR _ 4 0 fixDDIR) acosTinyPnIR (anfAcosFn "mathri_acos_full_any_nf")
        "acos_full_any_nf" name).runM m x =
      Mathri.Exp2.quickShellF wLoC wHiS
        (fun x => fixDD m ((kerM m cs acosOps x).getD 4 (SL.word 0)) ((kerM m cs acosOps x).getD 0 (SL.word 0)))
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          (wLoC).toNat then d64 wPI2h else anfAcosF m x) x := by
  rw [shellTIR_runM m (by decide)]
  congr 1
  · funext y
    obtain ⟨τ, h⟩ := kerNIR_hl (cs := cs) (os := acosOps) m 4 0 fixDDIR y
    rw [h, fixDDIR_evalM]
  · funext y
    rw [anfAcosFn_runM]
    simp only [acosTinyPnIR, Exp.evalM]

theorem acosFn_runM (name : String) (m : Mode) (x : Binary64) :
    (acosFn name).runM m x =
      Mathri.Exp2.quickShellF wLoC wHiS
        (fun x => fixDD m ((kerM m (cols8 P0.GeoAsinData.T P0.GeoAsinData.U) acosOps x).getD 4 (SL.word 0))
          ((kerM m (cols8 P0.GeoAsinData.T P0.GeoAsinData.U) acosOps x).getD 0 (SL.word 0)))
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          (wLoC).toNat then d64 wPI2h else anfAcosF m x) x :=
  acos_shell _ name m x

private theorem asinLo_shell (cs : List Col) (name : String) (m : Mode) (x : Binary64) :
    (shellTIR wLoS wHiS cs ops4n (SL.varIR _ 0) (v# 0) (anfAsinFn "mathri_asin_full_any_nf")
        "asin_full_any_nf" name).runM m x =
      Mathri.Exp2.quickShellF wLoS wHiS (fun x => (kerM m cs ops4n x).getD 0 (SL.word 0))
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoS.toNat then x else anfAsinF m x) x := by
  rw [shellTIR_runM m (by decide)]
  simp only [kerNIR_var]
  congr 1
  funext y
  rw [anfAsinFn_runM]
  simp only [Exp.evalM, Env.get]

theorem asinLoFn_runM (name : String) (m : Mode) (x : Binary64) :
    (asinLoFn name).runM m x =
      Mathri.Exp2.quickShellF wLoS wHiS
        (fun x => (kerM m (cols4 P18.GeoAsinData.T P18.GeoAsinData.U) ops4n x).getD 0 (SL.word 0))
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoS.toNat then x else anfAsinF m x) x :=
  asinLo_shell _ name m x

private theorem acosLo_shell (cs : List Col) (name : String) (m : Mode) (x : Binary64) :
    (shellTIR wLoC wHiS cs ops4nc (SL.varIR _ 0) acosTinyPnIR (anfAcosFn "mathri_acos_full_any_nf")
        "acos_full_any_nf" name).runM m x =
      Mathri.Exp2.quickShellF wLoC wHiS (fun x => (kerM m cs ops4nc x).getD 0 (SL.word 0))
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoC.toNat then d64 wPI2h else anfAcosF m x) x := by
  rw [shellTIR_runM m (by decide)]
  simp only [kerNIR_var]
  congr 1
  funext y
  rw [anfAcosFn_runM]
  simp only [acosTinyPnIR, Exp.evalM]

theorem acosLoFn_runM (name : String) (m : Mode) (x : Binary64) :
    (acosLoFn name).runM m x =
      Mathri.Exp2.quickShellF wLoC wHiS
        (fun x => (kerM m (cols4 P18.GeoAsinData.T P18.GeoAsinData.U) ops4nc x).getD 0 (SL.word 0))
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoC.toNat then d64 wPI2h else anfAcosF m x) x :=
  acosLo_shell _ name m x

/-! ## The entries -/

theorem asin_weaken {m : Mode} {p : ℤ} (hp : 0 ≤ p) {g x : Binary64} (h : AsinGood m 0 g x) :
    AsinGood m p g x :=
  h.imp_right fun ⟨a, b, c⟩ => ⟨a, near_weaken ⟨b.1, b.2.trans_eq (by rw [zpow_zero, one_mul])⟩ hp, c⟩

theorem acos_weaken {m : Mode} {p : ℤ} (hp : 0 ≤ p) {g x : Binary64} (h : AcosGood m 0 g x) :
    AcosGood m p g x :=
  h.imp_right fun ⟨a, b⟩ => ⟨a, near_weaken ⟨b.1, b.2.trans_eq (by rw [zpow_zero, one_mul])⟩ hp⟩

/-- `c` with `asinFn`, printed as `name`, outside round-to-nearest. -/
def asinAlt (c : CertifiedAsin) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨asin, fun g => fun | .cr => AsinSpec64CR g | .p n => AsinSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAsin c, asinFn name, wAnfInf,
    fun m hm => asin_alt (g := asinFn name) hp c.sound (fun m hd x fx =>
      asin_weaken hp (asin_good hd (cs := cols8 P0.GeoAsinData.T P0.GeoAsinData.U) rfl AsinCert.ok fx
        (asinFn_runM name m x))) m hm, thm⟩

def asin_p0 : AltMode64 :=
  asinAlt F64.P0.NoFma.GeoInst.asin_p0 (by decide) "mathri_asin_p0_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.Pn.asin_p0"

def asin_p2 : AltMode64 :=
  asinAlt F64.P2.Inst.asin_p2NoFma (by decide) "mathri_asin_p2_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.Pn.asin_p2"

def asin_p10 : AltMode64 :=
  asinAlt F64.P10.Inst.asin_p10NoFma (by decide) "mathri_asin_p10_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.Pn.asin_p10"

/-- `c` with `asinLoFn`, for a tier of at least `2^18` ulp. -/
def asinLoAlt (c : CertifiedAsin) (hp : 18 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨asin, fun g => fun | .cr => AsinSpec64CR g | .p n => AsinSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAsin c, asinLoFn name, wAnfInf,
    fun m hm => asin_alt (g := asinLoFn name) (le_trans (by norm_num) hp) c.sound (fun m _ x fx =>
      asinLo_good (cs := cols4 P18.GeoAsinData.T P18.GeoAsinData.U) rfl AsinLoCert.ok hp fx
        (asinLoFn_runM name m x)) m hm, thm⟩

def asin_p18 : AltMode64 :=
  asinLoAlt F64.P18.NoFma.Gen.certified (by decide) "mathri_asin_p18_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.Pn.asin_p18"

def asin_p26 : AltMode64 :=
  asinLoAlt F64.P26.Inst.asin_p26NoFma (by decide) "mathri_asin_p26_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.Pn.asin_p26"

/-- `c` with `acosFn`, printed as `name`, outside round-to-nearest. -/
def acosAlt (c : CertifiedAcos) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨acos, fun g => fun | .cr => AcosSpec64CR g | .p n => AcosSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAcos c, acosFn name, wAnfInf,
    fun m hm => acos_alt (g := acosFn name) hp c.sound (fun m hd x fx =>
      acos_weaken hp (acos_good hd (cs := cols8 P0.GeoAsinData.T P0.GeoAsinData.U) rfl AcosCert.ok fx
        (acosFn_runM name m x))) m hm, thm⟩

def acos_p0 : AltMode64 :=
  acosAlt F64.P0.NoFma.GeoInst.acos_p0 (by decide) "mathri_acos_p0_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.Pn.acos_p0"

def acos_p2 : AltMode64 :=
  acosAlt F64.P2.Inst.acos_p2NoFma (by decide) "mathri_acos_p2_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.Pn.acos_p2"

/-- `c` with `acosLoFn`, for a tier of at least `2^19` ulp. -/
def acosLoAlt (c : CertifiedAcos) (hp : 19 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨acos, fun g => fun | .cr => AcosSpec64CR g | .p n => AcosSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAcos c, acosLoFn name, wAnfInf,
    fun m hm => acos_alt (g := acosLoFn name) (le_trans (by norm_num) hp) c.sound (fun m _ x fx =>
      acosLo_good (cs := cols4 P18.GeoAsinData.T P18.GeoAsinData.U) rfl AcosLoCert.ok hp fx
        (acosLoFn_runM name m x)) m hm, thm⟩

def acos_p19 : AltMode64 :=
  acosLoAlt F64.P19.NoFma.Gen.certified (by decide) "mathri_acos_p19_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.Pn.acos_p19"

def acos_p26 : AltMode64 :=
  acosLoAlt F64.P26.Inst.acos_p26NoFma (by decide) "mathri_acos_p26_any_nf"
    "Mathri.Atan.F64.AnyMode.NoFma.Pn.acos_p26"

/-! The same programs for the entries with FMA (`Mathri.Registry.altModes64On`, `altModes64`). -/

def asin_p0Fma : AltMode64 :=
  asinAlt F64.P0.GeoInst.asin_p0 (by decide) "mathri_asin_p0_any"
    "Mathri.Atan.F64.AnyMode.NoFma.Pn.asin_p0Fma"

def asin_p18Fma : AltMode64 :=
  asinLoAlt F64.P18.Gen.certified (by decide) "mathri_asin_p18_any"
    "Mathri.Atan.F64.AnyMode.NoFma.Pn.asin_p18Fma"

def acos_p0Fma : AltMode64 :=
  acosAlt F64.P0.GeoInst.acos_p0 (by decide) "mathri_acos_p0_any"
    "Mathri.Atan.F64.AnyMode.NoFma.Pn.acos_p0Fma"

def acos_p19Fma : AltMode64 :=
  acosLoAlt F64.P19.Gen.certified (by decide) "mathri_acos_p19_any"
    "Mathri.Atan.F64.AnyMode.NoFma.Pn.acos_p19Fma"

end Mathri.Atan.F64.AnyMode.NoFma.Pn
