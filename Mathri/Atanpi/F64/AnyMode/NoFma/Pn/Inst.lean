/-
The binary64 `asinpi_pN` and `acospi_pN` without FMA outside round-to-nearest, by the programs on
`x·S(x²)` run in the caller's mode (`Mathri.AltMode64`): faithful for `p0` and `p3`, within `2^20` ulp
for `p27`. They replace the entries of the same names of `Mathri.Atanpi.F64.AnyMode.NoFma.Inst`.
-/
module

public import Mathri.Atanpi.F64.AnyMode.NoFma.Pn.Spec
public import Mathri.Atan.F64.AnyMode.NoFma.Pn.Inst
public import Mathri.Atanpi.Promise
public import Mathri.Atanpi.F64.P0.NoFma
public import Mathri.Atanpi.F64.P0.AsinArcGen
public import Mathri.Atanpi.F64.P2.AsinGen
public import Mathri.Atanpi.F64.P26.AsinGen
public import Mathri.Atanpi.F64.P3.AsinGen
public import Mathri.Atanpi.F64.P3.AcosGen
public import Mathri.Atanpi.F64.P27.AsinGen
public import Mathri.Atanpi.F64.P27.AcosGen
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.NoFma.Pn

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atan.Geo Mathri.Atanpi Mathri.Atanpi.F64.AnyMode
  Mathri.Atan.F64.AnyMode.NoFma.Pn FloatLib.Floats
open Mathri.IR (Mode)
open Mathri.Exp2 (quickShellF)

/-! ## The programs in the mode `m` -/

private theorem asinpi_shell (cs : List Col) (name : String) (m : Mode) (x : Binary64) :
    (shellIR wLoP wHiS cs asinOps (hlIR _ 20 0 ivFixIR) tinyIR (ansFn "mathri_asinpi_full_any_nf")
        "asinpi_full_any_nf" name).runM m x =
      quickShellF wLoP wHiS
        (fun x => fixDD m
          (ivMulN m ((kerM m cs asinOps x).getD 20 (SL.word 0)) ((kerM m cs asinOps x).getD 0 (SL.word 0))).1
          (ivMulN m ((kerM m cs asinOps x).getD 20 (SL.word 0)) ((kerM m cs asinOps x).getD 0 (SL.word 0))).2)
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoP.toNat then tinyIR.evalM m pool (.cons x .nil) else ansF m x) x := by
  rw [shellIR_runM]
  congr 1
  · funext y
    obtain ⟨τ, h⟩ := kerNIR_hl (cs := cs) (os := asinOps) m 20 0 ivFixIR y
    rw [h, ivFixIR_evalM]
  · funext y
    rw [ansFn_runM]

theorem asinpiFn_runM (name : String) (m : Mode) (x : Binary64) :
    (asinpiFn name).runM m x =
      quickShellF wLoP wHiS
        (fun x => fixDD m
          (ivMulN m ((kerM m (cols8 Mathri.Atan.F64.P0.GeoAsinData.T Mathri.Atan.F64.P0.GeoAsinData.U) asinOps x).getD 20 (SL.word 0)) ((kerM m (cols8 Mathri.Atan.F64.P0.GeoAsinData.T Mathri.Atan.F64.P0.GeoAsinData.U) asinOps x).getD 0 (SL.word 0))).1
          (ivMulN m ((kerM m (cols8 Mathri.Atan.F64.P0.GeoAsinData.T Mathri.Atan.F64.P0.GeoAsinData.U) asinOps x).getD 20 (SL.word 0)) ((kerM m (cols8 Mathri.Atan.F64.P0.GeoAsinData.T Mathri.Atan.F64.P0.GeoAsinData.U) asinOps x).getD 0 (SL.word 0))).2)
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoP.toNat then tinyIR.evalM m pool (.cons x .nil) else ansF m x) x :=
  asinpi_shell _ name m x

private theorem acospi_shell (cs : List Col) (name : String) (m : Mode) (x : Binary64) :
    (shellIR wLoCP wHiS cs acosOps (hlIR _ 4 0 ivFixIR) ancNearIR (ancFn "mathri_acospi_full_any_nf")
        "acospi_full_any_nf" name).runM m x =
      quickShellF wLoCP wHiS
        (fun x => fixDD m
          (ivMulN m ((kerM m cs acosOps x).getD 4 (SL.word 0)) ((kerM m cs acosOps x).getD 0 (SL.word 0))).1
          (ivMulN m ((kerM m cs acosOps x).getD 4 (SL.word 0)) ((kerM m cs acosOps x).getD 0 (SL.word 0))).2)
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoCP.toNat then ancNear m x else ancF m x) x := by
  rw [shellIR_runM]
  congr 1
  · funext y
    obtain ⟨τ, h⟩ := kerNIR_hl (cs := cs) (os := acosOps) m 4 0 ivFixIR y
    rw [h, ivFixIR_evalM]
  · funext y
    rw [ancFn_runM]
    simp only [ancNearIR_evalM]

theorem acospiFn_runM (name : String) (m : Mode) (x : Binary64) :
    (acospiFn name).runM m x =
      quickShellF wLoCP wHiS
        (fun x => fixDD m
          (ivMulN m ((kerM m (cols8 Mathri.Atan.F64.P0.GeoAsinData.T Mathri.Atan.F64.P0.GeoAsinData.U) acosOps x).getD 4 (SL.word 0)) ((kerM m (cols8 Mathri.Atan.F64.P0.GeoAsinData.T Mathri.Atan.F64.P0.GeoAsinData.U) acosOps x).getD 0 (SL.word 0))).1
          (ivMulN m ((kerM m (cols8 Mathri.Atan.F64.P0.GeoAsinData.T Mathri.Atan.F64.P0.GeoAsinData.U) acosOps x).getD 4 (SL.word 0)) ((kerM m (cols8 Mathri.Atan.F64.P0.GeoAsinData.T Mathri.Atan.F64.P0.GeoAsinData.U) acosOps x).getD 0 (SL.word 0))).2)
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoCP.toNat then ancNear m x else ancF m x) x :=
  acospi_shell _ name m x

private theorem asinpiLo_shell (cs : List Col) (name : String) (m : Mode) (x : Binary64) :
    (shellIR wLoP wHiS cs ops4n (mulIvIR _) tinyLoIR (ansFn "mathri_asinpi_full_any_nf")
        "asinpi_full_any_nf" name).runM m x =
      quickShellF wLoP wHiS
        (fun x => ExecFloat.Binary.mul ((kerM m cs ops4n x).getD 0 (SL.word 0))
          (ExecFloat.Binary.ofNatBits wIvH) m)
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoP.toNat then tinyLoIR.evalM m pool (.cons x .nil) else ansF m x) x := by
  rw [shellIR_runM]
  congr 1
  · funext y
    rw [kerNIR_mulIv]
  · funext y
    rw [ansFn_runM]

theorem asinpiLoFn_runM (name : String) (m : Mode) (x : Binary64) :
    (asinpiLoFn name).runM m x =
      quickShellF wLoP wHiS
        (fun x => ExecFloat.Binary.mul ((kerM m (cols4 Mathri.Atan.F64.P18.GeoAsinData.T Mathri.Atan.F64.P18.GeoAsinData.U) ops4n x).getD 0 (SL.word 0))
          (ExecFloat.Binary.ofNatBits wIvH) m)
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoP.toNat then tinyLoIR.evalM m pool (.cons x .nil) else ansF m x) x :=
  asinpiLo_shell _ name m x

private theorem acospiLo_shell (cs : List Col) (name : String) (m : Mode) (x : Binary64) :
    (shellIR wLoCP wHiS cs ops4nc (mulIvIR _) ancNearIR (ancFn "mathri_acospi_full_any_nf")
        "acospi_full_any_nf" name).runM m x =
      quickShellF wLoCP wHiS
        (fun x => ExecFloat.Binary.mul ((kerM m cs ops4nc x).getD 0 (SL.word 0))
          (ExecFloat.Binary.ofNatBits wIvH) m)
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoCP.toNat then ancNear m x else ancF m x) x := by
  rw [shellIR_runM]
  congr 1
  · funext y
    rw [kerNIR_mulIv]
  · funext y
    rw [ancFn_runM]
    simp only [ancNearIR_evalM]

theorem acospiLoFn_runM (name : String) (m : Mode) (x : Binary64) :
    (acospiLoFn name).runM m x =
      quickShellF wLoCP wHiS
        (fun x => ExecFloat.Binary.mul ((kerM m (cols4 Mathri.Atan.F64.P18.GeoAsinData.T Mathri.Atan.F64.P18.GeoAsinData.U) ops4nc x).getD 0 (SL.word 0))
          (ExecFloat.Binary.ofNatBits wIvH) m)
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoCP.toNat then ancNear m x else ancF m x) x :=
  acospiLo_shell _ name m x

/-! ## The entries -/

theorem asinpi_weaken {m : Mode} {p : ℤ} (hp : 0 ≤ p) {g x : Binary64} (h : AsinpiGood m 0 g x) :
    AsinpiGood m p g x :=
  h.imp_right fun ⟨a, b, c⟩ => ⟨a, near_weaken ⟨b.1, b.2.trans_eq (by rw [zpow_zero, one_mul])⟩ hp, c⟩

theorem acospi_weaken {m : Mode} {p : ℤ} (hp : 0 ≤ p) {g x : Binary64} (h : AcospiGood m 0 g x) :
    AcospiGood m p g x :=
  h.imp_right fun ⟨a, b⟩ => ⟨a, near_weaken ⟨b.1, b.2.trans_eq (by rw [zpow_zero, one_mul])⟩ hp⟩

/-- `c` with `asinpiFn`, printed as `name`, outside round-to-nearest. -/
def asinpiAlt (c : CertifiedAsinpi) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨asinpi, fun g => fun | .cr => AsinpiSpec64CR g | .p n => AsinpiSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAsinpi c, asinpiFn name, wAnfInf,
    fun m hm => asinpi_alt (g := asinpiFn name) hp c.sound (fun m hd x fx =>
      asinpi_weaken hp (asinpi_good hd (cs := (cols8 Mathri.Atan.F64.P0.GeoAsinData.T Mathri.Atan.F64.P0.GeoAsinData.U)) rfl
        Mathri.Atan.F64.AnyMode.NoFma.Pn.AsinCert.ok fx (asinpiFn_runM name m x))) m hm, thm⟩

/-- `c` with `asinpiLoFn`, for a tier of at least `2^20` ulp. -/
def asinpiLoAlt (c : CertifiedAsinpi) (hp : 20 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨asinpi, fun g => fun | .cr => AsinpiSpec64CR g | .p n => AsinpiSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAsinpi c, asinpiLoFn name, wAnfInf,
    fun m hm => asinpi_alt (g := asinpiLoFn name) (le_trans (by norm_num) hp) c.sound (fun m _ x fx =>
      asinpiLo_good (cs := (cols4 Mathri.Atan.F64.P18.GeoAsinData.T Mathri.Atan.F64.P18.GeoAsinData.U)) rfl Mathri.Atan.F64.AnyMode.NoFma.Pn.AsinLoCert.ok hp fx
        (asinpiLoFn_runM name m x)) m hm, thm⟩

/-- `c` with `acospiFn`, printed as `name`, outside round-to-nearest. -/
def acospiAlt (c : CertifiedAcospi) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨acospi, fun g => fun | .cr => AcospiSpec64CR g | .p n => AcospiSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAcospi c, acospiFn name, wAnfInf,
    fun m hm => acospi_alt (g := acospiFn name) hp c.sound (fun m hd x fx =>
      acospi_weaken hp (acospi_good hd (cs := (cols8 Mathri.Atan.F64.P0.GeoAsinData.T Mathri.Atan.F64.P0.GeoAsinData.U)) rfl
        Mathri.Atan.F64.AnyMode.NoFma.Pn.AcosCert.ok fx (acospiFn_runM name m x))) m hm, thm⟩

/-- `c` with `acospiLoFn`, for a tier of at least `2^20` ulp. -/
def acospiLoAlt (c : CertifiedAcospi) (hp : 20 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨acospi, fun g => fun | .cr => AcospiSpec64CR g | .p n => AcospiSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAcospi c, acospiLoFn name, wAnfInf,
    fun m hm => acospi_alt (g := acospiLoFn name) (le_trans (by norm_num) hp) c.sound (fun m _ x fx =>
      acospiLo_good (cs := (cols4 Mathri.Atan.F64.P18.GeoAsinData.T Mathri.Atan.F64.P18.GeoAsinData.U)) rfl Mathri.Atan.F64.AnyMode.NoFma.Pn.AcosLoCert.ok hp fx
        (acospiLoFn_runM name m x)) m hm, thm⟩

def asinpi_p0 : AltMode64 :=
  asinpiAlt F64.P0.NoFma.asinpi_p0 (by decide) "mathri_asinpi_p0_any_nf"
    "Mathri.Atanpi.F64.AnyMode.NoFma.Pn.asinpi_p0"

def asinpi_p3 : AltMode64 :=
  asinpiAlt F64.P3.AsinGen.p3NoFma (by decide) "mathri_asinpi_p3_any_nf"
    "Mathri.Atanpi.F64.AnyMode.NoFma.Pn.asinpi_p3"

def asinpi_p27 : AltMode64 :=
  asinpiLoAlt F64.P27.AsinGen.p27NoFma (by decide) "mathri_asinpi_p27_any_nf"
    "Mathri.Atanpi.F64.AnyMode.NoFma.Pn.asinpi_p27"

def acospi_p0 : AltMode64 :=
  acospiAlt F64.P0.NoFma.acospi_p0 (by decide) "mathri_acospi_p0_any_nf"
    "Mathri.Atanpi.F64.AnyMode.NoFma.Pn.acospi_p0"

def acospi_p3 : AltMode64 :=
  acospiAlt F64.P3.AcosGen.p3NoFma (by decide) "mathri_acospi_p3_any_nf"
    "Mathri.Atanpi.F64.AnyMode.NoFma.Pn.acospi_p3"

def acospi_p27 : AltMode64 :=
  acospiLoAlt F64.P27.AcosGen.p27NoFma (by decide) "mathri_acospi_p27_any_nf"
    "Mathri.Atanpi.F64.AnyMode.NoFma.Pn.acospi_p27"

/-! The same programs for the entries with FMA (`Mathri.Registry.altModes64`). -/

def asinpi_p0Fma : AltMode64 :=
  asinpiAlt F64.P0.AsinArcGen.p0 (by decide) "mathri_asinpi_p0_any"
    "Mathri.Atanpi.F64.AnyMode.NoFma.Pn.asinpi_p0Fma"

def asinpi_p2Fma : AltMode64 :=
  asinpiAlt F64.P2.AsinGen.p2 (by decide) "mathri_asinpi_p2_any"
    "Mathri.Atanpi.F64.AnyMode.NoFma.Pn.asinpi_p2Fma"

def asinpi_p26Fma : AltMode64 :=
  asinpiAlt F64.P26.AsinGen.p26 (by decide) "mathri_asinpi_p26_any"
    "Mathri.Atanpi.F64.AnyMode.NoFma.Pn.asinpi_p26Fma"

end Mathri.Atanpi.F64.AnyMode.NoFma.Pn
