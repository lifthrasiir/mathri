/-
The binary64 `sinpi` and `cospi` with FMA outside round-to-nearest, in the caller's mode on every finite `x`: each
`mathri_<func>_pN` runs a program of `Mathri.Pi.F64.AnyMode.RowFn` (`Mathri.AltMode64`), `p0` the faithful one and
the others the one within `2^2` ulps, and `mathri_<func>_cr` first tries one of `Mathri.Pi.F64.AnyMode.RowCr`
(`Mathri.AltDir64`).
-/
module

public import Mathri.Pi.F64.AnyMode.RowProm
public import Mathri.Pi.F64.AnyMode.RowCr
public import Mathri.Pi.F64.AnyMode.RowFix
public import Mathri.Pi.F64.RowsData
public import Mathri.Pi.F64.RowInst
public import Mathri.Pi.F64.RowLowInst
public import Mathri.Pi.F64.P2.Inst
public import Mathri.Pi.F64.P3.Inst
public import Mathri.Pi.F64.P26.Inst
public import Mathri.Pi.Promise
public import Mathri.Promise.AltDir64
import Mathri.Sin.F64.CR.FastTable

@[expose] public section

namespace Mathri.Pi.F64.AnyMode.RowInst

open Mathri.IR Mathri.Pi Mathri.Sin Mathri.Sin.F64.TableData Mathri.Pi.F64.RowsData Mathri.F64

/-- `sinpi` or `cospi` within `2^2` ulps, printed as `name`. -/
def sumFn : Bool → String → Fn1D
  | false => sinpiRowFn W rowSumIR rowTinyIR
  | true => cospiRowFn W rowSumIR (.f64 wAnOne)

/-- `sinpi` or `cospi` within an ulp. -/
def fixFn : Bool → String → Fn1D
  | false => sinpiRowFn W fixDDIR sinFixEndsIR
  | true => cospiRowFn W fixDDIR (.f64 wAnOne)

private theorem sum_spec (cos : Bool) {w : PiFn} (hw : w = ppFnOf cos) {f : Fn1D} {p : ℤ} (hp : 2 ≤ p)
    (hf : PiSpec64 w f.run (some p)) (name : String) (m : Mode) (hm : m.InC) :
    PiSpec64 w (f.runAlt64 (sumFn cos name) wAnInf m) (some p) := by
  subst hw
  cases cos
  · exact sinpiRowSum_alt64 hp hf T_ok d1TabCR_ok rows_ok name m hm
  · exact cospiRowSum_alt64 hp hf T_ok d1TabCR_ok rows_ok name m hm

private theorem fix_spec (cos : Bool) {w : PiFn} (hw : w = ppFnOf cos) {f : Fn1D} (hf : PiSpec64 w f.run (some 0))
    (name : String) (m : Mode) (hm : m.InC) : PiSpec64 w (f.runAlt64 (fixFn cos name) wAnInf m) (some 0) := by
  subst hw
  cases cos
  · exact sinpiRowFix_alt64 hf T_ok d1TabCR_ok rows_ok name m hm
  · exact cospiRowFix_alt64 hf T_ok d1TabCR_ok rows_ok name m hm

/-- `c`, of accuracy `2^n` ulp, `n ≥ 2`, with `sumFn` outside round-to-nearest. -/
def alt (cos : Bool) (c : CertifiedPi64) (n : ℕ) (hc : c.which = ppFnOf cos) (h : c.p = some (n : ℤ)) (hn : 2 ≤ n)
    (name thm : String) : AltMode64 :=
  ⟨pi64 c.which, fun g a => PiSpec64 c.which g a.opt, fun _ _ => Iff.rfl, ofPi64 c, sumFn cos name, wAnInf,
    fun m hm => by
      have hs := c.sound
      rw [h] at hs
      change PiSpec64 c.which _ (Acc.ofOpt c.p).opt
      rw [Acc.opt_ofOpt, h]
      exact sum_spec cos hc (by exact_mod_cast hn) hs name m hm,
    thm⟩

/-- The same for `p0`, with `fixFn`. -/
def alt0 (cos : Bool) (c : CertifiedPi64) (hc : c.which = ppFnOf cos) (h : c.p = some 0) (name thm : String) : AltMode64 :=
  ⟨pi64 c.which, fun g a => PiSpec64 c.which g a.opt, fun _ _ => Iff.rfl, ofPi64 c, fixFn cos name, wAnInf,
    fun m hm => by
      have hs := c.sound
      rw [h] at hs
      change PiSpec64 c.which _ (Acc.ofOpt c.p).opt
      rw [Acc.opt_ofOpt, h]
      exact fix_spec cos hc hs name m hm,
    thm⟩

def sinpi_p0 : AltMode64 := alt0 false Pi.F64.RowInst.sinpi_p0 rfl rfl "mathri_sinpi_p0_any"
  "Mathri.Pi.F64.AnyMode.RowInst.sinpi_p0"
def sinpi_p2Row : AltMode64 := alt false RowLowInst.sinpi_p2 2 rfl rfl (by decide) "mathri_sinpi_p2_row_any"
  "Mathri.Pi.F64.AnyMode.RowInst.sinpi_p2Row"
def sinpi_p7Row : AltMode64 := alt false RowLowInst.sinpi_p7 7 rfl rfl (by decide) "mathri_sinpi_p7_row_any"
  "Mathri.Pi.F64.AnyMode.RowInst.sinpi_p7Row"
def sinpi_p25Row : AltMode64 := alt false RowLowInst.sinpi_p25 25 rfl rfl (by decide) "mathri_sinpi_p25_row_any"
  "Mathri.Pi.F64.AnyMode.RowInst.sinpi_p25Row"
def sinpi_p2 : AltMode64 := alt false P2.Inst.sinpi_p2 2 rfl rfl (by decide) "mathri_sinpi_p2_any"
  "Mathri.Pi.F64.AnyMode.RowInst.sinpi_p2"
def sinpi_p3 : AltMode64 := alt false P3.Inst.sinpi_p3 3 rfl rfl (by decide) "mathri_sinpi_p3_any"
  "Mathri.Pi.F64.AnyMode.RowInst.sinpi_p3"
def sinpi_p26 : AltMode64 := alt false P26.Inst.sinpi_p26 26 rfl rfl (by decide) "mathri_sinpi_p26_any"
  "Mathri.Pi.F64.AnyMode.RowInst.sinpi_p26"

def cospi_p0 : AltMode64 := alt0 true Pi.F64.RowInst.cospi_p0 rfl rfl "mathri_cospi_p0_any"
  "Mathri.Pi.F64.AnyMode.RowInst.cospi_p0"
def cospi_p2Row : AltMode64 := alt true RowLowInst.cospi_p2 2 rfl rfl (by decide) "mathri_cospi_p2_row_any"
  "Mathri.Pi.F64.AnyMode.RowInst.cospi_p2Row"
def cospi_p7Row : AltMode64 := alt true RowLowInst.cospi_p7 7 rfl rfl (by decide) "mathri_cospi_p7_row_any"
  "Mathri.Pi.F64.AnyMode.RowInst.cospi_p7Row"
def cospi_p25Row : AltMode64 := alt true RowLowInst.cospi_p25 25 rfl rfl (by decide) "mathri_cospi_p25_row_any"
  "Mathri.Pi.F64.AnyMode.RowInst.cospi_p25Row"
def cospi_p2 : AltMode64 := alt true P2.Inst.cospi_p2 2 rfl rfl (by decide) "mathri_cospi_p2_any"
  "Mathri.Pi.F64.AnyMode.RowInst.cospi_p2"
def cospi_p3 : AltMode64 := alt true P3.Inst.cospi_p3 3 rfl rfl (by decide) "mathri_cospi_p3_any"
  "Mathri.Pi.F64.AnyMode.RowInst.cospi_p3"
def cospi_p26 : AltMode64 := alt true P26.Inst.cospi_p26 26 rfl rfl (by decide) "mathri_cospi_p26_any"
  "Mathri.Pi.F64.AnyMode.RowInst.cospi_p26"

/-- `mathri_sinpi_cr` in the directed modes on `2^-1022 ≤ |x| < 2^1024`. -/
def sinpiDir : AltDir64 where
  func := "sinpi"
  F := .mk fun x => Real.sin (Real.pi * x)
  alt := sinCrRowFn W "mathri_sinpi_cr_any"
  lo := wPiNfLo
  bound := wAnInf
  special := sinpiSpecial
  anyMode := fun m _ x hx hl _ => by
    rw [Erased.out_mk]
    exact (sinCrRow_spec T_ok d1TabCR_ok rows_ok m hx hl _).imp_right AltDirOK.of
  theorem_ := "Mathri.Pi.F64.AnyMode.RowInst.sinpiDir"

/-- `mathri_cospi_cr` in the directed modes on every finite `x`. -/
def cospiDir : AltDir64 where
  func := "cospi"
  F := .mk fun x => Real.cos (Real.pi * x)
  alt := cosCrRowFn W "mathri_cospi_cr_any"
  lo := 0#64
  bound := wAnInf
  anyMode := fun m hm x hx _ _ => by
    rw [Erased.out_mk]
    exact cosCrRow_spec T_ok d1TabCR_ok rows_ok hm hx _
  theorem_ := "Mathri.Pi.F64.AnyMode.RowInst.cospiDir"

end Mathri.Pi.F64.AnyMode.RowInst
