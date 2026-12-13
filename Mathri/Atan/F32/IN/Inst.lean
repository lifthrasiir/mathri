/-
`mathri_atanf_in`, `mathri_asinf_in` and `mathri_acosf_in`, the strict enclosures of `atan x`,
`asin x` and `acos x` under the strict axioms of `Mathri.Atan.F32.IN.TMD`
(`Mathri.Atan.atanInFn_spec`, `asinInFn_spec`, `acosInFn_spec`): the binary64 kernels of
`mathri_<f>_cr` (`Mathri.Atan.F32.Inst`) inside the interval shell of `Mathri.Sin.F32.IN.Fn`, with
the axioms' hard cases as exceptions.
-/
module

public import Mathri.Atan.F32.IN.Spec
public import Mathri.Atan.F32.Inst
import Mathri.IR.ExHashNodup

@[expose] public section

namespace Mathri.Atan.F32.IN.Inst

open FloatLib.Floats Mathri.Atan Mathri.F64 Mathri.Atan.F32.Data
open Mathri.F32 (absExF absInShell absTailF endsIs hardWords inHardOK signHard tinyAboveF
  tinyBelowF)
open Mathri.F32 (endsW exEnds exNone exWordF k46 m63)
open Mathri.F32 (ofW wordOf)

set_option maxRecDepth 100000

/-- The exceptions of a list of hard cases: the inputs with their lower ends, as words. -/
def exIn (hard : List (ℕ × ℕ × ℕ)) : List (BitVec 32 × BitVec 32) :=
  hard.map fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2.1)

/-! ## `atanf_in` -/

def atanEx : List (BitVec 32 × BitVec 32) := exIn Mathri.TMD.atanfInHard

theorem atan_hw : hardWords Mathri.TMD.atanfInHard = true := by decide +kernel

theorem atan_ex : atanEx.all (fun p => (Mathri.TMD.atanfInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

theorem atan_hard : inHardOK true (atanInF W atanEx) Mathri.TMD.atanfInHard = true := by
  float_decide [inHardOK, signHard, endsIs, atanInG, atanInfF, signedKerF, wordOf, absInShell,
    absTailF, absExF, m63, k46, exWordF, exEnds, exNone, endsW, tinyBelowF, F32.tailF,
    atanKerF, atKF, atTab, atPolyF, atRedF, ofW, extF, rndF, f64w, wSH, w64, wI64, wOne, wPI2, W,
    atanEx, exIn, Mathri.TMD.atanfInHard]

/-- The hash of the exceptions (`tools/exhash.py --list atanfInHard`). -/
def atanH : Mathri.IR.ExHash := ⟨0x7f62fc73#32, 5⟩

private theorem atanH_ok : atanH.use atanEx = true :=
  Mathri.IR.ExHash.use_of_nodup (by decide +kernel) (by decide +kernel)

/-- The enclosure of `atan x`. -/
def atanf_in : CertifiedAtanfIn where
  fn := atanInFn W atanEx "mathri_atanf_in" atanH
  theorem_ := "Mathri.Atan.F32.IN.Inst.atanf_in"
  sound := atanInFn_spec inst atanEx _ atan_hw atan_ex Mathri.TMD.atanf_in_tmd atan_hard

/-! ## `asinf_in` -/

def asinEx : List (BitVec 32 × BitVec 32) := exIn Mathri.TMD.asinfInHard

theorem asin_hw : hardWords Mathri.TMD.asinfInHard = true := by decide +kernel

theorem asin_ex : asinEx.all (fun p => (Mathri.TMD.asinfInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

theorem asin_hard : inHardOK true (asinInF W asinEx) Mathri.TMD.asinfInHard = true := by
  float_decide [inHardOK, signHard, endsIs, asinInG, signedKerF, wordOf, absInShell,
    absTailF, absExF, m63, k46, exWordF, exEnds, exNone, endsW, tinyAboveF, F32.tailF,
    asinKerF, atCoF, atKF, atTab, atPolyF, atRedF, ofW, extF, rndF, f64w, wSH, w64, wI64, wOne,
    wPI2, W, asinEx, exIn, Mathri.TMD.asinfInHard]

/-- The enclosure of `asin x`. -/
def asinf_in : CertifiedAsinfIn where
  fn := asinInFn W asinEx "mathri_asinf_in"
  theorem_ := "Mathri.Atan.F32.IN.Inst.asinf_in"
  sound := asinInFn_spec inst asinEx _ asin_hw asin_ex Mathri.TMD.asinf_in_tmd asin_hard

/-! ## `acosf_in` -/

def acosEx : List (BitVec 32 × BitVec 32) := exIn Mathri.TMD.acosfInHard

theorem acos_ex : acosEx.all (fun p => (Mathri.TMD.acosfInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

theorem acos_hard : acosInHardOK (acosInF W acosEx) Mathri.TMD.acosfInHard = true := by
  float_decide [acosInHardOK, endsIs, acosInG, wordOf, absTailF, absExF, m63, k46, exWordF,
    exEnds, exNone, endsW, F32.tailF, acosKerF, atCoF, atKF, atTab, atPolyF, atRedF, ofW,
    extF, rndF, f64w, wSH, w64, wI64, wOne, wPI2, wPI, W, acosEx, exIn, Mathri.TMD.acosfInHard]

/-- The hash of the exceptions (`tools/exhash.py --list acosfInHard`). -/
def acosH : Mathri.IR.ExHash := ⟨0x51c782d3#32, 5⟩

private theorem acosH_ok : acosH.use acosEx = true :=
  Mathri.IR.ExHash.use_of_nodup (by decide +kernel) (by decide +kernel)

/-- The enclosure of `acos x`. -/
def acosf_in : CertifiedAcosfIn where
  fn := acosInFn W acosEx "mathri_acosf_in" acosH
  theorem_ := "Mathri.Atan.F32.IN.Inst.acosf_in"
  sound := acosInFn_spec inst acosEx _ acos_ex Mathri.TMD.acosf_in_tmd acos_hard

end Mathri.Atan.F32.IN.Inst
