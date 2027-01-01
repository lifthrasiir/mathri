/-
The binary64 `asinpi` and `acospi` outside round-to-nearest, in the caller's mode, for `|x| < 1`:
the work versions with FMA run `atsFn` and `atcFn` (`Mathri.AltMode64`), and `_cr` first tries
`atsCRFn` (from `2^-1019` on) and `atcCRFn` (`Mathri.AltDir64`).
-/
module

public import Mathri.Atanpi.F64.AnyMode.ArcFn
public import Mathri.Atanpi.Promise
public import Mathri.Atanpi.F64.P3.AsinGen
public import Mathri.Atanpi.F64.P3.AcosGen
public import Mathri.Atanpi.F64.P27.AsinGen
public import Mathri.Atanpi.F64.P27.AcosGen
public import Mathri.Promise.AltDir64
public import Mathri.Atan.F64.AnyMode.ArcSpec
import Mathri.Atanpi.F64.AnyMode.ArcSpec
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.ArcInst

open Mathri.IR Mathri.Atan Mathri.Atanpi Mathri.F64 FloatLib.Floats

/-- A program of `asinpi` within `2^p` ulp, `p ≥ 0`, with `atsF` in the directed modes below
`1`. -/
theorem asin_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AsinpiSpec64 f.run p) (name : String)
    (m : Mode) (hm : m.InC) : AsinpiSpec64 (f.runAlt64 (atsFn name) wArHi m) p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  have key : ∀ x, f.runAlt64 (atsFn name) wArHi m x = f.run x ∨
      (alt64Cond wArHi x ∧ IvDir m ∧ f.runAlt64 (atsFn name) wArHi m x = atsF m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨h.2, hm.resolve_left h.1, atsFn_runM ..⟩
    · exact .inl rfl
  have out : ∀ x : Binary64, ¬ alt64Cond wArHi x → f.runAlt64 (atsFn name) wArHi m x = f.run x :=
    fun x hn => (key x).resolve_right fun h => hn h.1
  refine ⟨fun x hx hx1 => ?_, ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_⟩⟩
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h1 x hx hx1
    · obtain ⟨g1, g2, -⟩ := atsF_spec hd hx (ar_hi_cond hc).2
      refine ⟨g1, g2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (abs_nonneg _).trans g2
  · rcases key x with h | ⟨hc, -, -⟩
    · rw [h]; exact h2 x hx
    · exact absurd ⟨(ar_hi_cond hc).1, (ar_hi_cond hc).2.le⟩ hx
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h3 x hx h0
    · exact (atsF_spec hd hx (ar_hi_cond hc).2).2.2 h0
  · rw [out _ (by unfold alt64Cond wArHi; decide +kernel)]; exact h4
  · rw [out _ (by unfold alt64Cond wArHi; decide +kernel)]; exact h5

/-- A program of `acospi` within `2^p` ulp, `p ≥ 0`, with `atcF` in the directed modes below
`1`. -/
theorem acos_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AcospiSpec64 f.run p) (name : String)
    (m : Mode) (hm : m.InC) : AcospiSpec64 (f.runAlt64 (atcFn name) wArHi m) p := by
  obtain ⟨h1, h2⟩ := hf
  have key : ∀ x, f.runAlt64 (atcFn name) wArHi m x = f.run x ∨
      (alt64Cond wArHi x ∧ IvDir m ∧ f.runAlt64 (atcFn name) wArHi m x = atcF m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨h.2, hm.resolve_left h.1, atcFn_runM ..⟩
    · exact .inl rfl
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h1 x hx hx1
    · obtain ⟨g1, g2⟩ := atcF_spec hd hx (ar_hi_cond hc).2
      refine ⟨g1, g2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (abs_nonneg _).trans g2
  · rcases key x with h | ⟨hc, -, -⟩
    · rw [h]; exact h2 x hx
    · exact absurd ⟨(ar_hi_cond hc).1, (ar_hi_cond hc).2.le⟩ hx

/-- `c` with `atsFn`, printed as `name`, outside round-to-nearest. -/
def asinAlt (c : CertifiedAsinpi) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨asinpi, fun g => fun | .cr => AsinpiSpec64CR g | .p n => AsinpiSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAsinpi c, atsFn name, wArHi,
    fun m hm => asin_spec hp c.sound name m hm, thm⟩

/-- `c` with `atcFn`, printed as `name`, outside round-to-nearest. -/
def acosAlt (c : CertifiedAcospi) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨acospi, fun g => fun | .cr => AcospiSpec64CR g | .p n => AcospiSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAcospi c, atcFn name, wArHi,
    fun m hm => acos_spec hp c.sound name m hm, thm⟩

def asinpi_p3 : AltMode64 :=
  asinAlt F64.P3.AsinGen.p3 (by decide) "mathri_asinpi_p3_any"
    "Mathri.Atanpi.F64.AnyMode.ArcInst.asinpi_p3"
def asinpi_p27 : AltMode64 :=
  asinAlt F64.P27.AsinGen.p27 (by decide) "mathri_asinpi_p27_any"
    "Mathri.Atanpi.F64.AnyMode.ArcInst.asinpi_p27"
def acospi_p3 : AltMode64 :=
  acosAlt F64.P3.AcosGen.p3 (by decide) "mathri_acospi_p3_any"
    "Mathri.Atanpi.F64.AnyMode.ArcInst.acospi_p3"
def acospi_p27 : AltMode64 :=
  acosAlt F64.P27.AcosGen.p27 (by decide) "mathri_acospi_p27_any"
    "Mathri.Atanpi.F64.AnyMode.ArcInst.acospi_p27"

/-- `mathri_asinpi_cr` in the directed modes on `2^-1019 ≤ |x| < 1`. -/
def asinpiDir : AltDir64 where
  func := "asinpi"
  F := .mk asinpiR
  alt := atsCRFn "mathri_asinpi_cr_any"
  lo := 0x0040000000000000#64
  bound := wArHi
  anyMode := fun m hm x hx hl hc => by
    rw [atsCRFn_runM, Erased.out_mk]
    refine atsCR_spec hm hx (ar_hi_cond hc).2 ?_
    unfold alt64Cond at hl
    change ¬ (absW x).toNat < 0x0040000000000000 at hl
    rw [sp64_absW] at hl
    omega
  theorem_ := "Mathri.Atanpi.F64.AnyMode.ArcInst.asinpiDir"

/-- `mathri_acospi_cr` in the directed modes on `|x| < 1`. -/
def acospiDir : AltDir64 where
  func := "acospi"
  F := .mk acospiR
  alt := atcCRFn "mathri_acospi_cr_any"
  lo := 0#64
  bound := wArHi
  anyMode := fun m hm x hx _ hc => by
    rw [atcCRFn_runM, Erased.out_mk]
    exact atcCR_spec hm hx (ar_hi_cond hc).2
  theorem_ := "Mathri.Atanpi.F64.AnyMode.ArcInst.acospiDir"

end Mathri.Atanpi.F64.AnyMode.ArcInst
