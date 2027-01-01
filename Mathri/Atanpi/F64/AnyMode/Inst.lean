/-
The binary64 `atanpi` outside round-to-nearest, in the caller's mode: the `_pN` programs with FMA
run `atwFn` (`Mathri.AltMode64`), and `mathri_atanpi_cr` first tries `atqCRFn` from `2^-1019` on
(`Mathri.AltDir64`).
-/
module

public import Mathri.Atanpi.F64.AnyMode.FlatFn
public import Mathri.Atanpi.F64.AnyMode.TabFn
public import Mathri.Atanpi.Promise
public import Mathri.Atanpi.F64.P0.ZGen
public import Mathri.Atanpi.F64.P4.Gen
public import Mathri.Atanpi.F64.P13.Gen
public import Mathri.Atanpi.F64.P27.Gen
public import Mathri.Atanpi.F64.P28.Gen
public import Mathri.Promise.AltDir64
import Mathri.Atanpi.F64.AnyMode.FlatSpec
import Mathri.Atanpi.F64.AnyMode.TabSpec
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.Inst

open Mathri.IR Mathri.Atanpi Mathri.F64 FloatLib.Floats

private theorem hi_fin {x : Binary64} (h : alt64Cond 0x7ff0000000000000#64 x) : Fin64 x := by
  unfold alt64Cond at h
  change (absW x).toNat < 0x7ff0000000000000 at h
  rw [sp64_absW] at h
  exact (fin_iff_word64 x).2 (by omega)

/-- A program of `atanpi` within `2^p` ulp, `p ≥ 0`, with `atwF` in the directed modes on the
finite inputs. -/
theorem alt_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AtanpiSpec64 f.run p) (name : String)
    (m : Mode) (hm : m.InC) :
    AtanpiSpec64 (f.runAlt64 (atwFn name) 0x7ff0000000000000#64 m) p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  have key : ∀ x, f.runAlt64 (atwFn name) 0x7ff0000000000000#64 m x = f.run x ∨
      (alt64Cond 0x7ff0000000000000#64 x ∧ IvDir m ∧
        f.runAlt64 (atwFn name) 0x7ff0000000000000#64 m x = atwF m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨h.2, hm.resolve_left h.1, atwFn_runM ..⟩
    · exact .inl rfl
  have out : ∀ x : Binary64, ¬ alt64Cond 0x7ff0000000000000#64 x →
      f.runAlt64 (atwFn name) 0x7ff0000000000000#64 m x = f.run x :=
    fun x hn => (key x).resolve_right fun h => hn h.1
  refine ⟨fun x hx => ?_, ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩⟩
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h1 x hx
    · obtain ⟨g1, g2, -⟩ := atwF_spec hd hx
      refine ⟨g1, g2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (abs_nonneg _).trans g2
  · rw [out x fun h => sp64_nan_not_fin hx (hi_fin h)]
    exact h2 x hx
  · rw [out _ (by unfold alt64Cond; decide +kernel)]; exact h3
  · rw [out _ (by unfold alt64Cond; decide +kernel)]; exact h4
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h5 x hx h0
    · exact (atwF_spec hd hx).2.2 h0

/-- `c` with `atwFn`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedAtanpi) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨atanpi, fun g => fun | .cr => AtanpiSpec64CR g | .p n => AtanpiSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAtanpi c, atwFn name, 0x7ff0000000000000#64,
    fun m hm => alt_spec hp c.sound name m hm, thm⟩

def atanpi_p0 : AltMode64 :=
  alt F64.P0.ZGen.p0 (by decide) "mathri_atanpi_p0_any" "Mathri.Atanpi.F64.AnyMode.Inst.atanpi_p0"

def atanpi_p0V : AltMode64 :=
  alt F64.P0.ZGen.p0V (by decide) "mathri_atanpi_p0_any"
    "Mathri.Atanpi.F64.AnyMode.Inst.atanpi_p0V"

def atanpi_p4 : AltMode64 :=
  alt F64.P4.Gen.p4 (by decide) "mathri_atanpi_p4_any" "Mathri.Atanpi.F64.AnyMode.Inst.atanpi_p4"

def atanpi_p13 : AltMode64 :=
  alt F64.P13.Gen.p13 (by decide) "mathri_atanpi_p13_any"
    "Mathri.Atanpi.F64.AnyMode.Inst.atanpi_p13"

def atanpi_p27 : AltMode64 :=
  alt F64.P27.Gen.p27 (by decide) "mathri_atanpi_p27_any"
    "Mathri.Atanpi.F64.AnyMode.Inst.atanpi_p27"

def atanpi_p28 : AltMode64 :=
  alt F64.P28.Gen.p28 (by decide) "mathri_atanpi_p28_any"
    "Mathri.Atanpi.F64.AnyMode.Inst.atanpi_p28"

/-- `mathri_atanpi_cr` in the directed modes on `2^-1019 ≤ |x| < ∞`. -/
def atanpiDir : AltDir64 where
  func := "atanpi"
  F := .mk atanpiR
  alt := atqCRFn "mathri_atanpi_cr_any"
  lo := 0x0040000000000000#64
  bound := 0x7ff0000000000000#64
  anyMode := fun m hm x hx hl _ => by
    rw [atqCRFn_runM, Erased.out_mk]
    refine atqCR_spec hm hx ?_
    unfold alt64Cond at hl
    change ¬ (absW x).toNat < 0x0040000000000000 at hl
    rw [sp64_absW] at hl
    omega
  theorem_ := "Mathri.Atanpi.F64.AnyMode.Inst.atanpiDir"

end Mathri.Atanpi.F64.AnyMode.Inst
