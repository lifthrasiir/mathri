/-
The FMA-free `mathri_atanpif_p13`: binary32 `atanpi` within `2^13` ulp on every input in
round-to-nearest, with no axiom: the kernel of the FMA-free `mathri_atanf_p13`
(`Mathri.Atan.F32.P13.NoFma.AtPoly`, within `c = 102965/2^30` of `arctan |x|`, rounded to binary32
by the hardware's conversion, so within `2^12` ulp: `1/2 + 2^25·c ≤ 2^12`) times `RN(1/π)`
(`Mathri.Atanpi.Pn.atanpifGK_spec`: `2^12·1.2734 + 1.688 ≤ 2^13`). Outside round-to-nearest the
registry runs `mathri_atanpif_cr` (`atanpif_p13_any`).
-/
module

public import Mathri.Atanpi.F32.NoFmaShell
public import Mathri.Atanpi.F32.CrAlt
public import Mathri.Atan.F32.P13.NoFma.AtPoly

@[expose] public section

namespace Mathri.Atanpi.F32.P13.NoFma

open Mathri.IR Mathri.F64 Mathri.Atanpi Mathri.Atanpi.Pn Mathri.Atan FloatLib.Floats
open Mathri.Atan.F32.P13.NoFma

/-- The kernel of the program, in binary32. -/
noncomputable def kerN (ax : BitVec 32) : Binary32 := F64.rndF (atNK AtPoly.atPoly ax)

def kerIR : Exp [.u32, .u32, .f32] .f32 := .rnd (atNKIR AtPoly.atPolyIR)

theorem kerIR_eval : KerIs kerIR fun ax _ => kerN ax := fun ax ux x => by
  simp only [kerIR, Exp.eval, Exp.evalP, atNKIR_eval _ (fun s ρ => AtPoly.atPolyIR_eval _ s ρ)]
  rfl

theorem atanpif_spec : AtanpiSpec32 (atanpifGK kerN) 13 :=
  atanpifGK_spec (N := 12) (M := 13) (by norm_num) (by norm_num) (by norm_num)
    fun x hx h12 => by
      obtain ⟨hK, hb⟩ := atNK_spec AtPoly.ok (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (C := 4923897 / 2 ^ 73) (c := 102965 / 2 ^ 30) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hx h12
      obtain ⟨h0, h2⟩ := atan_bnd _ (abs_nonneg (F32.val x))
      exact nearK F32.rndF_near hK h0 h2 (by norm_num) (by norm_num) (by norm_num) hb

def atanpif_p13 : CertifiedAtanpif where
  fn := atanpifFn "mathri_atanpif_p13" kerIR
  p := 13
  theorem_ := "Mathri.Atanpi.F32.P13.NoFma.atanpif_p13"
  sound := by
    rw [show (atanpifFn _ kerIR).run = atanpifGK kerN from
      funext (atanpifFn_run kerIR_eval _)]
    exact atanpif_spec

theorem atanpif_p13_any (m : Mathri.IR.Mode) :
    AtanpiSpec32 (atanpif_p13.fn.runAlt atanpifCr.fn m) 13 :=
  atanpif_alt atanpif_p13 atanpifCr atanpifCr_any (by decide) m

end Mathri.Atanpi.F32.P13.NoFma
