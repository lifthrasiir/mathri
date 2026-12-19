/-
`mathri_exp10_p1`: the binary64 `exp10` within 2 ulp, with no axiom (`Mathri.Exp10.e10P1Fn`):
`exp_p1` with the constants of base 10, `INV1 ≈ 256·log2 10` and `L2H1 + L2L1 ≈ log10 2/256`
(`E10P1Inst`). The coefficients and the slow path are `exp10_p0`'s (`Mathri.Exp10.F64.Inst`), the
table `exp2_p1`'s.
-/
module

public import Mathri.Exp10.F64.P1.Spec
public import Mathri.Exp10.F64.Inst
public import Mathri.Exp2.F64.P1.Data

@[expose] public section

namespace Mathri.Exp10.F64.P1.Gen

open Mathri.Exp10 Mathri.F64

/-- The words. -/
def V : E10P1Words where
  E := Mathri.Exp10.F64.Inst.E
  T := Mathri.Exp2.F64.P1.Data.T
  wInv := 0x408a934f0979a371
  wL2H := 0x3f534413509f79ff
  wL2L := 0xbbc9dc1da994fd21

theorem inst : E10P1Inst V (7480317065143153 / 8796093022208 : ℚ) 5422874305198591
    (-7278894375042337 / 664613997892457936451903530140172288 : ℚ)
    (2592480341699211 / 1125899906842624 : ℚ) (5969406588676713 / 2251799813685248 : ℚ)
    (1145422218758953 / 562949953421312 : ℚ) (1318716063049265 / 1125899906842624 : ℚ) where
  p0 := ⟨_, _, _, Mathri.Exp10.F64.Inst.inst⟩
  red :=
    { dec := by decide +kernel
      M_lt := by norm_num
      inv := by unfold ln10Lo ln10Hi Mathri.Real.ln2Lo Mathri.Real.ln2Hi; norm_num
      l2 := by unfold ln10Lo ln10Hi Mathri.Real.ln2Lo Mathri.Real.ln2Hi; norm_num
      l2l_le := by norm_num [abs_le] }
  tab := Mathri.Exp2.F64.P1.Data.tabOK

/-- Within 2 ulp. -/
def certified : CertifiedExp10 where
  fn := e10P1Fn V "mathri_exp10_p1"
  p := 1
  theorem_ := "Mathri.Exp10.F64.P1.Gen.certified"
  sound := e10P1Fn_spec inst _

end Mathri.Exp10.F64.P1.Gen
