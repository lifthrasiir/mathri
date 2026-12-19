/-
`mathri_exp10_p1` without FMA: the binary64 `exp10` within 2 ulp, with no axiom
(`Mathri.Exp10.e10P1nFn`). On `|x| < 304` (read off the word, which also excludes NaN and ±∞) the
fast path is within 2 ulp (`e10P1nFast_spec`); elsewhere the result is the FMA-free `exp10_p0`'s
(`Mathri.Exp10.F64.P0.Gen.noFma`), which keeps the ends of `Exp10SpecEnds64` and is within 1 ulp.
The words are `exp10_p1`'s (`Mathri.Exp10.F64.P1.Gen`) but a 33-bit `L2H`.
-/
module

public import Mathri.Exp10.F64.P1.NoFma.Kernel
public import Mathri.Exp10.F64.P1.Spec
public import Mathri.Exp10.F64.P0.Gen
public import Mathri.Exp10.F64.Inst
public import Mathri.Exp2.F64.P1.Data

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- **Within 2 ulp**, with no axiom, for a faithful slow program. -/
theorem e10P1nFn_spec {V : E10P1Words} {inv : ℚ} {N : ℕ} {l2l : ℚ}
    (hI : E10P1nInst V inv N l2l) {slow : Fn1D} (hS : Exp10Spec64 slow.run 0) (name : String) :
    Exp10Spec64 (e10P1nFn V slow name).run 1 := by
  rw [show (e10P1nFn V slow name).run = e10P1nF V slow.run from
    funext (e10P1nFn_run V slow name)]
  exact e10P1Shell_spec (by norm_num)
    (fun x hx h => by rw [zpow_one]; exact e10P1nFast_spec hI hx h) hS

end Mathri.Exp10

namespace Mathri.Exp10.F64.P1.NoFma

open Mathri.Exp10 Mathri.F64

/-- The words: `p1`'s with a 33-bit `L2H`. -/
def V : E10P1Words where
  E := Mathri.Exp10.F64.Inst.E
  T := Mathri.Exp2.F64.P1.Data.T
  wInv := 0x408a934f0979a371
  wL2H := 0x3f53441350800000
  wL2L := 0x3d5f79fef311f12b

theorem inst : E10P1nInst V (7480317065143153 / 8796093022208 : ℚ) 5171655944
    (8859860184723755 / 19807040628566084398385987584 : ℚ) where
  p0 := ⟨_, _, _, _, _, _, _, Mathri.Exp10.F64.Inst.inst⟩
  red :=
    { dec := by decide +kernel
      N_lt := by norm_num
      inv := by unfold ln10Lo ln10Hi Mathri.Real.ln2Lo Mathri.Real.ln2Hi; norm_num
      l2 := by unfold ln10Lo ln10Hi Mathri.Real.ln2Lo Mathri.Real.ln2Hi; norm_num
      l2l_le := by norm_num [abs_le] }
  tab := Mathri.Exp2.F64.P1.Data.tabOK

/-- Within 2 ulp without FMA. -/
def certified : CertifiedExp10 where
  fn := e10P1nFn V Mathri.Exp10.F64.P0.Gen.noFma.fn "mathri_exp10_p1"
  p := 1
  theorem_ := "Mathri.Exp10.F64.P1.NoFma.certified"
  sound := e10P1nFn_spec inst Mathri.Exp10.F64.P0.Gen.noFma.sound _

end Mathri.Exp10.F64.P1.NoFma
