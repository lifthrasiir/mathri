/-
`mathri_atanpif_p13`: binary32 `atanpi` within `2^13` ulp on every input, in binary32 arithmetic with FMA:
one division and a polynomial of degree 3 (`Mathri.Atanpi.Fold32`), with no axiom. In scalar code with a
branch below `2^-12` and from `2^24` on, in SPMD code (`atanpif_p13V`) with selects. Outside
round-to-nearest they run `cr`, faithful in every mode (`…_any`).
-/
module

public import Mathri.Atanpi.F32.FoldSpec
public import Mathri.Atanpi.F32.CrAlt
public import Mathri.Atanpi.F32.P13.FoldData
import Mathri.Atan.F32.Pn.Err
import Mathri.Atanpi.F32.FoldErr

@[expose] public section

namespace Mathri.Atanpi.F32.P13.Inst

open Mathri.IR Mathri.Atanpi Mathri.Atanpi.Fold32 Mathri.F32 FloatLib.Floats
open Mathri.Atanpi.F32.P13.FoldData
open Mathri.Sinh (hb)
open Mathri.Atan (zev)

/-- `G` on real numbers. -/
noncomputable def Q (v : ℝ) : ℝ := (q0 : ℝ) + v * ((q1 : ℝ) + v * ((q2 : ℝ) + v * ((q3 : ℝ))))

private theorem Q_dist {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    |Q v - piQ * (1 + v * hb Atan.F64.P27.AtanData.csL v)| ≤ E := by
  refine Atan.Pn.abs_le_of_zboxes (f := fun v => Q v - piQ * (1 + v * hb Atan.F64.P27.AtanData.csL v))
    (s := 2 ^ 200) (by positivity) (by norm_num) dA_ok dB_ok ?_ ?_ h0 (h1.trans (by norm_num))
  · intro v
    simp only [dA, zev, Q, hb, Atan.F64.P27.AtanData.csL, E, q0, q1, q2, q3, piQ]
    push_cast; ring
  · intro v
    simp only [dB, zev, Q, hb, Atan.F64.P27.AtanData.csL, E, q0, q1, q2, q3, piQ]
    push_cast; ring

private theorem gok : GOK (g3 w0 w1 w2 w3) w0 (1140) :=
  gok_of (Q := Q) (r := 770 / 1000) (E := E)
    (fun _ fw h0 h1 => g3_err fw h0 h1
      ⟨val0.1, val0.2, by norm_num [q0], by norm_num [q0]⟩
      ⟨val1.1, val1.2, by norm_num [q1], by norm_num [q1]⟩
      ⟨val2.1, val2.2, by norm_num [q2], by norm_num [q2]⟩
      ⟨val3.1, val3.2, by norm_num [q3], by norm_num [q3]⟩)
    (fun _ h0 h1 => Q_dist h0 h1) ⟨val0.1, val0.2.trans (by unfold Q; ring)⟩ (by norm_num)
    (by norm_num [E]) (by norm_num) (by norm_num [E])

/-- `mathri_atanpif_p13`, for scalar code. -/
def atanpif_p13 : CertifiedAtanpif where
  fn := foldFnS "mathri_atanpif_p13" w0 0x12000000#32 true (g3IR w0 w1 w2 w3)
  p := 13
  theorem_ := "Mathri.Atanpi.F32.P13.Inst.atanpif_p13"
  sound := by
    rw [show (foldFnS "mathri_atanpif_p13" w0 0x12000000#32 true (g3IR w0 w1 w2 w3)).run = _ from
      funext (foldFnS_run (g3IR_is w0 w1 w2 w3) (hi := 0x4b800000#32) (by decide) (by decide) _ _ _)]
    exact foldS_spec gok (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- `mathri_atanpif_p13` in SPMD code: a program of its own name, since each runs `cr` outside
round-to-nearest (`altModes32`). -/
def atanpif_p13V : CertifiedAtanpif where
  fn := foldFnV "mathri_atanpif_p13_v" (g3IR w0 w1 w2 w3)
  p := 13
  theorem_ := "Mathri.Atanpi.F32.P13.Inst.atanpif_p13V"
  sound := by
    rw [show (foldFnV "mathri_atanpif_p13_v" (g3IR w0 w1 w2 w3)).run = _ from
      funext (foldFnV_run (g3IR_is w0 w1 w2 w3) _)]
    exact foldV_spec gok (by norm_num) (by decide +kernel) (by decide +kernel)

/-- With `cr` outside round-to-nearest they keep their promise in every mode. -/
theorem atanpif_p13_any (m : Mathri.IR.Mode) :
    AtanpiSpec32 (atanpif_p13.fn.runAlt atanpifCrFma.fn m) 13 :=
  atanpif_alt atanpif_p13 atanpifCrFma atanpifCrFma_any (by decide) m

theorem atanpif_p13V_any (m : Mathri.IR.Mode) :
    AtanpiSpec32 (atanpif_p13V.fn.runAlt atanpifCrFma.fn m) 13 :=
  atanpif_alt atanpif_p13V atanpifCrFma atanpifCrFma_any (by decide) m

end Mathri.Atanpi.F32.P13.Inst
