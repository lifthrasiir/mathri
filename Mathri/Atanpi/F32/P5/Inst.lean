/-
`mathri_atanpif_p5`: binary32 `atanpi` within `2^5` ulp on every input, in binary32 arithmetic with FMA:
one division and a polynomial of degree 6 (`Mathri.Atanpi.Fold32`), with no axiom. In scalar code with a
branch below `2^-12` and from `2^15` on, in SPMD code (`atanpif_p5V`) with selects. Outside
round-to-nearest they run `cr`, faithful in every mode (`…_any`).
-/
module

public import Mathri.Atanpi.F32.FoldSpec
public import Mathri.Atanpi.F32.CrAlt
public import Mathri.Atanpi.F32.P5.FoldData
import Mathri.Atan.F32.Pn.Err
import Mathri.Atanpi.F32.FoldErr

@[expose] public section

namespace Mathri.Atanpi.F32.P5.Inst

open Mathri.IR Mathri.Atanpi Mathri.Atanpi.Fold32 Mathri.F32 FloatLib.Floats
open Mathri.Atanpi.F32.P5.FoldData
open Mathri.Sinh (hb)
open Mathri.Atan (zev)

/-- `G` on real numbers. -/
noncomputable def Q (v : ℝ) : ℝ := (q0 : ℝ) + v * ((q1 : ℝ) + v * ((q2 : ℝ) + v * ((q3 : ℝ) + v * ((q4 : ℝ) + v * ((q5 : ℝ) + v * ((q6 : ℝ)))))))

private theorem Q_dist {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    |Q v - piQ * (1 + v * hb Atan.F64.P27.AtanData.csL v)| ≤ E := by
  refine Atan.Pn.abs_le_of_zboxes (f := fun v => Q v - piQ * (1 + v * hb Atan.F64.P27.AtanData.csL v))
    (s := 2 ^ 200) (by positivity) (by norm_num) dA_ok dB_ok ?_ ?_ h0 (h1.trans (by norm_num))
  · intro v
    simp only [dA, zev, Q, hb, Atan.F64.P27.AtanData.csL, E, q0, q1, q2, q3, q4, q5, q6, piQ]
    push_cast; ring
  · intro v
    simp only [dB, zev, Q, hb, Atan.F64.P27.AtanData.csL, E, q0, q1, q2, q3, q4, q5, q6, piQ]
    push_cast; ring

private theorem gok : GOK (g6 w0 w1 w2 w3 w4 w5 w6) w0 (540 / 100) :=
  gok_of (Q := Q) (r := 150 / 100) (E := E)
    (fun _ fw h0 h1 => g6_err fw h0 h1
      ⟨val0.1, val0.2, by norm_num [q0], by norm_num [q0]⟩
      ⟨val1.1, val1.2, by norm_num [q1], by norm_num [q1]⟩
      ⟨val2.1, val2.2, by norm_num [q2], by norm_num [q2]⟩
      ⟨val3.1, val3.2, by norm_num [q3], by norm_num [q3]⟩
      ⟨val4.1, val4.2, by norm_num [q4], by norm_num [q4]⟩
      ⟨val5.1, val5.2, by norm_num [q5], by norm_num [q5]⟩
      ⟨val6.1, val6.2, by norm_num [q6], by norm_num [q6]⟩)
    (fun _ h0 h1 => Q_dist h0 h1) ⟨val0.1, val0.2.trans (by unfold Q; ring)⟩ (by norm_num)
    (by norm_num [E]) (by norm_num) (by norm_num [E])

/-- `mathri_atanpif_p5`, for scalar code. -/
def atanpif_p5 : CertifiedAtanpif where
  fn := foldFnS "mathri_atanpif_p5" w0 0x0d800000#32 false (g6IR w0 w1 w2 w3 w4 w5 w6)
  p := 5
  theorem_ := "Mathri.Atanpi.F32.P5.Inst.atanpif_p5"
  sound := by
    rw [show (foldFnS "mathri_atanpif_p5" w0 0x0d800000#32 false (g6IR w0 w1 w2 w3 w4 w5 w6)).run = _ from
      funext (foldFnS_run (g6IR_is w0 w1 w2 w3 w4 w5 w6) (hi := 0x47000000#32) (by decide) (by decide) _ _ _)]
    exact foldS_spec gok (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- `mathri_atanpif_p5` in SPMD code: a program of its own name, since each runs `cr` outside
round-to-nearest (`altModes32`). -/
def atanpif_p5V : CertifiedAtanpif where
  fn := foldFnV "mathri_atanpif_p5_v" (g6IR w0 w1 w2 w3 w4 w5 w6)
  p := 5
  theorem_ := "Mathri.Atanpi.F32.P5.Inst.atanpif_p5V"
  sound := by
    rw [show (foldFnV "mathri_atanpif_p5_v" (g6IR w0 w1 w2 w3 w4 w5 w6)).run = _ from
      funext (foldFnV_run (g6IR_is w0 w1 w2 w3 w4 w5 w6) _)]
    exact foldV_spec gok (by norm_num) (by decide +kernel) (by decide +kernel)

/-- With `cr` outside round-to-nearest they keep their promise in every mode. -/
theorem atanpif_p5_any (m : Mathri.IR.Mode) :
    AtanpiSpec32 (atanpif_p5.fn.runAlt atanpifCrFma.fn m) 5 :=
  atanpif_alt atanpif_p5 atanpifCrFma atanpifCrFma_any (by decide) m

theorem atanpif_p5V_any (m : Mathri.IR.Mode) :
    AtanpiSpec32 (atanpif_p5V.fn.runAlt atanpifCrFma.fn m) 5 :=
  atanpif_alt atanpif_p5V atanpifCrFma atanpifCrFma_any (by decide) m

end Mathri.Atanpi.F32.P5.Inst
