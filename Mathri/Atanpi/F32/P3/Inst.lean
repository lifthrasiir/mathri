/-
`mathri_atanpif_p3`: binary32 `atanpi` within `2^3` ulp on every input, in binary32 arithmetic with FMA:
one division and a polynomial of degree 8 with selects (`Mathri.Atanpi.Fold32`), with no axiom. For SPMD
code. Outside round-to-nearest it runs `cr`, faithful in every mode (`atanpif_p3_any`).
-/
module

public import Mathri.Atanpi.F32.FoldSpec
public import Mathri.Atanpi.F32.CrAlt
public import Mathri.Atanpi.F32.P3.FoldData
import Mathri.Atan.F32.Pn.Err
import Mathri.Atanpi.F32.FoldErr

@[expose] public section

namespace Mathri.Atanpi.F32.P3.Inst

open Mathri.IR Mathri.Atanpi Mathri.Atanpi.Fold32 Mathri.F32 FloatLib.Floats
open Mathri.Atanpi.F32.P3.FoldData
open Mathri.Sinh (hb)
open Mathri.Atan (zev)

/-- `G` on real numbers. -/
noncomputable def Q (v : ℝ) : ℝ := (q0 : ℝ) + v * ((q1 : ℝ) + v * ((q2 : ℝ) + v * ((q3 : ℝ) + v * ((q4 : ℝ) + v * ((q5 : ℝ) + v * ((q6 : ℝ) + v * ((q7 : ℝ) + v * ((q8 : ℝ)))))))))

private theorem Q_dist {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    |Q v - piQ * (1 + v * hb Atan.F64.P27.AtanData.csL v)| ≤ E := by
  refine Atan.Pn.abs_le_of_zboxes (f := fun v => Q v - piQ * (1 + v * hb Atan.F64.P27.AtanData.csL v))
    (s := 2 ^ 200) (by positivity) (by norm_num) dA_ok dB_ok ?_ ?_ h0 (h1.trans (by norm_num))
  · intro v
    simp only [dA, zev, Q, hb, Atan.F64.P27.AtanData.csL, E, q0, q1, q2, q3, q4, q5, q6, q7, q8, piQ]
    push_cast; ring
  · intro v
    simp only [dB, zev, Q, hb, Atan.F64.P27.AtanData.csL, E, q0, q1, q2, q3, q4, q5, q6, q7, q8, piQ]
    push_cast; ring

private theorem gok : GOK (g8 w0 w1 w2 w3 w4 w5 w6 w7 w8) w0 (169 / 100) :=
  gok_of (Q := Q) (r := 132 / 100) (E := E)
    (fun _ fw h0 h1 => g8_err fw h0 h1
      ⟨val0.1, val0.2, by norm_num [q0], by norm_num [q0]⟩
      ⟨val1.1, val1.2, by norm_num [q1], by norm_num [q1]⟩
      ⟨val2.1, val2.2, by norm_num [q2], by norm_num [q2]⟩
      ⟨val3.1, val3.2, by norm_num [q3], by norm_num [q3]⟩
      ⟨val4.1, val4.2, by norm_num [q4], by norm_num [q4]⟩
      ⟨val5.1, val5.2, by norm_num [q5], by norm_num [q5]⟩
      ⟨val6.1, val6.2, by norm_num [q6], by norm_num [q6]⟩
      ⟨val7.1, val7.2, by norm_num [q7], by norm_num [q7]⟩
      ⟨val8.1, val8.2, by norm_num [q8], by norm_num [q8]⟩)
    (fun _ h0 h1 => Q_dist h0 h1) ⟨val0.1, val0.2.trans (by unfold Q; ring)⟩ (by norm_num)
    (by norm_num [E]) (by norm_num) (by norm_num [E])

/-- `mathri_atanpif_p3`, for SPMD code. -/
def atanpif_p3 : CertifiedAtanpif where
  fn := foldFnV "mathri_atanpif_p3" (g8IR w0 w1 w2 w3 w4 w5 w6 w7 w8)
  p := 3
  theorem_ := "Mathri.Atanpi.F32.P3.Inst.atanpif_p3"
  sound := by
    rw [show (foldFnV "mathri_atanpif_p3" (g8IR w0 w1 w2 w3 w4 w5 w6 w7 w8)).run = _ from
      funext (foldFnV_run (g8IR_is w0 w1 w2 w3 w4 w5 w6 w7 w8) _)]
    exact foldV_spec gok (by norm_num) (by decide +kernel) (by decide +kernel)

/-- With `cr` outside round-to-nearest it keeps its promise in every mode. -/
theorem atanpif_p3_any (m : Mathri.IR.Mode) :
    AtanpiSpec32 (atanpif_p3.fn.runAlt atanpifCrFma.fn m) 3 :=
  atanpif_alt atanpif_p3 atanpifCrFma atanpifCrFma_any (by decide) m

end Mathri.Atanpi.F32.P3.Inst
