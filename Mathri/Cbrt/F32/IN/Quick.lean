/-
The fast path of `mathri_cbrtf_in` with FMA, in round-to-nearest, on a normal `x`: the kernel of
`mathri_cbrtf_cr`, `y = g + g·P` in binary64 within `3·2^-40·|∛x|` of `∛x` (`d3_err`), and the neighbour
test (`Mathri.F32.NbrAt`):

    w = half a binary32 unit of the binade of g, less a 2^-13th part
    lo = (float)(y - w);  hi = (float)(y + w)
    [lo, hi] if they are neighbours in one binade, else slow(x)

`slow` is a whole `cbrtf_in`, called cold: on about one input in `2^13` and those within 0.2% of a power
of two on its far side from `g`, on the cubes of binary32 values (`lo = hi`), and on the other `x`.
-/
module

public import Mathri.Cbrt.F32.CR.FastD3
public import Mathri.Cbrt.F32.Red
public import Mathri.Cbrt.Spec
public import Mathri.F32.NbrAt
public import Mathri.Promise.DualIn
import Mathri.Cbrt.F32.CR.D3Err
import Mathri.F32.Special

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Real
open Mathri.F32 (nbrSel32 nbrF32S nbrF32SIR)

set_option exponentiation.threshold 2000

/-- `24·2^52 + δ·2^53` for `δ = 2^-13`. -/
def wNbrCF : BitVec 64 := 0x0180010000000000#64

/-- `y`. -/
def qY (u : BitVec 32) : Binary64 :=
  let t := ExecFloat.Binary.fma (uSig u) (uR u) (d64 wNeg1)
  ExecFloat.Binary.fma (uG u)
    (ExecFloat.Binary.fma (t * t) (ExecFloat.Binary.fma (d64 D3Data.wD3) t (d64 D3Data.wD2))
      (ExecFloat.Binary.fma (d64 D3Data.wD1) t (d64 D3Data.wD0))) (uG u)

/-- The Lean model. -/
def d3InF (slow : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  if uNormal (bits32 x) then nbrSel32 (nbrF32S wNbrCF (uG (bits32 x)) (qY (bits32 x))) (slow x)
  else slow x

/-- The program. -/
def d3InFn (slow : Fn1I) (slowName name : String) : Fn1I := ⟨name,
  uLetsIR
    -- P: [P, t, g, k, N, j, a, u, x]
    (.let_ "P" (.fma64 (.mul64 (v# 0) (v# 0)) (.fma64 (.f64 D3Data.wD3) (v# 0) (.f64 D3Data.wD2))
        (.fma64 (.f64 D3Data.wD1) (v# 0) (.f64 D3Data.wD0)))
    -- y: [y, P, t, g, k, N, j, a, u, x]
    (.let_ "y" (.note (.rem "\ny = g*(1 + P), within 3*2^-40 of cbrt(x) (relative).")
        (.fma64 (v# 2) (v# 0) (v# 2)))
      (.note (.rem "lo, hi = y -+ w, rounded: they enclose cbrt(x) if they are neighbours.")
        (nbrF32SIR wNbrCF (.succ (.succ (.succ .zero))) .zero (slow.cold slowName (v# 12))))))
    (.note (.rem "\nSubnormals, zero, infinities and NaN.") (slow.cold slowName (v# 2)))⟩

theorem d3InFn_run (slow : Fn1I) (slowName name : String) (x : Binary32) :
    (d3InFn slow slowName name).run x = d3InF slow.run x := by
  unfold d3InFn uLetsIR uGLetsIR uSigIR uRIR d3InF Fn1I.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  by_cases h : uNormal (bits32 x)
  · rw [ite_eq_left h, ite_eq_left (show _ < _ from h),
      Mathri.F32.nbrF32SIR_eval (z := slow.run x) wNbrCF _ _ _ (fun a b c => rfl)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ _ < _ from h)]; rfl

/-- **The ends enclose strictly** when they pass the test. -/
private theorem d3Ends_encl {x : Binary32} (h : uNormal (bits32 x))
    (hn : Mathri.F32.nbrOK32 (nbrF32S wNbrCF (uG (bits32 x)) (qY (bits32 x))).1
      (nbrF32S wNbrCF (uG (bits32 x)) (qY (bits32 x))).2) :
    Mathri.F32.EnclX (nbrF32S wNbrCF (uG (bits32 x)) (qY (bits32 x))).1
      (nbrF32S wNbrCF (uG (bits32 x)) (qY (bits32 x))).2 (cbrt (Mathri.F32.val x)) := by
  obtain ⟨h1, hx, -⟩ := uNormal_spec h
  obtain ⟨W, fg, -, -, g1, g2, hc, hW, -⟩ := u_red h
  obtain ⟨fy, ey⟩ := d3_err .nearest hx h1
  change Fin64 (qY (bits32 x)) at fy
  change |val (qY (bits32 x)) - _| ≤ _ at ey
  have hW' := abs_le.1 hW
  have hcg : |cbrt (Mathri.F32.val x)| = |val (uG (bits32 x))| * (1 + W) := by
    rw [hc, abs_mul, abs_of_pos (by linarith only [hW'.1] : 0 < 1 + W)]
  have g0 : 0 < |val (uG (bits32 x))| := (two_zpow_pos _).trans_le g1
  have a1 := mul_le_mul_of_nonneg_left hW'.1 g0.le
  have a2 := mul_le_mul_of_nonneg_left hW'.2 g0.le
  have b1 := abs_sub_abs_le_abs_sub (val (qY (bits32 x))) (cbrt (Mathri.F32.val x))
  have b2 := abs_sub_abs_le_abs_sub (cbrt (Mathri.F32.val x)) (val (qY (bits32 x)))
  rw [abs_sub_comm] at b2
  rw [hcg] at ey b1 b2
  set g := |val (uG (bits32 x))|
  set y := |val (qY (bits32 x))|
  have y1 : y ≤ 1002 / 1000 * g := by linarith only [b1, ey, a1, a2, g0]
  have y2 : 998 / 1000 * g ≤ y := by linarith only [b2, ey, a1, a2, g0]
  refine Mathri.F32.nbr_enclX32S (D := 2 ^ 40) (ε := 305 / 100 / 2 ^ 40) (by decide) (by norm_num)
    (by norm_num) fg fy (by linarith only [y1, g0]) (by linarith only [y2, g0]) ?_ ?_ ?_ ?_ hn
  · have k : (2 : ℝ) ^ (-125 : ℤ) * 2 ≤ 2 ^ (-52 : ℤ) := by norm_num
    linarith only [k, g1, y2, g0]
  · have k : (2 : ℝ) ^ 43 * 2 ≤ 3 * 2 ^ (126 : ℤ) := by norm_num
    linarith only [k, g2, y1, g0]
  · linarith only [ey, y2, a2, g0]
  · norm_num
    linarith only [y1, g0]

/-- **The program encloses strictly**, given a slow path that does. -/
theorem d3InFn_spec {slow : Fn1I} (hS : CbrtSpec32In slow.run) (slowName name : String) :
    CbrtSpec32In (d3InFn slow slowName name).run := by
  rw [show (d3InFn slow slowName name).run = d3InF slow.run from
    funext (d3InFn_run slow slowName name)]
  obtain ⟨hin, hinf, hninf, hnan, hz⟩ := hS
  have hslow : ∀ {x : Binary32}, ¬ uNormal (bits32 x) → d3InF slow.run x = slow.run x := fun h => by
    unfold d3InF; rw [ite_eq_right h]
  refine ⟨fun x hx h0 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold d3InF
    split_ifs with h
    · exact Mathri.F32.nbrSel32_enclX (d3Ends_encl h) (hin x hx h0)
    · exact hin x hx h0
  · rw [hslow (by decide)]; exact hinf
  · rw [hslow (by decide)]; exact hninf
  · rw [hslow (fun h => ?_)]
    · exact hnan x hx
    · have h1 := FloatLib.Floats.Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN
        (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (h1.symm.trans (uNormal_spec h).2.1)
  · rw [hslow (fun h => (uNormal_spec h).2.2 h0)]; exact hz x hx h0

end Mathri.Cbrt.F32
