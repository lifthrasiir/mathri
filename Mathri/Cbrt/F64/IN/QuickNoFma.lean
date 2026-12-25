/-
The fast path of `mathri_cbrt_in` without FMA, in round-to-nearest, on a normal `x`: the kernel of
`mathri_cbrt_cr` without FMA (`Mathri.Cbrt.F64.n6LetsIR`) and the neighbour test (`Mathri.F64.NbrS`).

    g, P                                            ∛x = g·(1 + W), P within 13.8·2^-64 of W (`nP_err`)
    b = g·P,  w = a little less than half a unit of g
    lo = g + (b - w);  hi = g + (b + w)
    [lo, hi] if they are neighbours in one binade, else slow(x)

`slow` is a whole `cbrt_in`, called cold: on about 2.2% of the inputs, among them the cubes of binary64
values (`lo = hi` there), and on the other `x`.
-/
module

public import Mathri.Cbrt.F64.CR.FastNoFma
public import Mathri.Cbrt.F64.Spec
public import Mathri.F64.NbrIR
public import Mathri.Promise.DualIn
import Mathri.Cbrt.F64.CR.FastNoFmaErr
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real

set_option exponentiation.threshold 2000

/-- `53·2^52 + δ·2^53` for `δ = 11/512`. -/
def wNbrN : BitVec 64 := 0x0350b00000000000#64

/-- The Lean model. -/
def n6InF (slow : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if dNormal (bits64 x) then
    nbrSelS (nbrAB wNbrN (dG (bits64 x)) (dG (bits64 x)) (dG (bits64 x) * nP (bits64 x))) (slow x)
  else slow x

/-- The program. -/
def n6InFn (slow : Fn1DI) (slowName name : String) : Fn1DI := ⟨name,
  -- w: [w, x]
  .let_ "w" (.note (.rem "cbrt(x), normal x.") (.bits64 (v# 0)))
  -- a: [a, w, x]
  (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x10000000000000#64)) (.word 0x7fe0000000000000#64)) true)
    (n6LetsIR
      -- b: [b, P, t2, t, r, mh, g, 2n, j, k, E, a, w, x]
      (.let_ "b" (.note (.rem "\nlo, hi = g + (g*P -+ w): they enclose cbrt(x) if they are neighbours.")
        (.mul64 (v# 5) (v# 0)))
        (nbrABIR wNbrN (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
          (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) .zero (slow.cold slowName (v# 16)))))
    (.note (.rem "\nSubnormals, zero, infinities and NaN.") (slow.cold slowName (v# 2)))))⟩

theorem n6InFn_run (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (n6InFn slow slowName name).run x = n6InF slow.run x := by
  unfold n6InFn n6LetsIR dGLetsIR n6InF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  by_cases h : dNormal (bits64 x)
  · rw [ite_eq_left h, ite_eq_left (show _ < _ from h),
      nbrABIR_eval (z := slow.run x) wNbrN _ _ _ _ (fun a b c => rfl)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ _ < _ from h)]; rfl

/-- **The fast path encloses strictly**, given a slow path that does. -/
theorem n6InFn_spec {slow : Fn1DI} (hS : CbrtSpec64In slow.run) (slowName name : String) :
    CbrtSpec64In (n6InFn slow slowName name).run := by
  rw [show (n6InFn slow slowName name).run = n6InF slow.run from
    funext (n6InFn_run slow slowName name)]
  obtain ⟨hin, hinf, hninf, hnan, hz⟩ := hS
  have hslow : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) → n6InF slow.run x = slow.run x := by
    intro x hx
    unfold n6InF
    rw [ite_eq_right (fun h => hx ⟨(nP_err h).1, (nP_err h).2.1⟩)]
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold n6InF
    split_ifs with h
    · obtain ⟨-, -, W, fG, g1, g2, hc, bW, fP, eP⟩ := nP_err h
      have hP : |val (nP (bits64 x))| ≤ 161 / 100000 := by
        have e1 := abs_le.1 eP
        have e2 := abs_le.1 bW
        rw [abs_le]; constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2]
      obtain ⟨fb, eb⟩ := gq fG fP g1 g2 (hP.trans (by norm_num))
      generalize dG (bits64 x) = g at *
      generalize nP (bits64 x) = P at *
      have hg0 := abs_nonneg (val g)
      have hb : |val (g * P)| ≤ 162 / 100000 * |val g| := by
        have h1 := abs_le_of_sub eb.1
        have h2 : |val g * val P| ≤ |val g| * (161 / 100000) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hP hg0
        linarith only [h1, h2, hg0]
      refine nbrSelS_enclX (nbr_ab (D := 11 * 2 ^ 44) (ε := 179 / 10 / 2 ^ 64) (κ := 162 / 100000)
        (by decide) (by norm_num) (by norm_num) fG fG fb g1 (by linarith only [hg0])
        (g2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) (by norm_num) hb ?_ ?_) (hin x hx)
      · rw [hc, show val g + val (g * P) - val g * (1 + W) =
          (val (g * P) - val g * val P) + val g * (val P - W) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (val g)]
        have := mul_le_mul_of_nonneg_left eP hg0
        linarith only [this, eb.1, hg0]
      · exact mul_le_mul_of_nonneg_right (by norm_num) hg0
    · exact hin x hx
  · rw [hslow _ (fun h => absurd h.1 (by decide))]; exact hinf
  · rw [hslow _ (fun h => absurd h.1 (by decide))]; exact hninf
  · rw [hslow x (fun h => sp64_nan_not_fin hx h.1)]; exact hnan x hx
  · rw [hslow x (fun h => h.2 h0)]; exact hz x hx h0

end Mathri.Cbrt.F64
