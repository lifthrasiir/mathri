/-
**The double-double step without FMA** (`ddStepN`, its program `ddStepNIR`, and `ddStepN_spec`):
`pl = dkP(z, h, ph)` is within `2^-300` of `z·h - ph` (`dkP_near`), and `pl2 = RN(RN(z·l) + pl)`
adds one rounding of at most `2^-110`. The conclusion is `Mathri.F64.ddStep_spec`'s.
-/
module

public import Mathri.F64.Dd.Step
public import Mathri.F64.TwoProd
import all Mathri.F64.Dd.Step
import Mathri.F64.Err
import Mathri.F64.MagExact

@[expose] public section

namespace Mathri.F64


open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- `ddStep` without FMA: `ph = RN(z·h)`, `pl = dkP z h ph` (exact), `pl2 = RN(RN(z·l) + pl)`. -/
noncomputable def ddStepN (ch cl z h l : Binary64) : Binary64 × Binary64 :=
  let ph := z * h
  let pl := dkP z h ph
  let pl2 := z * l + pl
  let sh := ch + ph
  (sh, ((ch - sh) + ph) + (cl + pl2))

/-! ## The program -/

/-- `ddStepN` on `[l, h]` and `z` deeper in the context: the tuple `(sh, sl)`. -/
def ddStepNIR (ch cl : Nat) {Γ : List Ty} (z : Var Γ .f64) :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- ph: [l, h]
  .note (.rem "Double-double Horner step (ch + cl) + z*(h + l), as the pair (sh, sl).") <|
  .let_ "ph" (.mul64 (.var (.succ (.succ z))) (v# 1))
  -- pl: [ph, l, h]
  (.let_ "pl" (dkPCall (.var (.succ (.succ (.succ z)))) (v# 2) (v# 0))
  -- pl2: [pl, ph, l, h]
  (.let_ "pl2" (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ z))))) (v# 2)) (v# 0))
  -- sh: [pl2, pl, ph, l, h]
  (.let_ "sh" (.add64 (.f64 ch) (v# 2))
  -- [sh, pl2, pl, ph, l, h]
  (.tcons (v# 0)
    (.tcons (.add64 (.add64 (.sub64 (.f64 ch) (v# 0)) (v# 3)) (.add64 (.f64 cl) (v# 1))) .tnil)))))

theorem ddStepNIR_eval (ch cl : Nat) {Γ : List Ty} (z : Var Γ .f64) (pool : Nat → Binary32)
    (h l : Binary64) (ρ : Env Γ) :
    (ddStepNIR ch cl z).evalP pool (.cons l (.cons h ρ)) =
      ((ddStepN (d64 ch) (d64 cl) (ρ.get z) h l).1, (ddStepN (d64 ch) (d64 cl) (ρ.get z) h l).2,
        ()) := by
  simp only [ddStepNIR, dkPCall_eval, Exp.evalP, Env.get]
  rfl

/-! ## The error -/

/-- **`ddStepN`**: `ddStep_spec`'s conclusion. -/
theorem ddStepN_spec {ch cl z h l : Binary64} (fch : Fin64 ch) (fcl : Fin64 cl) (fz : Fin64 z)
    (fh : Fin64 h) (fl : Fin64 l) (c1 : 1 / 8 ≤ |val ch|) (c2 : |val ch| ≤ 3 / 2)
    (hcl : |val cl| ≤ 1 / 2 ^ 51) (hz : |val z| ≤ 1 / 128) (hh : |val h| ≤ 3 / 2)
    (hl : |val l| ≤ 1 / 2 ^ 50) :
    Fin64 (ddStepN ch cl z h l).1 ∧ Fin64 (ddStepN ch cl z h l).2 ∧
      |val (ddStepN ch cl z h l).1 + val (ddStepN ch cl z h l).2 -
        (val ch + val cl + val z * (val h + val l))| ≤ 1 / 2 ^ 100 ∧
      |val (ddStepN ch cl z h l).1| ≤ |val ch| + |val z| * |val h| + 1 / 2 ^ 50 ∧
      |val (ddStepN ch cl z h l).2| ≤ 1 / 2 ^ 50 := by
  unfold ddStepN
  simp only
  have hzh0 : |val z * val h| = |val z| * |val h| := abs_mul _ _
  have hzh : |val z * val h| ≤ 3 / 256 := by
    rw [hzh0]
    exact le_trans (mul_le_mul hz hh (abs_nonneg _) (by norm_num)) (by norm_num)
  have hzl : |val z * val l| ≤ 1 / 2 ^ 57 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul hz hl (abs_nonneg _) (by norm_num)) (by norm_num)
  have fph : Fin64 (z * h) := mul_fin fz fh (dd_fin (hzh.trans (by norm_num)))
  have vph := mul_val fph
  obtain ⟨eph, -⟩ := dd_rn _ hzh
  rw [← vph] at eph
  have aph : |val (z * h)| ≤ 1 / 85 := by
    have := abs_le_of_sub eph; linarith only [this, hzh]
  set ph := z * h with hph
  have b64 : (2 : ℝ) ≤ 2 ^ (64 : ℤ) := by norm_num
  have b11 : (1 : ℝ) ≤ 2 ^ (11 : ℤ) := by norm_num
  obtain ⟨-, fpl, epl⟩ := dkP_near fz fh (hz.trans (le_trans (by norm_num) b64))
    (hh.trans (le_trans (by norm_num) b64)) (hzh.trans (le_trans (by norm_num) b11))
  rw [← hph] at fpl epl
  have e0 : |val z * val h - val ph| ≤ 1 / 2 ^ 59 := by
    rw [abs_sub_comm]; exact eph.trans (by norm_num)
  have apl : |val (dkP z h ph)| ≤ 1 / 2 ^ 58 := by
    have := abs_le_of_sub epl
    have n : (1 : ℝ) / 2 ^ 59 + 1 / 2 ^ 300 ≤ 1 / 2 ^ 58 := by norm_num
    linarith only [this, e0, n]
  set pl := dkP z h ph with hpl
  have fzl : Fin64 (z * l) := mul_fin fz fl (dd_fin (hzl.trans (by norm_num)))
  have vzl := mul_val fzl
  obtain ⟨ezl, -⟩ := dd_rn _ hzl
  rw [← vzl] at ezl
  have azl : |val (z * l)| ≤ 1 / 2 ^ 56 - 1 / 2 ^ 58 := by
    have := abs_le_of_sub ezl
    have n : (1 : ℝ) / 2 ^ 57 + (1 / 2 ^ 57 / 2 ^ 53 + 1 / 2 ^ 200) ≤
        1 / 2 ^ 56 - 1 / 2 ^ 58 := by norm_num
    linarith only [this, hzl, n]
  set zl := z * l with hzld
  have s0 : |val zl + val pl| ≤ 1 / 2 ^ 56 :=
    (abs_add_le _ _).trans (by linarith only [azl, apl])
  have fpl2 : Fin64 (zl + pl) := add_fin fzl fpl (dd_fin (s0.trans (by norm_num)))
  have vpl2 := add_val fpl2
  obtain ⟨epl2, -⟩ := dd_rn _ s0
  rw [← vpl2] at epl2
  have apl2 : |val (zl + pl)| ≤ 1 / 2 ^ 55 := by
    have := abs_le_of_sub epl2
    have n : (1 : ℝ) / 2 ^ 56 + (1 / 2 ^ 56 / 2 ^ 53 + 1 / 2 ^ 200) ≤ 1 / 2 ^ 55 := by norm_num
    linarith only [this, s0, n]
  set pl2 := zl + pl with hpl2
  have s1 : |val ch + val ph| ≤ 2 := (abs_add_le _ _).trans (by linarith only [c2, aph])
  have fsh : Fin64 (ch + ph) := add_fin fch fph (dd_fin (s1.trans (by norm_num)))
  have vsh := add_val fsh
  obtain ⟨esh, -⟩ := dd_rn _ s1
  rw [← vsh] at esh
  set sh := ch + ph with hsh
  have bsh : |val sh - val ch| ≤ 1 / 85 + 1 / 2 ^ 51 := by
    have e : val sh - val ch = (val sh - (val ch + val ph)) + val ph := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [esh, aph]
  -- `ch - sh` is exact: one sign, within a factor of two
  have fd : Fin64 (ch - sh) := sub_fin fch fsh (dd_fin (by
    rw [abs_sub_comm]; exact bsh.trans (by norm_num)))
  have vd : val (ch - sh) = val ch - val sh := by
    rw [sub_val fd]
    have hb := abs_le.1 bsh
    have hsg : 0 < val ch * val sh := by
      rcases le_or_gt 0 (val ch) with hc | hc
      · rw [abs_of_nonneg hc] at c1
        exact mul_pos (by linarith only [c1]) (by linarith only [c1, hb.1])
      · rw [abs_of_neg hc] at c1
        exact mul_pos_of_neg_of_neg hc (by linarith only [c1, hb.2])
    have a1 := abs_sub_abs_le_abs_sub (val sh) (val ch)
    have a2 := abs_sub_abs_le_abs_sub (val ch) (val sh)
    rw [abs_sub_comm] at a2
    exact sterbenz_of_mul_pos (onGrid_val fch) (onGrid_val fsh) hsg
      (by linarith only [a2, bsh, c1]) (by linarith only [a1, bsh, c1])
  have s2 : |val (ch - sh) + val ph| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 199 := by
    rw [vd]
    have e : val ch - val sh + val ph = -(val sh - (val ch + val ph)) := by ring
    rw [e, abs_neg]; exact esh.trans (by norm_num)
  have fe : Fin64 (ch - sh + ph) := add_fin fd fph (dd_fin (s2.trans (by norm_num)))
  have ve := add_val fe
  obtain ⟨ee, -⟩ := dd_rn _ s2
  rw [← ve] at ee
  have ae : |val (ch - sh + ph)| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 100 := by
    have := abs_le_of_sub ee; linarith only [this, s2]
  have s3 : |val cl + val pl2| ≤ 1 / 2 ^ 51 + 1 / 2 ^ 55 :=
    (abs_add_le _ _).trans (by linarith only [hcl, apl2])
  have ff : Fin64 (cl + pl2) := add_fin fcl fpl2 (dd_fin (s3.trans (by norm_num)))
  have vf := add_val ff
  obtain ⟨ef, -⟩ := dd_rn _ s3
  rw [← vf] at ef
  have af : |val (cl + pl2)| ≤ 1 / 2 ^ 51 + 1 / 2 ^ 54 := by
    have := abs_le_of_sub ef; linarith only [this, s3]
  have s4 : |val (ch - sh + ph) + val (cl + pl2)| ≤ 1 / 2 ^ 51 + 1 / 2 ^ 52 + 1 / 2 ^ 53 :=
    (abs_add_le _ _).trans (by linarith only [ae, af])
  have fsl : Fin64 (ch - sh + ph + (cl + pl2)) := add_fin fe ff (dd_fin (s4.trans (by norm_num)))
  have vsl := add_val fsl
  obtain ⟨esl, -⟩ := dd_rn _ s4
  rw [← vsl] at esl
  have asl : |val (ch - sh + ph + (cl + pl2))| ≤ 1 / 2 ^ 50 := by
    have := abs_le_of_sub esl; linarith only [this, s4]
  refine ⟨fsh, fsl, ?_, ?_, asl⟩
  · have e : val sh + val (ch - sh + ph + (cl + pl2)) -
        (val ch + val cl + val z * (val h + val l)) =
        (val (ch - sh + ph + (cl + pl2)) - (val (ch - sh + ph) + val (cl + pl2))) +
        (val (ch - sh + ph) - (val (ch - sh) + val ph)) +
        (val (cl + pl2) - (val cl + val pl2)) + (val pl2 - (val zl + val pl)) +
        ((val zl - val z * val l) + (val pl - (val z * val h - val ph))) := by rw [vd]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add4 _ _ _ _) (abs_add_le _ _)).trans ?_)
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 50) + 1 / 2 ^ 200 + (1 / 2 ^ 104 + 1 / 2 ^ 105) +
        1 / 2 ^ 102 + 1 / 2 ^ 107 + 1 / 2 ^ 108 + 1 / 2 ^ 300 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [esl, ee, ef, epl2, ezl, epl, n]
  · have e : val sh = (val sh - (val ch + val ph)) + val ch + (val ph - val z * val h) +
        val z * val h := by ring
    rw [e, ← hzh0]
    refine (abs_add_le _ _).trans ?_
    have a1 := abs_add_le ((val sh - (val ch + val ph)) + val ch) (val ph - val z * val h)
    have a2 := abs_add_le (val sh - (val ch + val ph)) (val ch)
    rw [abs_sub_comm] at e0
    linarith only [a1, a2, esh, e0]

end Mathri.F64
