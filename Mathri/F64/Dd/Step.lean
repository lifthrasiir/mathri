/-
**One double-double step** of Horner's scheme, `c + z·(h, l)` (`ddStep`, its program `ddStepIR`,
and `ddStep_spec`): within `2^-100` of `ch + cl + z·(h + l)`, for `|z| ≤ 1/128` and
`1/8 ≤ |ch| ≤ 3/2`. The double-double series of `log2(1 + z)` and of `2^r` are made of it.
-/
module

public import Mathri.IR
public import Mathri.F64.Ops
import Mathri.F64.Err
import Mathri.F64.MagExact

@[expose] public section

namespace Mathri.F64


open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- One double-double step `c + z·(h, l)`, `|z·h| ≤ |c|/2`: `(sh, ((c - sh) + ph) + (cl + pl))`
with `ph = RN(z·h)` and the low parts by FMAs. -/
noncomputable def ddStep (ch cl z h l : Binary64) : Binary64 × Binary64 :=
  let ph := z * h
  let pl := ExecFloat.Binary.fma z h (-ph)
  let pl2 := ExecFloat.Binary.fma z l pl
  let sh := ch + ph
  (sh, ((ch - sh) + ph) + (cl + pl2))

/-! ## The program -/

/-- `ddStep` on `[l, h]` and `z` deeper in the context: the tuple `(sh, sl)`. -/
def ddStepIR (ch cl : Nat) {Γ : List Ty} (z : Var Γ .f64) :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- ph: [l, h]
  .note (.rem "Double-double Horner step (ch + cl) + z*(h + l), as the pair (sh, sl).") <|
  .let_ "ph" (.mul64 (.var (.succ (.succ z))) (v# 1))
  -- pl: [ph, l, h]
  (.let_ "pl" (.fma64 (.var (.succ (.succ (.succ z)))) (v# 2) (.neg64 (v# 0)))
  -- pl2: [pl, ph, l, h]
  (.let_ "pl2" (.fma64 (.var (.succ (.succ (.succ (.succ z))))) (v# 2) (v# 0))
  -- sh: [pl2, pl, ph, l, h]
  (.let_ "sh" (.add64 (.f64 ch) (v# 2))
  -- [sh, pl2, pl, ph, l, h]
  (.tcons (v# 0)
    (.tcons (.add64 (.add64 (.sub64 (.f64 ch) (v# 0)) (v# 3)) (.add64 (.f64 cl) (v# 1))) .tnil)))))

theorem ddStepIR_eval (ch cl : Nat) {Γ : List Ty} (z : Var Γ .f64) (pool : Nat → Binary32)
    (h l : Binary64) (ρ : Env Γ) :
    (ddStepIR ch cl z).evalP pool (.cons l (.cons h ρ)) =
      ((ddStep (d64 ch) (d64 cl) (ρ.get z) h l).1,
        (ddStep (d64 ch) (d64 cl) (ρ.get z) h l).2, ()) := by
  simp only [ddStepIR, Exp.evalP, Env.get]
  rfl

/-! ## One rounding -/

/-- One rounding of a value of at most `B`. -/
private theorem dd_rn (z : ℝ) {B : ℝ} (h : |z| ≤ B) :
    |Model.roundAt fmt z - z| ≤ B / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |Model.roundAt fmt z| ≤ B + B / 2 ^ 53 + 1 / 2 ^ 200 := by
  have h0 := weaken_η (roundAt_err z)
  have h1 : |Model.roundAt fmt z - z| ≤ B / 2 ^ 53 + 1 / 2 ^ 200 := by
    linarith only [h0, h]
  exact ⟨h1, by have := abs_le_of_sub h1; linarith only [this, h]⟩

private theorem dd_fin {v : ℝ} (h : |v| ≤ 8) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (le_of_eq_of_le (by norm_num : (8 : ℝ) = 2 ^ (3 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

/-! ## The double-double step -/

/-- **`ddStep`**: `sh + sl` is within `2^-100` of `ch + cl + z·(h + l)`. -/
theorem ddStep_spec {ch cl z h l : Binary64} (fch : Fin64 ch) (fcl : Fin64 cl) (fz : Fin64 z)
    (fh : Fin64 h) (fl : Fin64 l) (c1 : 1 / 8 ≤ |val ch|) (c2 : |val ch| ≤ 3 / 2)
    (hcl : |val cl| ≤ 1 / 2 ^ 51) (hz : |val z| ≤ 1 / 128) (hh : |val h| ≤ 3 / 2)
    (hl : |val l| ≤ 1 / 2 ^ 50) :
    Fin64 (ddStep ch cl z h l).1 ∧ Fin64 (ddStep ch cl z h l).2 ∧
      |val (ddStep ch cl z h l).1 + val (ddStep ch cl z h l).2 -
        (val ch + val cl + val z * (val h + val l))| ≤ 1 / 2 ^ 100 ∧
      |val (ddStep ch cl z h l).1| ≤ |val ch| + |val z| * |val h| + 1 / 2 ^ 50 ∧
      |val (ddStep ch cl z h l).2| ≤ 1 / 2 ^ 50 := by
  unfold ddStep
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
  have fpl : Fin64 (ExecFloat.Binary.fma z h (-ph)) := fma_fin fz fh (neg_fin fph) (dd_fin (by
    rw [val_neg fph]
    have := abs_sub (val z * val h) (val ph)
    rw [← sub_eq_add_neg]; linarith only [this, hzh, aph]))
  have vpl := fma_val fpl
  rw [val_neg fph, ← sub_eq_add_neg] at vpl
  have e0 : |val z * val h - val ph| ≤ 1 / 2 ^ 59 := by
    rw [abs_sub_comm]; exact eph.trans (by norm_num)
  obtain ⟨epl, -⟩ := dd_rn _ e0
  rw [← vpl] at epl
  have apl : |val (ExecFloat.Binary.fma z h (-ph))| ≤ 1 / 2 ^ 58 := by
    have := abs_le_of_sub epl; linarith only [this, e0]
  set pl := ExecFloat.Binary.fma z h (-ph) with hpl
  have s0 : |val z * val l + val pl| ≤ 1 / 2 ^ 56 :=
    (abs_add_le _ _).trans (by linarith only [hzl, apl])
  have fpl2 : Fin64 (ExecFloat.Binary.fma z l pl) :=
    fma_fin fz fl fpl (dd_fin (s0.trans (by norm_num)))
  have vpl2 := fma_val fpl2
  obtain ⟨epl2, -⟩ := dd_rn _ s0
  rw [← vpl2] at epl2
  have apl2 : |val (ExecFloat.Binary.fma z l pl)| ≤ 1 / 2 ^ 55 := by
    have := abs_le_of_sub epl2; linarith only [this, s0]
  set pl2 := ExecFloat.Binary.fma z l pl with hpl2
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
        (val (cl + pl2) - (val cl + val pl2)) + (val pl2 - (val z * val l + val pl)) +
        (val pl - (val z * val h - val ph)) := by rw [vd]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add4 _ _ _ _) le_rfl).trans ?_)
    linarith only [esl, ee, ef, epl2, epl]
  · have e : val sh = (val sh - (val ch + val ph)) + val ch + (val ph - val z * val h) +
        val z * val h := by ring
    rw [e, ← hzh0]
    refine (abs_add_le _ _).trans ?_
    have a1 := abs_add_le ((val sh - (val ch + val ph)) + val ch) (val ph - val z * val h)
    have a2 := abs_add_le (val sh - (val ch + val ph)) (val ch)
    rw [abs_sub_comm] at e0
    linarith only [a1, a2, esh, e0]

end Mathri.F64
