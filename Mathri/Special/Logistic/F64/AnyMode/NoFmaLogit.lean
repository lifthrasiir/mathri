/-
`mathri_logit_p2` outside round-to-nearest (`Mathri.AltMode64`):
`Mathri.Special.Logistic.F64.AnyMode.ltF`, in the caller's mode on every input, within 4 ulp,
without FMA and without an axiom.
-/
module

public import Mathri.Special.Logistic.F64.AnyMode.NoFmaLogitFn
public import Mathri.Special.Logistic.F64.P2.Inst
public import Mathri.Special.Logistic.Promise
public import Mathri.Promise.Alt64
import Mathri.Special.Logistic.F64.AnyMode.NoFmaLogit.Main
import Mathri.Special.Logistic.F64.AnyMode.NoFmaLogit.Far
import Mathri.Log.F64.AnyMode.NoFma.Fns
import Mathri.Log.F64.CR.FastData
import Mathri.Log.F64.AnyMode.NoFma.Front
import Mathri.F64.Scale
import Mathri.F64.Interval
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Ops
import Mathri.F64.ModeSqrt

@[expose] public section

namespace Mathri.Special.Logistic.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log.LFN Mathri.NoFma FloatLib.Floats

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

theorem ltMainIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (e : Bool) (P : LFWords)
    (N : LFWordsN) (x : Binary64) (ρ : Env Γ) :
    (ltMainIR e P N).evalM m pool (.cons x ρ) =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wLgTiny.toNat
      then ltScaled m e P N x else ltMain m e P N x := by
  by_cases h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wLgTiny.toNat
  · simp only [ltMainIR, Exp.evalM, Env.get, Env.pushT, List.reverseAux, lnaCore_evalM, h, decide_true, ite_true]
    rfl
  · simp only [ltMainIR, ltRatioIR, Exp.evalM, Env.get, hiIR, Env.pushT, List.reverseAux, lnaCore_evalM, h, decide_false,
      Bool.false_eq_true, ite_false]
    unfold ltMain ltC ltQn hi hiWord
    rfl

theorem ltFn_runM (m : Mode) (e : Bool) (P : LFWords) (N : LFWordsN) (name : String)
    (x : Binary64) : (ltFn e P N name).runM m x = ltF m e P N x := by
  simp only [ltFn, Fn1D.runM, Exp.evalM, Env.get, ltMainIR_evalM, decide_eq_true_eq,
    ltF, ltOk]
  rfl

private theorem ltOk_iff (x : Binary64) : ltOk x ↔ Fin64 x ∧ 0 < val x ∧ val x < 1 := by
  have hw := toNatBits_lt64 x
  unfold ltOk
  rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0x3fefffffffffffff#64).toNat = 0x3fefffffffffffff from rfl]
  constructor
  · intro h
    obtain ⟨fx, h0⟩ := lna_pos (x := x) (by omega)
    refine ⟨fx, h0, ?_⟩
    have t := abs_lt_of_word (x := x) (T := 1023) fx (by norm_num) (by omega)
    simpa [abs_of_pos h0] using t
  · rintro ⟨fx, h0, h1⟩
    obtain ⟨w0, w1⟩ := word_pos fx h0
    by_contra h
    have t := (le_abs_of_word (x := x) (T := 1023) fx (by norm_num) (by omega)).1
    exact (not_le.2 h1) (by simpa [abs_of_pos h0] using t)

/-- **The model**, within 4 ulp on `0 < x < 1`. -/
theorem ltF_spec {m : Mode} {x : Binary64}
    (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x < 1) :
    Fin64 (ltF m true Mathri.Log.F64.CR.FastData.P Mathri.Log.F64.CR.NoFma.Data.N x) ∧
      |val (ltF m true Mathri.Log.F64.CR.FastData.P Mathri.Log.F64.CR.NoFma.Data.N x) - logit (val x)| ≤ 4 * ulp (logit (val x)) := by
  unfold ltF
  rw [ite_eq_left ((ltOk_iff x).2 ⟨fx, h0, h1⟩)]
  dsimp only
  obtain ⟨u, hu⟩ : ∃ v, v = ExecFloat.Binary.sub (ExecFloat.Binary.add x x m)
      (ExecFloat.Binary.ofNatBits wOne) m := ⟨_, rfl⟩
  rw [← hu]
  have U := lg_u m fx h0 h1
  rw [← hu] at U
  by_cases hn : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u) &&& 0x7fffffffffffffff#64).toNat
      < wLgNear.toNat
  · rw [ite_eq_left (decide_eq_true hn)]
    obtain ⟨fu, vu, hu14⟩ := U.1 hn
    by_cases hh : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u) &&& 0x7fffffffffffffff#64).toNat < 1
    · rw [ite_eq_left (decide_eq_true hh)]
      have u0 : val u = 0 := by
        rw [word64_abs_toNat] at hh
        exact (zero_of_magword (x := u) (by omega)).2
      have z : logit (val x) = 0 := by
        unfold logit; rw [show val x = 1 / 2 by linarith only [vu, u0]]; norm_num
      obtain ⟨fz, vz⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
      push_cast at vz
      rw [z, vz]
      refine ⟨fz, ?_⟩
      rw [sub_zero, abs_zero]
      exact mul_nonneg (by norm_num) ((two_zpow_pos (-1074)).le.trans (ulp64_ge_min _))
    · rw [ite_eq_right (by simpa using hh)]
      have ne : val x ≠ 1 / 2 := by
        intro e
        refine hh ?_
        rw [word64_abs_toNat]
        by_contra c
        exact val_ne_zero_of_word fu (by omega) (by rw [vu, e]; norm_num)
      exact near_half fx fu vu hu14 ne
  · rw [ite_eq_right (by simpa using hn)]
    have far := U.2.1 hn
    obtain ⟨w0, w1⟩ := word_pos fx h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x),
      show wLgTiny.toNat = 953 * 2 ^ 52 from rfl]
    split
    · have t := abs_lt_of_word (x := x) (T := 953) fx (by norm_num) (by omega)
      apply ltScaled_spec fx h0
      simpa [abs_of_pos h0, zpow_neg, one_div] using t
    · have t := (le_abs_of_word (x := x) (T := 953) fx (by norm_num) (by omega)).1
      refine main_end fx (le_trans (tn (b := 400) (a := 70) (by norm_num)) ?_) h1 far
      simpa [abs_of_pos h0, zpow_neg, one_div] using t

private theorem every (x : Binary64) : alt64Cond wEvery64 x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wEvery64.toNat = 2 ^ 64 - 1 by rfl]
  omega

/-- The entry for `Mathri.Registry.altModes64`. -/
def lt2 : AltMode64 where
  F := logit64
  onRun g := fun | .cr => False | .p n => Spec64 DomUnit logit LogitEnds64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofLogit P2.Inst.logit_p2
  alt := ltFn true Mathri.Log.F64.CR.FastData.P Mathri.Log.F64.CR.NoFma.Data.N "mathri_logit_p2_any"
  bound := wEvery64
  anyMode m hm := by
    have hf := P2.Inst.logit_p2.sound
    have run : ∀ x : Binary64, m ≠ .nearest → ∀ g : Fn1D,
        g.runAlt64 (ltFn true Mathri.Log.F64.CR.FastData.P Mathri.Log.F64.CR.NoFma.Data.N "mathri_logit_p2_any") wEvery64 m x =
          ltF m true Mathri.Log.F64.CR.FastData.P Mathri.Log.F64.CR.NoFma.Data.N x := by
      intro x hn g
      unfold Fn1D.runAlt64
      rw [ite_eq_left ⟨hn, every x⟩, ltFn_runM]
    have other : ∀ x : Binary64, m = .nearest → ∀ g : Fn1D,
        g.runAlt64 (ltFn true Mathri.Log.F64.CR.FastData.P Mathri.Log.F64.CR.NoFma.Data.N "mathri_logit_p2_any") wEvery64 m x = g.run x := by
      intro x h g
      unfold Fn1D.runAlt64
      exact ite_eq_right (fun c => c.1 h)
    obtain ⟨fz, vz⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    obtain ⟨f1, v1⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
    push_cast at vz v1
    have word1 : ∀ x : Binary64, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64 →
        val x = 1 := by
      intro x h
      have hw : ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 := by
        have := congrArg BitVec.toNat h
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x),
          show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl] at this
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, hw]; exact v1
    -- off `0 < x < 1`
    have off : ∀ x : Binary64,
        ¬ ((ExecFloat.Binary.ofNatBits 0 : Binary64) < x ∧ x < ExecFloat.Binary.ofNatBits wOne) →
        ltF m true Mathri.Log.F64.CR.FastData.P Mathri.Log.F64.CR.NoFma.Data.N x =
          if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < 1 then
            ExecFloat.Binary.ofNatBits 0xfff0000000000000
          else if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64 then
            ExecFloat.Binary.ofNatBits 0x7ff0000000000000
          else ExecFloat.Binary.ofNatBits 0x7ff8000000000000 := by
      intro x h
      unfold ltF
      dsimp only
      rw [ite_eq_right]
      · simp only [decide_eq_true_eq]
      · intro hh
        obtain ⟨fx, h0, h1⟩ := (ltOk_iff x).1 hh
        exact h (by rw [lt_iff fz fx, lt_iff fx f1, vz, v1]; exact ⟨h0, h1⟩)
    have out : ∀ x : Binary64, Fin64 x → ¬ (0 < val x ∧ val x < 1) →
        ¬ ((ExecFloat.Binary.ofNatBits 0 : Binary64) < x ∧ x < ExecFloat.Binary.ofNatBits wOne) := by
      intro x hx h
      rw [lt_iff fz hx, lt_iff hx f1, vz, v1]
      exact h
    -- an infinity or a NaN
    have nf : ∀ x : Binary64, ¬ Fin64 x →
        ExecFloat.Binary.isNaN (ltF m true Mathri.Log.F64.CR.FastData.P Mathri.Log.F64.CR.NoFma.Data.N x) =
          true := by
      intro x hx
      have big : 0x7ff0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
        not_lt.1 (mt fin_of_magword hx)
      have c : ¬ ((ExecFloat.Binary.ofNatBits 0 : Binary64) < x ∧ x < ExecFloat.Binary.ofNatBits wOne) := by
        rintro ⟨c1, c2⟩
        by_cases hN : ExecFloat.Binary.isNaN x = true
        · exact ExecFloat.Binary.not_lt_of_isNaN (Or.inr hN) c1
        have hN' : ExecFloat.Binary.isNaN x = false := by simpa using hN
        have wi := word_inf (Bool.eq_false_iff.2 hx) hN'
        have lt := toNatBits_lt64 x
        rcases (by omega : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 ∨
            ExecFloat.Binary.toNatBits x = 0xfff0000000000000) with h | h
        · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h] at c2
          exact absurd c2 (by decide +kernel)
        · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h] at c1
          exact absurd c1 (by decide +kernel)
      have a : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < 1 := by
        rw [word64_abs_toNat]; omega
      have b : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) ≠ 0x3ff0000000000000#64 := by
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x),
          show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl] at this
        omega
      rw [off x c, ite_eq_right a, ite_eq_right b]
      decide
    have zw : ∀ x : Binary64, Fin64 x → val x = 0 →
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < 1 := by
      intro x hx h
      rw [word64_abs_toNat]
      by_contra c
      exact val_ne_zero_of_word hx (by omega) h
    refine ⟨fun x hx hd => ?_, ?_, ?_, ?_, ?_⟩
    · show Fin64 (Fn1D.runAlt64 _ (ltFn _ _ _ _) _ m x) ∧
        |val (Fn1D.runAlt64 _ (ltFn _ _ _ _) _ m x) - _| ≤ _
      by_cases hn : m = .nearest
      · rw [other x hn]; exact hf.1 x hx hd
      · rw [run x hn, show P2.Inst.logit_p2.p = 2 from rfl,
          show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
        exact ltF_spec hx hd.1 hd.2
    · intro x hx
      show ExecFloat.Binary.isNaN (Fn1D.runAlt64 _ (ltFn _ _ _ _) _ m x) = true
      by_cases hn : m = .nearest
      · rw [other x hn]; exact hf.2.1 x hx
      by_cases hfin : Fin64 x
      · rw [run x hn, off x (out x hfin (fun c => hx ⟨hfin, c.1.le, c.2.le⟩))]
        have a : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < 1 := by
          intro c
          rw [word64_abs_toNat] at c
          have v0 := (zero_of_magword (x := x) (by omega)).2
          exact hx ⟨hfin, v0.ge, v0.le.trans zero_le_one⟩
        have b : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) ≠ 0x3ff0000000000000#64 := by
          intro c
          have v := word1 x c
          exact hx ⟨hfin, by rw [v]; exact zero_le_one, v.le⟩
        rw [ite_eq_right a, ite_eq_right b]
        decide
      · rw [run x hn]; exact nf x hfin
    · intro x hx h
      show Fn1D.runAlt64 _ (ltFn _ _ _ _) _ m x = _
      by_cases hn : m = .nearest
      · rw [other x hn]; exact hf.2.2.1 x hx h
      rw [run x hn, off x (out x hx (by rw [h]; exact fun c => lt_irrefl _ c.1)), ite_eq_left (zw x hx h)]
      rfl
    · show Fn1D.runAlt64 _ (ltFn _ _ _ _) _ m _ = _
      by_cases hn : m = .nearest
      · rw [other _ hn]; exact hf.2.2.2.1
      have w : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) =
          0x3ff0000000000000 := toNatBits_ofNatBits64 _ (by norm_num)
      have f1' : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) := f1
      rw [run _ hn, off _ (out _ f1' (fun c => by
        rw [show val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 from v1] at c
        exact lt_irrefl _ c.2)), w, ite_eq_right (by decide), ite_eq_left (by rfl)]
      rfl
    · show Fn1D.runAlt64 _ (ltFn _ _ _ _) _ m _ = _
      by_cases hn : m = .nearest
      · rw [other _ hn]; exact hf.2.2.2.2
      obtain ⟨fh, vh⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
      push_cast at vh
      have w : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) =
          0x3fe0000000000000 := toNatBits_ofNatBits64 _ (by norm_num)
      rw [run _ hn]
      have U := lg_u m fh (by rw [vh]; norm_num) (by rw [vh]; norm_num)
      unfold ltF
      dsimp only
      rw [ite_eq_left ((ltOk_iff _).2 ⟨fh, by rw [vh]; norm_num, by rw [vh]; norm_num⟩)]
      obtain ⟨hn', hz'⟩ := U.2.2 vh
      rw [ite_eq_left (decide_eq_true hn'), ite_eq_left (decide_eq_true hz')]
      rfl
  theorem_ := "Mathri.Special.Logistic.F64.AnyMode.lt2"

end Mathri.Special.Logistic.F64.AnyMode
