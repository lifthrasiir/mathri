/-
`erff` where its cells end, around another program (docs/erff.md): from `|x| = 2009/512` on, finite,

    `erffShellFn`:     (float)±(1 - 2^-40), which rounds as erf x in every mode
    `erffInShellFn`:   [1 - 2^-24, 1], or [-1, -(1 - 2^-24)]

and elsewhere the program `g`. Both keep `g`'s promise in every mode. The SPMD versions of a program that
calls them choose the constants, and run `g` only for a lane that needs it.
-/
module

public import Mathri.Erf.F32.Fn
public import Mathri.Erf.F32.IN.Row.Fn
public import Mathri.Erf.Spec
public import Mathri.F32.EndsEx
import Mathri.Erf.F32.CR.Spec
import Mathri.Erf.F32.IN.CellSpec
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F32 FloatLib.Floats
open FloatLib.Numerics (erf)

/-- Finite and from `2009/512` on, on the word `ux`. -/
def shellW (ux : BitVec 32) : Prop :=
  ((ux &&& 0x7fffffff#32) - 0x407b2000#32).toNat < 0x3f04e000

instance (ux : BitVec 32) : Decidable (shellW ux) := by unfold shellW; infer_instance

/-- The same, on `[ux, x]`. -/
def shellIR : Exp [.u32, .f32] .bool :=
  .ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x407b2000#32)) (.word 0x3f04e000#32)

/-- The rounding of `±(1 - 2^-40)`, elsewhere `g`. -/
def erffShellFn (g : Fn1) (slow name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0)) <|
    .note (.rem "2009/512 <= |x|, finite: +-(1 - 2^-40) rounds as erf(x). Else the whole program.") <|
    .ite shellIR (.rnd (.opq64 (.ite (.ult (v# 0) (.word 0x80000000#32)) (.f64 wOneM) (.f64 wMOneM))))
      (.call (ps := [.f32]) (params := ["x"]) slow .dontCare g.body (.tcons (v# 1) .tnil))⟩

/-- The ends next to `±1`, elsewhere `g`'s. -/
def erffInShellFn (g : Fn1I) (slow name : String) : Fn1I :=
  ⟨name, .let_ "ux" (.bits (v# 0)) <|
    .note (.rem "2009/512 <= |x|, finite: [1 - 2^-24, 1] with the sign of x. Else the whole program.") <|
    .ite shellIR (.ite (.ult (v# 0) (.word 0x80000000#32)) (endsWIR 0x3f7fffff#32 0x3f800000#32)
        (endsWIR 0xbf800000#32 0xbf7fffff#32))
      (dirCallI g slow (v# 1))⟩

/-- The word of `x`. -/
abbrev w32 (x : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)

theorem erffShellFn_runM (g : Fn1) (slow name : String) (m : IR.Mode) (x : Binary32) :
    (erffShellFn g slow name).runM m x =
      if shellW (w32 x) then F64.rndM m (if ExecFloat.Binary.toNatBits x < 0x80000000 then F64.f64w wOneM
        else F64.f64w wMOneM) else g.runM m x := by
  unfold Fn1.runM erffShellFn shellIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, word32_toNat]
  rfl

theorem erffInShellFn_runM (g : Fn1I) (slow name : String) (m : IR.Mode) (x : Binary32) :
    (erffInShellFn g slow name).runM m x =
      if shellW (w32 x) then
        if ExecFloat.Binary.toNatBits x < 0x80000000 then
          (ExecFloat.Binary.ofNatBits 0x3f7fffff, ExecFloat.Binary.ofNatBits 0x3f800000)
        else (ExecFloat.Binary.ofNatBits 0xbf800000, ExecFloat.Binary.ofNatBits 0xbf7fffff)
      else g.runM m x := by
  unfold Fn1I.runM erffInShellFn shellIR dirCallI shellW
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, word32_toNat]
  split_ifs <;> first | rfl | contradiction

/-- What the test says of `x`. -/
theorem shellW_spec {x : Binary32} (h : shellW (w32 x)) :
    Fin32 x ∧ val x ≠ 0 ∧ 2009 / 512 ≤ |val x| := by
  have hb := bits32_lt x
  unfold shellW at h
  rw [BitVec.toNat_sub, word_abs_toNat _ hb] at h
  have h' : 0x407b2000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
    norm_num at h; omega
  have hx : Fin32 x := (fin_iff_word x).2 (by omega)
  have c := word_cmp32 hx (c := 0x407b2000) (by norm_num)
  rw [show wordAbs32 0x407b2000 = 2009 / 512 by unfold wordAbs32; norm_num] at c
  have hv : 2009 / 512 ≤ |val x| := by
    rcases h'.1.eq_or_lt with e | e
    · exact (c.2.1 e.symm).ge
    · exact (c.2.2 e).le
  exact ⟨hx, fun e => by rw [e, abs_zero] at hv; norm_num at hv, hv⟩

/-- **The shell** rounds correctly in every mode in which `g` does. -/
theorem erffShellFn_spec {g : Fn1} {m : IR.Mode} (hg : ErfSpec32RM m (g.runM m)) (slow name : String) :
    ErfSpec32RM m ((erffShellFn g slow name).runM m) := by
  rw [show (erffShellFn g slow name).runM m = _ from funext (erffShellFn_runM g slow name m)]
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have off : ∀ x : Binary32, ¬ (Fin32 x ∧ val x ≠ 0) → ¬ shellW (w32 x) := fun x hx h =>
    hx ⟨(shellW_spec h).1, (shellW_spec h).2.1⟩
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩ <;> dsimp only
  · by_cases h : shellW (w32 x)
    · rw [ite_eq_left h]; exact erf_big_isRound m hx h0 (shellW_spec h).2.2
    · rw [ite_eq_right h]; exact g1 x hx h0
  · rw [ite_eq_right (off x fun h => nan_not_fin hx h.1)]; exact g2 x hx
  · rw [ite_eq_right (off _ fun h => absurd h.1 (by decide))]; exact g3
  · rw [ite_eq_right (off _ fun h => absurd h.1 (by decide))]; exact g4
  · rw [ite_eq_right (off x fun h => h.2 h0)]; exact g5 x hx h0

/-- **The shell** encloses in every mode in which `g` does. -/
theorem erffInShellFn_spec {g : Fn1I} {m : IR.Mode} (hg : ErfSpec32In (g.runM m)) (slow name : String) :
    ErfSpec32In ((erffInShellFn g slow name).runM m) := by
  rw [show (erffInShellFn g slow name).runM m = _ from funext (erffInShellFn_runM g slow name m)]
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have off : ∀ x : Binary32, ¬ (Fin32 x ∧ val x ≠ 0) → ¬ shellW (w32 x) := fun x hx h =>
    hx ⟨(shellW_spec h).1, (shellW_spec h).2.1⟩
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> dsimp only
  · by_cases h : shellW (w32 x)
    · rw [ite_eq_left h]
      have := erfIn_big m hx (shellW_spec h).2.1 (shellW_spec h).2.2
      split_ifs at this ⊢ with hs <;> exact this
    · rw [ite_eq_right h]; exact g1 x hx
  · rw [ite_eq_right (off _ fun h => absurd h.1 (by decide))]; exact g2
  · rw [ite_eq_right (off _ fun h => absurd h.1 (by decide))]; exact g3
  · rw [ite_eq_right (off x fun h => nan_not_fin hx h.1)]; exact g4 x hx
  · rw [ite_eq_right (off x fun h => h.2 h0)]; exact g5 x hx h0

end Mathri.Erf
