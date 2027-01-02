/-
The slow path of the correctly rounded binary64 `sincos`, one function at a time: in round-to-nearest a correctly
rounded program, in a directed mode the end of the interval version, run in the caller's mode, that is the rounding
in that mode (`Mathri.F64.sel`). The mode is read off two sums: `1 + 2^-1022` is above `1` only up, and
`-1 - 2^-1022` below `-1` only down.
-/
module

public import Mathri.F64.Directed
public import Mathri.IR.Mode64
public import Mathri.IR.ModeIn
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- The word of `1 + 2^-1022` in the mode `m`. -/
def upW (m : Mode) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64)
    (ExecFloat.Binary.ofNatBits 0x0010000000000000) m))

/-- The word of `-1 - 2^-1022` in the mode `m`. -/
def downW (m : Mode) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64)
    (ExecFloat.Binary.ofNatBits 0x0010000000000000) m))

private theorem upW_iff {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    (0x3ff0000000000000#64).toNat < (upW m).toNat ↔ m = .up := by
  rcases hm with rfl | rfl | rfl <;> decide +kernel

private theorem downW_iff {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    (0xbff0000000000000#64).toNat < (downW m).toNat ↔ m = .down := by
  rcases hm with rfl | rfl | rfl <;> decide +kernel

/-- `sel` in the caller's mode, a directed one, on `[hi, lo, …]`. -/
def selIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "The end that is the rounding in the caller's mode: 1 + 2^-1022 is above 1 only if it rounds up,\n\
      -1 - 2^-1022 below -1 only if it rounds down; else toward zero.") <|
  .let_ "up" (.ult (.word 0x3ff0000000000000#64) (.bits64 (.add64 (.opq64 (.f64 0x3ff0000000000000)) (.f64 0x0010000000000000))))
  (.let_ "down" (.ult (.word 0xbff0000000000000#64) (.bits64 (.sub64 (.opq64 (.f64 0xbff0000000000000)) (.f64 0x0010000000000000))))
    (.ite (v# 1) (v# 2) (.ite (v# 0) (v# 3)
      (.ite (.ult (.bits64 (v# 3)) (.word 0x8000000000000000#64)) (v# 3) (v# 2)))))

theorem selIR_evalM {Γ : List Ty} {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (pool : Nat → Binary32)
    (hi lo : Binary64) (ρ : Env Γ) :
    (selIR (Γ := Γ)).evalM m pool (.cons hi (.cons lo ρ)) = sel m lo hi := by
  have hu := upW_iff hm
  have hd := downW_iff hm
  have hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lo)).toNat < (0x8000000000000000#64).toNat ↔ signBit lo = false := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 lo), signBit, decide_eq_false_iff_not, not_le]; rfl
  unfold upW at hu
  unfold downW at hd
  simp only [selIR, Exp.evalM, Env.get, decide_eq_true_eq, hu, hd, hs]
  rcases hm with rfl | rfl | rfl <;> simp [sel]
  cases signBit lo <;> rfl

/-- One function in any mode: `rn` in round-to-nearest, else an end of `inF`. -/
def slowFn (name rname iname : String) (rn : Fn1D) (inF : Fn1DI) : Fn1D := ⟨name,
  .ite .isRn (.call (ps := [.f64]) (params := ["x"]) rname .cold rn.body (.tcons (v# 0) .tnil))
    (.unpack (ts := [.f64, .f64]) (names := ["lo", "hi"])
      (.call (ps := [.f64]) (params := ["x"]) iname .cold inF.body (.tcons (v# 0) .tnil)) selIR)⟩

theorem slowFn_nearest (name rname iname : String) (rn : Fn1D) (inF : Fn1DI) (x : Binary64) :
    (slowFn name rname iname rn inF).runM .nearest x = rn.run x := by
  rw [← rn.runM_nearest]
  unfold slowFn Fn1D.runM
  simp only [Exp.evalM, Env.get, decide_true, ite_true]
  rfl

theorem slowFn_directed (name rname iname : String) (rn : Fn1D) (inF : Fn1DI) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x : Binary64) :
    (slowFn name rname iname rn inF).runM m x = sel m (inF.runM m x).1 (inF.runM m x).2 := by
  have hn : m ≠ .nearest := by rintro rfl; simp at hm
  unfold slowFn Fn1D.runM Fn1DI.runM
  simp only [Exp.evalM, Env.get, hn, decide_false, Bool.false_eq_true, ite_false, Env.pushT, List.reverseAux]
  exact selIR_evalM hm _ _ _ _

end Mathri.Special.Sincos
