/-
An FMA-free shell for the directed-mode fallback of the binary32 exponentials.
Most inputs need only one of (i) the ordinary kernel, including its exception table,
(ii) the rounding of 1+x, (iii) the specified results at the ends of the range.
The kernel test combines both cutoffs, using the sign to pick the right upper bound.
-/
module

public import Mathri.Exp2.F32.AnyMode.CRSel
public import Mathri.Exp2.F32.CR.Fn
import Mathri.F32.Word
import Mathri.F32.Cmp
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats

def directScalarEdge (tiny : Nat) : Exp [.u32, .f32] .f32 :=
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.note (.rem "Round 1+x on tiny inputs. Narrow a large or small power of two to raise the range flag.") <|
      .let_ "b" (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 tiny)))
        (.f64 wOne64)
        (.ite (.ult (v# 0) (.word 0x80000000#32)) (.f64 wCPBig) (.f64 wCPTiny))) <|
      .let_ "y" (.rnd (.add64 (v# 0) (.ite (.ult (.and (v# 1) (.word 0x7fffffff#32))
        (.word (BitVec.ofNat 32 tiny))) (.ext (v# 2)) (.f64 0)))) <|
      .ite (.ult (.and (v# 2) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 tiny))) (v# 0)
        (.ite (.ult (v# 2) (.word 0x80000000#32)) (.ofBits (.word 0x7f800000#32)) (.f32 0)))
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x7f800000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.f32 0)
        (.ofBits (.word 0x7fc00000#32))))

def directVectorEdge (tiny : Nat) : Exp [.u32, .f32] .f32 :=
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 tiny)))
    (.rnd (.add64 (.f64 wOne64) (.ext (v# 1))))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (.ite (.ult (v# 0) (.word 0x80000000#32))
        (.flag .overflow (.f32 0x7f000000) (.ofBits (.word 0x7f800000#32)))
        (.flag .underflow (.f32 1) (.f32 0)))
      (.ite (.eq (v# 0) (.word 0x7f800000#32))
        (.ofBits (.word 0x7f800000#32))
        (.ite (.eq (v# 0) (.word 0xff800000#32)) (.f32 0)
          (.ofBits (.word 0x7fc00000#32)))))

/-- Absolute arguments in [tiny,hi) for positive signs and [tiny,lo−2^31] for negative signs.
Give the common path a likely hint where this is the first test. -/
def directBody (scalar hint : Bool) (tiny hi lo : Nat) (core : Exp [.u32, .f32] .f32) :
    Exp [.u32, .f32] .f32 :=
  let lim : Exp [.u32, .f32] .u32 :=
    .ite (.ult (v# 0) (.word 0x80000000#32)) (.word (BitVec.ofNat 32 (hi - tiny)))
      (.word (BitVec.ofNat 32 (lo + 1 - 2 ^ 31 - tiny)))
  let inside : Exp [.u32, .f32] .bool :=
    .ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 tiny))) lim
  .ite (if hint then .expect inside true else inside) core
    (if scalar then directScalarEdge tiny else directVectorEdge tiny)

/-- The directed-mode work version with no separate hot path. -/
def directFn (scalar : Bool) (tiny hi lo : Nat) (core : Exp [.u32, .f32] .f32)
    (name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0)) <|
    .note (.rem "Use the kernel between the tiny and overflow or underflow thresholds.") <|
    directBody scalar true tiny hi lo core⟩

/-- The subtract-and-compare test for one sign. -/
theorem direct_test {u a b : ℕ} (hu : u < 2 ^ 32) (ha : a ≤ b) (hb : b < 2 ^ 32) :
    ((BitVec.ofNat 32 u - BitVec.ofNat 32 a).toNat < (BitVec.ofNat 32 (b - a)).toNat ↔
      a ≤ u ∧ u < b) := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt (by omega : a < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b - a < 2 ^ 32)]
  omega

/-- The kernel test accepts exactly the interior non-tiny arguments. -/
theorem direct_inside {u tiny hi lo : ℕ} (hu : u < 2 ^ 32)
    (ht : tiny ≤ hi) (ht' : 2 ^ 31 + tiny ≤ lo) (h1 : hi < 0x7f800000) (l1 : lo < 0xff800000) :
    (((BitVec.ofNat 32 u &&& 0x7fffffff#32) - BitVec.ofNat 32 tiny).toNat <
      (if (BitVec.ofNat 32 u).toNat < (0x80000000#32).toNat then BitVec.ofNat 32 (hi - tiny)
        else BitVec.ofNat 32 (lo + 1 - 2 ^ 31 - tiny)).toNat ↔
      tiny ≤ u % 2 ^ 31 ∧ (u < hi ∨ 2 ^ 31 ≤ u) ∧ u ≤ lo) := by
  have e : BitVec.ofNat 32 u &&& 0x7fffffff#32 = BitVec.ofNat 32 (u % 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [F32.word_abs_toNat _ hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : u % 2 ^ 31 < 2 ^ 32)]
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu,
    show (0x80000000#32).toNat = 2 ^ 31 from rfl]
  split
  · rw [direct_test (by omega) ht (by omega)]
    omega
  · rw [direct_test (by omega) (by omega) (by omega)]
    omega

/-- The tiny rounding and the exception-checked kernel are the only possible finite interior
results. The two choices of edge code have identical values. -/
theorem directBody_evalM (m : Mode) (scalar hint : Bool) {tiny hi lo : ℕ}
    (ht : tiny ≤ hi) (ht' : 2 ^ 31 + tiny ≤ lo)
    (h0 : 2 ^ 23 ≤ hi) (h1 : hi < 0x7f800000)
    (l0 : 2 ^ 31 + 2 ^ 23 ≤ lo) (l1 : lo < 0xff800000)
    (core : Exp [.u32, .f32] .f32) (x : Binary32) :
    (directBody scalar hint tiny hi lo core).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
    e2FGW hi lo (fun x =>
      if ExecFloat.Binary.toNatBits x % 2 ^ 31 < tiny then
        rndM m (add64M m (f64w wOne64) (extM m x))
      else core.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) x := by
  have hu := F32.bits32_lt x
  have hs := direct_inside hu ht ht' h1 l1
  have ht32 : (BitVec.ofNat 32 tiny).toNat = tiny := Nat.mod_eq_of_lt (by omega)
  have hsg : (0x80000000#32).toNat = 2 ^ 31 := rfl
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  have hw : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat =
    ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt hu
  have test : ∀ (cond : Exp [.u32, .f32] .bool) (ρ : Env [.u32, .f32]),
      (if hint then Exp.expect cond true else cond).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        cond.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ := by
    intro cond ρ
    cases hint <;> rfl
  unfold directBody e2FGW
  simp only [test, Exp.evalM, Env.get, decide_eq_true_eq, hs]
  simp only [F32.word_abs_toNat _ hu, hinf]
  by_cases hfin : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000
  · have hxf : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
    obtain ⟨hh, hl⟩ := e2Limits_iff h0 h1 l0 l1 hxf
    rw [ite_eq_left hfin]
    simp only [hh, hl]
    cases scalar <;>
      simp only [Bool.false_eq_true, ↓reduceIte, directScalarEdge, directVectorEdge, Exp.evalM, Env.get,
        decide_eq_true_eq, F32.word_abs_toNat _ hu, hw, ht32, hsg, hinf, hfin] <;>
      split_ifs <;> first | rfl | omega
  · rw [ite_eq_right hfin, ite_eq_right (by omega)]
    cases scalar <;>
      simp only [Bool.false_eq_true, ↓reduceIte, directScalarEdge, directVectorEdge, Exp.evalM, Env.get,
        decide_eq_true_eq, F32.word_abs_toNat _ hu, ht32, hinf, hfin,
        show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < tiny by omega]

end Mathri.Exp2
