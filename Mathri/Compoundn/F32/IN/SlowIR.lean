/-
The slow path of `compoundnf_in` as MathriIR (`cmSlowInIR`), in the context `[n, x]`, and its
evaluation: the model `Mathri.Compoundn.cmSlowIn` where the fast path hands over
(`cmSlowInBody_eval`).

The arm `x ≥ 2^53` is the C function `compoundnf_big_in` (`cmBigInBody`, on `cmBigZIR` of
`compoundnf_cr`); arms (a) and (b) are `compoundnf_cr`'s (`Mathri.Compoundn.cmAccPart`, the C
functions `compoundnf_acc_a` and `compoundnf_acc_b`), whose high word is the interval word.
-/
module

public import Mathri.Compoundn.F32.CR.SlowIR
public import Mathri.Compoundn.F32.IN.Slow
import Mathri.Pow.ShellN
import Mathri.F32.Cmp
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats Mathri.Pow
open Mathri.F32 (wordOf)
open Mathri.Log2 (L64Words L64Inst L64AccData L64AccOK)
open Ev

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `cmCellW` on the binary64 in front of the context. -/
def cmCellWIR {Γ : List Ty} : Exp (.f64 :: Γ) .u32 :=
  -- c: [c, z, …]; w: [w, c, z, …]
  .note (.rem "Lower end of the interval around (1 + x)^n, which is near z and not a") <|
  .note (.rem "binary32: the word w of c = z rounded, or the word below when c > z.") <|
  .let_ "c" (.rnd (v# 0))
  (.let_ "w" (.bits (v# 0))
  (.let_ "wm" (.isub (v# 0) (.word 1#32))
  -- [w - 1, w, c, z, …]
  (.ite (.lt64 (v# 3) (.ext (v# 2))) (v# 0) (v# 1))))

theorem cmCellWIR_eval (pool : ℕ → Binary32) {Γ : List Ty} (z : Binary64) (ρ : Env Γ) :
    (cmCellWIR (Γ := Γ)).evalP pool (.cons z ρ) = cmCellW z := rfl

/-- The arm `x ≥ 2^53`, in the context `[n, x]`. -/
def cmBigInBody : Exp [.u64, .f32] .u32 :=
  -- z: [n, x]
  .let_ "z" cmBigZIR
  -- [z, n, x]
  (.note (.rem "x >= 2^53: enclose from z for n = -1, for n = -2 below the bound 0x64b504f4") <|
   .note (.rem "and for n = 2 below 2^64. Otherwise (1 + x)^n is outside the binary32 range.") <|
   .ite (.ite (.eq (v# 1) (.word 0xffffffffffffffff#64)) (.bconst true)
      (.ite (.eq (v# 1) (.word 0xfffffffffffffffe#64)) (.ult (.bits (v# 2)) (.word 0x64b504f4#32))
        (.ite (.eq (v# 1) (.word 2#64)) (.ult (.bits (v# 2)) (.word 0x5f800000#32))
          (.bconst false))))
    cmCellWIR
    (.ite (.eq (v# 1) (.word 0xfffffffffffffffe#64)) (.word 0#32) (.word 0x7f800000#32)))

theorem cmBigInBody_eval (pool : ℕ → Binary32) (x : Binary32) (n : BitVec 64) :
    cmBigInBody.evalP pool (.cons n (.cons x .nil)) =
      if n.toInt = -1 ∨ (n.toInt = -2 ∧ ExecFloat.Binary.toNatBits x < 0x64b504f4) ∨
          (n.toInt = 2 ∧ ExecFloat.Binary.toNatBits x < 0x5f800000) then
        cmCellW (cmBig n.toInt x)
      else if n.toInt = -2 then 0#32 else 0x7f800000#32 := by
  have e1 := toInt_eq n 0xffffffffffffffff#64 (-1) rfl
  have e2 := toInt_eq n 2#64 2 rfl
  have e3 := toInt_eq n 0xfffffffffffffffe#64 (-2) rfl
  -- `simp` with `cmCellWIR_eval` exhausts memory: rewrite it, then hide `cmCellW (cmBig …)`
  unfold cmBigInBody
  simp only [ev_let, ev_note, ev_ite, ev_eq, ev_word, ev_var, Env.get, ev_ult, ev_bits, ev_bconst,
    cmBigZIR_eval]
  rw [cmCellWIR_eval]
  generalize cmCellW (cmBig n.toInt x) = r
  simp only [decide_eq_true_eq, F32.wordOf_toNat, e1, e2, e3]
  have h5 : (1602224128#32 : BitVec 32).toNat = 0x5f800000 := rfl
  have h6 : (1689584884#32 : BitVec 32).toNat = 0x64b504f4 := rfl
  rw [h5, h6]
  by_cases d1 : n = 0xffffffffffffffff#64
  · simp [d1]
  by_cases d3 : n = 0xfffffffffffffffe#64
  · simp [d3]
  by_cases d2 : n = 2#64
  · simp [d2]
  simp [d1, d2, d3]

/-- The slow path of `compoundnf_in`, in the context `[n, x]`. -/
def cmSlowInBody (D : PAccData) : Exp [.u64, .f32] .u32 :=
  .note (.rem "Interval slow path, for inputs that the fast path cannot decide.") <|
  .let_ "B" (.bits (v# 1))
  -- B: [B, n, x]
  (.note (.rem "\nx >= 2^53, where 1 + x is not exact in binary64.") <|
   .ite (.ult (.isub (v# 0) (.word 0x5a000000#32)) (.word 0x26000000#32))
    (.call (ps := [.f32, .u64]) (params := ["x", "n"]) "compoundnf_big_in" .cold cmBigInBody
      (.tcons (v# 2) (.tcons (v# 1) .tnil)))
  (.let_ "a" (.and (v# 0) (.word 0x7fffffff#32))
  -- a: [a, B, n, x]
  (.note (.rem "\n|x| < 2^-89: (1 + x)^n is next to 1; the lower end is 1 if it lies above 1 (x") <|
   .note (.rem "and n of the same sign), else the float below 1.") <|
   .ite (.ult (v# 0) (.word 0x13000000#32))
    (.ite (.ult (v# 1) (.word 0x80000000#32))
      (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 2)) (.word 0x3f7fffff#32) (.word 0x3f800000#32))
      (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 2)) (.word 0x3f800000#32) (.word 0x3f7fffff#32)))
  (.note (.rem "Y = |n|; E = 1075, plus 2048 when n < 0. The high half of the accurate path's") <|
   .note (.rem "result is the interval word.") <|
   .let_ "Y" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 2)) (.isub (.word 0#64) (v# 2)) (v# 2))
  -- Y: [Y, a, B, n, x]
  (.let_ "E" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 3)) (.word 3123#64) (.word 1075#64))
  -- E: [E, Y, a, B, n, x]
  (.trunc (.shr (cmAccPart D) 32)))))))

/-- The slow path as a cold call on `x`, `n` (irreducible: its evaluation is
`cmSlowInIR_eval`). -/
@[irreducible] def cmSlowInIR (D : PAccData) {Γ : List Ty} (x : Exp Γ .f32) (n : Exp Γ .u64) :
    Exp Γ .u32 :=
  .call (ps := [.f32, .u64]) (params := ["x", "n"]) "compoundnf_slow_in" .cold (cmSlowInBody D)
    (.tcons x (.tcons n .tnil))

/-- The slow path's word on `x`, `n`. -/
def cmSlowInF (D : PAccData) (x : Binary32) (n : BitVec 64) : BitVec 32 :=
  (cmSlowInBody D).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))

theorem cmSlowInIR_eval (D : PAccData) {Γ : List Ty} (x : Exp Γ .f32) (n : Exp Γ .u64)
    (ρ : Env Γ) :
    (cmSlowInIR D x n).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      cmSlowInF D (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  unfold cmSlowInF cmSlowInIR
  exact ev_call2 _ ρ _ _ _ _ _

/-- `(ow V >>> 32).setWidth 32` is the high word of `V`. -/
private theorem ow_hi (V : ℕ) : (ow V >>> 32).setWidth 32 = BitVec.ofNat 32 (V / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 64 = 2 ^ 32 * 2 ^ 32 by norm_num,
    Nat.mod_mul_right_div_self, Nat.mod_mod]

/-- **The slow path of `compoundnf_in` in MathriIR is `cmSlowIn`** where the fast path hands
over. -/
theorem cmSlowInBody_eval {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {x : Binary32} {n : BitVec 64} (hd : CompoundnDom32 x n)
    (ht1 : -152 ≤ (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x))
    (ht2 : (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x) ≤ 1289 / 10) :
    (cmSlowInBody D).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      cmSlowIn D x n := by
  unfold cmSlowIn
  dsimp only
  simp only [cmSlowInBody, ev_let, ev_note, ev_bits, ev_ite, ev_ult, ev_word, ev_var, Env.get, ev_and,
    ev_isub, ev_trunc, ev_shr, ev_call2, decide_eq_true_eq]
  set B := ExecFloat.Binary.toNatBits x with hB
  have hBl : B < 2 ^ 32 := F32.bits32_lt x
  have hwx : (wordOf x).toNat = B := F32.wordOf_toNat x
  have c_big : (wordOf x - 1509949440#32).toNat < (637534208#32).toNat ↔
      (1509949440 ≤ B ∧ B < 2 ^ 31) := by
    rw [BitVec.toNat_sub, hwx]; simp only [BitVec.toNat_ofNat]; omega
  have c_and : (wordOf x &&& 2147483647#32).toNat = B % 2 ^ 31 := by
    rw [BitVec.toNat_and, hwx]
    have e : (2147483647#32 : BitVec 32).toNat = 2 ^ 31 - 1 := rfl
    rw [e, Nat.and_two_pow_sub_one_eq_mod]
  have e13 : (318767104#32 : BitVec 32).toNat = 318767104 := rfl
  have e31 : (2147483648#32 : BitVec 32).toNat = 2 ^ 31 := rfl
  simp only [c_big, c_and, e13, hwx, e31]
  by_cases h2 : 1509949440 ≤ B ∧ B < 2 ^ 31
  · rw [ite_eq_left h2, ite_eq_left h2]; exact cmBigInBody_eval _ x n
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h4 : B % 2 ^ 31 < 318767104
  · rw [ite_eq_left h4, ite_eq_left h4]
    have hc : ((9223372036854775807#64 : BitVec 64).toNat < n.toNat) ↔ n.toInt < 0 :=
      Mathri.Pow.nneg_iff n
    simp only [hc]
    by_cases hs : B < 2 ^ 31
    · have d1 : decide (2 ^ 31 ≤ B) = false := decide_eq_false (by omega)
      rw [ite_eq_left hs, d1]
      by_cases hN : n.toInt < 0
      · rw [ite_eq_left hN, decide_eq_true hN]; rfl
      · rw [ite_eq_right hN, decide_eq_false hN]; rfl
    · have d1 : decide (2 ^ 31 ≤ B) = true := decide_eq_true (by omega)
      rw [ite_eq_right hs, d1]
      by_cases hN : n.toInt < 0
      · rw [ite_eq_left hN, decide_eq_true hN]; rfl
      · rw [ite_eq_right hN, decide_eq_false hN]; rfl
  rw [ite_eq_right h4, ite_eq_right h4]
  obtain ⟨eY, eE⟩ := cm_YE n
  rw [cmAccPart_eval hI hDL hD hRn hLin hd ht1 ht2 h2 h4 eY eE, ow_hi, cmFromT2_hi]

end Mathri.Compoundn
