/-
The core of `compoundnf_in` as MathriIR (`cmINMagIR`), in the context `[n, x]`, and its evaluation:
the model `Mathri.Compoundn.cmIN` around the slow path `cmSlowInIR` (`cmINCallIR_ok`).

The core is `compoundnf_cr`'s (`Mathri.Compoundn.cmCRMagIR`) with the arm `n = 1` in front
(`cmOneInIR`) and Ziv's test for intervals (`cmZivIn`) in place of Ziv's test.
-/
module

public import Mathri.Compoundn.F32.IN.Core
public import Mathri.Compoundn.F32.IN.SlowIR
public import Mathri.Compoundn.F32.Fn
public import Mathri.Pow.F32.IN.Fn
import Mathri.Pow.ShellN

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Pow
open Mathri.Exp2 (wSH)
open Mathri.F32 (wordOf)
open Mathri.Log2 (L2Words CPWords)
open Ev

/-! ## The programs -/

/-- `cmTailW` on the binary64 in front of the context. -/
def cmTailWIR {Γ : List Ty} : Exp (.f64 :: Γ) .u32 :=
  -- c: [c, z, …]; w: [w, c, z, …]; ce: [ce, w, c, z, …]
  .note (.rem "Lower end of the interval around the exact value z: round to c and step down") <|
  .note (.rem "one float if c > z. The top bit marks that c equals z.") <|
  .let_ "c" (.rnd (v# 0))
  (.let_ "w" (.bits (v# 0))
  (.let_ "ce" (.ext (v# 1))
  (.ite (.lt64 (v# 0) (v# 3)) (v# 1)
    (.ite (.lt64 (v# 3) (v# 0)) (.isub (v# 1) (.word 1#32)) (.or (v# 1) (.word 0x80000000#32))))))

theorem cmTailWIR_eval (pool : ℕ → Binary32) {Γ : List Ty} (z : Binary64) (ρ : Env Γ) :
    (cmTailWIR (Γ := Γ)).evalP pool (.cons z ρ) = cmTailW z := rfl

/-- `n = 1`, in the context `[n, x]`. -/
def cmOneInIR : Exp [.u64, .f32] .u32 :=
  .note (.rem "n = 1: enclose 1 + x.") <|
  .let_ "B" (.bits (v# 1))
  -- B: [B, n, x]
  (.ite (.ult (.isub (v# 0) (.word 0x5a000000#32)) (.word 0x26000000#32)) (v# 0)
  (.note (.rem "|x| < 2^-29: the lower end of 1 + x is 1 for x >= 0, the float below 1 for x") <|
   .note (.rem "< 0. (For x >= 2^53, above, it is x itself.)") <|
   .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x31000000#32))
    (.ite (.ult (v# 0) (.word 0x80000000#32)) (.word 0x3f800000#32) (.word 0x3f7fffff#32))
  (.let_ "z" (.add64 (.f64 wOne64) (.ext (v# 2))) cmTailWIR)))

theorem cmOneInIR_eval (pool : ℕ → Binary32) (x : Binary32) (n : BitVec 64) :
    cmOneInIR.evalP pool (.cons n (.cons x .nil)) = cmOneIn x := by
  unfold cmOneInIR cmOneIn
  simp only [ev_let, ev_note, ev_bits, ev_ite, ev_ult, ev_word, ev_var, Env.get, ev_and, ev_isub, ev_add64,
    ev_f64, ev_ext, decide_eq_true_eq]
  rw [cmTailWIR_eval]
  generalize cmTailW (f64w wOne64 + extF x) = r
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
  have e31 : (822083584#32 : BitVec 32).toNat = 822083584 := rfl
  have e2 : (2147483648#32 : BitVec 32).toNat = 2 ^ 31 := rfl
  simp only [c_big, c_and, e31, e2, hwx]

/-- Ziv's test for intervals, in the context `[e, sb, r, s, t, L, n, x]`. -/
def cmZivInIR (D : PAccData) :
    Exp [.f64, .u64, .f64, .f64, .f64, .f64, .u64, .f32] .u32 :=
  .note (.rem "Ziv's test: if e, within its error bound, is clear of the rounded value c, the") <|
  .note (.rem "lower end is c or the float below it; else take the slow path. A too large e") <|
  .note (.rem "gives the word 0x7f800000.") <|
  .ite (.lt64 (v# 0) (.f64 wOvf))
    -- c: [c, e, …]; w: [w, c, e, …]
    (.let_ "c" (.rnd (v# 0))
    (.let_ "w" (.bits (v# 0))
    (.ite (.lt64 (.ext (v# 1)) (.mul64 (v# 2) (.f64 wClo))) (v# 0)
      (.ite (.lt64 (.mul64 (v# 2) (.f64 wChi)) (.ext (v# 1))) (.isub (v# 0) (.word 1#32))
        (cmSlowInIR D (v# 9) (v# 8))))))
    (.word 0x7f800000#32)

/-- The core of `compoundnf_in` around the exponential core `ec` (on `[sb, r, …]`), in the
context `[n, x]`. -/
def cmINMagIR (lname kname : String) (W : L2Words) (C : CPWords)
    (ec : ∀ {Γ : List Ty}, Exp (.u64 :: .f64 :: Γ) .f64) (D : PAccData) : Exp [.u64, .f32] .u32 :=
  .note (.rem "Enclosure of (1 + x)^n. n = 1 is handled apart.") <|
  .ite (.eq (v# 0) (.word 1#64)) cmOneInIR
  -- L: [n, x]
  (.note (.rem "\nOtherwise (1 + x)^n = 2^t with t = n*log2(1 + x).") <|
   .let_ "L" (.call (ps := [.f32, .u32]) (params := ["x", "ux"]) lname .hot (cmLIR kname W C)
    (.tcons (v# 1) (.tcons (.bits (v# 1)) .tnil)))
  -- t: [L, n, x]
  (.let_ "t" (.mul64 (.cvt64 (v# 1)) (v# 0))
  -- [t, L, n, x]
  (.note (.rem "t < -151: the lower end is 0. t >= 128: the overflow word.") <|
   .ite (.lt64 (v# 0) (.f64 wM151)) (.word 0#32)
    (.ite (.lt64 (v# 0) (.f64 w128))
      -- s: [t, …]; r: [s, t, …]; sb: [r, s, t, …]
      (.note (.rem "\ne = 2^t by the core of exp2f: s = t + shifter splits t; r is the rest.") <|
       .let_ "s" (.add64 (v# 0) (.f64 wSH))
      (.let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH)))
      (.let_ "sb" (.bits64 (v# 1))
      -- e: [sb, r, s, t, L, n, x]
      (.let_ "e" ec (cmZivInIR D)))))
      (.word 0x7f800000#32)))))

/-- The call of the core on `(x, n)`. -/
def cmINCallIR (name lname kname : String) (W : L2Words) (C : CPWords)
    (ec : ∀ {Γ : List Ty}, Exp (.u64 :: .f64 :: Γ) .f64) (D : PAccData) {Γ : List Ty}
    (x : Exp Γ .f32) (n : Exp Γ .u64) : Exp Γ .u32 :=
  .call (ps := [.f32, .u64]) (params := ["x", "n"]) name .hot (cmINMagIR lname kname W C ec D)
    (.tcons x (.tcons n .tnil))

theorem cmINCallIR_ok (name lname kname : String) (W : L2Words) (C : CPWords)
    {ec : ∀ {Γ : List Ty}, Exp (.u64 :: .f64 :: Γ) .f64} {ecF : BitVec 64 → Binary64 → Binary64}
    (hec : ∀ {Γ : List Ty} (sb : BitVec 64) (r : Binary64) (ρ : Env Γ),
      (ec (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons sb (.cons r ρ)) = ecF sb r)
    (D : PAccData) :
    CmMagOK (fun x n => cmINCallIR name lname kname W C ec D x n) (cmIN W C ecF (cmSlowInF D)) := by
  intro Γ x n ρ
  simp only [cmINCallIR, cmINMagIR, cmZivInIR, ev_call2, ev_call2', ev_let, ev_note, ev_var, Env.get,
    ev_bits, ev_mul64, ev_cvt64, ev_ite, ev_lt64, ev_f64, ev_word, ev_add64, ev_sub64, ev_bits64,
    ev_rnd, ev_ext, ev_eq, ev_isub, cmSlowInIR_eval, cmLIR_eval, hec, cmOneInIR_eval]
  rfl

end Mathri.Compoundn
