/-
The slow path of `compoundnf_cr` as MathriIR (`cmSlowIR`), in the context `[n, x]`, and its
evaluation: the model `Mathri.Compoundn.cmSlow` where the fast path hands over (`cmSlowIR_spec`).

The arm `x ≥ 2^53` is the C function `compoundnf_big` (`cmBigBody`); arms (a) and (b) are the word
programs `compoundnf_acc_a`, `compoundnf_acc_b` (`Mathri.Compoundn.cmAccAIR`, `cmAccBIR`), on the
words `W` of `1 + x`, or `a = |x|·2^128` in two words and the sign of `x`, and on `Y = |n|` and
`E = 1075` with the sign of `n` at `2048`.
-/
module

public import Mathri.Compoundn.F32.CR.LinAcc
public import Mathri.Compoundn.F32.CR.Slow
public import Mathri.F64.Split
import Mathri.Pow.F64.CR.AccLog
import Mathri.Pow.F64.CR.AccT
import Mathri.Pow.ShellN
import Mathri.F32.Cmp
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats Mathri.Pow
open Mathri.F32 (wordOf wordAbs32 word_cmp32 val_word_sign)
open Mathri.Log2 (L64Words L64Inst L64AccData L64AccOK l64AccW)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The pieces -/

/-- `cmOne` on `x`. -/
def cmOneIR {Γ : List Ty} (x : Exp Γ .f32) : Exp Γ .u32 :=
  .ite (.lt x (.f32 w2p25)) (.bits (.add (.f32 wOne32) x)) (.bits x)

/-- `cmR25` on `a`: the word plus `2^27`, shifted right and back left by `28`. -/
def cmR25IR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.shl (.shr (.iadd (.bits64 a) (.word 0x8000000#64)) 28) 28)

theorem cmOneIR_eval {Γ : List Ty} (x : Exp Γ .f32) (ρ : Env Γ) :
    (cmOneIR x).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      cmOne (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := rfl

private theorem r25_word {w : ℕ} (hw : w < 2 ^ 64) :
    ((BitVec.ofNat 64 w + 0x8000000#64) >>> 28 <<< 28).toNat =
      (w + 2 ^ 27) % 2 ^ 64 / 2 ^ 28 * 2 ^ 28 := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hw]
  have h1 : (0x8000000#64 : BitVec 64).toNat = 2 ^ 27 := rfl
  rw [h1]
  apply Nat.mod_eq_of_lt
  have := Nat.div_mul_le_self ((w + 2 ^ 27) % 2 ^ 64) (2 ^ 28)
  have := Nat.mod_lt (w + 2 ^ 27) (show 0 < 2 ^ 64 by norm_num)
  omega

theorem cmR25IR_eval (pool : ℕ → Binary32) {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) :
    (cmR25IR a).evalP pool ρ = cmR25 (a.evalP pool ρ) := by
  simp only [cmR25IR, Exp.evalP]
  rw [r25_word (toNatBits_lt64 _)]
  rfl

theorem hiIR_eval (pool : ℕ → Binary32) {Γ : List Ty} (a : Exp Γ .f64) (k : ℕ) (ρ : Env Γ) :
    (NoFma.hiIR a k).evalP pool ρ = NoFma.hi (a.evalP pool ρ) k := rfl

/-! ## `x ≥ 2^53` -/

/-- `cmBig n x`, in the context `[n, x]`. -/
def cmBigZIR : Exp [.u64, .f32] .f64 :=
  -- X: [n, x]
  .note (.rem "x >= 2^53: (1 + x)^n for n = -1, -2 or 2 is x^n times (1 + tiny). Compute it") <|
  .note (.rem "in binary64 and move it to the correct side, so that rounding to binary32 is") <|
  .note (.rem "right.") <|
  .let_ "X" (.ext (v# 1))
  -- a: [X, n, x]
  (.note (.rem "a = x^n: x^2 for n = 2, 1/x for n = -1, 1/x^2 otherwise (n = -2).") <|
   .let_ "a" (.ite (.eq (v# 1) (.word 2#64)) (.mul64 (v# 0) (v# 0))
      (.ite (.eq (v# 1) (.word 0xffffffffffffffff#64)) (.div64 (.f64 wOne64) (v# 0))
        (.div64 (.f64 wOne64) (.mul64 (v# 0) (v# 0)))))
  -- b: [a, X, n, x]
  (.note (.rem "b = a rounded to 25 significant bits, so that the test below is accurate.") <|
   .let_ "b" (cmR25IR (v# 0))
  -- T: [b, a, X, n, x]
  (.let_ "T" (.mul64 (v# 0) (v# 2))
  -- up: [T, b, a, X, n, x]
  (.note (.rem "up: whether (1 + x)^n lies above b. n = 2: x^2 >= b. n = -1: b < 1 - b*x. n =") <|
   .note (.rem "-2: 2*b*x + b*x^2 < 1, with b*x split in two halves in one product.") <|
   .let_ "up" (.ite (.eq (v# 4) (.word 2#64))
      (.ite (.lt64 (.mul64 (v# 3) (v# 3)) (v# 1)) (.bconst false) (.bconst true))
      (.ite (.eq (v# 4) (.word 0xffffffffffffffff#64)) (.lt64 (v# 1) (.sub64 (.f64 wOne64) (v# 0)))
        (.lt64 (.add64 (v# 0) (v# 0))
          (.sub64 (.sub64 (.f64 wOne64) (.mul64 (NoFma.hiIR (v# 0) 27) (v# 3)))
            (.mul64 (.sub64 (v# 0) (NoFma.hiIR (v# 0) 27)) (v# 3))))))
  -- [up, T, b, a, X, n, x]
  (.note (.rem "Return b*(1 + 2^-27) or b*(1 - 2^-27), on the side of the true value.") <|
   .mul64 (v# 2) (.ite (v# 0) (.f64 wUp27) (.f64 wDn27)))))))

/-- The arm `x ≥ 2^53`, in the context `[n, x]`: `rnd(cmBig n x)` for `n ∈ {-1, -2}` or
`x < 2^64`, `+∞` otherwise. -/
def cmBigBody : Exp [.u64, .f32] .u32 :=
  -- z: [n, x]
  .let_ "z" cmBigZIR
  -- [z, n, x]
  (.note (.rem "Round z for n = -1, -2 and for x < 2^64 (n = 2). Otherwise (1 + x)^n >=") <|
   .note (.rem "2^128: +inf.") <|
   .ite (.ite (.eq (v# 1) (.word 0xffffffffffffffff#64)) (.bconst true)
        (.ite (.eq (v# 1) (.word 0xfffffffffffffffe#64)) (.bconst true)
          (.ult (.bits (v# 2)) (.word 0x5f800000#32))))
    (.bits (.rnd (v# 0)))
    (.word 0x7f800000#32))

theorem toInt_eq (n : BitVec 64) (w : BitVec 64) (k : ℤ) (hk : w.toInt = k) :
    n.toInt = k ↔ n = w :=
  ⟨fun h => BitVec.eq_of_toInt_eq (by rw [h, hk]), fun h => by rw [h, hk]⟩

/-! Evaluation lemmas, one per constructor, that keep `extF`, `rndF` and `f64w` folded. -/
namespace Ev
variable (pool : ℕ → Binary32) {Γ : List Ty} (ρ : Env Γ)
theorem ev_ext (a : Exp Γ .f32) : (Exp.ext a).evalP pool ρ = extF (a.evalP pool ρ) := rfl
theorem ev_rnd (a : Exp Γ .f64) : (Exp.rnd a).evalP pool ρ = rndF (a.evalP pool ρ) := rfl
theorem ev_f64 (w : ℕ) : (Exp.f64 (Γ := Γ) w).evalP pool ρ = f64w w := rfl
theorem ev_bits (a : Exp Γ .f32) : (Exp.bits a).evalP pool ρ = wordOf (a.evalP pool ρ) :=
  rfl
theorem ev_mul64 (a b : Exp Γ .f64) :
    (Exp.mul64 a b).evalP pool ρ = a.evalP pool ρ * b.evalP pool ρ := rfl
theorem ev_div64 (a b : Exp Γ .f64) :
    (Exp.div64 a b).evalP pool ρ = a.evalP pool ρ / b.evalP pool ρ := rfl
theorem ev_add64 (a b : Exp Γ .f64) :
    (Exp.add64 a b).evalP pool ρ = a.evalP pool ρ + b.evalP pool ρ := rfl
theorem ev_sub64 (a b : Exp Γ .f64) :
    (Exp.sub64 a b).evalP pool ρ = a.evalP pool ρ - b.evalP pool ρ := rfl
theorem ev_lt64 (a b : Exp Γ .f64) :
    (Exp.lt64 a b).evalP pool ρ = decide (a.evalP pool ρ < b.evalP pool ρ) := rfl
theorem ev_ite {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) :
    (Exp.ite c a b).evalP pool ρ = if c.evalP pool ρ then a.evalP pool ρ else b.evalP pool ρ := rfl
theorem ev_let {nm : String} {t u : Ty} (e : Exp Γ t) (b : Exp (t :: Γ) u) :
    (Exp.let_ nm e b).evalP pool ρ = b.evalP pool (.cons (e.evalP pool ρ) ρ) := rfl
theorem ev_note {t : Ty} (n : Note) (e : Exp Γ t) :
    (Exp.note n e).evalP pool ρ = e.evalP pool ρ := rfl
theorem ev_eq {n : ℕ} (a b : Exp Γ (.bv n)) :
    (Exp.eq a b).evalP pool ρ = decide (a.evalP pool ρ = b.evalP pool ρ) := rfl
theorem ev_ult {n : ℕ} (a b : Exp Γ (.bv n)) :
    (Exp.ult a b).evalP pool ρ = decide ((a.evalP pool ρ).toNat < (b.evalP pool ρ).toNat) := rfl
theorem ev_word {n : ℕ} (w : BitVec n) : (Exp.word (Γ := Γ) w).evalP pool ρ = w := rfl
theorem ev_var {t : Ty} (i : Var Γ t) : (Exp.var i).evalP pool ρ = ρ.get i := rfl
theorem ev_and {n : ℕ} (a b : Exp Γ (.bv n)) :
    (Exp.and a b).evalP pool ρ = (a.evalP pool ρ &&& b.evalP pool ρ) := rfl
theorem ev_or {n : ℕ} (a b : Exp Γ (.bv n)) :
    (Exp.or a b).evalP pool ρ = (a.evalP pool ρ ||| b.evalP pool ρ) := rfl
theorem ev_isub {n : ℕ} (a b : Exp Γ (.bv n)) :
    (Exp.isub a b).evalP pool ρ = a.evalP pool ρ - b.evalP pool ρ := rfl
theorem ev_shr {n : ℕ} (a : Exp Γ (.bv n)) (k : ℕ) :
    (Exp.shr a k).evalP pool ρ = a.evalP pool ρ >>> k := rfl
theorem ev_shlv {n : ℕ} (a b : Exp Γ (.bv n)) :
    (Exp.shlv a b).evalP pool ρ = a.evalP pool ρ <<< ((b.evalP pool ρ).toNat % n) := rfl
theorem ev_shrv {n : ℕ} (a b : Exp Γ (.bv n)) :
    (Exp.shrv a b).evalP pool ρ = a.evalP pool ρ >>> ((b.evalP pool ρ).toNat % n) := rfl
theorem ev_zext (a : Exp Γ .u32) :
    (Exp.zext a).evalP pool ρ = (a.evalP pool ρ).setWidth 64 := rfl
theorem ev_trunc (a : Exp Γ .u64) :
    (Exp.trunc a).evalP pool ρ = (a.evalP pool ρ).setWidth 32 := rfl
theorem ev_bits64 (a : Exp Γ .f64) :
    (Exp.bits64 a).evalP pool ρ = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (a.evalP pool ρ)) :=
  rfl
theorem ev_tcons {t : Ty} {ts : List Ty} (a : Exp Γ t) (b : Exp Γ (.tup ts)) :
    (Exp.tcons a b).evalP pool ρ = (a.evalP pool ρ, b.evalP pool ρ) := rfl
theorem ev_tnil : (Exp.tnil (Γ := Γ)).evalP pool ρ = () := rfl
theorem ev_call2 {prm : List String} {t : Ty} (name : String) (h : Inline) (body : Exp [.u64, .f32] t)
    (a : Exp Γ .f32) (b : Exp Γ .u64) :
    (Exp.call (ps := [.f32, .u64]) (params := prm) name h body (.tcons a (.tcons b .tnil))).evalP pool ρ =
      body.evalP pool (.cons (b.evalP pool ρ) (.cons (a.evalP pool ρ) .nil)) := rfl
theorem ev_call2' {prm : List String} {t : Ty} (name : String) (h : Inline) (body : Exp [.u32, .f32] t)
    (a : Exp Γ .f32) (b : Exp Γ .u32) :
    (Exp.call (ps := [.f32, .u32]) (params := prm) name h body (.tcons a (.tcons b .tnil))).evalP pool ρ =
      body.evalP pool (.cons (b.evalP pool ρ) (.cons (a.evalP pool ρ) .nil)) := rfl
theorem ev_cvt64 (a : Exp Γ .u64) :
    (Exp.cvt64 a).evalP pool ρ = cvt64F (a.evalP pool ρ) := rfl
theorem ev_flag {s t : Ty} (k : Flag) (a : Exp Γ s) (e : Exp Γ t) :
    (Exp.flag k a e).evalP pool ρ = e.evalP pool ρ := rfl
theorem ev_expect (c : Exp Γ .bool) (b : Bool) :
    (Exp.expect c b).evalP pool ρ = c.evalP pool ρ := rfl
theorem ev_call3 {prm : List String} {t : Ty} (name : String) (h : Inline) (body : Exp [.u64, .u64, .u64] t)
    (a b c : Exp Γ .u64) :
    (Exp.call (ps := [.u64, .u64, .u64]) (params := prm) name h body
        (.tcons a (.tcons b (.tcons c .tnil)))).evalP pool ρ =
      body.evalP pool
        (.cons (c.evalP pool ρ) (.cons (b.evalP pool ρ) (.cons (a.evalP pool ρ) .nil))) := rfl
theorem ev_call5 {prm : List String} {t : Ty} (name : String) (h : Inline)
    (body : Exp [.u64, .u64, .u64, .u64, .u64] t) (a b c d e : Exp Γ .u64) :
    (Exp.call (ps := [.u64, .u64, .u64, .u64, .u64]) (params := prm) name h body
        (.tcons a (.tcons b (.tcons c (.tcons d (.tcons e .tnil)))))).evalP pool ρ =
      body.evalP pool (.cons (e.evalP pool ρ) (.cons (d.evalP pool ρ) (.cons (c.evalP pool ρ)
        (.cons (b.evalP pool ρ) (.cons (a.evalP pool ρ) .nil))))) := rfl
theorem ev_iadd {n : ℕ} (a b : Exp Γ (.bv n)) :
    (Exp.iadd a b).evalP pool ρ = a.evalP pool ρ + b.evalP pool ρ := rfl
theorem ev_bconst (b : Bool) : (Exp.bconst (Γ := Γ) b).evalP pool ρ = b := rfl
end Ev

open Ev

theorem cmBigZIR_eval (pool : ℕ → Binary32) (x : Binary32) (n : BitVec 64) :
    cmBigZIR.evalP pool (.cons n (.cons x .nil)) = cmBig n.toInt x := by
  have e2 := toInt_eq n 2#64 2 rfl
  have e1 := toInt_eq n 0xffffffffffffffff#64 (-1) rfl
  simp only [cmBigZIR, ev_let, ev_note, ev_ext, ev_f64, ev_mul64, ev_div64, ev_add64,
    ev_sub64, ev_lt64, ev_ite, ev_eq, ev_word, ev_bconst, ev_var, Env.get,
    cmR25IR_eval, hiIR_eval, decide_eq_true_eq]
  unfold cmBig cmBigA cmBigUp
  simp only [e1, e2]
  by_cases d2 : n = 2#64
  · subst d2; simp; split_ifs <;> rfl
  by_cases d1 : n = 0xffffffffffffffff#64
  · subst d1; simp; split_ifs <;> rfl
  simp [d1, d2]; split_ifs <;> rfl

theorem cmBigBody_eval (pool : ℕ → Binary32) (x : Binary32) (n : BitVec 64) :
    cmBigBody.evalP pool (.cons n (.cons x .nil)) =
      if n.toInt = -1 ∨ n.toInt = -2 ∨ ExecFloat.Binary.toNatBits x < 0x5f800000 then
        wordOf (rndF (cmBig n.toInt x))
      else 0x7f800000#32 := by
  have e1 := toInt_eq n 0xffffffffffffffff#64 (-1) rfl
  have e3 := toInt_eq n 0xfffffffffffffffe#64 (-2) rfl
  simp only [cmBigBody, ev_let, ev_note, ev_rnd, ev_bits, ev_ite, ev_eq, ev_ult, ev_word, ev_bconst, ev_var,
    Env.get, cmBigZIR_eval, decide_eq_true_eq, F32.wordOf_toNat, e1, e3]
  have h5 : (1602224128#32 : BitVec 32).toNat = 0x5f800000 := rfl
  rw [h5]
  by_cases d1 : n = 0xffffffffffffffff#64
  · simp [d1]
  by_cases d3 : n = 0xfffffffffffffffe#64
  · simp [d3]
  simp [d1, d3]

/-! ## The slow path -/

/-- The words of arm (b), in the context `[a64, E, Y, a, B, n, x]`: `s`, `m`, `t = m << s`, then
the call on `(E, Y, sign, a1, a0)`. -/
def cmArmBIR (D : PAccData) : Exp [.u64, .u64, .u64, .u32, .u32, .u64, .f32] .u64 :=
  .note (.rem "Arm (b), 2^-89 <= |x| < 2^-29: 1 + x is not exact in binary64. Pass a =") <|
  .note (.rem "|x|*2^128 as a 128-bit integer a1:a0 = m << s, with m the significand of x and") <|
  .note (.rem "s the shift.") <|
  .let_ "s" (.isub (.shr (v# 0) 23) (.word 22#64))
  -- s: [s, a64, E, Y, a, B, n, x]
  (.let_ "m" (.iadd (.and (v# 1) (.word 0x7fffff#64)) (.word 0x800000#64))
  -- m: [m, s, a64, E, Y, a, B, n, x]
  (.let_ "t" (.shlv (v# 0) (v# 1))
  -- t: [t, m, s, a64, E, Y, a, B, n, x]
  (.call (ps := [.u64, .u64, .u64, .u64, .u64]) (params := ["E", "Y", "neg", "a1", "a0"])
    "compoundnf_acc_b" .cold
    (cmAccBIR D [.u64, .u64, .u64, .u64, .u64])
    (.tcons (v# 4) (.tcons (v# 5) (.tcons (.zext (.shr (v# 7) 31))
      (.tcons (.ite (.ult (v# 2) (.word 64#64)) (.shrv (v# 1) (.isub (.word 64#64) (v# 2))) (v# 0))
      (.tcons (.ite (.ult (v# 2) (.word 64#64)) (v# 0) (.word 0#64)) .tnil))))))))

/-- Arms (a) and (b), in the context `[E, Y, a, B, n, x]`: both words of `cmFromT2`. -/
def cmAccPart (D : PAccData) : Exp [.u64, .u64, .u32, .u32, .u64, .f32] .u64 :=
  .note (.rem "\nAccurate evaluation: by |x|*2^128 for |x| < 2^-29, otherwise by X = 1 + x,") <|
  .note (.rem "which is exact in binary64.") <|
  .ite (.ult (v# 2) (.word 0x31000000#32))
    (.let_ "a64" (.zext (v# 2)) (cmArmBIR D))
    (.call (ps := [.u64, .u64, .u64]) (params := ["E", "Y", "W"]) "compoundnf_acc_a" .cold
      (cmAccAIR D [.u64, .u64, .u64])
      (.tcons (v# 0) (.tcons (v# 1)
        (.tcons (.bits64 (.add64 (.f64 wOne64) (.ext (v# 5)))) .tnil))))

/-- The slow path, in the context `[n, x]`. -/
def cmSlowBody (D : PAccData) : Exp [.u64, .f32] .u32 :=
  .note (.rem "Slow path, for inputs that the fast path cannot round. n = 1: the result is 1") <|
  .note (.rem "+ x.") <|
  .ite (.eq (v# 0) (.word 1#64)) (cmOneIR (v# 1))
  (.let_ "B" (.bits (v# 1))
  -- B: [B, n, x]
  (.note (.rem "\nx >= 2^53, where 1 + x is not exact in binary64.") <|
   .ite (.ult (.isub (v# 0) (.word 0x5a000000#32)) (.word 0x26000000#32))
    (.call (ps := [.f32, .u64]) (params := ["x", "n"]) "compoundnf_big" .cold cmBigBody
      (.tcons (v# 2) (.tcons (v# 1) .tnil)))
  (.let_ "a" (.and (v# 0) (.word 0x7fffffff#32))
  -- a: [a, B, n, x]
  (.note (.rem "\n|x| < 2^-89: the result rounds to 1.") <|
   .ite (.ult (v# 0) (.word 0x13000000#32)) (.word 0x3f800000#32)
  (.note (.rem "Y = |n|; E = 1075, plus 2048 when n < 0: the form of the exponent that the") <|
   .note (.rem "accurate path of pow takes.") <|
   .let_ "Y" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 2)) (.isub (.word 0#64) (v# 2)) (v# 2))
  -- Y: [Y, a, B, n, x]
  (.let_ "E" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 3)) (.word 3123#64) (.word 1075#64))
  -- E: [E, Y, a, B, n, x]
  (.trunc (cmAccPart D))))))))

/-- The slow path as a cold call on `x`, `n` (irreducible: its evaluation is `cmSlowIR_eval`). -/
@[irreducible] def cmSlowIR (D : PAccData) {Γ : List Ty} (x : Exp Γ .f32) (n : Exp Γ .u64) :
    Exp Γ .u32 :=
  .call (ps := [.f32, .u64]) (params := ["x", "n"]) "compoundnf_slow" .cold (cmSlowBody D)
    (.tcons x (.tcons n .tnil))


set_option maxRecDepth 10000 in
private theorem armB_words {a64 : BitVec 64} (ha : 0x13000000 ≤ a64.toNat)
    (hb : a64.toNat < 0x31000000) :
    (if ((a64 >>> 23) - 22#64).toNat < 64 then
        ((a64 &&& 0x7fffff#64) + 0x800000#64) <<< (((a64 >>> 23) - 22#64).toNat % 64)
      else 0#64).toNat +
      2 ^ 64 * (if ((a64 >>> 23) - 22#64).toNat < 64 then
        ((a64 &&& 0x7fffff#64) + 0x800000#64) >>> ((64#64 - ((a64 >>> 23) - 22#64)).toNat % 64)
      else ((a64 &&& 0x7fffff#64) + 0x800000#64) <<< (((a64 >>> 23) - 22#64).toNat % 64)).toNat =
      cmA a64.toNat ∧
    (if ((a64 >>> 23) - 22#64).toNat < 64 then
        ((a64 &&& 0x7fffff#64) + 0x800000#64) >>> ((64#64 - ((a64 >>> 23) - 22#64)).toNat % 64)
      else ((a64 &&& 0x7fffff#64) + 0x800000#64) <<< (((a64 >>> 23) - 22#64).toNat % 64)).toNat <
      2 ^ 56 ∧ cmA a64.toNat ≤ 2 ^ 120 := by
  set A := a64.toNat with hA
  have hs : ((a64 >>> 23) - 22#64).toNat = A / 2 ^ 23 - 22 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]; omega
  have hm : ((a64 &&& 0x7fffff#64) + 0x800000#64).toNat = 2 ^ 23 + A % 2 ^ 23 := by
    rw [BitVec.toNat_add, BitVec.toNat_and]
    have : (0x7fffff#64 : BitVec 64).toNat = 2 ^ 23 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_ofNat]; omega
  have h38 : 38 ≤ A / 2 ^ 23 := by omega
  have h97 : A / 2 ^ 23 ≤ 97 := by omega
  have hsub : A / 2 ^ 23 - 22 < 64 →
      (64#64 - ((a64 >>> 23) - 22#64)).toNat % 64 = 64 - (A / 2 ^ 23 - 22) := by
    have e64 : (64#64 : BitVec 64).toNat = 64 := rfl
    rw [BitVec.toNat_sub, hs, e64]
    generalize A / 2 ^ 23 = e at h38 h97 ⊢
    omega
  rw [hs]
  set m := (a64 &&& 0x7fffff#64) + 0x800000#64 with hmd
  set s := A / 2 ^ 23 - 22 with hsd
  have hs1 : 16 ≤ s := by omega
  have hs2 : s ≤ 75 := by omega
  have hml : m.toNat < 2 ^ 24 := by omega
  have hcA : cmA A = m.toNat * 2 ^ s := by unfold cmA; rw [hm]
  rw [hcA]
  have hpow : 2 ^ s ≤ 2 ^ 75 := Nat.pow_le_pow_right (by norm_num) hs2
  have hbound : m.toNat * 2 ^ s ≤ 2 ^ 120 := by
    calc m.toNat * 2 ^ s ≤ 2 ^ 24 * 2 ^ 75 := Nat.mul_le_mul hml.le hpow
      _ ≤ 2 ^ 120 := by norm_num
  have hsh : ∀ k, (m <<< k).toNat = m.toNat * 2 ^ k % 2 ^ 64 := fun k => by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  by_cases h64 : s < 64
  · rw [ite_eq_left h64, ite_eq_left h64]
    rw [hsh]
    rw [Nat.mod_eq_of_lt h64]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [hsub h64]
    have e : m.toNat * 2 ^ s / 2 ^ 64 = m.toNat / 2 ^ (64 - s) := by
      have h' : (2 : ℕ) ^ 64 = 2 ^ (64 - s) * 2 ^ s := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : s ≤ 64)]
      rw [h']
      exact Nat.mul_div_mul_right _ _ (by positivity)
    refine ⟨?_, ?_, hbound⟩
    · rw [← e]; exact Nat.mod_add_div _ _
    · have := Nat.div_le_self m.toNat (2 ^ (64 - s)); omega
  · rw [ite_eq_right h64, ite_eq_right h64, hsh, BitVec.toNat_ofNat, Nat.zero_mod, zero_add]
    have hk : s % 64 = s - 64 := by omega
    have hp : 2 ^ (s - 64) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hl : m.toNat * 2 ^ (s - 64) < 2 ^ 35 := by
      calc m.toNat * 2 ^ (s - 64) < 2 ^ 24 * 2 ^ 11 :=
            Nat.mul_lt_mul_of_lt_of_le hml hp (by positivity)
        _ = 2 ^ 35 := by norm_num
    rw [hk, Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, by omega, hbound⟩
    rw [show s = 64 + (s - 64) by omega, pow_add]
    rw [show 64 + (s - 64) - 64 = s - 64 by omega]
    ring

theorem cm_YE (n : BitVec 64) :
    (if (0x7fffffffffffffff#64).toNat < n.toNat then 0#64 - n else n).toNat = n.toInt.natAbs ∧
      (if (0x7fffffffffffffff#64).toNat < n.toNat then 3123#64 else 1075#64).toNat =
        cmEN (decide (n.toInt < 0)) := by
  have hl := n.isLt
  have e : (0x7fffffffffffffff#64 : BitVec 64).toNat = 0x7fffffffffffffff := rfl
  rw [e]
  by_cases h : 0x7fffffffffffffff < n.toNat
  · have hneg := (Mathri.Pow.nneg_iff n).1 h
    rw [ite_eq_left h, ite_eq_left h]
    refine ⟨?_, by unfold cmEN; simp [hneg]⟩
    rw [BitVec.toInt_eq_toNat_cond, ite_eq_right (by omega), BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  · have hpos : ¬ n.toInt < 0 := fun h' => h ((Mathri.Pow.nneg_iff n).2 h')
    rw [ite_eq_right h, ite_eq_right h]
    refine ⟨?_, by unfold cmEN; simp [hpos]⟩
    rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
    omega

/-- `pow`'s `PPre` for arm (a). -/
theorem cmA_pre {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {X : Binary64} (hX : Fin64 X) (hpos : 0 < val X) {n : ℤ} (hn0 : -2 ^ 63 ≤ n)
    (hn2 : n < 2 ^ 63) (hyL : |(n : ℝ) * Real.logb 2 (val X)| ≤ 1100) :
    PPre D (l64AccW X) n.natAbs (cmEN (decide (n < 0))) := by
  obtain ⟨hbe, hyv, hy64⟩ := cmEN_spec hn0 hn2
  exact ⟨by rw [hRn]; exact (Mathri.Log2.l64AccLin_pre hI hDL hX hpos).1,
    by unfold cmEN; split_ifs <;> norm_num, by unfold cmEN; split_ifs <;> norm_num, hbe,
    (paToff_err hbe hyv hy64 hyL (paLog_err hI hDL hD hRn hX hpos)).2⟩

private theorem e64 : (64#64 : BitVec 64).toNat = 64 := rfl

/-- **Arm (b)'s words**: `a0`, `a1` hold `cmA a`, and the call is arm (b)'s word program. -/
theorem cmArmBIR_eval {D : PAccData} (hLin : paLinOK D = true) (a64 E Y : BitVec 64)
    (a B : BitVec 32) (n : BitVec 64) (x : Binary32) {wneg : Bool}
    (hwn : decide (2 ^ 31 ≤ B.toNat) = wneg) (h1 : 0x13000000 ≤ a64.toNat)
    (h2 : a64.toNat < 0x31000000) (hE12 : E.toNat < 2 ^ 12) (hbe1 : 953 ≤ E.toNat % 2048)
    (hbe2 : E.toNat % 2048 ≤ 1086)
    (hT : paTAbs (if wneg then 0 else cmM D (cmA a64.toNat) wneg)
      (if wneg then cmM D (cmA a64.toNat) wneg else 0)
      Y.toNat E.toNat < 2 ^ 267) :
    (cmArmBIR D).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons a64 (.cons E (.cons Y (.cons a (.cons B (.cons n (.cons x .nil))))))) =
      ow (cmFromT2 D (paToff
        (if wneg then 0 else cmM D (cmA a64.toNat) wneg)
        (if wneg then cmM D (cmA a64.toNat) wneg else 0)
        Y.toNat E.toNat)) := by
  simp only [cmArmBIR, ev_let, ev_note, ev_ite, ev_ult, ev_word, ev_var, Env.get, ev_and, ev_isub, ev_shr,
    ev_shlv, ev_shrv, ev_zext, ev_call5, ev_iadd, e64, decide_eq_true_eq]
  obtain ⟨hsum, hA1, hle⟩ := armB_words h1 h2
  set m := (a64 &&& 8388607#64) + 8388608#64 with hm
  set s := a64 >>> 23 - 22#64 with hsd
  set w0 := (if s.toNat < 64 then m <<< (s.toNat % 64) else 0#64) with hw0
  set w1 := (if s.toNat < 64 then m >>> ((64#64 - s).toNat % 64) else m <<< (s.toNat % 64))
    with hw1
  have hs : (B >>> 31).setWidth 64 = ow (if wneg then 1 else 0) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := B.isLt
    subst hwn
    by_cases h : 2 ^ 31 ≤ B.toNat
    · simp only [h, decide_true, ite_true]; rw [ow_toNat (by norm_num)]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      rw [ow_toNat (by norm_num)]; omega
  have hB := cmAccBIR_eval (fun w => ExecFloat.Binary.ofNatBits w) hLin
    (Γ := [.u64, .u64, .u64, .u64, .u64])
    (.cons w0 (.cons w1 (.cons ((B >>> 31).setWidth 64) (.cons Y (.cons E .nil)))))
    (wneg := wneg) (Lin.word_cons_zero _ _)
    (by rw [Lin.word_cons_succ, Lin.word_cons_zero])
    (by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero, hs])
    (by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero])
    (by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_succ,
      Lin.word_cons_zero]) hA1 (by rw [hsum]; exact hle) hE12 hbe1 hbe2 (by rw [hsum]; exact hT)
  rw [hB, hsum]

private theorem l64AccW_normal {X : Binary64} (hX : (2 : ℝ) ^ (-1000 : ℤ) ≤ val X) :
    l64AccW X = ExecFloat.Binary.toNatBits X := by
  have hw := toNatBits_lt64 X
  have hn : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X)).toNat < Mathri.Log2.wMinN.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    intro h
    have e : Mathri.Log2.wMinN.toNat = 2 ^ 52 := rfl
    rw [e] at h
    have hv := val_of_word_sub X (by omega)
    have hf : ((ExecFloat.Binary.toNatBits X % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 52 := by
      exact_mod_cast Nat.mod_lt _ (by positivity)
    have : val X < 2 ^ (-1000 : ℤ) := by
      rw [hv]
      calc (if ExecFloat.Binary.toNatBits X / 2 ^ 63 = 1 then -1 else 1) *
            ((ExecFloat.Binary.toNatBits X % 2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)
          ≤ ((ExecFloat.Binary.toNatBits X % 2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
            gcongr; split_ifs <;> norm_num
        _ < 2 ^ 52 * (2 : ℝ) ^ (-1074 : ℤ) := by gcongr
        _ ≤ 2 ^ (-1000 : ℤ) := by norm_num
    linarith only [this, hX]
  unfold l64AccW Mathri.Log2.l64Pre
  rw [ite_eq_right hn]
  simp only [BitVec.or_zero, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hw

private theorem one_add_ge {x : Binary32} (hx : F32.Fin32 x) (hx1 : -1 < F32.val x) :
    (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 + F32.val x := by
  have hl : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 24 := by norm_num
  by_cases h0 : 0 ≤ F32.val x
  · refine hl.trans ?_
    linarith only [h0, show (1 : ℝ) / 2 ^ 24 ≤ 1 by norm_num]
  push Not at h0
  have hB := F32.bits32_lt x
  have h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 := by
    by_contra hc
    have hc' := word_cmp32 hx (c := 0x3f800000) (by norm_num)
    have e : wordAbs32 0x3f800000 = 1 := by unfold wordAbs32; norm_num
    have : 1 ≤ |F32.val x| := by
      rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h | h
      · rw [← e]; exact (hc'.2.2 h).le
      · rw [← e]; exact (hc'.2.1 h.symm).ge
    rw [abs_of_neg h0] at this
    linarith only [this, hx1]
  have hc := word_cmp32 hx (c := 0x3f7fffff) (by norm_num)
  have e : wordAbs32 0x3f7fffff = 1 - 1 / 2 ^ 24 := by unfold wordAbs32; norm_num
  have : |F32.val x| ≤ 1 - 1 / 2 ^ 24 := by
    rcases Nat.lt_or_eq_of_le (show ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x3f7fffff by omega)
      with h | h
    · rw [← e]; exact (hc.1 h).le
    · rw [← e]; exact (hc.2.1 h).le
  rw [abs_of_neg h0] at this
  refine hl.trans ?_
  linarith only [this]

/-- The slow path's word on `x`, `n`. -/
def cmSlowF (D : PAccData) (x : Binary32) (n : BitVec 64) : BitVec 32 :=
  (cmSlowBody D).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))

theorem cmSlowIR_eval (D : PAccData) {Γ : List Ty} (x : Exp Γ .f32) (n : Exp Γ .u64) (ρ : Env Γ) :
    (cmSlowIR D x n).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      cmSlowF D (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  unfold cmSlowF cmSlowIR
  exact ev_call2 _ ρ _ _ _ _ _

set_option maxRecDepth 20000 in
/-- **Arms (a) and (b) in MathriIR** give both words of `cmFromT2` on `cmToff`, for
`2^-89 ≤ |x|`, `x < 2^53`. -/
theorem cmAccPart_eval {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {x : Binary32} {n : BitVec 64} (hd : CompoundnDom32 x n)
    (ht1 : -152 ≤ (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x))
    (ht2 : (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x) ≤ 1289 / 10)
    (h2 : ¬ (1509949440 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2 ^ 31))
    (h4 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 318767104) {E Y : BitVec 64}
    (eY : Y.toNat = n.toInt.natAbs) (eE : E.toNat = cmEN (decide (n.toInt < 0))) :
    (cmAccPart D).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons E (.cons Y
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons (wordOf x) (.cons n (.cons x .nil)))))) =
      ow (cmFromT2 D (cmToff D x n)) := by
  obtain ⟨hx, hx1, hx0, hn0⟩ := hd
  unfold cmToff
  dsimp only
  simp only [cmAccPart, ev_let, ev_note, ev_ext, ev_f64, ev_add64, ev_ite, ev_ult, ev_word, ev_var, Env.get,
    ev_zext, ev_bits64, ev_call3, decide_eq_true_eq]
  set B := ExecFloat.Binary.toNatBits x with hB
  have hBl : B < 2 ^ 32 := F32.bits32_lt x
  have hwx : (wordOf x).toNat = B := F32.wordOf_toNat x
  have c_and : (wordOf x &&& 2147483647#32).toNat = B % 2 ^ 31 := by
    rw [BitVec.toNat_and, hwx]
    have e : (2147483647#32 : BitVec 32).toNat = 2 ^ 31 - 1 := rfl
    rw [e, Nat.and_two_pow_sub_one_eq_mod]
  have e31 : (822083584#32 : BitVec 32).toNat = 822083584 := rfl
  simp only [c_and, e31]
  have hN0 : -2 ^ 63 ≤ n.toInt := by have := n.le_toInt; simpa using this
  have hN2 : n.toInt < 2 ^ 63 := by have := n.toInt_lt; simpa using this
  have hE1 : cmEN (decide (n.toInt < 0)) < 2 ^ 12 := by unfold cmEN; split_ifs <;> norm_num
  have hE2 : 953 ≤ cmEN (decide (n.toInt < 0)) % 2048 := by unfold cmEN; split_ifs <;> norm_num
  have hE3 : cmEN (decide (n.toInt < 0)) % 2048 ≤ 1086 := by unfold cmEN; split_ifs <;> norm_num
  have hpos : 0 < 1 + F32.val x := by linarith only [hx1]
  by_cases h5 : B % 2 ^ 31 < 822083584
  · rw [ite_eq_left h5, ite_eq_left h5]
    have h29 : |F32.val x| < 1 / 2 ^ 29 := by
      have := (word_cmp32 hx (c := 0x31000000) (by norm_num)).1 h5
      have e : wordAbs32 0x31000000 = 1 / 2 ^ 29 := by unfold wordAbs32; norm_num
      rwa [e] at this
    have hwneg : decide (2 ^ 31 ≤ B) = true ↔ F32.val x < 0 := by
      rw [decide_eq_true_iff]
      constructor
      · intro h; exact lt_of_le_of_ne ((val_word_sign x hx).2.1 h) hx0
      · intro h; by_contra hc
        have := (val_word_sign x hx).1 (by omega); linarith only [this, h]
    have ha64 : ((wordOf x &&& 2147483647#32).setWidth 64).toNat = B % 2 ^ 31 := by
      rw [BitVec.toNat_setWidth, c_and]; exact Nat.mod_eq_of_lt (by omega)
    have hyL : |(n.toInt : ℝ) * Real.logb 2 (1 + F32.val x)| ≤ 1100 := by
      rw [abs_le]; constructor <;> linarith only [ht1, ht2]
    have hT := (cmB_toff hD (by linarith only [h29]) (cmA_val hx (by omega)) hwneg hN0 hN2 hyL).2
    rw [cmArmBIR_eval hLin _ _ _ _ _ n x (wneg := decide (2 ^ 31 ≤ B)) (by rw [hwx])
      (by rw [ha64]; omega) (by rw [ha64]; omega) (by rw [eE]; exact hE1) (by rw [eE]; exact hE2)
      (by rw [eE]; exact hE3) (by rw [ha64, eY, eE]; exact hT), ha64, eY, eE]
    simp only [decide_eq_true_eq]
  · rw [ite_eq_right h5, ite_eq_right h5]
    have h29 : 1 / 2 ^ 29 ≤ |F32.val x| := by
      have := (word_cmp32 hx (c := 0x31000000) (by norm_num))
      have e : wordAbs32 0x31000000 = 1 / 2 ^ 29 := by unfold wordAbs32; norm_num
      rcases Nat.lt_or_eq_of_le (not_lt.1 h5) with h | h
      · rw [← e]; exact (this.2.2 h).le
      · rw [← e]; exact (this.2.1 h.symm).ge
    have hx53 : F32.val x < 2 ^ 53 := by
      by_cases hs : B < 2 ^ 31
      · have := (word_cmp32 hx (c := 0x5a000000) (by norm_num)).1 (by omega)
        have e : wordAbs32 0x5a000000 = 2 ^ 53 := by unfold wordAbs32; norm_num
        rw [e] at this
        linarith only [this, le_abs_self (F32.val x)]
      · have := (val_word_sign x hx).2.1 (by omega)
        linarith only [this, show (0 : ℝ) < 2 ^ 53 by positivity]
    obtain ⟨fX, vX⟩ := cm_onePlus hx hx1 h29 hx53
    have hXv : 0 < val (f64w wOne64 + extF x) := by rw [vX]; exact hpos
    have hW : l64AccW (f64w wOne64 + extF x) = ExecFloat.Binary.toNatBits (f64w wOne64 + extF x) :=
      l64AccW_normal (by rw [vX]; exact one_add_ge hx hx1)
    have hyL : |(n.toInt : ℝ) * Real.logb 2 (val (f64w wOne64 + extF x))| ≤ 1100 := by
      rw [vX, abs_le]; constructor <;> linarith only [ht1, ht2]
    have hP := cmA_pre hI hDL hD hRn fX hXv hN0 hN2 hyL
    have hWn : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (f64w wOne64 + extF x))).toNat =
        l64AccW (f64w wOne64 + extF x) := by
      rw [hW, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 _)
    rw [cmAccAIR_eval _ hLin (Γ := [.u64, .u64, .u64]) _ (Lin.word_cons_zero _ _)
      (by rw [Lin.word_cons_succ, Lin.word_cons_zero])
      (by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero])
      (by rw [hWn, eY, eE]; exact hP), hWn, eY, eE]

/-- `(ow V).setWidth 32` is the low word of `V`. -/
theorem ow_trunc (V : ℕ) : (ow V).setWidth 32 = BitVec.ofNat 32 V := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd V (by norm_num)

/-- **The slow path in MathriIR is `cmSlow`** where the fast path hands over. -/
theorem cmSlowBody_eval {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {x : Binary32} {n : BitVec 64} (hd : CompoundnDom32 x n)
    (ht1 : -152 ≤ (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x))
    (ht2 : (n.toInt : ℝ) * Real.logb 2 (1 + F32.val x) ≤ 1289 / 10) :
    (cmSlowBody D).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      cmSlow D x n := by
  unfold cmSlow
  dsimp only
  simp only [cmSlowBody, ev_let, ev_note, ev_bits, ev_ite, ev_eq, ev_ult, ev_word, ev_var, Env.get, ev_and,
    ev_isub, ev_trunc, ev_call2, cmOneIR_eval, decide_eq_true_eq]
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
  simp only [c_big, c_and, e13]
  by_cases h1 : n = 1#64
  · simp only [h1, ite_true]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : 1509949440 ≤ B ∧ B < 2 ^ 31
  · rw [ite_eq_left h2, ite_eq_left h2]; exact cmBigBody_eval _ x n
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h4 : B % 2 ^ 31 < 318767104
  · rw [ite_eq_left h4, ite_eq_left h4]
  rw [ite_eq_right h4, ite_eq_right h4]
  obtain ⟨eY, eE⟩ := cm_YE n
  rw [cmAccPart_eval hI hDL hD hRn hLin hd ht1 ht2 h2 h4 eY eE, ow_trunc, cmFromT2_lo]
  unfold cmToff cmAccA cmAccB
  dsimp only
  rw [← hB]
  split_ifs <;> rfl

end Mathri.Compoundn
