/-
Word expressions: what the compiler (`Mathri.IR.LinInline`) prints for a word it does not bind.

A word expression (`WE`) is a tree of operations over the words computed so far, the inputs and
constants. An instruction of a program is one (`Ins.toWE`); the compiler substitutes the
expressions of the words it inlines for their references.
-/
import Mathri.IR.Lin

namespace Mathri.IR.Lin

open Mathri.IR

variable {Γ₀ : List Ty}

/-- A word expression over the words computed so far (`ref`, by absolute index, `0` out of range),
the input words (`inp`) and constants. -/
inductive WE where
  | ref (i : ℕ)
  | inp (k : ℕ)
  | const (w : BitVec 64)
  | add (a b : WE)
  | sub (a b : WE)
  | mul (a b : WE)
  | and (a b : WE)
  | or (a b : WE)
  | xor (a b : WE)
  | shl (a : WE) (s : ℕ)
  | shr (a : WE) (s : ℕ)
  /-- `1` if `a < b`, else `0`. -/
  | ltu (a b : WE)
  /-- `a` if `c ≠ 0`, else `b`. -/
  | sel (c a b : WE)
  /-- `ws[(i mod 2^32) mod #ws]`. -/
  | tab (ws : List (BitVec 64)) (i : WE)
  deriving Inhabited

namespace WE

instance {n : ℕ} : OfNat WE n := ⟨.const (BitVec.ofNat 64 n)⟩
instance : Add WE := ⟨.add⟩
instance : Sub WE := ⟨.sub⟩
instance : Mul WE := ⟨.mul⟩
instance : AndOp WE := ⟨.and⟩
instance : OrOp WE := ⟨.or⟩
instance : HXor WE WE WE := ⟨.xor⟩
instance : HShiftLeft WE ℕ WE := ⟨.shl⟩
instance : HShiftRight WE ℕ WE := ⟨.shr⟩

/-- The value of an expression. -/
def sem (ρ₀ : Env Γ₀) (vs : List (BitVec 64)) : WE → BitVec 64
  | .ref i => vs.getD i 0
  | .inp k => ρ₀.word k
  | .const w => w
  | .add a b => a.sem ρ₀ vs + b.sem ρ₀ vs
  | .sub a b => a.sem ρ₀ vs - b.sem ρ₀ vs
  | .mul a b => a.sem ρ₀ vs * b.sem ρ₀ vs
  | .and a b => a.sem ρ₀ vs &&& b.sem ρ₀ vs
  | .or a b => a.sem ρ₀ vs ||| b.sem ρ₀ vs
  | .xor a b => a.sem ρ₀ vs ^^^ b.sem ρ₀ vs
  | .shl a s => a.sem ρ₀ vs <<< s
  | .shr a s => a.sem ρ₀ vs >>> s
  | .ltu a b => if (a.sem ρ₀ vs).toNat < (b.sem ρ₀ vs).toNat then 1 else 0
  | .sel c a b => if 0 < (c.sem ρ₀ vs).toNat then a.sem ρ₀ vs else b.sem ρ₀ vs
  | .tab ws i => ws.getD (((i.sem ρ₀ vs).setWidth 32).toNat % ws.length) 0

section SemLemmas

variable {ρ₀ : Env Γ₀} {vs : List (BitVec 64)} {a b : WE}

@[simp] theorem sem_ofNat (n : ℕ) : (OfNat.ofNat n : WE).sem ρ₀ vs = BitVec.ofNat 64 n := rfl
@[simp] theorem sem_hadd : (a + b).sem ρ₀ vs = a.sem ρ₀ vs + b.sem ρ₀ vs := rfl
@[simp] theorem sem_hsub : (a - b).sem ρ₀ vs = a.sem ρ₀ vs - b.sem ρ₀ vs := rfl
@[simp] theorem sem_hmul : (a * b).sem ρ₀ vs = a.sem ρ₀ vs * b.sem ρ₀ vs := rfl
@[simp] theorem sem_hand : (a &&& b).sem ρ₀ vs = a.sem ρ₀ vs &&& b.sem ρ₀ vs := rfl
@[simp] theorem sem_hor : (a ||| b).sem ρ₀ vs = a.sem ρ₀ vs ||| b.sem ρ₀ vs := rfl
@[simp] theorem sem_hxor : (a ^^^ b).sem ρ₀ vs = a.sem ρ₀ vs ^^^ b.sem ρ₀ vs := rfl
@[simp] theorem sem_hshl (s : ℕ) : (a <<< s).sem ρ₀ vs = a.sem ρ₀ vs <<< s := rfl
@[simp] theorem sem_hshr (s : ℕ) : (a >>> s).sem ρ₀ vs = a.sem ρ₀ vs >>> s := rfl

end SemLemmas

/-- The expression at depth `m` of a chain in `Γ`. -/
def exp (Γ : List Ty) (m : ℕ) : WE → Exp Γ .u64
  | .ref i => Lin.ref Γ m i
  | .inp k => wordAt Γ (m + k)
  | .const w => .word w
  | .add a b => .iadd (a.exp Γ m) (b.exp Γ m)
  | .sub a b => .isub (a.exp Γ m) (b.exp Γ m)
  | .mul a b => .imul (a.exp Γ m) (b.exp Γ m)
  | .and a b => .and (a.exp Γ m) (b.exp Γ m)
  | .or a b => .or (a.exp Γ m) (b.exp Γ m)
  | .xor a b => .xor (a.exp Γ m) (b.exp Γ m)
  | .shl a s => .shl (a.exp Γ m) s
  | .shr a s => .shr (a.exp Γ m) s
  | .ltu a b => .ite (.ult (a.exp Γ m) (b.exp Γ m)) (.word 1) (.word 0)
  | .sel c a b => .ite (.ult (.word 0) (c.exp Γ m)) (a.exp Γ m) (b.exp Γ m)
  | .tab ws i => .table ws (.trunc (i.exp Γ m))

theorem exp_eval (pool : Nat → FloatLib.Floats.Binary32) {ρ₀ : Env Γ₀} {m : ℕ} {Γ : List Ty}
    {ρ : Env Γ} {vs : List (BitVec 64)} (h : Rel ρ₀ m ρ vs) (e : WE) :
    (e.exp Γ m).evalP pool ρ = e.sem ρ₀ vs := by
  induction e with
  | ref i => exact ref_eval pool h i
  | inp k => simp only [exp, sem, wordAt_eval, h.2.2]
  | const w => rfl
  | ltu a b iha ihb => simp [exp, sem, Exp.evalP, iha, ihb]
  | sel c a b ihc iha ihb => simp [exp, sem, Exp.evalP, ihc, iha, ihb]
  | tab ws i ih => simp only [exp, sem, Exp.evalP, ih]
  | _ => simp_all only [exp, sem, Exp.evalP]

end WE

end Mathri.IR.Lin
