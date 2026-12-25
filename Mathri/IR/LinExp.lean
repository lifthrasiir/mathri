/-
Word expressions: what the compiler (`Mathri.IR.LinInline`) prints for a word it does not bind.

A word expression (`WE`) is a tree of operations over the words computed so far, the inputs and
constants. An instruction of a program is one (`Ins.toWE`); the compiler substitutes the
expressions of the words it inlines for their references.
-/
module

public import Mathri.IR.Lin

@[expose] public section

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
  /-- The high word of the product. -/
  | mulhi (a b : WE)
  | and (a b : WE)
  | or (a b : WE)
  | xor (a b : WE)
  | shl (a : WE) (s : ℕ)
  | shr (a : WE) (s : ℕ)
  /-- `a` shifted left by `b mod 64`. -/
  | shlv (a b : WE)
  /-- `a` shifted right by `b mod 64`. -/
  | shrv (a b : WE)
  /-- `1` if `a < b`, else `0`. -/
  | ltu (a b : WE)
  /-- `a` if `c ≠ 0`, else `b`. -/
  | sel (c a b : WE)
  /-- `ws[(i mod 2^32) mod #ws]`. -/
  | tab (name : String) (ws : List (BitVec 64)) (i : WE)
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
  | .mulhi a b => BitVec.ofNat 64 ((a.sem ρ₀ vs).toNat * (b.sem ρ₀ vs).toNat / 2 ^ 64)
  | .and a b => a.sem ρ₀ vs &&& b.sem ρ₀ vs
  | .or a b => a.sem ρ₀ vs ||| b.sem ρ₀ vs
  | .xor a b => a.sem ρ₀ vs ^^^ b.sem ρ₀ vs
  | .shl a s => a.sem ρ₀ vs <<< s
  | .shr a s => a.sem ρ₀ vs >>> s
  | .shlv a b => a.sem ρ₀ vs <<< ((b.sem ρ₀ vs).toNat % 64)
  | .shrv a b => a.sem ρ₀ vs >>> ((b.sem ρ₀ vs).toNat % 64)
  | .ltu a b => if (a.sem ρ₀ vs).toNat < (b.sem ρ₀ vs).toNat then 1 else 0
  | .sel c a b => if 0 < (c.sem ρ₀ vs).toNat then a.sem ρ₀ vs else b.sem ρ₀ vs
  | .tab _ ws i => ws.getD (((i.sem ρ₀ vs).setWidth 32).toNat % ws.length) 0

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

/-- The expression at depth `m` of a chain in `Γ`. A selection on a comparison tests the
comparison itself (`a < b ? x : y`). -/
def exp (Γ : List Ty) (m : ℕ) : WE → Exp Γ .u64
  | .ref i => Lin.ref Γ m i
  | .inp k => wordAt Γ (m + k)
  | .const w => .word w
  | .add a b => .iadd (a.exp Γ m) (b.exp Γ m)
  | .sub a b => .isub (a.exp Γ m) (b.exp Γ m)
  | .mul a b => .imul (a.exp Γ m) (b.exp Γ m)
  | .mulhi a b => .umulhi (a.exp Γ m) (b.exp Γ m)
  | .and a b => .and (a.exp Γ m) (b.exp Γ m)
  | .or a b => .or (a.exp Γ m) (b.exp Γ m)
  | .xor a b => .xor (a.exp Γ m) (b.exp Γ m)
  | .shl a s => .shl (a.exp Γ m) s
  | .shr a s => .shr (a.exp Γ m) s
  | .shlv a b => .shlv (a.exp Γ m) (b.exp Γ m)
  | .shrv a b => .shrv (a.exp Γ m) (b.exp Γ m)
  | .ltu a b => .ite (.ult (a.exp Γ m) (b.exp Γ m)) (.word 1) (.word 0)
  | .sel (.ltu a b) x y => .ite (.ult (a.exp Γ m) (b.exp Γ m)) (x.exp Γ m) (y.exp Γ m)
  | .sel c a b => .ite (.ult (.word 0) (c.exp Γ m)) (a.exp Γ m) (b.exp Γ m)
  | .tab nm ws i => .table nm ws (.trunc (i.exp Γ m))

private theorem exp_sel {Γ : List Ty} {m : ℕ} (c x y : WE) (hc : ∀ a b, c ≠ .ltu a b) :
    (WE.sel c x y).exp Γ m = .ite (.ult (.word 0) (c.exp Γ m)) (x.exp Γ m) (y.exp Γ m) := by
  cases c <;> first | rfl | exact absurd rfl (hc _ _)

private theorem sel_eval (pool : Nat → FloatLib.Floats.Binary32) {ρ₀ : Env Γ₀} {m : ℕ} {Γ : List Ty}
    {ρ : Env Γ} {vs : List (BitVec 64)} (c x y : WE) (hc' : (c.exp Γ m).evalP pool ρ = c.sem ρ₀ vs)
    (hx : (x.exp Γ m).evalP pool ρ = x.sem ρ₀ vs) (hy : (y.exp Γ m).evalP pool ρ = y.sem ρ₀ vs)
    (hc : ∀ a b, c ≠ .ltu a b) : ((WE.sel c x y).exp Γ m).evalP pool ρ = (WE.sel c x y).sem ρ₀ vs := by
  rw [exp_sel c x y hc]
  simp only [Exp.evalP, hc', hx, hy, sem, decide_eq_true_eq]
  rfl

theorem exp_eval (pool : Nat → FloatLib.Floats.Binary32) {ρ₀ : Env Γ₀} {m : ℕ} {Γ : List Ty}
    {ρ : Env Γ} {vs : List (BitVec 64)} (h : Rel ρ₀ m ρ vs) :
    ∀ e : WE, (e.exp Γ m).evalP pool ρ = e.sem ρ₀ vs
  | .ref i => ref_eval pool h i
  | .inp k => by simp only [exp, sem, wordAt_eval, h.2.2]
  | .const w => rfl
  | .add a b | .sub a b | .mul a b | .mulhi a b | .and a b | .or a b | .xor a b | .shlv a b
  | .shrv a b => by
      simp only [exp, sem, Exp.evalP, exp_eval pool h a, exp_eval pool h b]
  | .shl a s | .shr a s => by simp only [exp, sem, Exp.evalP, exp_eval pool h a]
  | .ltu a b => by
      simp only [exp, sem, Exp.evalP, exp_eval pool h a, exp_eval pool h b, decide_eq_true_eq]
  | .sel (.ltu a b) x y => by
      simp only [exp, sem, Exp.evalP, exp_eval pool h a, exp_eval pool h b, exp_eval pool h x,
        exp_eval pool h y]
      by_cases hab : (sem ρ₀ vs a).toNat < (sem ρ₀ vs b).toNat <;> simp only [hab, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> rfl
  | .sel (.ref i) x y =>
      sel_eval pool (.ref i) x y (exp_eval pool h _) (exp_eval pool h x) (exp_eval pool h y) nofun
  | .sel (.inp k) x y =>
      sel_eval pool (.inp k) x y (exp_eval pool h _) (exp_eval pool h x) (exp_eval pool h y) nofun
  | .sel (.const w) x y =>
      sel_eval pool (.const w) x y (exp_eval pool h _) (exp_eval pool h x) (exp_eval pool h y) nofun
  | .sel (.add p q) x y =>
      sel_eval pool (.add p q) x y (exp_eval pool h _) (exp_eval pool h x) (exp_eval pool h y) nofun
  | .sel (.sub p q) x y =>
      sel_eval pool (.sub p q) x y (exp_eval pool h _) (exp_eval pool h x) (exp_eval pool h y) nofun
  | .sel (.mul p q) x y =>
      sel_eval pool (.mul p q) x y (exp_eval pool h _) (exp_eval pool h x) (exp_eval pool h y) nofun
  | .sel (.mulhi p q) x y =>
      sel_eval pool (.mulhi p q) x y (exp_eval pool h _) (exp_eval pool h x) (exp_eval pool h y) nofun
  | .sel (.and p q) x y =>
      sel_eval pool (.and p q) x y (exp_eval pool h _) (exp_eval pool h x) (exp_eval pool h y) nofun
  | .sel (.or p q) x y =>
      sel_eval pool (.or p q) x y (exp_eval pool h _) (exp_eval pool h x) (exp_eval pool h y) nofun
  | .sel (.xor p q) x y =>
      sel_eval pool (.xor p q) x y (exp_eval pool h _) (exp_eval pool h x) (exp_eval pool h y) nofun
  | .sel (.shl p s) x y =>
      sel_eval pool (.shl p s) x y (exp_eval pool h _) (exp_eval pool h x) (exp_eval pool h y) nofun
  | .sel (.shr p s) x y =>
      sel_eval pool (.shr p s) x y (exp_eval pool h _) (exp_eval pool h x) (exp_eval pool h y) nofun
  | .sel (.shlv p q) x y =>
      sel_eval pool (.shlv p q) x y (exp_eval pool h _) (exp_eval pool h x) (exp_eval pool h y) nofun
  | .sel (.shrv p q) x y =>
      sel_eval pool (.shrv p q) x y (exp_eval pool h _) (exp_eval pool h x) (exp_eval pool h y) nofun
  | .sel (.sel p q r) x y =>
      sel_eval pool (.sel p q r) x y (exp_eval pool h _) (exp_eval pool h x) (exp_eval pool h y) nofun
  | .sel (.tab nm ws p) x y =>
      sel_eval pool (.tab nm ws p) x y (exp_eval pool h _) (exp_eval pool h x) (exp_eval pool h y) nofun
  | .tab _ ws i => by simp only [exp, sem, Exp.evalP, exp_eval pool h i]

end WE

end Mathri.IR.Lin
