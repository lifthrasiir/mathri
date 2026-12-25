/-
Straight-line binary64 kernels as data: a list of operations (`SL.Op`) on the values computed so
far, the latest first (operand `i` is the `i`-th latest, as a de Bruijn index).

* `SL.run`: the values the list computes, on Lean's binary64;
* `SL.compile`: the same operations as nested `let`s of a MathriIR program, and `SL.compile_eval`:
  they compute what `run` computes;
* `sl% [x, y] { a := x * y; b := fma(a, -x, 0x3ff0000000000000); (s, e) := a + b; … }`: a list with
  names instead of indices; `(s, e)` are a sum or a product and its rounding error (`Op.sum2`,
  `Op.prod2`).

`Mathri.IR.SL.Bound` bounds the rounding errors of such a list by computation.
-/
module

public import Mathri.IR
public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.IR.SL

open FloatLib.Floats

/-- An operand: a value computed before or its negation, by its index, or a constant word. -/
inductive Arg where
  | v (i : Nat)
  | n (i : Nat)
  | c (w : Nat)
  deriving Repr, DecidableEq

inductive Op where
  | mul (a b : Arg)
  | add (a b : Arg)
  | sub (a b : Arg)
  | fma (a b c : Arg)
  | div (a b : Arg)
  /-- Fast2Sum, two values: `s = RN(a + b)`, then `b - (s - a)`, the latest. -/
  | sum2 (a b : Arg)
  /-- TwoProd, two values: `p = RN(a·b)`, then `fma(a, b, -p)`, the latest. -/
  | prod2 (a b : Arg)
  deriving Repr, DecidableEq

/-! ## The values -/

/-- A constant, by its word. -/
abbrev word (w : Nat) : Binary64 := ExecFloat.Binary.ofNatBits w

def Arg.get : Arg → List Binary64 → Binary64
  | .v i, xs => xs.getD i (word 0)
  | .n i, xs => -(xs.getD i (word 0))
  | .c w, _ => word w

/-- The values of an operation, the latest first. -/
def Op.eval : Op → List Binary64 → List Binary64
  | .mul a b, xs => [a.get xs * b.get xs]
  | .add a b, xs => [a.get xs + b.get xs]
  | .sub a b, xs => [a.get xs - b.get xs]
  | .fma a b c, xs => [ExecFloat.Binary.fma (a.get xs) (b.get xs) (c.get xs)]
  | .div a b, xs => [a.get xs / b.get xs]
  | .sum2 a b, xs => [b.get xs - ((a.get xs + b.get xs) - a.get xs), a.get xs + b.get xs]
  | .prod2 a b, xs =>
    [ExecFloat.Binary.fma (a.get xs) (b.get xs) (-(a.get xs * b.get xs)), a.get xs * b.get xs]

/-- The values after the operations, the latest first. -/
def run : List Op → List Binary64 → List Binary64
  | [], xs => xs
  | o :: os, xs => run os (o.eval xs ++ xs)

/-! ## The program -/

/-- `n` binary64 variables in front of `Γ`. -/
def Ctx (Γ : List Ty) : Nat → List Ty
  | 0 => Γ
  | n + 1 => .f64 :: Ctx Γ n

/-- The number of values an operation gives. -/
def Op.outs : Op → Nat
  | .sum2 _ _ | .prod2 _ _ => 2
  | .mul _ _ | .add _ _ | .sub _ _ | .fma _ _ _ | .div _ _ => 1

/-- `n` variables more, one at a time, so that contexts reduce. -/
def bump : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => bump k (n + 1)

/-- The number of variables after the operations. -/
def after : List Op → Nat → Nat
  | [], n => n
  | o :: os, n => after os (bump o.outs n)

/-- The binary64 variables of an environment, the latest first. -/
def vals {Γ : List Ty} : (n : Nat) → Env (Ctx Γ n) → List Binary64
  | 0, _ => []
  | n + 1, .cons x ρ => x :: vals n ρ

def varIR {Γ : List Ty} : (n i : Nat) → Exp (Ctx Γ n) .f64
  | 0, _ => .f64 0
  | n + 1, i => match varAt (n + 1) i with
    | some x => .var x
    | none => .f64 0
where
  varAt {Γ : List Ty} : (n i : Nat) → Option (Var (Ctx Γ n) .f64)
  | 0, _ => none
  | _ + 1, 0 => some .zero
  | n + 1, i + 1 => (varAt n i).map .succ

def Arg.ir {Γ : List Ty} (n : Nat) : Arg → Exp (Ctx Γ n) .f64
  | .v i => varIR n i
  | .n i => .neg64 (varIR n i)
  | .c w => .f64 w

/-- An operand one variable later. -/
def Arg.up : Arg → Arg
  | .v i => .v (i + 1)
  | .n i => .n (i + 1)
  | .c w => .c w

/-- An operation as `let`s around `body`. -/
def Op.ir {Γ : List Ty} {t : Ty} (n : Nat) :
    (o : Op) → Exp (Ctx Γ (bump o.outs n)) t → Exp (Ctx Γ n) t
  | .mul a b, k => .let_ "" (.mul64 (a.ir n) (b.ir n)) k
  | .add a b, k => .let_ "" (.add64 (a.ir n) (b.ir n)) k
  | .sub a b, k => .let_ "" (.sub64 (a.ir n) (b.ir n)) k
  | .fma a b c, k => .let_ "" (.fma64 (a.ir n) (b.ir n) (c.ir n)) k
  | .div a b, k => .let_ "" (.div64 (a.ir n) (b.ir n)) k
  | .sum2 a b, k => .let_ "" (.add64 (a.ir n) (b.ir n))
      (.let_ "" (.sub64 (b.up.ir (n + 1)) (.sub64 (varIR (n + 1) 0) (a.up.ir (n + 1)))) k)
  | .prod2 a b, k => .let_ "" (.mul64 (a.ir n) (b.ir n))
      (.let_ "" (.fma64 (a.up.ir (n + 1)) (b.up.ir (n + 1)) (.neg64 (varIR (n + 1) 0))) k)

/-- The operations as nested `let`s around `body`. -/
def compile {Γ : List Ty} {t : Ty} : (os : List Op) → (n : Nat) → Exp (Ctx Γ (after os n)) t →
    Exp (Ctx Γ n) t
  | [], _, body => body
  | o :: os, n, body => o.ir n (compile os (bump o.outs n) body)

/-- The environment after an operation. -/
def Op.env {Γ : List Ty} (n : Nat) (ρ : Env (Ctx Γ n)) : (o : Op) → Env (Ctx Γ (bump o.outs n))
  | .mul a b => .cons (a.get (vals n ρ) * b.get (vals n ρ)) ρ
  | .add a b => .cons (a.get (vals n ρ) + b.get (vals n ρ)) ρ
  | .sub a b => .cons (a.get (vals n ρ) - b.get (vals n ρ)) ρ
  | .fma a b c => .cons (ExecFloat.Binary.fma (a.get (vals n ρ)) (b.get (vals n ρ)) (c.get (vals n ρ))) ρ
  | .div a b => .cons (a.get (vals n ρ) / b.get (vals n ρ)) ρ
  | .sum2 a b => .cons (b.get (vals n ρ) - ((a.get (vals n ρ) + b.get (vals n ρ)) - a.get (vals n ρ)))
      (.cons (a.get (vals n ρ) + b.get (vals n ρ)) ρ)
  | .prod2 a b => .cons (ExecFloat.Binary.fma (a.get (vals n ρ)) (b.get (vals n ρ))
      (-(a.get (vals n ρ) * b.get (vals n ρ)))) (.cons (a.get (vals n ρ) * b.get (vals n ρ)) ρ)

/-- The environment after the operations. -/
def runEnv {Γ : List Ty} : (os : List Op) → (n : Nat) → Env (Ctx Γ n) → Env (Ctx Γ (after os n))
  | [], _, ρ => ρ
  | o :: os, n, ρ => runEnv os (bump o.outs n) (o.env n ρ)

private theorem varAt_get {Γ : List Ty} : ∀ (n i : Nat) (ρ : Env (Ctx Γ n)),
    (match varIR.varAt (Γ := Γ) n i with
      | some x => ρ.get x
      | none => word 0) = (vals n ρ).getD i (word 0)
  | 0, _, _ => rfl
  | _ + 1, 0, .cons _ _ => rfl
  | n + 1, i + 1, .cons x ρ => by
    have h := varAt_get n i ρ
    simp only [varIR.varAt, vals, List.getD_cons_succ]
    rw [← h]
    cases varIR.varAt (Γ := Γ) n i <;> rfl

private theorem varIR_eval {Γ : List Ty} (pool : Nat → Binary32) (n i : Nat) (ρ : Env (Ctx Γ n)) :
    (varIR n i).evalP pool ρ = (vals n ρ).getD i (word 0) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [← varAt_get]
    simp only [varIR]
    cases varIR.varAt (Γ := Γ) (n + 1) i <;> rfl

private theorem Arg.ir_eval {Γ : List Ty} (pool : Nat → Binary32) (n : Nat) (a : Arg)
    (ρ : Env (Ctx Γ n)) : (a.ir n).evalP pool ρ = a.get (vals n ρ) := by
  cases a with
  | v i => exact varIR_eval pool n i ρ
  | n i => simp only [Arg.ir, Exp.evalP, varIR_eval, Arg.get]
  | c w => rfl

private theorem Arg.up_get (a : Arg) (x : Binary64) (xs : List Binary64) :
    a.up.get (x :: xs) = a.get xs := by
  cases a <;> rfl

private theorem Arg.up_eval {Γ : List Ty} (pool : Nat → Binary32) (n : Nat) (a : Arg)
    (ρ : Env (Ctx Γ n)) (x : Binary64) :
    (a.up.ir (n + 1)).evalP pool (Env.cons x ρ : Env (Ctx Γ (n + 1))) = a.get (vals n ρ) := by
  exact (Arg.ir_eval pool (n + 1) a.up (Env.cons x ρ : Env (Ctx Γ (n + 1)))).trans (a.up_get x _)

private theorem Op.ir_eval {Γ : List Ty} {t : Ty} (pool : Nat → Binary32) (n : Nat) (o : Op)
    (k : Exp (Ctx Γ (bump o.outs n)) t) (ρ : Env (Ctx Γ n)) :
    (o.ir n k).evalP pool ρ = k.evalP pool (o.env n ρ) := by
  cases o with
  | sum2 a b =>
    simp only [Op.ir, Exp.evalP, Arg.ir_eval, Op.env]
    exact congrArg₂ (fun p q : Binary64 => k.evalP pool
      (.cons (p - ((a.get (vals n ρ) + b.get (vals n ρ)) - q))
        (.cons (a.get (vals n ρ) + b.get (vals n ρ)) ρ)))
      (b.up_eval pool n ρ _) (a.up_eval pool n ρ _)
  | prod2 a b =>
    simp only [Op.ir, Exp.evalP, Arg.ir_eval, Op.env]
    exact congrArg₂ (fun p q : Binary64 => k.evalP pool
      (.cons (ExecFloat.Binary.fma p q (-(a.get (vals n ρ) * b.get (vals n ρ))))
        (.cons (a.get (vals n ρ) * b.get (vals n ρ)) ρ)))
      (a.up_eval pool n ρ _) (b.up_eval pool n ρ _)
  | _ => simp only [Op.ir, Exp.evalP, Arg.ir_eval, Op.env]; rfl

/-- **The program computes what `run` computes.** -/
theorem compile_eval {Γ : List Ty} {t : Ty} (pool : Nat → Binary32) :
    ∀ (os : List Op) (n : Nat) (body : Exp (Ctx Γ (after os n)) t) (ρ : Env (Ctx Γ n)),
      (compile os n body).evalP pool ρ = body.evalP pool (runEnv os n ρ)
  | [], _, _, _ => rfl
  | o :: os, n, body, ρ => by
    simp only [compile, Op.ir_eval, runEnv]
    exact compile_eval pool os (bump o.outs n) body _

private theorem Op.vals_env {Γ : List Ty} (n : Nat) (ρ : Env (Ctx Γ n)) (o : Op) :
    vals (bump o.outs n) (o.env n ρ) = o.eval (vals n ρ) ++ vals n ρ := by
  cases o <;> rfl

theorem vals_runEnv {Γ : List Ty} : ∀ (os : List Op) (n : Nat) (ρ : Env (Ctx Γ n)),
    vals (after os n) (runEnv os n ρ) = run os (vals n ρ)
  | [], _, _ => rfl
  | o :: os, n, ρ => by
    simp only [after, runEnv, run]
    rw [vals_runEnv os _ _, Op.vals_env]

/-- The variable `i` after the operations. -/
theorem varIR_run {Γ : List Ty} (pool : Nat → Binary32) (os : List Op) (n i : Nat)
    (ρ : Env (Ctx Γ n)) :
    (varIR (after os n) i).evalP pool (runEnv os n ρ) = (run os (vals n ρ)).getD i (word 0) := by
  rw [varIR_eval, vals_runEnv]

/-! ## Names for the indices -/

declare_syntax_cat sl_arg
declare_syntax_cat sl_op
syntax ident : sl_arg
syntax "-" ident : sl_arg
syntax num : sl_arg
syntax sl_arg " * " sl_arg : sl_op
syntax sl_arg " + " sl_arg : sl_op
syntax sl_arg " - " sl_arg : sl_op
syntax sl_arg " / " sl_arg : sl_op
syntax "fma(" sl_arg ", " sl_arg ", " sl_arg ")" : sl_op
declare_syntax_cat sl_let
syntax ident " := " sl_op ";" : sl_let
syntax "(" ident ", " ident ")" " := " sl_arg " + " sl_arg ";" : sl_let
syntax "(" ident ", " ident ")" " := " sl_arg " * " sl_arg ";" : sl_let
/-- The operations on the inputs in brackets, the first of which is the earliest value. -/
syntax "sl% " "[" ident,* "]" " { " sl_let* " }" : term

open Lean in
macro_rules
  | `(sl% [$xs,*] { $ls* }) => do
    let mut names : List Name := xs.getElems.toList.reverse.map (·.getId)
    let arg (names : List Name) (a : TSyntax `sl_arg) : MacroM (TSyntax `term) := do
      let idx (x : TSyntax `ident) : MacroM (TSyntax `num) :=
        match names.findIdx? (· == x.getId) with
        | some i => pure (quote i)
        | none => Macro.throwErrorAt x s!"unknown value {x.getId}"
      match a with
      | `(sl_arg| $x:ident) => do `(Arg.v $(← idx x))
      | `(sl_arg| - $x:ident) => do `(Arg.n $(← idx x))
      | `(sl_arg| $w:num) => `(Arg.c $w)
      | _ => Macro.throwUnsupported
    let mut os : Array (TSyntax `term) := #[]
    for l in ls do
      let g := arg names
      match l with
      | `(sl_let| $x:ident := $o:sl_op;) =>
        let t ← match o with
          | `(sl_op| $a:sl_arg * $b:sl_arg) => do `(Op.mul $(← g a) $(← g b))
          | `(sl_op| $a:sl_arg + $b:sl_arg) => do `(Op.add $(← g a) $(← g b))
          | `(sl_op| $a:sl_arg - $b:sl_arg) => do `(Op.sub $(← g a) $(← g b))
          | `(sl_op| $a:sl_arg / $b:sl_arg) => do `(Op.div $(← g a) $(← g b))
          | `(sl_op| fma($a:sl_arg, $b:sl_arg, $c:sl_arg)) => do
            `(Op.fma $(← g a) $(← g b) $(← g c))
          | _ => Macro.throwUnsupported
        os := os.push t
        names := x.getId :: names
      | `(sl_let| ($s:ident, $e:ident) := $a:sl_arg + $b:sl_arg;) =>
        os := os.push (← `(Op.sum2 $(← g a) $(← g b)))
        names := e.getId :: s.getId :: names
      | `(sl_let| ($s:ident, $e:ident) := $a:sl_arg * $b:sl_arg;) =>
        os := os.push (← `(Op.prod2 $(← g a) $(← g b)))
        names := e.getId :: s.getId :: names
      | _ => Macro.throwUnsupported
    `(([$os,*] : List Op))

end Mathri.IR.SL
