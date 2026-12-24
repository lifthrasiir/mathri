/-
Rounding errors of a straight-line binary64 kernel (`Mathri.IR.SL`), by computation.

`absRun` runs the operations on abstract values `AV`, natural numbers in units of `2^-256` that
bound a value `x` and the real `X` it stands for (its *ideal*): `|X| ≤ m·ρ^p`, `|X| ≥ l·ρ^p`,
`|x - X| ≤ e·ρ^p`, and `x` is a multiple of `2^-g` (nothing if `g ≥ 1074`). The real `0 ≤ ρ ≤ 1` is the caller's (say the
magnitude of the reduced argument): a power of it lets the errors be relative where the function
has a zero. `irun` gives the ideals: exact operations on the ideals of the operands, except that

* the sum `s` of `Op.sum2` and the product of `Op.prod2` are their own ideals, and the ideal of the
  second value is what the first lacks of the exact result. So the two ideals add up to the exact
  sum or product of the ideals, and a computed error term that is exact costs nothing.

`absRun_good` (`Mathri.IR.SL.Sound`): if `absRun` gives a list, it bounds the values of `run` against the ideals of `irun`.
A certificate is one evaluation of `absRun` (`by decide +kernel`), once for each row of a table.
-/
module

public import Mathri.IR.SL

@[expose] public section

namespace Mathri.IR.SL

open FloatLib.Floats Mathri.F64

/-! ## The ideals -/

/-- The ideal of an operand. -/
noncomputable def Arg.ideal : Arg → List ℝ → ℝ
  | .v i, Xs => Xs.getD i 0
  | .n i, Xs => -(Xs.getD i 0)
  | .c w, _ => val (word w)

/-- The ideals of the values of an operation, the latest first. -/
noncomputable def Op.ideal : Op → List Binary64 → List ℝ → List ℝ
  | .mul a b, _, Xs => [a.ideal Xs * b.ideal Xs]
  | .add a b, _, Xs => [a.ideal Xs + b.ideal Xs]
  | .sub a b, _, Xs => [a.ideal Xs - b.ideal Xs]
  | .fma a b c, _, Xs => [a.ideal Xs * b.ideal Xs + c.ideal Xs]
  | .div a b, _, Xs => [a.ideal Xs / b.ideal Xs]
  | .sum2 a b, xs, Xs =>
    [a.ideal Xs + b.ideal Xs - val (a.get xs + b.get xs), val (a.get xs + b.get xs)]
  | .prod2 a b, xs, Xs =>
    [a.ideal Xs * b.ideal Xs - val (a.get xs * b.get xs), val (a.get xs * b.get xs)]

/-- The ideals after the operations, the latest first. -/
noncomputable def irun : List Op → List Binary64 → List ℝ → List ℝ
  | [], _, Xs => Xs
  | o :: os, xs, Xs => irun os (o.eval xs ++ xs) (o.ideal xs Xs ++ Xs)

/-! ## Abstract values -/

/-- Bounds in units of `2^-256`; see the head of the module. -/
structure AV where
  m : Nat
  l : Nat
  e : Nat
  p : Nat
  g : Nat
  deriving Repr, DecidableEq

/-- What is known of `ρ`: `ρ ≤ R·2^-256`, and `ρ = 0` or `ρ ≥ 2^-L`. -/
structure Cfg where
  R : Nat
  L : Nat

/-- `n·2^-k`, rounded up. -/
def up (n k : Nat) : Nat := (n + (2 ^ k - 1)) >>> k

def AV.zero (a : AV) : Bool := a.m == 0 && a.e == 0

/-- The bounds in a lower power of `ρ`. -/
def AV.lower (c : Cfg) (q : Nat) (a : AV) : AV :=
  if a.p = q then a else
    { m := up (a.m * c.R ^ (a.p - q)) (256 * (a.p - q)), l := 0,
      e := up (a.e * c.R ^ (a.p - q)) (256 * (a.p - q)), p := q, g := a.g }

/-- The power of `ρ` for a sum. -/
def AV.com (a b : AV) : Nat := if a.zero then b.p else if b.zero then a.p else min a.p b.p

def AV.addX (c : Cfg) (a b : AV) : AV :=
  let a' := a.lower c (a.com b)
  let b' := b.lower c (a.com b)
  { m := a'.m + b'.m, l := max (a'.l - b'.m) (b'.l - a'.m), e := a'.e + b'.e, p := a.com b,
    g := max a.g b.g }

def AV.mulX (a b : AV) : AV :=
  { m := up (a.m * b.m) 256, l := (a.l * b.l) >>> 256,
    e := up (a.e * (b.m + b.e) + a.m * b.e) 256, p := a.p + b.p, g := a.g + b.g }

/-- A quotient, by a denominator bounded away from zero. -/
def AV.divX (a b : AV) : Option AV :=
  if b.p = 0 ∧ b.e < b.l then
    some { m := (a.m <<< 256) / b.l + 1, l := (a.l <<< 256) / (b.m + 1),
           e := ((a.e * b.l + a.m * b.e) <<< 256) / (b.l * (b.l - b.e)) + 1, p := a.p, g := 1074 }
  else none

/-- What rounding adds to the error. -/
def AV.delta (a : AV) : Nat :=
  if a.p = 0 then (2 ^ Nat.log2 (a.m + a.e)) >>> 53 + 2 else (a.m + a.e) >>> 53 + 2

/-- The bounds of a rounded value from those of the real that is rounded. -/
def AV.rnd (c : Cfg) (a : AV) : Option AV :=
  if a.zero ∨ (a.g < 1074 ∧ ((a.lower c 0).m + (a.lower c 0).e) <<< a.g ≤ 2 ^ 309) then
    some { a with g := min a.g 1074 }
  else if a.m + a.e ≤ 2 ^ 1200 ∧ 256 + c.L * a.p ≤ 900 then
    some { a with e := a.e + a.delta, g := min a.g 1074 }
  else none

/-- A value is `0` or at least `2^-low`. -/
def AV.low (c : Cfg) (a : AV) : Nat := if a.e < a.l then min a.g (256 + c.L * a.p) else a.g

/-- A rounded value that is its own ideal and what it lacks, from the bounds `a` of the exact real
and those `r` of the rounded value. -/
def AV.split (a r : AV) : List AV :=
  [{ m := r.e, l := 0, e := a.e, p := a.p, g := r.g },
   { m := a.m + r.e, l := a.l - r.e, e := 0, p := a.p, g := r.g }]

/-- The bounds of a constant. -/
def cst (w : Nat) : Option AV :=
  if w = 0 then some ⟨0, 0, 0, 0, 0⟩ else
    let E := w / 2 ^ 52 % 2048
    let M := 2 ^ 52 + w % 2 ^ 52
    let t := Nat.log2 (Nat.gcd M (2 ^ 52))
    if w < 2 ^ 64 ∧ 0 < E ∧ E < 2047 ∧ M % 2 ^ t = 0 then
      some { m := up (M * 2 ^ E) 819, l := (M * 2 ^ E) >>> 819, e := 0, p := 0, g := 1075 - (E + t) }
    else none

/-- A constant that stands for a real within `e·2^-256` of it. -/
def cstE (w e : Nat) : Option AV :=
  (cst w).map fun a => { a with m := a.m + e, l := a.l - e, e := e }

def Arg.av (as : List AV) : Arg → Option AV
  | .v i | .n i => as[i]?
  | .c w => cst w

/-- The bounds of the values of an operation, the latest first. -/
def Op.av (c : Cfg) (as : List AV) : Op → Option (List AV)
  | .mul a b => do return [← ((← a.av as).mulX (← b.av as)).rnd c]
  | .add a b | .sub a b => do return [← ((← a.av as).addX c (← b.av as)).rnd c]
  | .fma x y z => do return [← (((← x.av as).mulX (← y.av as)).addX c (← z.av as)).rnd c]
  | .div a b => do return [← (← (← a.av as).divX (← b.av as)).rnd c]
  | .sum2 x y => do
    let a ← x.av as
    let b ← y.av as
    let a' := a.lower c (a.com b)
    let b' := b.lower c (a.com b)
    let s := a.addX c b
    let r ← s.rnd c
    if (a.zero ∨ b.zero ∨ b'.m + b'.e + a'.e + 1 ≤ a'.l) ∧ a'.m + a'.e + b'.m + b'.e ≤ 2 ^ 1200 ∧
      256 + c.L * a.com b ≤ 900 then some (s.split r) else none
  | .prod2 x y => do
    let a ← x.av as
    let b ← y.av as
    let r ← (a.mulX b).rnd c
    if (a.mulX b).m + (a.mulX b).e ≤ 2 ^ 1200 ∧ (a.zero ∨ b.zero ∨ a.low c + b.low c ≤ 900) then
      some ((a.mulX b).split r) else none

/-- The bounds after the operations, the latest first. -/
def absRun (c : Cfg) : List Op → List AV → Option (List AV)
  | [], as => some as
  | o :: os, as => do absRun c os ((← o.av c as) ++ as)

/-! ## Their meaning -/

/-- `2^256`, the scale. -/
noncomputable def S : ℝ := 2 ^ 256

theorem S_eq : S = 2 ^ 256 := by rw [S]
theorem S_pos : 0 < S := by rw [S_eq]; positivity

structure Cfg.Ok (c : Cfg) (ρ : ℝ) : Prop where
  nonneg : 0 ≤ ρ
  le_one : ρ ≤ 1
  le : ρ * S ≤ c.R
  low : ρ = 0 ∨ 1 ≤ ρ * 2 ^ c.L

/-- The bounds hold for a real `z` that stands for `Z`. -/
structure AV.Holds (ρ : ℝ) (a : AV) (z Z : ℝ) : Prop where
  m : |Z| * S ≤ a.m * ρ ^ a.p
  l : a.l * ρ ^ a.p ≤ |Z| * S
  e : |z - Z| * S ≤ a.e * ρ ^ a.p
  g : a.g < 1074 → ∃ k : ℤ, z * 2 ^ a.g = k

/-- The bounds hold for a finite binary64. -/
def AV.Good (ρ : ℝ) (a : AV) (x : Binary64) (X : ℝ) : Prop := Fin64 x ∧ a.Holds ρ (val x) X

/-- The bounds hold for a list of values and their ideals. -/
def Goods (ρ : ℝ) : List AV → List Binary64 → List ℝ → Prop
  | [], [], [] => True
  | a :: as, x :: xs, X :: Xs => a.Good ρ x X ∧ Goods ρ as xs Xs
  | _, _, _ => False

end Mathri.IR.SL
