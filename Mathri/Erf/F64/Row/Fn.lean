/-
The rows of the binary64 `erf` and `erfc`, with FMA or without (the flag `f`; docs/erf.md) as Lean models and MathriIR
pieces: the words of a row, the kernel `Mathri.Erf.rowKer` on them, and `erf`'s range and kernel value.
A row has 16 words: `c1h, c1l, k0, …, k7, h0, h1, C`, and three more that only `erfc` uses.
-/
module

public import Mathri.Erf.F64.Row.Red
public import Mathri.Erf.F64.Row.Ker
public import Mathri.Atan.F64.Fn
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-! ## The model -/

/-- The word `n` of the row that starts at `r`. -/
def rwAt (T : List (BitVec 64)) (r : BitVec 32) (n : ℕ) : ℕ :=
  (T.getD ((r + BitVec.ofNat 32 n).toNat % T.length) 0).toNat

/-- The kernel's words: the polynomial's at `r`, `h0` and `h1` at `r'`. -/
def rowW (T : List (BitVec 64)) (r r' : BitVec 32) : List ℕ :=
  [rwAt T r 0, rwAt T r 1, rwAt T r 2, rwAt T r 3, rwAt T r 4, rwAt T r 5, rwAt T r 6, rwAt T r 7,
    rwAt T r 8, rwAt T r 9, rwAt T r' 10, rwAt T r' 11]

/-- The words of `2^-30` and of `95.5/16`, less the first. -/
def erLo : ℕ := 0x3e10000000000000
def erN : ℕ := 0x4017e00000000000 - 0x3e10000000000000

/-- The kernel of `erf` on `a`. -/
def erfRowK (f : Bool) (T : List (BitVec 64)) (a : Binary64) : Binary64 × Binary64 :=
  rowKerF f (rowW T (rwJ a <<< 4) (rwJ a <<< 4)) (rwZ a) (rwZ a)

/-! ## The program -/

section
variable {Γ : List Ty}

/-- A word of the table. -/
def rwIR (T : List (BitVec 64)) (r : Exp Γ .u32) (n : ℕ) : Exp Γ .f64 :=
  .ofBits64 (.table "" T (.iadd r (.word (BitVec.ofNat 32 n))))

/-- The kernel, on `[zs, z, r', r, …]`. -/
def rowKerIR (f : Bool) (T : List (BitVec 64)) :
    Exp (.f64 :: .f64 :: .u32 :: .u32 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem
      "The row: s + l = h0 + h1 + c1*zs + zs*z*(k0 + k1*z + ... + k7*z^7), c1 = c1h + c1l, the \
          polynomial by\nEstrin's scheme, the products with zs with their errors.") <|
  .let_ "c1h" (rwIR T (v# 3) 0) <| .let_ "c1l" (rwIR T (v# 4) 1) <| .let_ "k0" (rwIR T (v# 5) 2) <|
  .let_ "k1" (rwIR T (v# 6) 3) <| .let_ "k2" (rwIR T (v# 7) 4) <| .let_ "k3" (rwIR T (v# 8) 5) <|
  .let_ "k4" (rwIR T (v# 9) 6) <| .let_ "k5" (rwIR T (v# 10) 7) <| .let_ "k6" (rwIR T (v# 11) 8) <|
  .let_ "k7" (rwIR T (v# 12) 9) <| .let_ "h0" (rwIR T (v# 12) 10) <| .let_ "h1" (rwIR T (v# 13) 11) <|
  .let_ "z" (v# 13) <| .let_ "zs" (v# 13) <|
  if f then
    SL.compile (Γ := .f64 :: .f64 :: .u32 :: .u32 :: Γ) rowOps 14
      (.tcons (SL.varIR (SL.after rowOps 14) 5) (.tcons (SL.varIR (SL.after rowOps 14) 0) .tnil))
  else
    .let_ "p" (.mul64 (v# 0) (v# 13)) <| .let_ "pe" (dkPCall (v# 1) (v# 14) (v# 0)) <|
    SL.compile (Γ := .f64 :: .f64 :: .u32 :: .u32 :: Γ) rowOpsN 16
      (.tcons (SL.varIR (SL.after rowOpsN 16) 3) (.tcons (SL.varIR (SL.after rowOpsN 16) 0) .tnil))

end

/-! ## The program is the model -/

/-- The pool of constants. -/
abbrev rwPool : ℕ → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

private theorem ker_eval {Γ : List Ty} (ops : List SL.Op) (n i : ℕ) (ρ : Env (SL.Ctx Γ n)) :
    (SL.compile ops n (.tcons (SL.varIR (SL.after ops n) i)
      (.tcons (SL.varIR (SL.after ops n) 0) .tnil))).evalP rwPool ρ =
      ((SL.run ops (SL.vals n ρ)).getD i (SL.word 0), (SL.run ops (SL.vals n ρ)).getD 0 (SL.word 0), ()) := by
  rw [SL.compile_eval]
  simp only [Exp.evalP, SL.varIR_run]

theorem rowKerIR_eval {Γ : List Ty} (f : Bool) (T : List (BitVec 64)) (z zs : Binary64) (r r' : BitVec 32)
    (ρ : Env Γ) :
    (rowKerIR f T).evalP rwPool (.cons zs (.cons z (.cons r' (.cons r ρ)))) =
      ((rowKerF f (rowW T r r') z zs).1, (rowKerF f (rowW T r r') z zs).2, ()) := by
  cases f
  · simp only [rowKerIR, rwIR, Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get, dkPCall_eval]
    exact ker_eval (Γ := .f64 :: .f64 :: .u32 :: .u32 :: Γ) rowOpsN 16 3 _
  · simp only [rowKerIR, rwIR, ↓reduceIte, Exp.evalP, Env.get]
    exact ker_eval (Γ := .f64 :: .f64 :: .u32 :: .u32 :: Γ) rowOps 14 5 _

theorem ite_eval {Γ : List Ty} {t : Ty} {c : Exp Γ .bool} {a b : Exp Γ t} {ρ : Env Γ} {P : Prop}
    [Decidable P] {A B : t.denote} (hc : c.evalP rwPool ρ = decide P) (ha : a.evalP rwPool ρ = A)
    (hb : b.evalP rwPool ρ = B) : (Exp.ite c a b).evalP rwPool ρ = if P then A else B := by
  show (if c.evalP rwPool ρ = true then _ else _) = _
  rw [hc, ha, hb]
  by_cases h : P <;> simp [h]

theorem unpack_eval {nms : List String} {Γ : List Ty} {ts : List Ty} {t : Ty} (c : Exp Γ (.tup ts))
    (b : Exp (ts.reverseAux Γ) t) (ρ : Env Γ) :
    (Exp.unpack c b nms).evalP rwPool ρ = b.evalP rwPool (Env.pushT (c.evalP rwPool ρ) ρ) := rfl

theorem let_eval {nm : String} {Γ : List Ty} {s t : Ty} (e : Exp Γ s) (b : Exp (s :: Γ) t) (ρ : Env Γ) :
    (Exp.let_ nm e b).evalP rwPool ρ = b.evalP rwPool (.cons (e.evalP rwPool ρ) ρ) := rfl

theorem note_eval {Γ : List Ty} {t : Ty} (n : Note) (e : Exp Γ t) (ρ : Env Γ) :
    (Exp.note n e).evalP rwPool ρ = e.evalP rwPool ρ := rfl

end Mathri.Erf
