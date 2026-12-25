/-
The first stage of `erf_cr` with FMA (docs/erf.md), to nearest, as a Lean model and a MathriIR
program, and the kernel's program that `erfc_cr` shares. For `2^-30 ≤ a = |x| < 95.5/16`:

    j/16 the cell nearest to a,  z = a - j/16           `Mathri.Erf.row_red`
    s, l = the kernel on the row j                      `Mathri.Erf.rowKer`
    y = s + l,  accepted when fma(l - (y - s), C[j], y) = y

A rejected `x` (about 0.3%) and every other one take the program of every mode, a cold call. A row has 16
words: `c1h, c1l, k0, …, k7, h0, h1, C`, and three more that only `erfc` uses.
-/
module

public import Mathri.Erf.F64.CR.Row.Red
public import Mathri.Erf.F64.CR.Row.Ker
public import Mathri.Atan.F64.CR.ZTest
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

/-- Whether the rounding test accepts `s + l`. -/
def rowAcc (k : Binary64 × Binary64) (c : ℕ) : Prop :=
  bits64 (ztT k.1 k.2 (f64w c)) = bits64 (ztY k.1 k.2)

instance (k : Binary64 × Binary64) (c : ℕ) : Decidable (rowAcc k c) := by
  unfold rowAcc; infer_instance

/-- The words of `2^-30` and of `95.5/16`, less the first. -/
def erLo : ℕ := 0x3e10000000000000
def erN : ℕ := 0x4017e00000000000 - 0x3e10000000000000

/-- The kernel of `erf` on `a`. -/
def erfRowK (T : List (BitVec 64)) (a : Binary64) : Binary64 × Binary64 :=
  rowKer (rowW T (rwJ a <<< 4) (rwJ a <<< 4)) (rwZ a) (rwZ a)

/-- `erf`, `g` the program of every mode. -/
def erfRowF (T : List (BitVec 64)) (g : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x - BitVec.ofNat 64 erLo).toNat < erN then
    if rowAcc (erfRowK T (f64w (absW x).toNat)) (rwAt T (rwJ (f64w (absW x).toNat) <<< 4) 12) then
      a64Sgn (ztY (erfRowK T (f64w (absW x).toNat)).1 (erfRowK T (f64w (absW x).toNat)).2) x
    else g x
  else g x

/-! ## The program -/

section
variable {Γ : List Ty}

/-- A word of the table. -/
def rwIR (T : List (BitVec 64)) (r : Exp Γ .u32) (n : ℕ) : Exp Γ .f64 :=
  .ofBits64 (.table "" T (.iadd r (.word (BitVec.ofNat 32 n))))

/-- The kernel, on `[zs, z, r', r, …]`. -/
def rowKerIR (T : List (BitVec 64)) :
    Exp (.f64 :: .f64 :: .u32 :: .u32 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "c1h" (.note (.rem
      "Coefficients of the row of the cell: the polynomial's, and h0 + h1 of erf at its center")
    (rwIR T (v# 3) 0)) <|
  .let_ "c1l" (rwIR T (v# 4) 1) <|
  .let_ "k0" (rwIR T (v# 5) 2) <|
  .let_ "k1" (rwIR T (v# 6) 3) <| .let_ "k2" (rwIR T (v# 7) 4) <| .let_ "k3" (rwIR T (v# 8) 5) <|
  .let_ "k4" (rwIR T (v# 9) 6) <| .let_ "k5" (rwIR T (v# 10) 7) <| .let_ "k6" (rwIR T (v# 11) 8) <|
  .let_ "k7" (rwIR T (v# 12) 9) <| .let_ "h0" (rwIR T (v# 12) 10) <|
  .let_ "h1" (rwIR T (v# 13) 11) <|
  .let_ "" (v# 13) <| .let_ "" (v# 13) <|
  SL.compile (Γ := .f64 :: .f64 :: .u32 :: .u32 :: Γ) rowOps 14
    (.tcons (SL.varIR (SL.after rowOps 14) 5) (.tcons (SL.varIR (SL.after rowOps 14) 0) .tnil))

/-- The rounding test, on `[c, y, l, s, …]`. -/
def rowAccIR : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .bool :=
  .expect (.eq (.bits64 (.fma64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 3))) (v# 0) (v# 1)))
    (.bits64 (v# 1))) true

end

/-- `erf` to nearest. -/
def erfRowIR (T : List (BitVec 64)) (g : Fn1D) (cold : String) : Exp [.f64] .f64 :=
  .let_ "ux" (.note (.rem "erf(x) to nearest. ux: the word of x; ax: the word of \
      |x|.")
      (.bits64 (v# 0))) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  -- [ax, ux, x]
  .ite (.expect (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 erLo))) (.word (BitVec.ofNat 64 erN))) true)
    (.let_ "a" (.note (.rem
        "\nFor 2^-30 <= |x| < 95.5/16: j/16 is the multiple of 1/16 nearest to a = |x|, read \
            from the low bits of s = a + 1.5*2^48; r = 16*j is the offset of its row in the \
            table")
        (.ofBits64 (v# 0))) <|
     .let_ "s" (.add64 (v# 0) (.f64 rwM)) <|
     .let_ "r" (.shl (.trunc (.bits64 (v# 0))) 4) <|
     .let_ "" (v# 0) <|
     -- [r', r, s, a, ax, ux, x]
     .let_ "z" (.note (.rem "z = a - j/16, exact") (.sub64 (v# 3) (.sub64 (v# 2) (.f64 rwM)))) <|
     .let_ "" (v# 0) <|
     .unpack (names := ["s", "l"]) (rowKerIR T) <|
     -- [l, s, zs, z, r', r, …], then [c, y, l, s, zs, z, r', r, s, a, ax, ux, x]
     .let_ "y" (.note (.rem
         "\nRounding test: y = s + l is the result when fma(l - (y - s), c, y) = y; a rare \
             rejected x, like every other x, takes the program of every mode")
         (.add64 (v# 1) (v# 0))) <|
     .let_ "c" (rwIR T (v# 5) 12) <|
     .ite rowAccIR (a64SgnIR (v# 1) (v# 11)) (g.cold cold (v# 12)))
    (g.cold cold (v# 2))

/-! ## The program is the model -/

/-- The pool of constants. -/
abbrev rwPool : ℕ → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

private theorem ker_eval {Γ : List Ty} (ops : List SL.Op) (n : ℕ) (ρ : Env (SL.Ctx Γ n)) :
    (SL.compile ops n (.tcons (SL.varIR (SL.after ops n) 5)
      (.tcons (SL.varIR (SL.after ops n) 0) .tnil))).evalP rwPool ρ =
      ((kerOf ops (SL.vals n ρ)).1, (kerOf ops (SL.vals n ρ)).2, ()) := by
  rw [SL.compile_eval]
  simp only [Exp.evalP, SL.varIR_run, kerOf]

theorem rowKerIR_eval {Γ : List Ty} (T : List (BitVec 64)) (z zs : Binary64) (r r' : BitVec 32)
    (ρ : Env Γ) :
    (rowKerIR T).evalP rwPool (.cons zs (.cons z (.cons r' (.cons r ρ)))) =
      ((rowKer (rowW T r r') z zs).1, (rowKer (rowW T r r') z zs).2, ()) := by
  simp only [rowKerIR, rwIR, Exp.evalP, Env.get]
  exact ker_eval (Γ := .f64 :: .f64 :: .u32 :: .u32 :: Γ) rowOps 14 _

theorem ite_eval {Γ : List Ty} {t : Ty} {c : Exp Γ .bool} {a b : Exp Γ t} {ρ : Env Γ} {P : Prop}
    [Decidable P] {A B : t.denote} (hc : c.evalP rwPool ρ = decide P) (ha : a.evalP rwPool ρ = A)
    (hb : b.evalP rwPool ρ = B) : (Exp.ite c a b).evalP rwPool ρ = if P then A else B := by
  show (if c.evalP rwPool ρ = true then _ else _) = _
  rw [hc, ha, hb]
  by_cases h : P <;> simp [h]

theorem unpack_eval {nms : List String} {Γ : List Ty} {ts : List Ty} {t : Ty} (c : Exp Γ (.tup ts))
    (b : Exp (ts.reverseAux Γ) t) (ρ : Env Γ) :
    (Exp.unpack c b nms).evalP rwPool ρ = b.evalP rwPool (Env.pushT (c.evalP rwPool ρ) ρ) := rfl

theorem let_eval {nm : String} {Γ : List Ty} {s t : Ty} (e : Exp Γ s) (b : Exp (s :: Γ) t)
    (ρ : Env Γ) :
    (Exp.let_ nm e b).evalP rwPool ρ = b.evalP rwPool (.cons (e.evalP rwPool ρ) ρ) := rfl

/-- **The program is the model.** -/
theorem erfRowIR_eval (T : List (BitVec 64)) (g : Fn1D) (cold : String) (x : Binary64) :
    (erfRowIR T g cold).eval (.cons x .nil) = erfRowF T g.run x := by
  unfold Exp.eval erfRowIR erfRowF
  rw [let_eval, let_eval]
  refine ite_eval (P := (absW x - BitVec.ofNat 64 erLo).toNat < erN) rfl ?_ rfl
  rw [let_eval, let_eval, let_eval, let_eval, let_eval, let_eval, unpack_eval]
  refine (congrArg (fun k => Exp.evalP rwPool _ (Env.pushT k _))
    (rowKerIR_eval T (rwZ (f64w (absW x).toNat)) (rwZ (f64w (absW x).toNat))
      (rwJ (f64w (absW x).toNat) <<< 4) (rwJ (f64w (absW x).toNat) <<< 4) _)).trans ?_
  change _ = if rowAcc (rowKer _ _ _) _ then a64Sgn (ztY (rowKer _ _ _).1 (rowKer _ _ _).2) x else _
  generalize rowKer (rowW T (rwJ (f64w (absW x).toNat) <<< 4) (rwJ (f64w (absW x).toNat) <<< 4))
    (rwZ (f64w (absW x).toNat)) (rwZ (f64w (absW x).toNat)) = k
  rw [let_eval, let_eval]
  exact ite_eval rfl rfl rfl

end Mathri.Erf
