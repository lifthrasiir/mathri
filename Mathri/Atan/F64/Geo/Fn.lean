/-
The binary64 programs on `x·S(x²)` (docs/atan.md, "Cells of x²"), `S(w) = arctan(√w)/√w` or
`arcsin(√w)/√w`, with no division, no square root and no choice on `x` but the range test:

    if lo ≤ |x| < hi
      u = fma(x, x, 1)   (`asin`, `acos`: fma(-x, x, 1 - 2^-53))
      j = (bits(u) >> 48) & 127, or 255 for `atan`   the cell: 16 for each binade of u
      t_1, t_2, … = words of the row j of the tables
      the operations `os` on [x, t_1, t_2, …]         (`Mathri.IR.SL`), the last of which is the result
    else if |x| < lo: x, or RN(π/2) for `acos`
    else slow(x)

The operations start with `t = fma(x, x, -w_j)`: `w_j`, near the middle of the cell, is chosen so that
`S(w_j)` is a binary64 number up to about `2^-63`, the row's `c_0`, which needs no second word.
`slow` is a whole program for the same function, called cold.
-/
module

public import Mathri.IR.SL
public import Mathri.Exp2.F64.CR.QuickFn

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-! ## The model -/

/-- `1 + x²` or `1 - x²`, rounded; the latter below 1 for every `x`. -/
def uF (asn : Bool) (x : Binary64) : Binary64 :=
  if asn then ExecFloat.Binary.fma (-x) x (SL.word 0x3fefffffffffffff)
  else ExecFloat.Binary.fma x x (SL.word 0x3ff0000000000000)

/-- 128 rows, or 256 for the arctangent, whose `u` has more binades. -/
def mask (asn : Bool) : BitVec 64 := if asn then 127#64 else 255#64

/-- The row, from the word of `u`. -/
def rowJ (asn : Bool) (u : Binary64) : BitVec 32 :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u) >>> 48) &&& mask asn).setWidth 32

/-- A column of a table of rows of `2^k` words: the table, `k` and the column. -/
abbrev Col := List (BitVec 64) × ℕ × ℕ

/-- The word of the row `j`. -/
def Col.at (c : Col) (j : BitVec 32) : Binary64 :=
  SL.word (c.1.getD (((j <<< c.2.1) ||| BitVec.ofNat 32 c.2.2).toNat % c.1.length) 0).toNat

/-- The values the operations start from, the latest first. -/
def inputs (asn : Bool) (cs : List Col) (x : Binary64) : List Binary64 :=
  (cs.map (·.at (rowJ asn (uF asn x)))).reverse ++ [x]

/-- The kernel. -/
def ker (asn : Bool) (cs : List Col) (os : List SL.Op) (x : Binary64) : Binary64 :=
  (SL.run os (inputs asn cs x)).getD 0 (SL.word 0)

/-! ## The program -/

section
variable {Γ : List Ty}

/-- The variable below `n` binary64 ones. -/
def under : (n : ℕ) → Var (SL.Ctx (.u32 :: Γ) n) .u32
  | 0 => .zero
  | n + 1 => .succ (under n)

/-- The names of the words of a row, by their columns. -/
def rowName (i : ℕ) : String := if i = 0 then "w" else s!"c{i - 1}"

/-- The columns `cs` of the row `j` as `let`s; `i` is the first one's place in the row, for its name. -/
def loadIR {t : Ty} : (cs : List Col) → (n : ℕ) →
    Exp (SL.Ctx (.u32 :: Γ) (SL.bump cs.length n)) t → (i : ℕ := 0) → Exp (SL.Ctx (.u32 :: Γ) n) t
  | [], _, k, _ => k
  | c :: cs, n, k, i => .let_ (rowName i) (.ofBits64 (.table "" c.1
      (.or (.shl (.var (under n)) c.2.1) (.word (BitVec.ofNat 32 c.2.2))))) (loadIR cs (n + 1) k (i + 1))

/-- The remark above the polynomial. -/
def polyNote : Note :=
  .rem "\nWith t = x^2 - w and S(t) = c0 + c1*t + ... (Estrin), x*S(t) is atan or asin of x;
      acos(x) is pi/2 minus it."

/-- The kernel, on `[x]`: `k` on the values after the operations. -/
def kerIR (asn : Bool) (cs : List Col) (os : List SL.Op) {t : Ty}
    (k : Exp (SL.Ctx [.u32, .f64, .f64] (SL.after os (SL.bump cs.length 1))) t) : Exp [.f64] t :=
  .note (.rem "The cell of x^2: j is the exponent and the 4 leading bits of u = 1 + x^2 (atan) or
      1 - x^2, modulo the number of rows.") <|
  .let_ "u" (if asn then .fma64 (.neg64 (v# 0)) (v# 0) (.f64 0x3fefffffffffffff)
    else .fma64 (v# 0) (v# 0) (.f64 0x3ff0000000000000))
  (.let_ "j" (.trunc (.and (.shr (.bits64 (v# 0)) 48) (.word (mask asn))))
  (.note (.rem "\nThe row of the cell: a point w in it, and the coefficients of S near w.") <|
   .let_ "x" (v# 2)
    (loadIR (Γ := [.f64, .f64]) cs 1 (.note polyNote <|
      SL.compile (Γ := [.u32, .f64, .f64]) os _ k))))

end

/-- `e` where the word of `|x|` is below `lo`, `slow` elsewhere. -/
def outF (lo : BitVec 64) (e : Exp [.f64] .f64) (slow : Fn1D) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < lo.toNat then
    e.eval (.cons x .nil)
  else slow.run x

/-- `ker` where the word of `|x|` is in `[lo, hi)`, `e` below, `slow` elsewhere. -/
def fn (lo hi : BitVec 64) (asn : Bool) (cs : List Col) (os : List SL.Op) (e : Exp [.f64] .f64)
    (slow : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .note (.rem "Inside the range of the table the polynomial of the cell; below it the result is x
      (pi/2 for acos), rounded; every other x takes the full program.") <|
   .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
    (.word (hi - lo))) true) (kerIR asn cs os (SL.varIR _ 0))
    (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo)) e
      (slow.cold cold (v# 0)))⟩

/-! ## The program computes the model -/

/-- `σ` is `ρ` under `j` and `n` values. -/
def Ext {Γ : List Ty} (j : BitVec 32) (ρ : Env Γ) :
    (n : ℕ) → Env (SL.Ctx (.u32 :: Γ) n) → Prop
  | 0, σ => σ = Env.cons j ρ
  | n + 1, .cons _ σ => Ext j ρ n σ

theorem ext_one {Γ : List Ty} (j : BitVec 32) (ρ : Env Γ) (a : Binary64) :
    Ext j ρ (0 + 1) (Env.cons a (Env.cons j ρ)) := rfl

private theorem under_get {Γ : List Ty} (j : BitVec 32) (ρ : Env Γ) : ∀ (n : ℕ)
    (σ : Env (SL.Ctx (.u32 :: Γ) n)), Ext j ρ n σ → σ.get (under n) = j
  | 0, σ, h => by
    have h' : σ = Env.cons j ρ := h
    rw [h']; rfl
  | n + 1, .cons _ σ, h => under_get j ρ n σ h

theorem loadIR_eval {Γ : List Ty} {t : Ty} (pool : ℕ → Binary32) (j : BitVec 32) (ρ : Env Γ) :
    ∀ (cs : List Col) (n : ℕ) (k : Exp (SL.Ctx (.u32 :: Γ) (SL.bump cs.length n)) t)
      (σ : Env (SL.Ctx (.u32 :: Γ) n)) {i : ℕ}, Ext j ρ n σ →
      ∃ τ, (loadIR cs n k i).evalP pool σ = k.evalP pool τ ∧
        SL.vals _ τ = (cs.map (·.at j)).reverse ++ SL.vals n σ
  | [], n, k, σ, _, _ => ⟨σ, rfl, rfl⟩
  | c :: cs, n, k, σ, _, h => by
    obtain ⟨τ, h1, h2⟩ := loadIR_eval pool j ρ cs (n + 1) k (Env.cons (c.at j) σ) h
    refine ⟨τ, Eq.trans ?_ h1, h2.trans ?_⟩
    · simp only [loadIR, Exp.evalP, under_get j ρ n σ h]
      rfl
    · simp [SL.vals]

/-- The kernel's continuation runs on the environment after the operations. -/
theorem kerIR_eval {asn : Bool} {cs : List Col} {os : List SL.Op} {t : Ty}
    (k : Exp (SL.Ctx [.u32, .f64, .f64] (SL.after os (SL.bump cs.length 1))) t) (x : Binary64) :
    ∃ τ : Env (SL.Ctx [.u32, .f64, .f64] (SL.bump cs.length 1)),
      (kerIR asn cs os k).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        k.evalP (fun w => ExecFloat.Binary.ofNatBits w) (SL.runEnv os _ τ) ∧
      SL.vals _ τ = inputs asn cs x := by
  have hu : (if asn then .fma64 (.neg64 (v# 0)) (v# 0) (.f64 0x3fefffffffffffff)
      else .fma64 (v# 0) (v# 0) (.f64 0x3ff0000000000000) : Exp [.f64] .f64).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = uF asn x := by
    cases asn <;> rfl
  obtain ⟨τ, h1, h2⟩ := loadIR_eval (fun w => ExecFloat.Binary.ofNatBits w) (rowJ asn (uF asn x))
    (.cons (uF asn x) (.cons x .nil)) cs 1 (.note polyNote (SL.compile os _ k))
    (Env.cons x (Env.cons (rowJ asn (uF asn x)) (.cons (uF asn x) (.cons x .nil)))) (i := 0) (ext_one _ _ _)
  refine ⟨τ, ?_, h2⟩
  rw [← SL.compile_eval]
  refine Eq.trans ?_ h1
  simp only [kerIR, Exp.evalP, hu]
  rfl

theorem fn_run (lo hi : BitVec 64) (asn : Bool) (cs : List Col) (os : List SL.Op) (e : Exp [.f64] .f64)
    (slow : Fn1D) (cold name : String) (x : Binary64) :
    (fn lo hi asn cs os e slow cold name).run x =
      quickShellF lo hi (ker asn cs os) (outF lo e slow) x := by
  obtain ⟨τ, h1, h2⟩ := kerIR_eval (asn := asn) (cs := cs) (os := os) (SL.varIR _ 0) x
  rw [SL.varIR_run, h2] at h1
  unfold fn Fn1D.run Exp.eval quickShellF outF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · exact h1
  · rfl
  · exact slow.cold_eval cold (v# 0) _

end Mathri.Atan.Geo
