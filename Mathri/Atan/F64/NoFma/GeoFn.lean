/-
The binary64 programs on `x·S(x²)` (`Mathri.Atan.F64.Geo.Fn`; docs/atan.md, "Cells of x²") without FMA, on
the same tables:

    if lo ≤ |x| < hi
      u = 1 + x·x        (`asin`, `acos`: (1 - 2^-53) - x·x)
      j = the cell of u, the words of the row j
      xh = x with its 27 low bits cleared (`Mathri.NoFma.hi`)
      the operations `os` on [x, xh, t_1, t_2, …], the last of which is the result
    else if |x| < lo: x, or RN(π/2) for `acos`
    else slow(x)

`xh` splits `x` in two halves whose squares and products by `c_0`, a number of 26 bits, are exact. The lower
tiers do not use it.
-/
module

public import Mathri.Atan.F64.Geo.Fn
public import Mathri.F64.Split

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.NoFma FloatLib.Floats

/-! ## The model -/

/-- `1 + x²` or `1 - 2^-53 - x²`, rounded twice. -/
def uN (asn : Bool) (x : Binary64) : Binary64 :=
  if asn then SL.word 0x3fefffffffffffff - x * x else SL.word 0x3ff0000000000000 + x * x

/-- The values the operations start from, the latest first. -/
def inputsN (asn : Bool) (cs : List Col) (x : Binary64) : List Binary64 :=
  (cs.map (·.at (rowJ asn (uN asn x)))).reverse ++ [hi x 27, x]

/-- The kernel. -/
def kerN (asn : Bool) (cs : List Col) (os : List SL.Op) (x : Binary64) : Binary64 :=
  (SL.run os (inputsN asn cs x)).getD 0 (SL.word 0)

/-! ## The program -/

/-- The kernel, on `[x]`: `k` on the values after the operations. -/
def kerNIR (asn : Bool) (cs : List Col) (os : List SL.Op) {t : Ty}
    (k : Exp (SL.Ctx [.u32, .f64, .f64] (SL.after os (SL.bump cs.length 2))) t) : Exp [.f64] t :=
  .note (.rem "The cell of x^2: j is the exponent and the 4 leading bits of u = 1 + x^2 (atan) or
      1 - x^2, modulo the number of rows.") <|
  .let_ "u" (if asn then .sub64 (.f64 0x3fefffffffffffff) (.mul64 (v# 0) (v# 0))
    else .add64 (.f64 0x3ff0000000000000) (.mul64 (v# 0) (v# 0)))
  (.let_ "j" (.trunc (.and (.shr (.bits64 (v# 0)) 48) (.word (mask asn))))
  (.note (.rem "\nxh: x without its 27 low bits, so that its products by itself and by c0 are exact.
      Then the row of the cell: a point w in it, and the coefficients of S near w.") <|
   .let_ "x" (v# 2)
  (.let_ "xh" (hiIR (v# 0) 27)
    (loadIR (Γ := [.f64, .f64]) cs 2 (.note polyNote <|
      SL.compile (Γ := [.u32, .f64, .f64]) os _ k)))))

/-- `kerN` where the word of `|x|` is in `[lo, hi)`, `e` below, `slow` elsewhere. -/
def fnN (lo hi : BitVec 64) (asn : Bool) (cs : List Col) (os : List SL.Op) (e : Exp [.f64] .f64)
    (slow : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .note (.rem "Inside the range of the table the polynomial of the cell; below it the result is x
      (pi/2 for acos), rounded; every other x takes the full program.") <|
   .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
    (.word (hi - lo))) true) (kerNIR asn cs os (SL.varIR _ 0))
    (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo)) e
      (slow.cold cold (v# 0)))⟩

/-! ## The program computes the model -/

theorem kerNIR_eval {asn : Bool} {cs : List Col} {os : List SL.Op} {t : Ty}
    (k : Exp (SL.Ctx [.u32, .f64, .f64] (SL.after os (SL.bump cs.length 2))) t) (x : Binary64) :
    ∃ τ : Env (SL.Ctx [.u32, .f64, .f64] (SL.bump cs.length 2)),
      (kerNIR asn cs os k).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        k.evalP (fun w => ExecFloat.Binary.ofNatBits w) (SL.runEnv os _ τ) ∧
      SL.vals _ τ = inputsN asn cs x := by
  have hu : (if asn then .sub64 (.f64 0x3fefffffffffffff) (.mul64 (v# 0) (v# 0))
      else .add64 (.f64 0x3ff0000000000000) (.mul64 (v# 0) (v# 0)) : Exp [.f64] .f64).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = uN asn x := by
    cases asn <;> rfl
  obtain ⟨τ, h1, h2⟩ := loadIR_eval (fun w => ExecFloat.Binary.ofNatBits w) (rowJ asn (uN asn x))
    (.cons (uN asn x) (.cons x .nil)) cs 2 (.note polyNote (SL.compile os _ k))
    (Env.cons (hi x 27) (Env.cons x (Env.cons (rowJ asn (uN asn x)) (.cons (uN asn x) (.cons x .nil)))))
    (i := 0) (ext_one _ _ _)
  refine ⟨τ, ?_, h2⟩
  rw [← SL.compile_eval]
  refine Eq.trans ?_ h1
  simp only [kerNIR, Exp.evalP, hu]
  rfl

theorem fnN_run (lo hi : BitVec 64) (asn : Bool) (cs : List Col) (os : List SL.Op) (e : Exp [.f64] .f64)
    (slow : Fn1D) (cold name : String) (x : Binary64) :
    (fnN lo hi asn cs os e slow cold name).run x =
      quickShellF lo hi (kerN asn cs os) (outF lo e slow) x := by
  obtain ⟨τ, h1, h2⟩ := kerNIR_eval (asn := asn) (cs := cs) (os := os) (SL.varIR _ 0) x
  rw [SL.varIR_run, h2] at h1
  unfold fnN Fn1D.run Exp.eval quickShellF outF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · exact h1
  · rfl
  · exact slow.cold_eval cold (v# 0) _

end Mathri.Atan.Geo
