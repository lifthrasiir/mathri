/-
The binary32 programs on `x·S(x²)` (docs/atanf.md, "Cells of x²"), `S(w) = arctan(√w)/√w` or
`arcsin(√w)/√w`, in binary32 arithmetic with FMA:

    if lo ≤ |x| < hi
      u = fma(x, x, 1)   (`asinf`, `acosf`: fma(-x, x, 1 - 2^-24))
      j = (bits(u) >> (23 - b)) & 127                 the cell: 2^b for each binade of u
      w, c_0, c_1, c_2 = the row j of T,  c_3 = U[j]  (`p0` only)
      t = fma(x, x, -w)
      q = fma(t·t, c_3, fma(t, c_2, c_1))             or fma(t, c_2, c_1)
      `atanf`, `asinf`:  fma(x, c_0, (x·t)·q)
      `acosf`:           fma(-x, fma(t, q, c_0), C),  C + Cl near π/2, or, faithful,
                         p = x·c_0,  s = C - p,  s + fma(-(x·t), q, (((C - s) - p) - fma(x, c_0, -p)) + Cl)
    else slow(x)

`w`, near the middle of the cell, is chosen so that `S(w)` is the binary32 number `c_0` up to about
`2^-36`. `slow` is a whole program for the same function, called cold.
-/
module

public import Mathri.IR
public import Mathri.IR.Cold
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atan.Geo32

open Mathri.IR FloatLib.Floats
open Mathri.F32 (wordOf)

/-! ## The model -/

def word (w : ℕ) : Binary32 := ExecFloat.Binary.ofNatBits w

/-- `1 + x²` or `1 - x²`, rounded; the latter below 1 for every `x`. -/
def uF (asn : Bool) (x : Binary32) : Binary32 :=
  if asn then ExecFloat.Binary.fma (-x) x (word 0x3f7fffff)
  else ExecFloat.Binary.fma x x (word 0x3f800000)

/-- The row, from the word of `u`. -/
def rowJ (b : ℕ) (u : Binary32) : BitVec 32 := (wordOf u >>> (23 - b)) &&& 127#32

/-- The word `k` of the row `j` of a table of 4 columns. -/
def at4 (T : List (BitVec 32)) (j : BitVec 32) (k : ℕ) : Binary32 :=
  word (T.getD (((j <<< 2) ||| BitVec.ofNat 32 k).toNat % T.length) 0).toNat

/-- The word of the row `j` of a table of 1 column. -/
def at1 (T : List (BitVec 32)) (j : BitVec 32) : Binary32 := word (T.getD (j.toNat % T.length) 0).toNat

/-- The polynomial. -/
def polyF : List Binary32 → Binary32 → Binary32
  | [c1, c2, c3], t => ExecFloat.Binary.fma (t * t) c3 (ExecFloat.Binary.fma t c2 c1)
  | [c1, c2], t => ExecFloat.Binary.fma t c2 c1
  | _, _ => word 0

/-- What the program returns. -/
inductive Out where
  /-- `x·(c_0 + t·q)`. -/
  | odd
  /-- `C - x·(c_0 + t·q)`, faithful. -/
  | acos
  /-- `C - x·(c_0 + t·q)`, for the lower tiers. -/
  | acosLow

def outF : Out → (x t c0 q : Binary32) → Binary32
  | .odd, x, t, c0, q => ExecFloat.Binary.fma x c0 (x * t * q)
  | .acos, x, t, c0, q =>
    let p := x * c0
    let s := word 0x3fc90fdb - p
    s + ExecFloat.Binary.fma (-(x * t)) q
      (((word 0x3fc90fdb - s) - p - ExecFloat.Binary.fma x c0 (-p)) + word 0xb33bbd2e)
  | .acosLow, x, t, c0, q =>
    ExecFloat.Binary.fma (-x) (ExecFloat.Binary.fma t q c0) (word 0x3fc90fdb)

/-- The coefficients of the row `j`, from `c_1`. -/
def coefs (T : List (BitVec 32)) (U : Option (List (BitVec 32))) (j : BitVec 32) : List Binary32 :=
  match U with
  | some U => [at4 T j 2, at4 T j 3, at1 U j]
  | none => [at4 T j 2, at4 T j 3]

/-- The kernel. -/
def ker (asn : Bool) (b : ℕ) (T : List (BitVec 32)) (U : Option (List (BitVec 32))) (o : Out)
    (x : Binary32) : Binary32 :=
  let j := rowJ b (uF asn x)
  let t := ExecFloat.Binary.fma x x (-at4 T j 0)
  outF o x t (at4 T j 1) (polyF (coefs T U j) t)

/-! ## The program -/

/-- The word `k` of the row `j`, a variable. -/
def at4IR {Γ : List Ty} (T : List (BitVec 32)) (j : Exp Γ .u32) (k : ℕ) : Exp Γ .f32 :=
  .ofBits (.table T (.or (.shl j 2) (.word (BitVec.ofNat 32 k))))

/-- The polynomial in a context `[t, j, …]`. -/
def polyIR {Γ : List Ty} (T : List (BitVec 32)) (U : Option (List (BitVec 32))) :
    Exp (.f32 :: .u32 :: Γ) .f32 :=
  let l := .fma (v# 0) (at4IR T (v# 1) 3) (at4IR T (v# 1) 2)
  match U with
  | some U => .fma (.mul (v# 0) (v# 0)) (.ofBits (.table U (v# 1))) l
  | none => l

/-- The result in a context `[q, c_0, t, j, u, x]`. -/
def outIR : Out → Exp [.f32, .f32, .f32, .u32, .f32, .f32] .f32
  | .odd => .fma (v# 5) (v# 1) (.mul (.mul (v# 5) (v# 2)) (v# 0))
  | .acos => .let_ (.mul (v# 5) (v# 1)) (.let_ (.sub (.f32 0x3fc90fdb) (v# 0))
      (.add (v# 0) (.fma (.neg (.mul (v# 7) (v# 4))) (v# 2)
        (.add (.sub (.sub (.sub (.f32 0x3fc90fdb) (v# 0)) (v# 1)) (.fma (v# 7) (v# 3) (.neg (v# 1))))
          (.f32 0xb33bbd2e)))))
  | .acosLow => .fma (.neg (v# 5)) (.fma (v# 2) (v# 0) (v# 1)) (.f32 0x3fc90fdb)

def kerIR (asn : Bool) (b : ℕ) (T : List (BitVec 32)) (U : Option (List (BitVec 32))) (o : Out) :
    Exp [.f32] .f32 :=
  .let_ (if asn then .fma (.neg (v# 0)) (v# 0) (.f32 0x3f7fffff)
    else .fma (v# 0) (v# 0) (.f32 0x3f800000))
  (.let_ (.and (.shr (.bits (v# 0)) (23 - b)) (.word 127#32))
  (.let_ (.fma (v# 2) (v# 2) (.neg (at4IR T (v# 0) 0)))
  (.let_ (at4IR T (v# 1) 1)
  (.let_ (.let_ (v# 2) (.let_ (v# 2) (polyIR T U))) (outIR o)))))

/-- `ker` where the word of `|x|` is in `[lo, hi)`, `slow` elsewhere. -/
def fn (lo hi : BitVec 32) (asn : Bool) (b : ℕ) (T : List (BitVec 32)) (U : Option (List (BitVec 32)))
    (o : Out) (slow : Fn1) (cold name : String) : Fn1 :=
  ⟨name, .ite (.expect (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word lo))
    (.word (hi - lo))) true) (kerIR asn b T U o) (slow.cold cold (v# 0))⟩

/-! ## The program computes the model -/

theorem kerIR_eval (asn : Bool) (b : ℕ) (T : List (BitVec 32)) (U : Option (List (BitVec 32)))
    (o : Out) (x : Binary32) : (kerIR asn b T U o).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = ker asn b T U o x := by
  cases asn <;> cases U <;> cases o <;> rfl

theorem fn_run (lo hi : BitVec 32) (asn : Bool) (b : ℕ) (T : List (BitVec 32))
    (U : Option (List (BitVec 32))) (o : Out) (slow : Fn1) (cold name : String) (x : Binary32) :
    (fn lo hi asn b T U o slow cold name).run x =
      if ((wordOf x &&& 0x7fffffff#32) - lo).toNat < (hi - lo).toNat then ker asn b T U o x
      else slow.run x := by
  unfold fn Fn1.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · exact kerIR_eval asn b T U o x
  · exact slow.cold_eval cold (v# 0) _

end Mathri.Atan.Geo32
