/-
`mathri_lgammaf_cr` by 44 cells of width 1/8 on `-2.4375 < x < 3.0625`, to nearest (docs/lgamma.md),
with the reduction of `Mathri.Tgamma.F32.CR.Estrin.Red`:

    L = Σ T[16i + n]·hⁿ, n = 0 … 11          Estrin's scheme with FMA: `log |Γ(x)·(x - n)|` next to a pole
    v = i < 24 ? |t| : 1                      a select
    (float)(L - log v)                        `Mathri.Lgamma.lgfOut`; the word of `v` runs beside `L`
-/
module

public import Mathri.Lgamma.F32.CR.Estrin.Check
public import Mathri.Lgamma.F32.CR.Estrin.Log
public import Mathri.Tgamma.F32.CR.Estrin.Fn

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Tgamma FloatLib.Floats

/-- The argument of the logarithm. -/
def lgfV (x : Binary32) : Binary32 :=
  if magS 3 x < (ExecFloat.Binary.ofNatBits (magW 3 + 5) : Binary32) then ExecFloat.Binary.abs (poleT x)
  else ExecFloat.Binary.ofNatBits 0x3f800000

/-- The kernel, for the cells' table `T`, the logarithm's `U` and its polynomial `Q`. -/
def lgEstKer (T U : List (BitVec 64)) (Q : List ℕ) (x : Binary32) : Binary64 :=
  lgfOut U Q (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (lgfV x)))
    (est12.flt (cellH x) (row16 T 12 (magI 3 19 x)))

/-- The scheme's IR, in the context `[h, i, …]`. -/
def est12IR {Γ : List Ty} (T : List (BitVec 64)) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "Estrin's scheme: 12 coefficients of row i in h, for log |Gamma(x) * (x - n)|.") <|
  .let_ "row" (.shl (v# 1) 4) <|
  .let_ "h2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "h4" (.mul64 (v# 0) (v# 0)) <|
  -- [h4, h2, r, h, i, …]
  let c (n : ℕ) : Exp (.f64 :: .f64 :: .u32 :: .f64 :: .u32 :: Γ) .f64 :=
    .ofBits64 (.table "" T (.iadd (v# 2) (.word (BitVec.ofNat 32 n))))
  let q (n : ℕ) : Exp (.f64 :: .f64 :: .u32 :: .f64 :: .u32 :: Γ) .f64 :=
    .fma64 (v# 1) (.fma64 (v# 3) (c (n + 3)) (c (n + 2))) (.fma64 (v# 3) (c (n + 1)) (c n))
  .fma64 (v# 0) (.fma64 (v# 0) (q 8) (q 4)) (q 0)

theorem est12IR_evalP (T : List (BitVec 64)) (pool : Nat → Binary32) {Γ : List Ty} (h : Binary64)
    (i : BitVec 32) (ρ : Env Γ) :
    (est12IR T).evalP pool (.cons h (.cons i ρ)) = est12.flt h (row16 T 12 i) := by
  simp only [est12, Tr.quad, Tr.h4, Tr.h2, Tr.flt, Nat.reduceAdd,
    row16_getD T i (show 0 < 12 by norm_num), row16_getD T i (show 1 < 12 by norm_num),
    row16_getD T i (show 2 < 12 by norm_num), row16_getD T i (show 3 < 12 by norm_num),
    row16_getD T i (show 4 < 12 by norm_num), row16_getD T i (show 5 < 12 by norm_num),
    row16_getD T i (show 6 < 12 by norm_num), row16_getD T i (show 7 < 12 by norm_num),
    row16_getD T i (show 8 < 12 by norm_num), row16_getD T i (show 9 < 12 by norm_num),
    row16_getD T i (show 10 < 12 by norm_num), row16_getD T i (show 11 < 12 by norm_num)]
  simp only [est12IR, Exp.evalP, Env.get, Nat.reduceAdd, f64w]

/-- `L - log v`, in the context `[L, w, …]` with `w` the word of `v`; `A`, `B`, `K` and `C` are the
words `0x40ce0000`, `0x3f320000`, `2^52` and `2^52 + 256`. -/
def lgOutIR {Γ : List Ty} (A B : BitVec 32) (K : BitVec 64) (C : ℕ) (U : List (BitVec 64))
    (Q : List ℕ) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .note (.rem
    "\nL - log v: write v = 2^k * z and take ic ~ 1/z from a table, r = z * ic - 1.") <|
  .note (.rem
    "Then log v = k * log 2 - log ic + log1p(r).") <|
  .let_ "e" (.iadd (v# 1) (.word A)) <|
  .let_ "m" (.and (.shr (v# 0) 17) (.word 62#32)) <|
  .let_ "r" (.fma64 (.ext (.ofBits (.iadd (.and (v# 1) (.word 0x7fffff#32)) (.word B))))
    (.ofBits64 (.table "" U (.iadd (v# 0) (.word (BitVec.ofNat 32 0))))) (.f64 0xbff0000000000000)) <|
  .let_ "r2" (.mul64 (v# 0) (v# 0)) <|
  -- [r2, r, m, e, L, w, …]
  let c (n : ℕ) : Exp (.f64 :: .f64 :: .u32 :: .u32 :: .f64 :: .u32 :: Γ) .f64 := .f64 (Q.getD n 0)
  .note (.rem "Subtract log1p(r) = r - r^2 * q(r), q of degree 5.") <|
  .fma64 (.neg64 (v# 0))
    (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 1) (c 5) (c 4)) (.fma64 (v# 1) (c 3) (c 2)))
      (.fma64 (v# 1) (c 1) (c 0)))
    (.sub64 (v# 4) (.add64 (.fma64
      (.sub64 (.ofBits64 (.iadd (.zext (.shr (v# 3) 23)) (.word K))) (.f64 C)) (.f64 wLN2)
      (.ofBits64 (.table "" U (.iadd (v# 2) (.word (BitVec.ofNat 32 1)))))) (v# 1)))

theorem lgOutIR_evalP (U : List (BitVec 64)) (Q : List ℕ) (pool : Nat → Binary32) {Γ : List Ty}
    (L : Binary64) (w : BitVec 32) (ρ : Env Γ) :
    (lgOutIR 0x40ce0000#32 0x3f320000#32 0x4330000000000000#64 0x4330000000000100 U Q).evalP pool
      (.cons L (.cons w ρ)) = lgfOut U Q w L := by
  simp only [lgOutIR, lgfOut, lgfR, lgK, lgZ, lgTab, lgIx, lgfE, lgQ, Tr.h2, Tr.flt, Exp.evalP, Env.get,
    f64w, extF]

/-- The fast path, for the words `M` and `S` of the addend and of the side's bound. -/
def lgFastG (M S : ℕ) (T U : List (BitVec 64)) (Q : List ℕ) : Exp PoleCtx .f32 :=
  .note (.rem
    "v = |t| next to a pole (cells i < 24, t = x - n), else 1: its log is subtracted below.") <|
  .let_ "w" (.bits (.ite (.lt (v# 2) (.f32 S)) (.abs (v# 0)) (.ofBits (.word 0x3f800000#32)))) <|
  -- [w, t, i, s, x]
  .note (.rem "h = x - (s - M) is the offset in the cell.") <|
  .let_ "L" (.let_ "i" (v# 2) (.let_ "h" (.ext (.sub (v# 5) (.sub (v# 4) (.f32 M)))) (est12IR T))) <|
  .rnd (lgOutIR 0x40ce0000#32 0x3f320000#32 0x4330000000000000#64 0x4330000000000100 U Q)

theorem lgFastG_evalP (M S : ℕ) (T U : List (BitVec 64)) (Q : List ℕ) (pool : Nat → Binary32)
    (t s x : Binary32) (i : BitVec 32) :
    (lgFastG M S T U Q).evalP pool (.cons t (.cons i (.cons s (.cons x .nil)))) =
      rndF (lgfOut U Q (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits
          (if s < pool S then ExecFloat.Binary.abs t else ExecFloat.Binary.ofNatBits 0x3f800000)))
        (est12.flt (extF (x - (s - pool M))) (row16 T 12 i))) := by
  simp only [lgFastG, Exp.evalP, Env.get, est12IR_evalP, lgOutIR_evalP, decide_eq_true_eq, rndF, extF]
  rfl

/-- The fast path. -/
def lgFast (T U : List (BitVec 64)) (Q : List ℕ) : Exp PoleCtx .f32 :=
  lgFastG (magW 3) (magW 3 + 5) T U Q

/-- The program. -/
def lgEstFn (T U : List (BitVec 64)) (Q : List ℕ) (cold : String) (g : Fn1) (name : String) : Fn1 :=
  poleFn (lgFast T U Q) cold g name

/-- **The program to nearest is its model.** -/
theorem lgEstFn_run (T U : List (BitVec 64)) (Q : List ℕ) (cold : String) (g : Fn1) (name : String)
    (x : Binary32) :
    (poleRnFn (lgFast T U Q) cold g name).run x =
      if poleIn x then rndF (lgEstKer T U Q x) else g.run x :=
  poleRnFn_run (v := fun x => rndF (lgEstKer T U Q x))
    (fun x => lgFastG_evalP _ _ T U Q _ (poleT x) (magS 3 x) x (magI 3 19 x)) cold g name x

end Mathri.Lgamma
