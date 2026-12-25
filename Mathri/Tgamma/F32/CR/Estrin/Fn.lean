/-
`mathri_tgammaf_cr` by 44 cells of width 1/8 on `-2.4375 < x < 3.0625`, to nearest (docs/tgamma.md),
with the reduction of `Mathri.Tgamma.F32.CR.Estrin.Red`:

    g = Σ T[16i + n]·hⁿ, n = 0 … 13          Estrin's scheme with FMA: `Γ(x)·(x - n)` next to a pole
    d = i < 24 ? t : 1                        a select
    (float)(g·(1/d))                          the reciprocal runs beside the polynomial
-/
module

public import Mathri.Tgamma.F32.CR.Estrin.Check

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats

/-- The first `L` words of the row `i` of a table of 16 words a row. -/
def row16 (T : List (BitVec 64)) (L : ℕ) (i : BitVec 32) : List ℕ :=
  (List.range L).map fun n => (T.getD ((i <<< 4 + BitVec.ofNat 32 n).toNat % T.length) 0).toNat

theorem row16_getD (T : List (BitVec 64)) {L : ℕ} (i : BitVec 32) {n : ℕ} (hn : n < L) :
    (row16 T L i).getD n 0 =
      (T.getD ((i <<< 4 + BitVec.ofNat 32 n).toNat % T.length) 0).toNat := by
  unfold row16
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn,
    Option.map_some, Option.getD_some]

/-- `h`. -/
def cellH (x : Binary32) : Binary64 := extF (x - magT 3 x)

/-- The divisor. -/
def tgD (x : Binary32) : Binary32 :=
  if magS 3 x < (ExecFloat.Binary.ofNatBits (magW 3 + 5) : Binary32) then poleT x
  else ExecFloat.Binary.ofNatBits 0x3f800000

/-- The kernel. -/
def tgKer (T : List (BitVec 64)) (x : Binary32) : Binary64 :=
  est14.flt (cellH x) (row16 T 14 (magI 3 19 x)) * (f64w 0x3ff0000000000000 / extF (tgD x))

/-- The scheme's IR, in the context `[h, i, …]`. -/
def est14IR {Γ : List Ty} (T : List (BitVec 64)) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "\nEstrin's scheme with FMA for g = sum T[16*i + n] * h^n, n = 0 .. 13, over row") <|
  .note (.rem "i of the table:") <|
  .note (.rem "g is Gamma(x), or Gamma(x)*(x - n) in the cells next to a pole at x = n.") <|
  .let_ "r" (.shl (v# 1) 4) <|
  .let_ "h2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "h4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "h8" (.mul64 (v# 0) (v# 0)) <|
  -- [h8, h4, h2, r, h, i, …]
  let c (n : ℕ) : Exp (.f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .u32 :: Γ) .f64 :=
    .ofBits64 (.table "" T (.iadd (v# 3) (.word (BitVec.ofNat 32 n))))
  let q (n : ℕ) : Exp (.f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .u32 :: Γ) .f64 :=
    .fma64 (v# 2) (.fma64 (v# 4) (c (n + 3)) (c (n + 2))) (.fma64 (v# 4) (c (n + 1)) (c n))
  .fma64 (v# 0) (.fma64 (v# 1) (.fma64 (v# 4) (c 13) (c 12)) (q 8)) (.fma64 (v# 1) (q 4) (q 0))

theorem est14IR_evalP (T : List (BitVec 64)) (pool : Nat → Binary32) {Γ : List Ty} (h : Binary64)
    (i : BitVec 32) (ρ : Env Γ) :
    (est14IR T).evalP pool (.cons h (.cons i ρ)) = est14.flt h (row16 T 14 i) := by
  simp only [est14, h8, Tr.quad, Tr.h4, Tr.h2, Tr.flt, Nat.reduceAdd,
    row16_getD T i (show 0 < 14 by norm_num), row16_getD T i (show 1 < 14 by norm_num),
    row16_getD T i (show 2 < 14 by norm_num), row16_getD T i (show 3 < 14 by norm_num),
    row16_getD T i (show 4 < 14 by norm_num), row16_getD T i (show 5 < 14 by norm_num),
    row16_getD T i (show 6 < 14 by norm_num), row16_getD T i (show 7 < 14 by norm_num),
    row16_getD T i (show 8 < 14 by norm_num), row16_getD T i (show 9 < 14 by norm_num),
    row16_getD T i (show 10 < 14 by norm_num), row16_getD T i (show 11 < 14 by norm_num),
    row16_getD T i (show 12 < 14 by norm_num), row16_getD T i (show 13 < 14 by norm_num)]
  simp only [est14IR, Exp.evalP, Env.get, Nat.reduceAdd, f64w]

/-- The fast path, for the words `M` and `S` of the addend and of the side's bound. -/
def tgFastG (M S : ℕ) (T : List (BitVec 64)) : Exp PoleCtx .f32 :=
  .note (.rem "The divisor d is t = x - n in the cells next to a pole, and 1 elsewhere.") <|
  .let_ "d" (.ite (.lt (v# 2) (.f32 S)) (v# 0) (.ofBits (.word 0x3f800000#32))) <|
  .note (.rem "h = x minus the center of its cell of width 1/8.") <|
  .let_ "h" (.ext (.sub (v# 4) (.sub (v# 3) (.f32 M)))) <|
  -- [h, d, t, i, s, x]
  .note (.rem "Result g/d in binary32: the reciprocal of d runs beside the polynomial.") <|
  .rnd (.mul64 (.let_ "i" (v# 3) (.let_ "h" (v# 1) (est14IR T)))
    (.div64 (.f64 0x3ff0000000000000) (.ext (v# 1))))

theorem tgFastG_evalP (M S : ℕ) (T : List (BitVec 64)) (pool : Nat → Binary32) (t s x : Binary32)
    (i : BitVec 32) :
    (tgFastG M S T).evalP pool (.cons t (.cons i (.cons s (.cons x .nil)))) =
      rndF (est14.flt (extF (x - (s - pool M))) (row16 T 14 i) *
        (f64w 0x3ff0000000000000 /
          extF (if s < pool S then t else ExecFloat.Binary.ofNatBits 0x3f800000))) := by
  simp only [tgFastG, Exp.evalP, Env.get, est14IR_evalP, decide_eq_true_eq, rndF, extF, f64w]
  rfl

/-- The fast path. -/
def tgFast (T : List (BitVec 64)) : Exp PoleCtx .f32 := tgFastG (magW 3) (magW 3 + 5) T

/-- The program. -/
def tgEstFn (T : List (BitVec 64)) (cold : String) (g : Fn1) (name : String) : Fn1 :=
  poleFn (tgFast T) cold g name

/-- **The program to nearest is its model.** -/
theorem tgEstFn_run (T : List (BitVec 64)) (cold : String) (g : Fn1) (name : String) (x : Binary32) :
    (poleRnFn (tgFast T) cold g name).run x = if poleIn x then rndF (tgKer T x) else g.run x :=
  poleRnFn_run (v := fun x => rndF (tgKer T x))
    (fun x => tgFastG_evalP _ _ T _ (poleT x) (magS 3 x) x (magI 3 19 x)) cold g name x

end Mathri.Tgamma
