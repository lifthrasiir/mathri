/-
A function evaluated in binary32 on cells of width `2^-w` (docs/erff.md), to nearest: the programs of
the `pN` tiers of `erff` (`w = 4`) and `erfcf` (`w = 6`), with FMA or without (the flag `f`).

    s = x + 1.5·2^(23-w),   i = word(s) - (word(1.5·2^(23-w)) - J)     the cell centred on (i - J)/2^w
    i < N:      h = x - (s - 1.5·2^(23-w))                     exact, |h| ≤ 2^-(w+1)
                a scheme of low degree in h on the row i       `Tr.cub`, `Tr.sq`, `Tr.lin`
    otherwise   `out`

One table holds the rows, `2^k` binary32 words each, for both signs of `x`: there is no absolute value
to take and no sign to put back.
-/
module

public import Mathri.Erf.F32.MagicRed
public import Mathri.Erf.F32.Row.Tr
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Erf

open Mathri.IR FloatLib.Floats

/-- The rows: the first cell is centred on `-J/2^w`, there are `N`, of `2^k` words in the table `T`. -/
structure Row32 where
  J : ℕ
  N : ℕ
  k : ℕ
  T : List (BitVec 32)
  w : ℕ

/-- The first `n` words of the row `i`. -/
def Row32.row (W : Row32) (n : ℕ) (i : BitVec 32) : List ℕ :=
  (List.range n).map fun m => (W.T.getD ((i <<< W.k + BitVec.ofNat 32 m).toNat % W.T.length) 0).toNat

theorem Row32.row_getD (W : Row32) (i : BitVec 32) {n m : ℕ} (hm : m < n) :
    (W.row n i).getD m 0 = (W.T.getD ((i <<< W.k + BitVec.ofNat 32 m).toNat % W.T.length) 0).toNat := by
  unfold Row32.row
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm,
    Option.map_some, Option.getD_some]

/-- The value of the scheme `t` on `n` words of the row of `x`. -/
def Row32.ker (W : Row32) (f : Bool) (t : Tr) (n : ℕ) (x : Binary32) : Binary32 :=
  t.flt32 f (x - magT W.w x) (W.row n (magI W.w W.J x))

/-- The model: the rows, elsewhere `g`. -/
def Row32.fn (W : Row32) (f : Bool) (t : Tr) (n : ℕ) (g : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (magI W.w W.J x).toNat < W.N then W.ker f t n x else g x

section
variable {Γ : List Ty}

/-- The word `m` of the row that starts at `r`. -/
def r32IR (T : List (BitVec 32)) (r : Var Γ .u32) (m : ℕ) : Exp Γ .f32 :=
  .ofBits (.table "" T (.iadd (.var r) (.word (BitVec.ofNat 32 m))))

/-- `a·b + c`, one `fma` or a product and a sum. -/
def fmaIR32 (f : Bool) (a b c : Exp Γ .f32) : Exp Γ .f32 := if f then .fma a b c else .add (.mul a b) c

/-- The degree 3, on `[h, i, …]`. -/
def cubIR (f : Bool) (k : ℕ) (T : List (BitVec 32)) : Exp (.f32 :: .u32 :: Γ) .f32 :=
  .let_ "r" (.shl (v# 1) k) <|
  -- [r, h, i, …]
  fmaIR32 f (v# 1) (fmaIR32 f (v# 1) (fmaIR32 f (v# 1) (r32IR T .zero 3) (r32IR T .zero 2)) (r32IR T .zero 1)) (r32IR T .zero 0)

/-- The degree 2, on `[h, i, …]`. -/
def sqIR (f : Bool) (k : ℕ) (T : List (BitVec 32)) : Exp (.f32 :: .u32 :: Γ) .f32 :=
  .let_ "r" (.shl (v# 1) k) <|
  fmaIR32 f (v# 1) (fmaIR32 f (v# 1) (r32IR T .zero 2) (r32IR T .zero 1)) (r32IR T .zero 0)

/-- The degree 1, on `[h, i, …]`. -/
def linIR (f : Bool) (k : ℕ) (T : List (BitVec 32)) : Exp (.f32 :: .u32 :: Γ) .f32 :=
  .let_ "r" (.shl (v# 1) k) <|
  fmaIR32 f (v# 1) (r32IR T .zero 1) (r32IR T .zero 0)

/-- The program: `body` on `[h, i, s, x]` in a cell, `out` on `[i, s, x]` elsewhere. -/
def row32IR (M I N : ℕ) (body : Exp [.f32, .u32, .f32, .f32] .f32) (out : Exp [.u32, .f32, .f32] .f32) :
    Exp [.f32] .f32 :=
  .note (.rem
      "In binary32 arithmetic, for round-to-nearest. i = the cell whose center is nearest \
          to x: adding a constant 1.5*2^k leaves it, rounded, in the low bits of s.") <|
  .let_ "s" (.add (v# 0) (.f32 M)) <|
  .let_ "i" (.isub (.bits (v# 0)) (.word (BitVec.ofNat 32 I))) <|
  .note (.rem
      "\nInside the table: h = x - center (exact) and the polynomial of the row r of the cell.") <|
  .ite (.expect (.ult (v# 0) (.word (BitVec.ofNat 32 N))) true)
    (.let_ "h" (.sub (v# 2) (.sub (v# 1) (.f32 M))) body) out

end

/-- The pool of constants. -/
abbrev r32Pool : ℕ → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

theorem cubIR_eval (W : Row32) (f : Bool) {Γ : List Ty} (h : Binary32) (i : BitVec 32) (ρ : Env Γ) :
    (cubIR f W.k W.T).evalP r32Pool (.cons h (.cons i ρ)) = Tr.cub.flt32 f h (W.row 4 i) := by
  simp only [Tr.cub, Tr.flt32, W.row_getD i (show 0 < 4 by norm_num),
    W.row_getD i (show 1 < 4 by norm_num), W.row_getD i (show 2 < 4 by norm_num),
    W.row_getD i (show 3 < 4 by norm_num)]
  cases f <;> rfl

theorem sqIR_eval (W : Row32) (f : Bool) {Γ : List Ty} (h : Binary32) (i : BitVec 32) (ρ : Env Γ) :
    (sqIR f W.k W.T).evalP r32Pool (.cons h (.cons i ρ)) = Tr.sq.flt32 f h (W.row 3 i) := by
  simp only [Tr.sq, Tr.flt32, W.row_getD i (show 0 < 3 by norm_num),
    W.row_getD i (show 1 < 3 by norm_num), W.row_getD i (show 2 < 3 by norm_num)]
  cases f <;> rfl

theorem linIR_eval (W : Row32) (f : Bool) {Γ : List Ty} (h : Binary32) (i : BitVec 32) (ρ : Env Γ) :
    (linIR f W.k W.T).evalP r32Pool (.cons h (.cons i ρ)) = Tr.lin.flt32 f h (W.row 2 i) := by
  simp only [Tr.lin, Tr.flt32, W.row_getD i (show 0 < 2 by norm_num),
    W.row_getD i (show 1 < 2 by norm_num)]
  cases f <;> rfl

/-- **The program is its model.** -/
theorem row32IR_eval (W : Row32) (f : Bool) (hN : W.N < 2 ^ 32) (t : Tr) (n : ℕ)
    {body : Exp [.f32, .u32, .f32, .f32] .f32} {out : Exp [.u32, .f32, .f32] .f32}
    {g : Binary32 → Binary32} {x : Binary32}
    (hb : ∀ (h : Binary32) (i : BitVec 32) (ρ : Env [.f32, .f32]),
      body.evalP r32Pool (.cons h (.cons i ρ)) = t.flt32 f h (W.row n i))
    (ho : ∀ (i : BitVec 32) (s : Binary32),
      out.evalP r32Pool (.cons i (.cons s (.cons x .nil))) = g x) :
    (row32IR (magW W.w) (magW W.w - W.J) W.N body out).evalP r32Pool (.cons x .nil) =
      W.fn f t n g x := by
  simp only [row32IR, Exp.evalP, Env.get, decide_eq_true_eq, hb, ho]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
  rfl

end Mathri.Erf
