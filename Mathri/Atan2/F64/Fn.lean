/-
The binary64 `atan2` as a Lean model and a MathriIR program. With `uy`, `ux` the words of `y`, `x`,
`ay`, `ax` those of `|y|`, `|x|`, it computes the magnitude `r` of the result and gives it the sign
of `y` (`(r`'s word `& (2^63 - 1)) | (uy & 2^63)`):

    NaN in                 → NaN
    y = ±∞                 → π/2 (x finite), π/4 (x = +∞), 3π/4 (x = -∞), as `RN` values
    x = ±∞, y finite       → 0 (x = +∞), RN(π) (x = -∞)
    y = ±0, x finite       → 0 (x with a clear sign bit), RN(π) otherwise
    x = ±0, y ≠ 0 finite   → RN(π/2)
    otherwise              → the general case on `ux`, `ax`, `ay`

The general case (`a2Gen`) takes `a ≤ b`, the smaller and the larger of `|x|` and `|y|` (`inv`:
`|y| > |x|`, by the words), both multiplied by `2^968` when `b < 2^-967` (exact; then both are
normal, at least `2^-106`), and with `Q = a/b`:

    word(b) - word(a) ≥ 55·2^52 (Q ≤ 2^-55)
                       → x > 0, |y| ≤ |x|: the tiny branch `tn a b` (`RN(a/b)` for `p0`, as
                         `arctan Q` is less than `Q` by at most `Q³/3`)
                         otherwise: RN(π/2) or RN(π), which `π/2 ± arctan Q`, `π - arctan Q` are
                         within `2^-55` of
    otherwise          → the tail on `A`, `B`: `a`, `b` with `b`'s exponent replaced by that of
                         `1/2`, through the words: `B ∈ [1/2, 1)`, `A/B = Q > 2^-55`.

The tail also sees `|y|` and `x`, which a failing tail reports.

The faithful tail (`a2TailP0`) runs the reduction and the core of the binary64 `atan`
(`Mathri.Atan.a64DivS`, `Mathri.Atan.a64Ker`) on `Q = A/B` and returns `K`, `π/2 - K`, `π - K` or
`π/2 + K` by `x > 0` and `inv`, rounded once.
-/
module

public import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atan2

variable {fm : Bool}

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (A64Words a64DivS a64Ker a64Sum a64CombSub a64CombAdd wPI2h wPI2l wPIh wPIl
  a64DivSIR a64KerIR a64SumIR a64CombSubIR a64CombAddIR a64PairIR)

/-- `RN(π/4)` and `RN(3π/4)`. -/
def wPI4h : Nat := 0x3fe921fb54442d18
def wPI34h : Nat := 0x4002d97c7f3321d2

/-- `2^968`, the prescaling factor, and `2^-967`, below which `b` is prescaled. -/
def wSc : Nat := 0x7c70000000000000
def wScT : Nat := 0x0380000000000000

/-- `55·2^52`: from it up, the words' difference makes `Q ≤ 2^-55` (the tiny branch and the
clamp). -/
def wTiny : Nat := 0x0370000000000000

/-- The exponent field of `1/2`. -/
def wHalfE : Nat := 0x3fe0000000000000

/-! ## The Lean model -/

/-- The word `w` with the exponent of `b`'s word `bw` traded for that of `1/2`. -/
def a2Norm (w bw : BitVec 64) : Binary64 :=
  d64 (w - ((bw >>> 52) <<< 52) + BitVec.ofNat 64 wHalfE).toNat

/-- The general case on `ux`, `ax`, `ay` (finite, nonzero), with the tiny branch `tn a b`, the
tail `tl A B xpos inv` and the clamps `k RN(π/2)`, `k RN(π)`, as values of any type: a run with
what else it yields (whether it fails). -/
def a2GenK {α : Type} (k : Binary64 → α) (tn : Binary64 → Binary64 → α)
    (tl : Binary64 → Binary64 → Bool → Bool → α) (ux ax ay : BitVec 64) : α :=
  let inv := decide (ax.toNat < ay.toNat)
  let mn := if inv then ax else ay
  let mx := if inv then ay else ax
  let xpos := decide (ux.toNat < (0x8000000000000000#64).toNat)
  let sc := decide (mx.toNat < (BitVec.ofNat 64 wScT).toNat)
  let a := if sc then d64 mn.toNat * d64 wSc else d64 mn.toNat
  let b := if sc then d64 mx.toNat * d64 wSc else d64 mx.toNat
  if decide ((bits64 b - bits64 a).toNat < (BitVec.ofNat 64 wTiny).toNat) then
    tl (a2Norm (bits64 a) (bits64 b)) (a2Norm (bits64 b) (bits64 b)) xpos inv
  else if xpos then (if inv then k (d64 wPI2h) else tn a b)
  else (if inv then k (d64 wPI2h) else k (d64 wPIh))

/-- The general case on `ux`, `ax`, `ay` (finite, nonzero), with the tiny branch `tn a b` and the
tail `tl A B xpos inv`. -/
def a2Gen (tn : Binary64 → Binary64 → Binary64) (tl : Binary64 → Binary64 → Bool → Bool → Binary64) :
    BitVec 64 → BitVec 64 → BitVec 64 → Binary64 :=
  a2GenK id tn tl

/-- The magnitude on `ux`, `ax`, `ay` (no NaN), around the general case `gen ux ax ay`. -/
def a2Mag (gen : BitVec 64 → BitVec 64 → BitVec 64 → Binary64) (ux ax ay : BitVec 64) :
    Binary64 :=
  if ay.toNat < (0x7ff0000000000000#64).toNat then
    if ax.toNat < (0x7ff0000000000000#64).toNat then
      if ay.toNat < (1#64).toNat then
        (if ux.toNat < (0x8000000000000000#64).toNat then d64 wZero64 else d64 wPIh)
      else if ax.toNat < (1#64).toNat then d64 wPI2h else gen ux ax ay
    else (if ux.toNat < (0x8000000000000000#64).toNat then d64 wZero64 else d64 wPIh)
  else if ax.toNat < (0x7ff0000000000000#64).toNat then d64 wPI2h
  else (if ux.toNat < (0x8000000000000000#64).toNat then d64 wPI4h else d64 wPI34h)

/-- The whole `atan2(y, x)` around the general case. -/
def atan2G (gen : BitVec 64 → BitVec 64 → BitVec 64 → Binary64) (y x : Binary64) : Binary64 :=
  let uy := bits64 y
  let ux := bits64 x
  let ay := uy &&& 0x7fffffffffffffff#64
  let ax := ux &&& 0x7fffffffffffffff#64
  if ay.toNat < (0x7ff0000000000001#64).toNat then
    if ax.toNat < (0x7ff0000000000001#64).toNat then
      ExecFloat.Binary.ofNatBits
        (((bits64 (a2Mag gen ux ax ay) &&& 0x7fffffffffffffff#64) |||
          (uy &&& 0x8000000000000000#64)).toNat)
    else d64 wNaN64
  else d64 wNaN64

/-- The faithful tail: `K(A/B)` and its combination by `xpos` and `inv`, rounded once. -/
def a2TailP0 (fm : Bool) (W : A64Words) (a b : Binary64) (xpos inv : Bool) : Binary64 :=
  let q := a64DivS fm a (d64 wZero64) b
  let k := a64Ker W q.1 q.2
  if xpos then (if inv then a64CombSub (d64 wPI2h) (d64 wPI2l) k else a64Sum k)
  else (if inv then a64CombAdd (d64 wPI2h) (d64 wPI2l) k else a64CombSub (d64 wPIh) (d64 wPIl) k)

/-! ## The program -/

/-- The context of a tail: `[A, B, xpos, inv, |y|, x, …]`. -/
abbrev Tail64Ctx (Γ : List Ty) : List Ty := .f64 :: .f64 :: .bool :: .bool :: .f64 :: .f64 :: Γ

/-- The context of a tiny branch: `[word(b), word(a), b, a, …]`. -/
abbrev Tiny64Ctx (Γ : List Ty) : List Ty := .u64 :: .u64 :: .f64 :: .f64 :: Γ

/-- The tiny branch of `p0`: `RN(a/b)`, with underflow (`Flag`) when it is subnormal, where the
quotient may be exact but `atan2` is not. -/
def a2DivIR {Γ : List Ty} : Exp (Tiny64Ctx Γ) .f64 :=
  .let_ "q" (.note (.rem "Tiny ratio: atan(a/b) rounds to about a/b.") (.div64 (v# 3) (v# 2)))
    (.flag .underflow (v# 0) (v# 0))

/-- The faithful tail. -/
def a2TailP0IR (fm : Bool) (W : A64Words) {Γ : List Ty} : Exp (Tail64Ctx Γ) .f64 :=
  -- [ql, qh, A, B, xpos, inv, …]
  .unpack (names := ["qh", "ql"]) (a64DivSIR fm (v# 0) (.f64 wZero64) (v# 1))
  -- [L, H, ql, qh, A, B, xpos, inv, …]
  (.unpack (names := ["H", "L"]) (a64KerIR W (v# 1) (v# 0))
  (.note
    (.rem "atan(A/B) = H + L; return it, pi/2 -+ it or pi - it by the signs of x and |y| - |x|.") <|
  .ite (v# 6)
    (.ite (v# 7) (a64CombSubIR wPI2h wPI2l (a64PairIR (v# 1) (v# 0)))
      (a64SumIR (a64PairIR (v# 1) (v# 0))))
    (.ite (v# 7) (a64CombAddIR wPI2h wPI2l (a64PairIR (v# 1) (v# 0)))
      (a64CombSubIR wPIh wPIl (a64PairIR (v# 1) (v# 0))))))

/-- `a2Norm` on words. -/
def a2NormIR {Γ : List Ty} (w bw : Exp Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.iadd (.isub w (.shl (.shr bw 52) 52))
    (.word (BitVec.ofNat 64 wHalfE)))

/-- The general case, in a context `[ux, ax, ay, …]`, with the tiny branch `tn` and the tail
`tl`. -/
def a2GenIR (tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64)
    (tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') .f64) {Γ : List Ty} :
    Exp (.u64 :: .u64 :: .u64 :: Γ) .f64 :=
  -- [inv, ux, ax, ay]
  .note (.rem "General case: order |x|, |y| so that mn <= mx; inv: |y| > |x|.") <|
  .let_ "inv" (.ult (v# 1) (v# 2))
  -- [mn, inv, ux, ax, ay]
  (.let_ "mn" (.ite (v# 0) (v# 2) (v# 3))
  -- [mx, mn, inv, ux, ax, ay]
  (.let_ "mx" (.ite (v# 1) (v# 4) (v# 3))
  -- [xpos, mx, mn, inv, ux, ax, ay]
  (.let_ "xpos" (.ult (v# 3) (.word 0x8000000000000000#64))
  -- [sc, xpos, mx, mn, inv, …]
  (.note (.rem "Scale both by 2^968 (exact) when b is tiny, so that they become normal.") <|
  .let_ "sc" (.ult (v# 1) (.word (BitVec.ofNat 64 wScT)))
  -- [a, sc, xpos, mx, mn, inv, …]
  (.let_ "a" (.ite (v# 0) (.mul64 (.ofBits64 (v# 3)) (.f64 wSc)) (.ofBits64 (v# 3)))
  -- [b, a, sc, xpos, mx, mn, inv, …]
  (.let_ "b" (.ite (v# 1) (.mul64 (.ofBits64 (v# 3)) (.f64 wSc)) (.ofBits64 (v# 3)))
  -- [aw, b, a, sc, xpos, mx, mn, inv, …]
  (.note
    (.rem "\nUnless a/b <= about 2^-55, give A, B with B in [1/2, 1) and A/B = a/b to the tail.") <|
  .let_ "aw" (.bits64 (v# 1))
  -- [bw, aw, b, a, sc, xpos, mx, mn, inv, …]
  (.let_ "bw" (.bits64 (v# 1))
  (.ite (.ult (.isub (v# 0) (v# 1)) (.word (BitVec.ofNat 64 wTiny)))
    -- [x, bw, …], [|y|, x, bw, …], [inv, |y|, x, …], [xpos, inv, |y|, x, …],
    -- [B, xpos, inv, …], [A, B, xpos, inv, …]
    (.let_ "x" (.ofBits64 (v# 9)) (.let_ "ay" (.ofBits64 (v# 12)) (.let_ "inv" (v# 10) (.let_ "xpos" (v# 8)
      (.let_ "B" (a2NormIR (v# 4) (v# 4)) (.let_ "A" (a2NormIR (v# 6) (v# 5)) tl))))))
    (.note (.rem "a/b tiny: the tiny branch for x > 0 and |y| <= |x|, else RN(pi/2) or RN(pi).") <|
    .ite (v# 5) (.ite (v# 8) (.f64 wPI2h) tn)
      (.ite (v# 8) (.f64 wPI2h) (.f64 wPIh))))))))))))

/-- The magnitude, in a context `[ax, ay, ux, …]`, around the general case `gen` (in a context
`[ux, ax, ay, …]`). -/
def a2MagIR {Γ : List Ty} (gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') .f64) :
    Exp (.u64 :: .u64 :: .u64 :: Γ) .f64 :=
  .note (.rem "Infinities and zeros give exact multiples of pi/4; else the general case.") <|
  .ite (.ult (v# 1) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 1) (.word 1#64))
        (.ite (.ult (v# 2) (.word 0x8000000000000000#64)) (.f64 wZero64) (.f64 wPIh))
        (.ite (.ult (v# 0) (.word 1#64)) (.f64 wPI2h)
          -- [ay, ax, ay, ux], [ax, ay, ax, ay, ux], [ux, ax, ay, …]
          (.let_ "ay" (v# 1) (.let_ "ax" (v# 1) (.let_ "ux" (v# 4) gen)))))
      (.ite (.ult (v# 2) (.word 0x8000000000000000#64)) (.f64 wZero64) (.f64 wPIh)))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64)) (.f64 wPI2h)
      (.ite (.ult (v# 2) (.word 0x8000000000000000#64)) (.f64 wPI4h) (.f64 wPI34h)))

/-- `atan2`, in the context `[x, y]` of `Mathri.IR.Fn2D` (the first argument is `y`). -/
def atan2IR (gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') .f64) :
    Exp [.f64, .f64] .f64 :=
  -- [uy, x, y], [ux, uy, x, y], [ay, ux, uy, x, y], [ax, ay, ux, uy, x, y]
  .note (.rem "Words of y and x; the magnitude gets the sign of y; NaN in gives NaN.") <|
  .let_ "uy" (.bits64 (v# 1))
  (.let_ "ux" (.bits64 (v# 1))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 1) (.word 0x7ff0000000000001#64))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
      (.ofBits64 (.or (.and (.bits64 (a2MagIR gen)) (.word 0x7fffffffffffffff#64))
        (.and (v# 3) (.word 0x8000000000000000#64))))
      (.ofBits64 (.word 0x7ff8000000000000#64)))
    (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-! ## The programs compute the models -/

section
variable (pool : Nat → Binary32)

/-- A tail program computes its model. -/
def Tail64OK (tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') .f64)
    (tF : Binary64 → Binary64 → Bool → Bool → Binary64) : Prop :=
  ∀ {Γ' : List Ty} (a b : Binary64) (xp iv : Bool) (yv xv : Binary64) (ρ : Env Γ'),
    tl.evalP pool (.cons a (.cons b (.cons xp (.cons iv (.cons yv (.cons xv ρ)))))) = tF a b xp iv

/-- A tiny branch's program computes its model. -/
def Tiny64OK (tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64)
    (tnF : Binary64 → Binary64 → Binary64) : Prop :=
  ∀ {Γ' : List Ty} (a b : Binary64) (ρ : Env Γ'),
    tn.evalP pool (.cons (bits64 b) (.cons (bits64 a) (.cons b (.cons a ρ)))) = tnF a b

theorem a2DivIR_ok : Tiny64OK pool a2DivIR (fun a b => a / b) := fun _ _ _ => rfl

theorem a2TailP0_ok (fm : Bool) (W : A64Words) :
    Tail64OK pool (a2TailP0IR fm W) (a2TailP0 fm W) := by
  intro Γ' a b xp iv yv xv ρ
  unfold a2TailP0IR a2TailP0
  rw [Mathri.Atan.a64unpack_eval, Mathri.Atan.a64DivSIR_eval, Mathri.Atan.a64unpack_eval,
    Mathri.Atan.a64KerIR_eval]
  cases xp <;> cases iv
  · exact Mathri.Atan.a64CombSubIR_eval _ _ _ _ _ rfl
  · exact Mathri.Atan.a64CombAddIR_eval _ _ _ _ _ rfl
  · exact Mathri.Atan.a64SumIR_eval _ _ _ rfl
  · exact Mathri.Atan.a64CombSubIR_eval _ _ _ _ _ rfl

private theorem a2GenIR_eval {tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64}
    {tnF : Binary64 → Binary64 → Binary64} (htn : Tiny64OK pool tn tnF)
    {tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') .f64}
    {tF : Binary64 → Binary64 → Bool → Bool → Binary64} (htl : Tail64OK pool tl tF)
    {Γ : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ) :
    (a2GenIR tn tl).evalP pool (.cons ux (.cons ax (.cons ay ρ))) = a2Gen tnF tF ux ax ay := by
  unfold Tail64OK at htl
  unfold Tiny64OK at htn
  simp only [a2GenIR, a2NormIR, Exp.evalP, Env.get, htl, htn]
  rfl

private theorem a2MagIR_eval {Γ : List Ty} {gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') .f64}
    {genF : BitVec 64 → BitVec 64 → BitVec 64 → Binary64}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ'),
      gen.evalP pool (.cons ux (.cons ax (.cons ay ρ))) = genF ux ax ay)
    (ax ay ux : BitVec 64) (ρ : Env Γ) :
    (a2MagIR gen).evalP pool (.cons ax (.cons ay (.cons ux ρ))) = a2Mag genF ux ax ay := by
  simp only [a2MagIR, Exp.evalP, Env.get, hgen, decide_eq_true_eq]
  rfl

private theorem atan2IR_eval {gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') .f64}
    {genF : BitVec 64 → BitVec 64 → BitVec 64 → Binary64}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ'),
      gen.evalP pool (.cons ux (.cons ax (.cons ay ρ))) = genF ux ax ay)
    (y x : Binary64) :
    (atan2IR gen).evalP pool (.cons x (.cons y .nil)) = atan2G genF y x := by
  simp only [atan2IR, Exp.evalP, Env.get, a2MagIR_eval pool hgen, decide_eq_true_eq]
  rfl

end

/-! ## The functions -/

/-- `atan2` with the tiny branch `tn` and the tail `tl`, as a function of two arguments (`y`
first). -/
def atan2Fn (tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64)
    (tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') .f64) (name : String) : Fn2D :=
  ⟨name, atan2IR (a2GenIR tn tl)⟩

theorem atan2Fn_run {tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64}
    {tnF : Binary64 → Binary64 → Binary64}
    (htn : Tiny64OK (fun w => ExecFloat.Binary.ofNatBits w) tn tnF)
    {tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') .f64}
    {tF : Binary64 → Binary64 → Bool → Bool → Binary64}
    (htl : Tail64OK (fun w => ExecFloat.Binary.ofNatBits w) tl tF) (name : String) (y x : Binary64) :
    (atan2Fn tn tl name).run y x = atan2G (a2Gen tnF tF) y x :=
  atan2IR_eval _ (fun ux ax ay ρ => a2GenIR_eval _ htn htl ux ax ay ρ) y x

end Mathri.Atan2
