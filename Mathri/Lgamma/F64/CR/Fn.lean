/-
The programs of the correctly rounded binary64 `lgamma` and of its interval version:

    NaN:                      NaN
    ±∞, ±0, negative integers: +∞
    1, 2:                     +0
    x > 0x1.754d9278b51a7p+1014:  +∞ (`_in`: [largest finite, +∞])
    else:                     the fast path with Ziv's test (`….CR.FastIR`), and when the test
                              fails the accurate path, called cold

The accurate path is `lgamma_cell`: the sign and the cell of `|log |Γ(x)||` in the 54-bit grid
(`Mathri.F64.g54`) from the words of `x` (`Mathri.Lgamma.lgAccIR`). `_cr` rounds the cell to
nearest, `_in` takes its ends (`Mathri.F64.cellInW`).
-/
module

public import Mathri.Lgamma.F64.CR.LinOut
public import Mathri.Lgamma.F64.CR.LinData
public import Mathri.Lgamma.F64.CR.FastIR
public import Mathri.Lgamma.F64.CR.TMD
public import Mathri.F64.CellIn
public import Mathri.Pow.F64.CR.Fn
import Mathri.Pow.F64.CR.AccCall
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Log2 FloatLib.Floats
open Mathri.IR.Lin (ow)

set_option maxRecDepth 20000

/-! ## The words of the accurate path -/

/-- `2^52`. -/
def lgC52 : Binary64 := f64w 0x4330000000000000

/-- `RN(|x| + 2^52) - 2^52 - |x|`, `ax` the word of `|x|`: minus the fraction of `|x|`. -/
def lgTv (ax : BitVec 64) : Binary64 :=
  ((ofW64 ax + f64w 0x4330000000000000) - f64w 0x4330000000000000) - ofW64 ax

/-- The word of `t = x - round x` for `x ≤ -1/2`: that of `lgTv`, `-1/2` when `|lgTv| = 1/2`. -/
def lgWt (ax : BitVec 64) : BitVec 64 :=
  if word64 (lgTv ax) &&& 0x7fffffffffffffff#64 = 0x3fe0000000000000#64 then 0xbfe0000000000000#64
  else word64 (lgTv ax)

/-- The word of `RN(1/|x|)`, of `1` below `|x| = 1`: the engine reads it from `|x| = 32` up only,
and the quotient of a subnormal `|x|` would raise the overflow flag. -/
def lgR (ax : BitVec 64) : BitVec 64 :=
  word64 (f64w 0x3ff0000000000000 /
    if ax.toNat < 0x3ff0000000000000 then f64w 0x3ff0000000000000 else ofW64 ax)

/-- `(V, E)` of the accurate path on the word `w` of `x`. -/
noncomputable def lgVx (w : BitVec 64) : ℤ × ℕ :=
  lgV Mathri.Pow.F64.CR.AccData.D w.toNat
    (lgR (w &&& 0x7fffffffffffffff#64)).toNat (lgWt (w &&& 0x7fffffffffffffff#64)).toNat

/-! ## The accurate path -/

/-- `lx` or `lt`: the word of `pow`'s accurate logarithm, from the word `ax` of `|v|`. -/
def lgLxIR {Γ : List Ty} (ax : Exp Γ .u64) : Exp Γ .u64 :=
  pcWIR (.ite (.ult ax (.word wMinN)) (.mul64 (.ofBits64 ax) (.f64 w2p52)) (.ofBits64 ax)) ax

theorem lgLxIR_eval {Γ : List Ty} (ax : Exp Γ .u64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (lgLxIR ax).evalP pool ρ = pcWW (ax.evalP pool ρ) := by
  simp only [lgLxIR, pcWIR, pcWW, pcX, Exp.evalP, decide_eq_true_eq]
  by_cases h : (ax.evalP pool ρ).toNat < wMinN.toNat <;> simp only [h, ite_true, ite_false] <;> rfl

/-- The context of the engine: `[lt, lx, wt, r, w]` above the others. -/
abbrev LgCtx : List Ty :=
  [.u64, .u64, .u64, .u64, .u64, .u64, .u64, .u64, .u64, .u64, .f64, .u64, .f64, .u64, .u64, .f64]

/-- The words of `x`, in front of the engine `B`. -/
def lgCellG {t : Ty} (B : Exp LgCtx t) : Exp [.f64] t :=
  -- [w, x]; [ax, w, x]
  .note (.rem
    "Words of x for the accurate path: |x|, r ~ 1/|x|, t = x - round(x) and the") <|
  .note (.rem
    "accurate logarithms lx of |x|, lt of |t|.") <|
  .let_ "w" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  -- [a, ax, w, x]; [r, a, ax, w, x]
  .let_ "a" (.ofBits64 (v# 0)) <|
  .let_ "r" (.bits64 (.div64 (.f64 0x3ff0000000000000)
    (.ite (.ult (v# 1) (.word 0x3ff0000000000000#64)) (.f64 0x3ff0000000000000) (v# 0)))) <|
  -- [t, r, a, ax, w, x]; [tb, t, …]
  .let_ "t" (.sub64 (.sub64 (.add64 (v# 1) (.f64 0x4330000000000000)) (.f64 0x4330000000000000))
    (v# 1)) <|
  .let_ "tb" (.bits64 (v# 0)) <|
  -- [wt, tb, t, r, a, ax, w, x]; [at, wt, tb, t, r, a, ax, w, x]
  .let_ "wt" (.ite (.eq (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0x3fe0000000000000#64))
    (.word 0xbfe0000000000000#64) (v# 0)) <|
  .let_ "at" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  -- [lx, at, wt, tb, t, r, a, ax, w, x]; [lt, lx, at, wt, tb, t, r, a, ax, w, x]
  .let_ "lx" (lgLxIR (v# 6)) <|
  .let_ "lt" (lgLxIR (v# 1)) <|
  -- the five words `[lt, lx, wt, r, w]`
  .let_ "w" (v# 9) <|
  .let_ "r" (v# 7) <|
  .let_ "wt" (v# 5) <|
  .let_ "lx" (v# 4) <|
  .let_ "lt" (v# 4) <|
  B

/-- The five words of `x` are the engine's. -/
theorem lgCellG_eval {t : Ty} (B : Exp LgCtx t) (pool : Nat → Binary32) (x : Binary64) :
    ∃ ρ : Env LgCtx,
      LgEnv ρ (word64 x).toNat (lgR (word64 x &&& 0x7fffffffffffffff#64)).toNat
        (lgWt (word64 x &&& 0x7fffffffffffffff#64)).toNat
        (pcWW (word64 x &&& 0x7fffffffffffffff#64)).toNat
        (pcWW (lgWt (word64 x &&& 0x7fffffffffffffff#64) &&& 0x7fffffffffffffff#64)).toNat ∧
      (lgCellG B).evalP pool (.cons x .nil) = B.evalP pool ρ := by
  unfold lgCellG
  simp only [Exp.evalP, Env.get, lgLxIR_eval, decide_eq_true_eq]
  have e : ∀ n : BitVec 64, ow n.toNat = n := fun n => by
    apply BitVec.eq_of_toNat_eq
    exact Mathri.IR.Lin.ow_toNat n.isLt
  refine ⟨_, ?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [e] <;> rfl

/-- **The accurate path** `lgamma_cell`: the sign word (`0` or `1`) and the cell. -/
def lgCellBody : Exp [.f64] LgOutTy := lgCellG (lgAccIR Mathri.Pow.F64.CR.AccData.D LgCtx)

/-- **The accurate path computes `lgOut (lgV …)`** on the words of a finite nonzero `x` that meets
the engine's obligations. -/
theorem lgCellBody_eval (pool : Nat → Binary32) (x : Binary64)
    (hin : LgIn (word64 x).toNat (lgR (word64 x &&& 0x7fffffffffffffff#64)).toNat
      (lgWt (word64 x &&& 0x7fffffffffffffff#64)).toNat
      (pcWW (word64 x &&& 0x7fffffffffffffff#64)).toNat
      (pcWW (lgWt (word64 x &&& 0x7fffffffffffffff#64) &&& 0x7fffffffffffffff#64)).toNat) :
    lgCellBody.evalP pool (.cons x .nil) =
      (ow (if decide ((lgVx (word64 x)).1 < 0) then 1 else 0),
        (ow (lgOut (lgVx (word64 x)).1 (lgVx (word64 x)).2), ())) := by
  obtain ⟨ρ, hρ, e⟩ := lgCellG_eval (lgAccIR Mathri.Pow.F64.CR.AccData.D LgCtx) pool x
  unfold lgCellBody
  rw [e]
  exact lgAccIR_eval pool lgData ρ hρ hin

/-- The call of the accurate path. -/
def lgCellCall {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ LgOutTy :=
  .call (ps := [.f64]) (params := ["x"]) "lgamma_cell" .cold lgCellBody (.tcons x .tnil)

/-- The word of a cell rounded to nearest: `(n + 1)/2` with the sign. -/
def lgCrAcc : Exp [.f64] .f64 :=
  -- [n, sg, x]
  .note (.rem
    "n is the cell of |log |Gamma(x)|| on the 54-bit grid, sg its sign:") <|
  .note (.rem
    "rounded to nearest, (n + 1)/2 with the sign.") <|
  .unpack (names := ["sg", "n"]) (lgCellCall (v# 0))
    (.ofBits64 (.or (.shr (.iadd (v# 0) (.word 1#64)) 1) (.shl (v# 1) 63)))

/-- The ends of a cell. -/
def lgInAcc : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "The ends of the cell n, with the sign sg.") <|
  .unpack (names := ["sg", "n"]) (lgCellCall (v# 0))
    (.let_ "sb" (.shl (v# 1) 63) cellInIR)

/-- The value of `lgCrAcc`. -/
noncomputable def lgCrAccM (x : Binary64) : Binary64 :=
  lgCrAcc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)

/-- The value of `lgInAcc`. -/
noncomputable def lgInAccM (x : Binary64) : Binary64 × Binary64 :=
  let r := lgInAcc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
  (r.1, r.2.1)

/-! ## The dispatch -/

/-- A negative `x` with magnitude word `ax` is an integer. -/
def lgIsInt (ax : BitVec 64) : Bool :=
  if ax.toNat < 0x4330000000000000 then
    decide (word64 (lgTv ax) &&& 0x7fffffffffffffff#64 = 0#64)
  else true

/-- The word of `lgammaTop`. -/
def lgTopW : ℕ := 0x7f5754d9278b51a7

/-- The specials in front of the finite domain: `pole` at `0` and the negative integers, `zero` at
`1` and `2`, `ovf` past `lgammaTop`, `inf` at `±∞`, `nan` at NaN, else `main`. -/
def lgPreM {α : Type} (x : Binary64) (pole zero ovf inf nan main : α) : α :=
  let ux := word64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < 0x7ff0000000000000 then
    if ax = 0#64 then pole
    else if 0x8000000000000000 ≤ ux.toNat then (if lgIsInt ax then pole else main)
    else if ax = 0x3ff0000000000000#64 ∨ ax = 0x4000000000000000#64 then zero
    else if lgTopW < ax.toNat then ovf
    else main
  else if ax = 0x7ff0000000000000#64 then inf else nan

/-- `lgPreM` as a program, context `[x]`; the branches in `[ax, ux, x]`. -/
def lgPreIR {t : Ty} (pole zero ovf inf nan main : Exp [.u64, .u64, .f64] t) : Exp [.f64] t :=
  .note (.rem "Special cases first.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.note (.rem "\nZero and the negative integers are poles, 1 and 2 give 0, huge x overflows.") <|
     .ite (.eq (v# 0) (.word 0#64)) pole
      (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 1))
        (.ite (.ite (.ult (v# 0) (.word 0x4330000000000000#64))
            (.eq (.and (.bits64 (.sub64 (.sub64
                (.add64 (.ofBits64 (v# 0)) (.f64 0x4330000000000000))
              (.f64 0x4330000000000000)) (.ofBits64 (v# 0)))) (.word 0x7fffffffffffffff#64))
              (.word 0#64))
            (.bconst true)) pole main)
        (.ite (.ite (.eq (v# 0) (.word 0x3ff0000000000000#64)) (.bconst true)
            (.eq (v# 0) (.word 0x4000000000000000#64))) zero
          (.ite (.ult (.word (BitVec.ofNat 64 lgTopW)) (v# 0)) ovf main))))
    (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64)) inf nan)

theorem lgPreIR_eval {t : Ty} (pole zero ovf inf nan main : Exp [.u64, .u64, .f64] t)
    (pool : Nat → Binary32) (x : Binary64) (ρ : Env [.u64, .u64, .f64])
    (hρ : ρ = .cons (word64 x &&& 0x7fffffffffffffff#64) (.cons (word64 x) (.cons x .nil))) :
    (lgPreIR pole zero ovf inf nan main).evalP pool (.cons x .nil) =
      lgPreM x (pole.evalP pool ρ) (zero.evalP pool ρ) (ovf.evalP pool ρ) (inf.evalP pool ρ)
        (nan.evalP pool ρ) (main.evalP pool ρ) := by
  have eb : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = word64 x := rfl
  subst hρ
  have h4 : (BitVec.ofNat 64 lgTopW).toNat = lgTopW := by decide +kernel
  have c : (0x7fffffffffffffff#64).toNat < (word64 x).toNat ↔
      0x8000000000000000 ≤ (word64 x).toNat := by
    rw [show (0x7fffffffffffffff#64).toNat = 0x7fffffffffffffff from rfl]; omega
  unfold lgPreIR lgPreM
  dsimp only
  simp only [Exp.evalP, Env.get, eb, h4]
  set ax := word64 x &&& 0x7fffffffffffffff#64 with hax
  have h1 : ax.toNat < (0x7ff0000000000000#64).toNat ↔ ax.toNat < 0x7ff0000000000000 := Iff.rfl
  by_cases p1 : ax.toNat < 0x7ff0000000000000
  swap
  · rw [ite_eq_right (show ¬ decide (ax.toNat < (0x7ff0000000000000#64).toNat) = true by
      rw [decide_eq_true_eq]; exact p1), ite_eq_right p1]
    by_cases p : ax = 0x7ff0000000000000#64
    · rw [ite_eq_left (decide_eq_true p), ite_eq_left p]
    · rw [ite_eq_right (show ¬ decide (ax = 0x7ff0000000000000#64) = true by
        rw [decide_eq_true_eq]; exact p), ite_eq_right p]
  rw [ite_eq_left (decide_eq_true (h1.2 p1)), ite_eq_left p1]
  by_cases p2 : ax = 0#64
  · rw [ite_eq_left (decide_eq_true p2), ite_eq_left p2]
  rw [ite_eq_right (show ¬ decide (ax = 0#64) = true by rw [decide_eq_true_eq]; exact p2),
    ite_eq_right p2]
  by_cases p3 : 0x8000000000000000 ≤ (word64 x).toNat
  · rw [ite_eq_left (decide_eq_true (c.2 p3)), ite_eq_left p3]
    unfold lgIsInt lgTv
    by_cases p4 : ax.toNat < 0x4330000000000000
    · rw [ite_eq_left (show decide (ax.toNat < (0x4330000000000000#64).toNat) = true from
        decide_eq_true p4), ite_eq_left p4]
    · rw [ite_eq_right (show ¬ decide (ax.toNat < (0x4330000000000000#64).toNat) = true by
        rw [decide_eq_true_eq]; exact p4), ite_eq_right p4, ite_eq_left rfl]
  rw [ite_eq_right (show ¬ decide ((0x7fffffffffffffff#64).toNat < (word64 x).toNat) = true by
    rw [decide_eq_true_eq, c]; exact p3), ite_eq_right p3]
  by_cases p4 : ax = 0x3ff0000000000000#64
  · rw [ite_eq_left (decide_eq_true p4), ite_eq_left (Or.inl p4), ite_eq_left rfl]
  rw [ite_eq_right (show ¬ decide (ax = 0x3ff0000000000000#64) = true by
    rw [decide_eq_true_eq]; exact p4)]
  by_cases p5 : ax = 0x4000000000000000#64
  · rw [ite_eq_left (decide_eq_true p5), ite_eq_left (Or.inr p5)]
  rw [ite_eq_right (show ¬ decide (ax = 0x4000000000000000#64) = true by
    rw [decide_eq_true_eq]; exact p5), ite_eq_right (not_or.2 ⟨p4, p5⟩)]
  by_cases p6 : lgTopW < ax.toNat
  · rw [ite_eq_left (decide_eq_true p6), ite_eq_left p6]
  rw [ite_eq_right (show ¬ decide (lgTopW < ax.toNat) = true by
    rw [decide_eq_true_eq]; exact p6), ite_eq_right p6]

/-! ## The programs -/

/-- The main path, in `[ax, ux, x]`. -/
def lgCallMain {t : Ty} (name : String) (body : Exp [.f64] t) : Exp [.u64, .u64, .f64] t :=
  .call (ps := [.f64]) (params := ["x"]) name .dontCare body (.tcons (v# 2) .tnil)

/-- `lgamma_cr` (`nf`: without FMA). -/
def lgCrProg (nf : Bool) : Exp [.f64] .f64 :=
  lgPreIR
    (.flag .divByZero (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64)))
    (.f64 0)
    (.flag .overflow (.f64 0x7fe0000000000000) (.ofBits64 (.word 0x7ff0000000000000#64)))
    (.ofBits64 (.word 0x7ff0000000000000#64))
    (.add64 (v# 2) (v# 2))
    (lgCallMain (nm nf "lgamma_fast_cr") (lgCrIR nf "lgamma_accurate" lgCrAcc))

/-- A pair of the same constant. -/
def lgPair {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .tcons a (.tcons b .tnil)

/-- `lgamma_in` (`nf`: without FMA). -/
def lgInProg (nf : Bool) : Exp [.f64] (.tup [.f64, .f64]) :=
  lgPreIR
    (lgPair (.ofBits64 (.word 0x7ff0000000000000#64)) (.ofBits64 (.word 0x7ff0000000000000#64)))
    (lgPair (.f64 0) (.f64 0))
    (lgPair (.f64 0x7fefffffffffffff) (.ofBits64 (.word 0x7ff0000000000000#64)))
    (lgPair (.ofBits64 (.word 0x7ff0000000000000#64)) (.ofBits64 (.word 0x7ff0000000000000#64)))
    (lgPair (.add64 (v# 2) (v# 2)) (.add64 (v# 2) (v# 2)))
    (lgCallMain (nm nf "lgamma_fast_in") (lgInCrIR nf "lgamma_in_accurate" lgInAcc))

end Mathri.Lgamma
