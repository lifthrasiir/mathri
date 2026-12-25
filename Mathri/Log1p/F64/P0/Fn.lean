/-
The binary64 `log1p_p0` programs as MathriIR programs, and their Lean model (`log1p64F`), around a
kernel `K x c ≈ log x + c` (`Mathri.Log1p.lnAddN`: with FMA, or without). On the word `ux` of `x`
and `ax`, that of `|x|`:

    ax < 2^-53                          x                   log1p x = x - x²/2 + …
    ax < 2^-45                          x - (x·x)·0.5
    ux < 0xbff0… (x > -1, +∞, +NaN):
      finite                            K(X, T/X)            X + T = 1 + x exactly
      +∞                                x
      +NaN                              NaN
    x = -1                              -∞                   divide-by-zero
    otherwise (x < -1, -∞, -NaN)        NaN                  invalid

The double-double `X + T = 1 + x`: below `2^53`, Fast2Sum on `bg + sm`, with `(bg, sm) = (1, x)`
for `|x| < 1` and `(x, 1)` above; from `2^53` up, `(x, 1)` itself.
-/
module

public import Mathri.Log1p.F64.P0.Kernel
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

set_option maxRecDepth 8000

/-- The word of `0.5`. -/
def wHalf64D : Nat := 0x3fe0000000000000

/-! ## The Lean model -/

/-- `x - (x·x)·0.5`. -/
noncomputable def smallD (x : Binary64) : Binary64 := x - x * x * d64 wHalf64D

/-- `(X, T)` with `X + T = 1 + x`, for `-1 < x < ∞`. -/
noncomputable def log1pT (x : Binary64) : Binary64 × Binary64 :=
  let bg := if (absW x).toNat < 0x3ff0000000000000 then d64 wOne64 else x
  let sm := if (absW x).toNat < 0x3ff0000000000000 then x else d64 wOne64
  let th := bg + sm
  let tl := sm - (th - bg)
  (if (absW x).toNat < 0x4340000000000000 then th else x,
    if (absW x).toNat < 0x4340000000000000 then tl else d64 wOne64)

/-- `log(1 + x)` through the kernel, for `-1 < x < ∞`, `|x| ≥ 2^-45`. -/
noncomputable def log1pK (K : Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  K (log1pT x).1 ((log1pT x).2 / (log1pT x).1)

/-- `log1p`. -/
noncomputable def log1p64F (K : Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x3d20000000000000 then
    if (absW x).toNat < 0x3ca0000000000000 then x else smallD x
  else if (bits64 x).toNat < 0xbff0000000000000 then
    if (absW x).toNat < 0x7ff0000000000000 then log1pK K x
    else if bits64 x = 0x7ff0000000000000#64 then x else d64 wNaN64
  else if bits64 x = 0xbff0000000000000#64 then d64 0xfff0000000000000
  else d64 wNaN64

/-! ## The program -/

/-- `log(1 + x)` through the kernel, on `[ax, ux, x]`. -/
def log1pKIR (KIR : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64] .f64) :
    Exp [.u64, .u64, .f64] .f64 :=
  -- [bg, ax, ux, x]
  .note (.rem "1 + x = X + T exactly: Fast2Sum of 1 and x, the")
    <| .note (.rem "larger (bg) first; from 2^53 up, (X, T) = (x, 1).")
  <| .let_ "bg" (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64)) (.f64 wOne64) (v# 2))
  -- [sm, bg, ax, ux, x]
  (.let_ "sm" (.ite (.ult (v# 1) (.word 0x3ff0000000000000#64)) (v# 3) (.f64 wOne64))
  -- [th, sm, bg, ax, ux, x]
  (.let_ "th" (.add64 (v# 1) (v# 0))
  -- [tl, th, sm, bg, ax, ux, x]
  (.let_ "tl" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  -- [X, tl, th, sm, bg, ax, ux, x]
  (.let_ "X" (.ite (.ult (v# 4) (.word 0x4340000000000000#64)) (v# 1) (v# 6))
  -- [T, X, tl, th, sm, bg, ax, ux, x]
  (.let_ "T" (.ite (.ult (v# 5) (.word 0x4340000000000000#64)) (v# 1) (.f64 wOne64))
  -- [c, T, X, …], then [X, c, T, X, …]
  (.note (.rem "log(1 + x) = log(X) + c with c = T/X.")
    <| .let_ "c" (.div64 (v# 0) (v# 1)) (.let_ "X" (v# 2) KIR)))))))

/-- `log1p`. -/
def log1p64IR (KIR : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64] .f64) :
    Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.note (.rem "|x| < 2^-45: log1p(x) = x - x^2/2 + ..., which is x itself below 2^-53.")
  <| .ite (.ult (v# 0) (.word 0x3d20000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3ca0000000000000#64)) (v# 2)
      (.sub64 (v# 2) (.mul64 (.mul64 (v# 2) (v# 2)) (.f64 wHalf64D))))
    (.note (.rem "\nx > -1 (or +inf, +NaN)")
      <| .ite (.ult (v# 1) (.word 0xbff0000000000000#64))
      (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64)) (log1pKIR KIR)
        (.ite (.eq (v# 1) (.word 0x7ff0000000000000#64)) (v# 2)
          (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))
      (.note (.rem "\nx = -1 gives -inf (pole); x < -1, -inf and negative NaN give NaN.")
        <| .ite (.eq (v# 1) (.word 0xbff0000000000000#64))
        (.flag .divByZero (.f64 0) (.ofBits64 (.word 0xfff0000000000000#64)))
        (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))))

/-! ## The program computes the model -/

/-- A kernel program `KIR` that computes `K` on `[x, c, …]`. -/
def LnAddIR (KIR : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64] .f64)
    (K : Binary64 → Binary64 → Binary64) : Prop :=
  ∀ (pool : Nat → Binary32) (x c : Binary64) (ρ : Env [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64]),
    KIR.evalP pool (.cons x (.cons c ρ)) = K x c

private theorem log1pKIR_eval
    {KIR : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64] .f64}
    {K : Binary64 → Binary64 → Binary64} (hK : LnAddIR KIR K) (pool : Nat → Binary32)
    (x : Binary64) :
    (log1pKIR KIR).evalP pool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = log1pK K x := by
  simp only [log1pKIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rw [hK]
  rfl

private theorem log1p64IR_eval
    {KIR : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64] .f64}
    {K : Binary64 → Binary64 → Binary64} (hK : LnAddIR KIR K) (x : Binary64) :
    (log1p64IR KIR).eval (.cons x .nil) = log1p64F K x := by
  unfold Exp.eval log1p64IR log1p64F
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [log1pKIR_eval hK]
  rfl

/-- The function an instance names, around the kernel program `KIR`. -/
def log1p64FnK (KIR : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64] .f64)
    (name : String) : Fn1D :=
  ⟨name, log1p64IR KIR⟩

theorem log1p64FnK_run
    {KIR : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64] .f64}
    {K : Binary64 → Binary64 → Binary64} (hK : LnAddIR KIR K) (name : String) (x : Binary64) :
    (log1p64FnK KIR name).run x = log1p64F K x := log1p64IR_eval hK x

/-- The function an instance names. -/
def log1p64Fn (nf : Bool) (W : L64Words) (name : String) : Fn1D := log1p64FnK (lnAddNIR nf W) name

theorem log1p64Fn_run (nf : Bool) (W : L64Words) (name : String) (x : Binary64) :
    (log1p64Fn nf W name).run x = log1p64F (lnAddN nf W) x :=
  log1p64FnK_run (fun pool x c ρ => lnAddNIR_eval nf W pool x c ρ) name x

end Mathri.Log1p
