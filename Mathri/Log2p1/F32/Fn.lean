/-
The binary32 `log2p1` programs, as MathriIR and as their Lean models in a rounding mode `m`
(`Mathri.IR.Exp.evalM`). With `ux` the word of `x` and `a = ux & 0x7fffffff`:

    a = 0                      → x                       (±0)
    -1 < x < +∞, |x| < 2^-13   → fin(ys)                 ys = X·(s1 + X·(s2 + X·(s3 + X·s4)))
    -1 < x < +∞, otherwise     → fin(ym)
    x = -1                     → -∞, divide-by-zero
    x = +∞                     → +∞
    otherwise                  → NaN, invalid             (x < -1, -∞, NaN)

with `X` the extension of `x` to binary64 and

    v  = 1 + X                                 exact below 2^52
    vh = rnd(x ≥ 2^24 ? X : v)                  binary32: `x` itself above 2^24
    vd = ext(vh)
    c  = (v - vd)/vd                           v - vd exact (Sterbenz)
    ym = ker(vh) + c·(t1 + c·t2)               log2 vh + log2(1 + c)

`ker` is a binary32 `log2` kernel on the word and the value of its argument (`Mathri.Log2.l2KerGM`),
called as a C function. `fin` is the last rounding: `Mathri.F32.rndBIR` for the faithful programs,
the conversion and the exceptions (`Mathri.F32.CellPoly`) for the correctly rounded one. Every
binary64 operation rounds in the caller's mode.

The domain test `-1 < x < +∞` is one comparison on the word: `ux < 0x7f800000 + ((ux >> 31) << 30)`,
the bound `0x7f800000` for a positive and `0xbf800000` for a negative word.
-/
module

public import Mathri.F64.Mode
public import Mathri.F32.Word
public import Mathri.F32.Special
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The coefficient words: the small arm `s1 … s4`, the correction `t1`, `t2`. -/
structure LpWords where
  s1 : Nat
  s2 : Nat
  s3 : Nat
  s4 : Nat
  t1 : Nat
  t2 : Nat

/-- The word of `1`. -/
def wOne : Nat := 0x3ff0000000000000

/-- The coefficients of the programs, rounded to nearest: `s_i = (-1)^(i+1)/(i·log 2)`,
`t1 = s1`, `t2 = s2`. -/
def lpW : LpWords :=
  ⟨0x3ff71547652b82fe, 0xbfe71547652b82fe, 0x3fdec709dc3a03fd, 0xbfd71547652b82fe,
    0x3ff71547652b82fe, 0xbfe71547652b82fe⟩

section
variable (m : Mode)

/-- The small arm in the mode `m`. -/
def lpSmallM (C : LpWords) (x : Binary32) : Binary64 :=
  mul64M m (extM m x) (add64M m (f64w C.s1) (mul64M m (extM m x) (add64M m (f64w C.s2)
    (mul64M m (extM m x) (add64M m (f64w C.s3) (mul64M m (extM m x) (f64w C.s4)))))))

/-- Whether the word is that of `x ≥ 2^24` (and below `+∞`, or a negative word). -/
def lpBig (ux : BitVec 32) : Bool := decide ((ux - 0x4b800000#32).toNat < (0x34000000#32).toNat)

/-- `vh` in the mode `m`. -/
def lpVh (ux : BitVec 32) (x : Binary32) : Binary32 :=
  rndM m (if lpBig ux then extM m x else add64M m (f64w wOne) (extM m x))

/-- `c` in the mode `m`. -/
def lpC (ux : BitVec 32) (x : Binary32) : Binary64 :=
  div64M m (sub64M m (add64M m (f64w wOne) (extM m x)) (extM m (lpVh m ux x)))
    (extM m (lpVh m ux x))

/-- The main arm in the mode `m`, around the kernel `kerF`. -/
def lpMainM (kerF : Binary32 → Binary64) (C : LpWords) (ux : BitVec 32) (x : Binary32) :
    Binary64 :=
  add64M m (kerF (lpVh m ux x))
    (mul64M m (lpC m ux x) (add64M m (f64w C.t1) (mul64M m (lpC m ux x) (f64w C.t2))))

end

/-- Whether the word is that of `-1 < x < +∞`. -/
def lpDom (ux : BitVec 32) : Bool := decide (ux.toNat < (0x7f800000#32 + ((ux >>> 31) <<< 30)).toNat)

/-- Whether `|x| < 2^-13`. -/
def lpSmall (ux : BitVec 32) : Bool := decide ((ux &&& 0x7fffffff#32).toNat < (0x39000000#32).toNat)

/-- The shell around the arms and the last rounding `fin` (on the word of `x` and the arm). -/
def lpShell (fin : BitVec 32 → Binary64 → Binary32) (ys ym : BitVec 32 → Binary32 → Binary64)
    (x : Binary32) : Binary32 :=
  if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 then x
  else if lpDom (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then
    fin (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (if lpSmall (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        then ys (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x
        else ym (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x)
  else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0xbf800000#32 then
    ExecFloat.Binary.ofNatBits (0xff800000#32).toNat
  else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 then
    ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The programs -/

/-- The small arm, in the context `[ux, x]`. -/
def lpSmallIR (C : LpWords) : Exp [.u32, .f32] .f64 :=
  .note (.rem "|x| < 2^-13: X * (s1 + X*(s2 + X*(s3 + X*s4))) ~ log2(1 + x), in binary64.") <|
  .let_ "X" (.ext (v# 1))
    (.mul64 (v# 0) (.add64 (.f64 C.s1) (.mul64 (v# 0) (.add64 (.f64 C.s2)
      (.mul64 (v# 0) (.add64 (.f64 C.s3) (.mul64 (v# 0) (.f64 C.s4))))))))

/-- The main arm around the kernel `ker` (called as the C function `kname`), in the context
`[ux, x]`. -/
def lpMainIR (kname : String) (ker : Exp [.u32, .f32] .f64) (C : LpWords) :
    Exp [.u32, .f32] .f64 :=
  -- X: [ux, x]
  .note (.rem "v = 1 + x; vh = v in binary32 (x itself from 2^24); c = (v - vh)/vh.") <|
  .note (.rem "Then log2(1 + x) = log2(vh) + log2(1 + c).") <|
  .let_ "X" (.ext (v# 1))
  -- v: [X, ux, x]
  (.let_ "v" (.add64 (.f64 wOne) (v# 0))
  -- vh: [v, X, ux, x]
  (.let_ "vh" (.rnd (.ite (.expect (.ult (.isub (v# 2) (.word 0x4b800000#32)) (.word 0x34000000#32)) false)
      (v# 1) (v# 0)))
  -- vd: [vh, v, X, ux, x]
  (.let_ "vd" (.ext (v# 0))
  -- c: [vd, vh, v, X, ux, x]
  (.let_ "c" (.div64 (.sub64 (v# 2) (v# 0)) (v# 0))
  -- [c, vd, vh, v, X, ux, x]
    (.note (.rem "\nlog2(vh) from the binary32 log2 kernel, plus c*(t1 + c*t2).") <|
     .add64 (Exp.call (ps := [.f32, .u32]) (params := ["v", "uv"]) kname .hot ker (.tcons (v# 2) (.tcons (.bits (v# 2)) .tnil)))
      (.mul64 (v# 0) (.add64 (.f64 C.t1) (.mul64 (v# 0) (.f64 C.t2)))))))))

/-- The program around the arms and the last rounding `fin`. -/
def lpShellIR (fin : Exp [.u32, .f32] .f64 → Exp [.u32, .f32] .f32)
    (ys ym : Exp [.u32, .f32] .f64) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.note (.rem "Special: +-0 is x; -1 is -inf; +inf stays; below -1 and NaN give NaN.") <|
   .note (.rem "The domain test -1 < x < +inf is one unsigned comparison of the word.") <|
   .ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (v# 1)
    (.ite (.ult (v# 0) (.iadd (.word 0x7f800000#32) (.shl (.shr (v# 0) 31) 30)))
      (.note (.rem "|x| < 2^-13 takes the small arm, else the main one; then the rounding.") <|
       fin (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39000000#32)) ys ym))
      (.ite (.eq (v# 0) (.word 0xbf800000#32))
        (.flag .divByZero (.f32 0) (.ofBits (.word 0xff800000#32)))
        (.ite (.eq (v# 0) (.word 0x7f800000#32))
          (.ofBits (.word 0x7f800000#32))
          (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))))))

/-! ## The programs are the models -/

theorem lpSmallIR_evalM (m : Mode) (C : LpWords) (ux : BitVec 32) (x : Binary32) :
    (lpSmallIR C).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      lpSmallM m C x := by
  simp only [lpSmallIR, Exp.evalM, Env.get]
  rfl

theorem lpMainIR_evalM (m : Mode) (kname : String) {ker : Exp [.u32, .f32] .f64}
    {kerF : Binary32 → Binary64}
    (hk : ∀ (ux : BitVec 32) (x : Binary32),
      ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerF x)
    (C : LpWords) (ux : BitVec 32) (x : Binary32) :
    (lpMainIR kname ker C).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = lpMainM m kerF C ux x := by
  simp only [lpMainIR, Exp.evalM, Env.get, Env.pushT]
  erw [hk]
  rfl

theorem lpShellIR_evalM (m : Mode) {fin : Exp [.u32, .f32] .f64 → Exp [.u32, .f32] .f32}
    {finF : BitVec 32 → Binary64 → Binary32}
    (hf : ∀ (e : Exp [.u32, .f32] .f64) (ux : BitVec 32) (x : Binary32),
      (fin e).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
        finF ux (e.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))))
    {ys ym : Exp [.u32, .f32] .f64} {ysF ymF : BitVec 32 → Binary32 → Binary64}
    (hs : ∀ (ux : BitVec 32) (x : Binary32),
      ys.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = ysF ux x)
    (hm : ∀ (ux : BitVec 32) (x : Binary32),
      ym.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = ymF ux x)
    (x : Binary32) :
    (lpShellIR fin ys ym).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      lpShell finF ysF ymF x := by
  unfold lpShellIR lpShell lpDom lpSmall
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hf]
  split_ifs <;> simp_all

end Mathri.Log2p1
