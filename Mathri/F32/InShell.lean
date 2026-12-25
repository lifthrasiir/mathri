/-
The shell of the binary32 interval versions around a binary64 kernel, with both ends (`absInShell`):

    ux = bits(x); ax = ux & 0x7fffffff
    ax not finite            [NaN, NaN]
    |x| < 2^-12              the ends of the function's own tiny path, from ux
    ax listed in `ex`        the listed ends of f(|x|), negated and swapped for x < 0 if f is odd
    otherwise                the ends from the kernel value (`tailF`)

The exceptions are consulted only when the kernel value lies close to a binary32 (as in `inTailF`).
The two tiny paths of the odd functions: `[x⁻, x]` for `x > 0` when `|F(x)| < |x|`
(`tinyBelowF`: `sin`, `atan`, `tanh`, `asinh`) and `[x, x⁺]` when `|F(x)| > |x|` (`tinyAboveF`:
`tan`, `asin`, `sinh`, `atanh`), both `[x, x]` at `±0`.
-/
module

public import Mathri.F32.EndsEx

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The exceptions, keyed by the word `ax` of `|x|`, in front of `d`: the listed ends of `f(|x|)`
(`exEnds`), negated and swapped for a negative `x` when `f` is odd. -/
def absExF (odd : Bool) (ex : List (BitVec 32 × BitVec 32)) (ux ax : BitVec 32) (d : Ends32) :
    Ends32 :=
  if exWordF ex ax = exNone then d
  else if odd then
    if ux.toNat < (0x80000000#32).toNat then exEnds (exWordF ex ax)
    else endsW ((exWordF ex ax + 1#32 - ((exWordF ex ax >>> 31) + (exWordF ex ax >>> 31))) ^^^
      0x80000000#32) (exWordF ex ax ^^^ 0x80000000#32)
  else exEnds (exWordF ex ax)

/-- The ends from the kernel value `v`, with the exceptions consulted only when `v` lies within
`2^-46·|v|` of `RN32(v)`, as `inTailF`. -/
def absTailF (odd : Bool) (ex : List (BitVec 32 × BitVec 32)) (ux ax : BitVec 32) (v : Binary64) :
    Ends32 :=
  if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) &&& m63) - k46).toNat <
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (v - F64.extF (F64.rndF v))) &&& m63).toNat then
    F32.tailF v
  else absExF odd ex ux ax (F32.tailF v)

/-- The whole interval function around a kernel `ker`, with the tiny path `tiny` and the exceptions
`ex` (keyed by the word of `|x|`; `odd` says whether to negate them for a negative `x`). -/
def absInShell (odd : Bool) (tiny : BitVec 32 → Ends32) (ker : Binary32 → Binary64)
    (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) : Ends32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x39800000#32).toNat then
      tiny (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    else absTailF odd ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) (ker x)
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- `absExF` in front of the ends from `v`, in the context `[v, ax, ux, x]`. -/
def absExIR (odd : Bool) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f64, .u32, .u32, .f32] (.tup [.f32, .f32]) :=
  -- [l, v, ax, ux, x]
  .note (.rem "Listed input: l the listed lower end of f(|x|), h the next float up.") <|
  .note (.rem "If not listed, the ends come from the kernel value v.") <|
  .let_ "l" (exWordIR Var.zero.succ ex H)
  -- [h, l, v, ax, ux, x]
  (.let_ "h" (.isub (.iadd (v# 0) (.word 1#32)) (.iadd (.shr (v# 0) 31) (.shr (v# 0) 31)))
    (.ite (.eq (v# 1) (.word exNone))
      (.let_ "" (v# 2) F32.tailIR)
      (if odd then
        .ite (.ult (v# 4) (.word 0x80000000#32))
          (.tcons (.ofBits (v# 1)) (.tcons (.ofBits (v# 0)) .tnil))
          (.tcons (.ofBits (.xor (v# 0) (.word 0x80000000#32)))
            (.tcons (.ofBits (.xor (v# 1) (.word 0x80000000#32))) .tnil))
      else (.tcons (.ofBits (v# 1)) (.tcons (.ofBits (v# 0)) .tnil)))))

/-- `absTailF`, in the context `[v, ax, ux, x]`. -/
def absTailIR (odd : Bool) (H : ExHash) :
    List (BitVec 32 × BitVec 32) → Exp [.f64, .u32, .u32, .f32] (.tup [.f32, .f32])
  | [] => F32.tailIR
  | ex@(_ :: _) => .note (.rem "Look up hard cases only if v is within 2^-46*|v| of a float;") <|
    .note (.rem "a hard case is that close.") <|
    .ite (.ult (.isub (.and (.bits64 (v# 0)) (.word m63)) (.word k46))
      (.and (.bits64 (.sub64 (v# 0) (.ext (.rnd (v# 0))))) (.word m63)))
    F32.tailIR (absExIR odd ex H)

/-- The whole program around a tiny path `tiny` and a kernel `ker` (both in the context
`[ax, ux, x]`), as `absInShell`. -/
def absInShellIR (odd : Bool) (tiny : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]))
    (ker : Exp [.u32, .u32, .f32] .f64) (ex : List (BitVec 32 × BitVec 32))
    (H : ExHash := .empty) : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "Interval shell: NaN ends for a non-finite x, the tiny path for |x| < 2^-12,") <|
  .note (.rem "else the ends from the kernel value v.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.ult (v# 0) (.word 0x39800000#32)) tiny
        (.let_ "v" ker (absTailIR odd H ex)))
      (endsWIR 0x7fc00000#32 0x7fc00000#32)))

private theorem absExIR_eval (odd : Bool) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (v : Binary64) (ax ux : BitVec 32) (x : Binary32) :
    (absExIR odd ex H).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons v (.cons ax (.cons ux (.cons x .nil)))) = absExF odd ex ux ax (F32.tailF v) := by
  simp only [absExIR, Exp.evalP]
  erw [exWordIR_eval]
  simp only [Env.get, F32.tailIR_eval]
  unfold absExF exEnds endsW
  by_cases h : exWordF ex ax = exNone
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases odd
    · rfl
    · simp only [↓reduceIte, Exp.evalP, Env.get, decide_eq_true_eq]

theorem absTailIR_eval (odd : Bool) (H : ExHash) (ex : List (BitVec 32 × BitVec 32))
    (v : Binary64) (ax ux : BitVec 32) (x : Binary32) :
    (absTailIR odd H ex).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons v (.cons ax (.cons ux (.cons x .nil)))) = absTailF odd ex ux ax v := by
  cases ex with
  | nil =>
    simp only [absTailIR, F32.tailIR_eval]
    unfold absTailF absExF
    simp [exWordF]
  | cons p l =>
    simp only [absTailIR, Exp.evalP, absExIR_eval, F32.tailIR_eval]
    unfold absTailF
    exact if_congr (decide_eq_true_iff) rfl rfl

theorem absInShellIR_eval (odd : Bool) {tiny : Exp [.u32, .u32, .f32] (.tup [.f32, .f32])}
    {tinyF : BitVec 32 → Ends32} {ker : Exp [.u32, .u32, .f32] .f64} {kerF : Binary32 → Binary64}
    (ht : ∀ x : Binary32, tiny.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
        tinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
    (hk : ∀ x : Binary32, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) = kerF x)
    (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) (x : Binary32) :
    (absInShellIR odd tiny ker ex H).eval (.cons x .nil) = absInShell odd tinyF kerF ex x := by
  unfold Exp.eval absInShellIR
  simp only [Exp.evalP, Env.get, absTailIR_eval, decide_eq_true_eq, hk, ht]
  rfl

/-- The tiny path of `sin`: `[x, x]` at `±0`, `[x⁻, x]` for `x > 0`, `[x, x⁺]` for `x < 0`. -/
def tinyBelowF (ux : BitVec 32) : Ends32 :=
  if (ux &&& 0x7fffffff#32).toNat < (1#32).toNat then endsW ux ux
  else if ux.toNat < (0x80000000#32).toNat then endsW (ux - 1#32) ux
  else endsW ux (ux - 1#32)

/-- `tinyBelowF`, in the context `[ax, ux, x]`. -/
def tinyBelowIR : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.ult (v# 0) (.word 1#32)) (.tcons (.ofBits (v# 1)) (.tcons (.ofBits (v# 1)) .tnil))
    (.ite (.ult (v# 1) (.word 0x80000000#32))
      (.tcons (.ofBits (.isub (v# 1) (.word 1#32))) (.tcons (.ofBits (v# 1)) .tnil))
      (.tcons (.ofBits (v# 1)) (.tcons (.ofBits (.isub (v# 1) (.word 1#32))) .tnil)))

theorem tinyBelowIR_eval (ux : BitVec 32) (x : Binary32) :
    tinyBelowIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ux &&& 0x7fffffff#32) (.cons ux (.cons x .nil))) = tinyBelowF ux := by
  simp only [tinyBelowIR, tinyBelowF, Exp.evalP, Env.get, decide_eq_true_eq, endsW]

/-- The tiny path of `tan`: `[x, x]` at `±0`, `[x, x⁺]` for `x > 0`, `[x⁻, x]` for `x < 0`. -/
def tinyAboveF (ux : BitVec 32) : Ends32 :=
  if (ux &&& 0x7fffffff#32).toNat < (1#32).toNat then endsW ux ux
  else if ux.toNat < (0x80000000#32).toNat then endsW ux (ux + 1#32)
  else endsW (ux + 1#32) ux

/-- `tinyAboveF`, in the context `[ax, ux, x]`. -/
def tinyAboveIR : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.ult (v# 0) (.word 1#32)) (.tcons (.ofBits (v# 1)) (.tcons (.ofBits (v# 1)) .tnil))
    (.ite (.ult (v# 1) (.word 0x80000000#32))
      (.tcons (.ofBits (v# 1)) (.tcons (.ofBits (.iadd (v# 1) (.word 1#32))) .tnil))
      (.tcons (.ofBits (.iadd (v# 1) (.word 1#32))) (.tcons (.ofBits (v# 1)) .tnil)))

theorem tinyAboveIR_eval (ux : BitVec 32) (x : Binary32) :
    tinyAboveIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ux &&& 0x7fffffff#32) (.cons ux (.cons x .nil))) = tinyAboveF ux := by
  simp only [tinyAboveIR, tinyAboveF, Exp.evalP, Env.get, decide_eq_true_eq, endsW]

end Mathri.F32
