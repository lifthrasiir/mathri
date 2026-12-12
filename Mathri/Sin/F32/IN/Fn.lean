/-
The shell of the binary32 interval versions `sinf_in`, `cosf_in` and `tanf_in` around a binary64
kernel, with both ends:

    ux = bits(x); ax = ux & 0x7fffffff
    ax not finite            [NaN, NaN]
    |x| < 2^-12              the ends of the function's own tiny path, from ux
    ax listed in `ex`        the listed ends of f(|x|), negated and swapped for x < 0 if f is odd
    otherwise                the ends from the kernel value (`Mathri.F32.tailF`)

The exceptions are consulted only when the kernel value lies close to a binary32 (as in
`Mathri.Exp2.inTailF`).

The kernel returns the signed binary64 value before the rounding of the correctly rounded version.
For `sin`: the kernel of `mathri_sinf_cr` on the fast reduction below `2^20`, and on the 128-bit
Payne–Hanek reduction of `|x|` from `2^20` on, negated for a negative `x` (`crSinVF`). Its tiny path
is `[x⁻, x]` for `x > 0` and `[x, x⁺]` for `x < 0` (`sin x` lies strictly between `x` and its
neighbour towards zero), `[x, x]` at `±0`.
-/
import Mathri.Sin.F32.CR.Fn
import Mathri.Exp2.F32.IN.Fn

namespace Mathri.Sin

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-! ## The shell -/

/-- The exceptions, keyed by the word `ax` of `|x|`, in front of `d`: the listed ends of `f(|x|)`
(`exEnds`), negated and swapped for a negative `x` when `f` is odd. -/
def trigExF (odd : Bool) (ex : List (BitVec 32 × BitVec 32)) (ux ax : BitVec 32) (d : Ends32) :
    Ends32 :=
  if exWordF ex ax = exNone then d
  else if odd then
    if ux.toNat < (0x80000000#32).toNat then exEnds (exWordF ex ax)
    else endsW ((exWordF ex ax + 1#32 - ((exWordF ex ax >>> 31) + (exWordF ex ax >>> 31))) ^^^
      0x80000000#32) (exWordF ex ax ^^^ 0x80000000#32)
  else exEnds (exWordF ex ax)

/-- The ends from the kernel value `v`, with the exceptions consulted only when `v` lies within
`2^-46·|v|` of `RN32(v)`, as `inTailF`. -/
def trigTailF (odd : Bool) (ex : List (BitVec 32 × BitVec 32)) (ux ax : BitVec 32) (v : Binary64) :
    Ends32 :=
  if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) &&& m63) - k46).toNat <
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (v - F64.extF (F64.rndF v))) &&& m63).toNat then
    F32.tailF v
  else trigExF odd ex ux ax (F32.tailF v)

/-- The whole interval function around a kernel `ker`, with the tiny path `tiny` and the exceptions
`ex` (keyed by the word of `|x|`; `odd` says whether to negate them for a negative `x`). -/
def trigInShell (odd : Bool) (tiny : BitVec 32 → Ends32) (ker : Binary32 → Binary64)
    (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) : Ends32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x39800000#32).toNat then
      tiny (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    else trigTailF odd ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) (ker x)
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- `trigExF` in front of the ends from `v`, in the context `[v, ax, ux, x]`. -/
def trigExIR (odd : Bool) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f64, .u32, .u32, .f32] (.tup [.f32, .f32]) :=
  -- [l, v, ax, ux, x]
  .let_ (exWordIR Var.zero.succ ex H)
  -- [h, l, v, ax, ux, x]
  (.let_ (.isub (.iadd (v# 0) (.word 1#32)) (.iadd (.shr (v# 0) 31) (.shr (v# 0) 31)))
    (.ite (.eq (v# 1) (.word exNone))
      (.let_ (v# 2) F32.tailIR)
      (if odd then
        .ite (.ult (v# 4) (.word 0x80000000#32))
          (.tcons (.ofBits (v# 1)) (.tcons (.ofBits (v# 0)) .tnil))
          (.tcons (.ofBits (.xor (v# 0) (.word 0x80000000#32)))
            (.tcons (.ofBits (.xor (v# 1) (.word 0x80000000#32))) .tnil))
      else (.tcons (.ofBits (v# 1)) (.tcons (.ofBits (v# 0)) .tnil)))))

/-- `trigTailF`, in the context `[v, ax, ux, x]`. -/
def trigTailIR (odd : Bool) (H : ExHash) :
    List (BitVec 32 × BitVec 32) → Exp [.f64, .u32, .u32, .f32] (.tup [.f32, .f32])
  | [] => F32.tailIR
  | ex@(_ :: _) => .ite (.ult (.isub (.and (.bits64 (v# 0)) (.word m63)) (.word k46))
      (.and (.bits64 (.sub64 (v# 0) (.ext (.rnd (v# 0))))) (.word m63)))
    F32.tailIR (trigExIR odd ex H)

/-- The whole program around a tiny path `tiny` and a kernel `ker` (both in the context
`[ax, ux, x]`), as `trigInShell`. -/
def trigInShellIR (odd : Bool) (tiny : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]))
    (ker : Exp [.u32, .u32, .f32] .f64) (ex : List (BitVec 32 × BitVec 32))
    (H : ExHash := .empty) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ (.bits (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.ult (v# 0) (.word 0x39800000#32)) tiny
        (.let_ ker (trigTailIR odd H ex)))
      (endsWIR 0x7fc00000#32 0x7fc00000#32)))

theorem trigExIR_eval (odd : Bool) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (v : Binary64) (ax ux : BitVec 32) (x : Binary32) :
    (trigExIR odd ex H).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons v (.cons ax (.cons ux (.cons x .nil)))) = trigExF odd ex ux ax (F32.tailF v) := by
  simp only [trigExIR, Exp.evalP]
  erw [exWordIR_eval]
  simp only [Env.get, F32.tailIR_eval]
  unfold trigExF exEnds endsW
  by_cases h : exWordF ex ax = exNone
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases odd
    · rfl
    · simp only [↓reduceIte, Exp.evalP, Env.get, decide_eq_true_eq]

theorem trigTailIR_eval (odd : Bool) (H : ExHash) (ex : List (BitVec 32 × BitVec 32))
    (v : Binary64) (ax ux : BitVec 32) (x : Binary32) :
    (trigTailIR odd H ex).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons v (.cons ax (.cons ux (.cons x .nil)))) = trigTailF odd ex ux ax v := by
  cases ex with
  | nil =>
    simp only [trigTailIR, F32.tailIR_eval]
    unfold trigTailF trigExF
    simp [exWordF]
  | cons p l =>
    simp only [trigTailIR, Exp.evalP, trigExIR_eval, F32.tailIR_eval]
    unfold trigTailF
    exact if_congr (decide_eq_true_iff) rfl rfl

theorem trigInShellIR_eval (odd : Bool) {tiny : Exp [.u32, .u32, .f32] (.tup [.f32, .f32])}
    {tinyF : BitVec 32 → Ends32} {ker : Exp [.u32, .u32, .f32] .f64} {kerF : Binary32 → Binary64}
    (ht : ∀ x : Binary32, tiny.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
        tinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
    (hk : ∀ x : Binary32, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) = kerF x)
    (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) (x : Binary32) :
    (trigInShellIR odd tiny ker ex H).eval (.cons x .nil) = trigInShell odd tinyF kerF ex x := by
  unfold Exp.eval trigInShellIR
  simp only [Exp.evalP, Env.get, trigTailIR_eval, decide_eq_true_eq, hk, ht]
  rfl

/-! ## `sin` -/

/-- The tiny path of `sin`: `[x, x]` at `±0`, `[x⁻, x]` for `x > 0`, `[x, x⁺]` for `x < 0`. -/
def sinTinyF (ux : BitVec 32) : Ends32 :=
  if (ux &&& 0x7fffffff#32).toNat < (1#32).toNat then endsW ux ux
  else if ux.toNat < (0x80000000#32).toNat then endsW (ux - 1#32) ux
  else endsW ux (ux - 1#32)

/-- `sinTinyF`, in the context `[ax, ux, x]`. -/
def sinTinyIR : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.ult (v# 0) (.word 1#32)) (.tcons (.ofBits (v# 1)) (.tcons (.ofBits (v# 1)) .tnil))
    (.ite (.ult (v# 1) (.word 0x80000000#32))
      (.tcons (.ofBits (.isub (v# 1) (.word 1#32))) (.tcons (.ofBits (v# 1)) .tnil))
      (.tcons (.ofBits (v# 1)) (.tcons (.ofBits (.isub (v# 1) (.word 1#32))) .tnil)))

theorem sinTinyIR_eval (ux : BitVec 32) (x : Binary32) :
    sinTinyIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ux &&& 0x7fffffff#32) (.cons ux (.cons x .nil))) = sinTinyF ux := by
  simp only [sinTinyIR, sinTinyF, Exp.evalP, Env.get, decide_eq_true_eq, endsW]

/-- The signed binary64 value of the kernel of `mathri_sinf_cr`, before its rounding. -/
def crSinVF (W : CRWords) (x : Binary32) : Binary64 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
    crKerF W (crRedF x).1
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32)
  else
    if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
      -crKerF W (crPHF W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        (crPHF W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2
    else
      crKerF W (crPHF W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
        (crPHF W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2

/-- The fast path of `crSinVF`, in the context `[ax, ux, x]`: `crFastIR` without the rounding. -/
def crFastVIR (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  .let_ (.ext (v# 2))
  (.let_ (.add64 (.mul64 (v# 0) (.f64 wMK)) (.f64 wC))
  (.let_ (.add64 (.sub64 (.mul64 (v# 1) (.f64 wMHI)) (.sub64 (v# 0) (.f64 wC)))
    (.mul64 (v# 1) (.f64 wMLO)))
  (.let_ (.trunc (.bits64 (v# 1)))
    (crKerIR W))))

/-- The 128-bit Payne–Hanek path of `crSinVF`, in the context `[ax, ux, x]`: `crSlowIR` with the
sign applied to the binary64 value. -/
def crSlowVIR (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  .let_ (.zext (.iadd (.and (v# 1) (.word 0x7fffff#32)) (.word 0x800000#32)))
  (.let_ (.and (.shr (v# 2) 23) (.word 0xff#32))
  (.let_ (.imul (v# 1) (.table W.T3 (v# 0)))
  (.let_ (.iadd (.imul (v# 2) (.table W.T2 (v# 1)))
    (.shr (v# 0) 32))
  (.let_ (.iadd (.imul (v# 3) (.table W.T1 (v# 2)))
    (.shr (v# 0) 32))
  (.let_ (.iadd (.imul (v# 4)
      (.table W.T0 (v# 3)))
    (.shr (v# 0) 32))
  (.let_ (.iadd (.shl (v# 0) 32) (.and (v# 1) (.word 0xffffffff#64)))
  (.let_ (.iadd (.shl (.and (v# 3) (.word 0xffffffff#64)) 32)
    (.and (v# 4) (.word 0xffffffff#64)))
  (.let_ (.iadd (v# 1) (.word 0x80000000000000#64))
  (.let_ (.isub (.and (v# 0) (.word 0xffffffffffffff#64)) (.word 0x80000000000000#64))
  (.let_ (.and (v# 3) (.word 0xff#64))
  (.let_ (.add64
      (.mul64 (.cvt64 (.isub (v# 1) (v# 0))) (.f64 w2m56))
      (.mul64 (.cvt64 (.iadd (.shl (v# 0) 45) (.shr (v# 3) 19)))
        (.f64 w2m101)))
  (.let_ (.trunc (.shr (v# 3) 56))
  (.let_ (crKerIR W)
    (.ite (.lt (v# 16)
        (.f32 0))
      (.neg64 (v# 0)) (v# 0)))))))))))))))

/-- `crSinVF`, in the context `[ax, ux, x]`. -/
def crSinVIR (W : CRWords) : Exp [.u32, .u32, .f32] .f64 :=
  .ite (.lt (.abs (v# 2)) (.f32 0x49800000)) (crFastVIR W) (crSlowVIR W)

theorem crSinVIR_eval (W : CRWords) (x : Binary32) :
    (crSinVIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) = crSinVF W x := by
  simp only [crSinVIR, crFastVIR, crSlowVIR, Exp.evalP, Env.get, crKerIR_eval, decide_eq_true_eq]
  rfl

/-- The program of `sinf_in` around the words `W`. -/
def sinInFn (W : CRWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I :=
  ⟨name, trigInShellIR true sinTinyIR (crSinVIR W) ex H⟩

end Mathri.Sin
