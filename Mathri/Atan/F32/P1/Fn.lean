/-
The binary32 `asinf_p1`, `acosf_p1` and `atanf_p1` as MathriIR programs, all in binary32 with FMA,
and their Lean models.

`asinf`, `acosf` (`a = |x|`, `lo = a < 1/2`):

    w = lo ? a·a : (1 - a)·0.5,   u = lo ? a : sqrt(w)
    P = fma(w⁴, fma(w, A5, A4), fma(w², fma(w, A3, A2), fma(w, A1, A0)))
    r = fma(k, u, C) + fma(u·(k·w), P, D)

with `(k, C, D)` chosen by `lo` (and, for `acosf`, the sign of `x`): `asin a = r` below `1/2`
(`1, 0, 0`), `π/2 - 2·asin √w` above (`-2, CK, DK`, `CK + DK ≈ π/2`); `acos ±a = π/2 ∓ asin a`,
`2·asin √w`, `π - 2·asin √w`. `atanf` (`hi = a > 1`):

    q = hi ? 1/a : a,  t = fma(q, q, -S0),  P = Q(t) (degree 10, `b₀ + t·E(t)`, Estrin)
    r = fma(k, q, C) + fma(q·(k·(q·q)), P, D),   (k, C, D) = hi ? (-1, π/2) : (1, 0)

The shells (`asinfG`, `acosfG`, `atanfG`) are those of `mathri_asinf_p0_any` and `atanf_p0`
(`Mathri.Atan.asinfGW`, `Mathri.Atan.atanfGB`) around a binary32 kernel: `x` itself below `2^-12`
(with the underflow flag), `|r|` with the sign of `x`, NaN out of the domain, `±RN(π/2)` from
`2^24` on (`±∞` included), and `RN(π/2)` for `acosf` below `2^-26`, where the kernels' products
would underflow (they still raise the underflow flag on some larger inputs).
-/
module

public import Mathri.Atan.F32.P1.Br
public import Mathri.F32.Word
public import Mathri.IR
public import Mathri.Atan.F32.Fn

@[expose] public section

namespace Mathri.Atan.P1

open Mathri.IR Mathri.Atan Mathri.Atan.F32.P1.Data FloatLib.Floats
open Mathri.F32 (nan32 sgnOr wordOf)

/-- A binary32 constant from its word. -/
abbrev d32 (w : Nat) : Binary32 := ExecFloat.Binary.ofNatBits w

/-! ## The models -/

/-- The kernel of `asinf` and `acosf` on `a`, with `k`, `C`, `D`. -/
noncomputable def sqKerF (a k C D : Binary32) (lo : Bool) : Binary32 :=
  let w := if lo then a * a else (d32 wOne32 - a) * d32 wHalf32
  let u := if lo then a else ExecFloat.Binary.sqrt w
  let P := ExecFloat.Binary.fma (w * w * (w * w))
    (ExecFloat.Binary.fma w (d32 wA5) (d32 wA4))
    (ExecFloat.Binary.fma (w * w) (ExecFloat.Binary.fma w (d32 wA3) (d32 wA2))
      (ExecFloat.Binary.fma w (d32 wA1) (d32 wA0)))
  ExecFloat.Binary.fma k u C + ExecFloat.Binary.fma (u * (k * w)) P D

/-- The kernel of `atanf` on `a`. -/
noncomputable def atKerF (a k C D : Binary32) (hi : Bool) : Binary32 :=
  let q := if hi then d32 wOne32 / a else a
  let t := ExecFloat.Binary.fma q q (d32 wNS0)
  let t2 := t * t
  let t4 := t2 * t2
  let P := ExecFloat.Binary.fma t (ExecFloat.Binary.fma (t4 * t4)
      (ExecFloat.Binary.fma t (d32 wB10) (d32 wB9))
      (ExecFloat.Binary.fma t4 (ExecFloat.Binary.fma t2 (ExecFloat.Binary.fma t (d32 wB8) (d32 wB7))
          (ExecFloat.Binary.fma t (d32 wB6) (d32 wB5)))
        (ExecFloat.Binary.fma t2 (ExecFloat.Binary.fma t (d32 wB4) (d32 wB3))
          (ExecFloat.Binary.fma t (d32 wB2) (d32 wB1))))) (d32 wB0)
  ExecFloat.Binary.fma k q C + ExecFloat.Binary.fma (q * (k * (q * q))) P D

/-- The value of `ax` and its tests. -/
abbrev aOf (ax : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits ax.toNat
abbrev loOf (ax : BitVec 32) : Bool := decide (ax.toNat < (0x3f000000#32).toNat)
abbrev negOf (ux : BitVec 32) : Bool := decide ((0x7fffffff#32).toNat < ux.toNat)
abbrev hiOf (ax : BitVec 32) : Bool := decide ((0x3f800000#32).toNat < ax.toNat)

noncomputable def asinK (ax : BitVec 32) : Binary32 :=
  sqKerF (aOf ax) (if loOf ax then d32 wOne32 else d32 wMTwo32)
    (if loOf ax then d32 wZero32 else d32 wCK) (if loOf ax then d32 wZero32 else d32 wDK) (loOf ax)

noncomputable def acosK (ax ux : BitVec 32) : Binary32 :=
  sqKerF (aOf ax)
    (if loOf ax then (if negOf ux then d32 wOne32 else d32 wMOne32)
      else (if negOf ux then d32 wMTwo32 else d32 wTwo32))
    (if loOf ax then d32 wPI2h else (if negOf ux then d32 wPIh else d32 wZero32))
    (if loOf ax then d32 wPI2l else (if negOf ux then d32 wPIl else d32 wZero32)) (loOf ax)

noncomputable def atanK (ax : BitVec 32) : Binary32 :=
  atKerF (aOf ax) (if hiOf ax then d32 wMOne32 else d32 wOne32)
    (if hiOf ax then d32 wPI2h else d32 wZero32) (if hiOf ax then d32 wPI2l else d32 wZero32)
    (hiOf ax)

abbrev axOf (x : Binary32) : BitVec 32 := wordOf x &&& 0x7fffffff#32

/-- `asinf`. -/
noncomputable def asinfG (x : Binary32) : Binary32 :=
  if (axOf x).toNat < (0x39800000#32).toNat then x
  else if (axOf x).toNat < (0x3f800001#32).toNat then
    sgnOr (ExecFloat.Binary.abs (asinK (axOf x))) (wordOf x)
  else nan32

/-- `acosf`. -/
noncomputable def acosfG (x : Binary32) : Binary32 :=
  if (axOf x).toNat < (0x32800000#32).toNat then ExecFloat.Binary.ofNatBits wPI2f.toNat
  else if (axOf x).toNat < (0x3f800001#32).toNat then
    ExecFloat.Binary.abs (acosK (axOf x) (wordOf x))
  else nan32

/-- `atanf`. -/
noncomputable def atanfG (x : Binary32) : Binary32 :=
  if (axOf x).toNat < (0x39800000#32).toNat then x
  else if (axOf x).toNat < (0x4b800000#32).toNat then
    sgnOr (ExecFloat.Binary.abs (atanK (axOf x))) (wordOf x)
  else if (axOf x).toNat < (0x7f800001#32).toNat then
    ExecFloat.Binary.ofNatBits ((wPI2f ^^^ (wordOf x &&& 0x80000000#32)).toNat)
  else nan32

/-! ## The programs -/

/-- The tail of `asinf` and `acosf`, on `[D, C, k, lo, a, …]`. -/
def sqTailIR {Γ : List Ty} : Exp (.f32 :: .f32 :: .f32 :: .bool :: .f32 :: Γ) .f32 :=
  -- wl: [wl, D, C, k, lo, a, …]
  .let_ (.mul (v# 4) (v# 4))
  -- wh: [wh, wl, D, C, k, lo, a, …]
  (.let_ (.mul (.sub (.f32 wOne32) (v# 5)) (.f32 wHalf32))
  -- w: [w, wh, wl, D, C, k, lo, a, …]
  (.let_ (.ite (v# 5) (v# 1) (v# 0))
  -- s: [s, w, wh, wl, D, C, k, lo, a, …]
  (.let_ (.sqrt (v# 0))
  -- u: [u, s, w, wh, wl, D, C, k, lo, a, …]
  (.let_ (.ite (v# 7) (v# 8) (v# 0))
  -- w2: [w2, u, s, w, wh, wl, D, C, k, lo, a, …]
  (.let_ (.mul (v# 2) (v# 2))
  -- P: [P, w2, u, s, w, wh, wl, D, C, k, lo, a, …]
  (.let_ (.fma (.mul (v# 0) (v# 0)) (.fma (v# 3) (.f32 wA5) (.f32 wA4))
    (.fma (v# 0) (.fma (v# 3) (.f32 wA3) (.f32 wA2)) (.fma (v# 3) (.f32 wA1) (.f32 wA0))))
  -- d: [d, P, w2, u, s, w, wh, wl, D, C, k, lo, a, …]
  (.let_ (.fma (.mul (v# 2) (.mul (v# 9) (v# 4))) (v# 0) (v# 7))
  -- c: [c, d, …]
  (.let_ (.fma (v# 10) (v# 3) (v# 9))
  (.add (v# 0) (v# 1))))))))))

/-- The kernel of `asinf` on `[ax, ux, x]`. -/
def asinKIR : Exp [.u32, .u32, .f32] .f32 :=
  .let_ (.ofBits (v# 0))
  (.let_ (.ult (v# 1) (.word 0x3f000000#32))
  (.let_ (.ite (v# 0) (.f32 wOne32) (.f32 wMTwo32))
  (.let_ (.ite (v# 1) (.f32 wZero32) (.f32 wCK))
  (.let_ (.ite (v# 2) (.f32 wZero32) (.f32 wDK)) sqTailIR))))

/-- The kernel of `acosf` on `[ax, ux, x]`. -/
def acosKIR : Exp [.u32, .u32, .f32] .f32 :=
  -- a, lo, ng: [ng, lo, a, ax, ux, x]
  .let_ (.ofBits (v# 0))
  (.let_ (.ult (v# 1) (.word 0x3f000000#32))
  (.let_ (.ult (.word 0x7fffffff#32) (v# 3))
  -- the arms, then selects on two variables: [dh, ch, kh, kl, ng, lo, a, …]
  (.let_ (.ite (v# 0) (.f32 wOne32) (.f32 wMOne32))
  (.let_ (.ite (v# 1) (.f32 wMTwo32) (.f32 wTwo32))
  (.let_ (.ite (v# 2) (.f32 wPIh) (.f32 wZero32))
  (.let_ (.ite (v# 3) (.f32 wPIl) (.f32 wZero32))
  -- k, C, D: [D, C, k, dh, ch, kh, kl, ng, lo, a, …]
  (.let_ (.ite (v# 5) (v# 3) (v# 2))
  (.let_ (.ite (v# 6) (.f32 wPI2h) (v# 2))
  (.let_ (.ite (v# 7) (.f32 wPI2l) (v# 2))
  -- [D, C, k, lo, a, …] for the tail
  (.let_ (v# 9)
  (.let_ (v# 9)
  (.let_ (v# 4)
  (.let_ (v# 4)
  (.let_ (v# 4)
    sqTailIR))))))))))))))

/-- The kernel of `atanf` on `[ax, ux, x]`. -/
def atanKIR : Exp [.u32, .u32, .f32] .f32 :=
  -- a: [a, ax, ux, x]
  .let_ (.ofBits (v# 0))
  -- hi: [hi, a, …]
  (.let_ (.ult (.word 0x3f800000#32) (v# 1))
  -- r: [r, hi, a, …]
  (.let_ (.div (.f32 wOne32) (v# 1))
  -- q: [q, r, hi, a, …]
  (.let_ (.ite (v# 1) (v# 0) (v# 2))
  -- k, C, D: [D, C, k, q, r, hi, a, …]
  (.let_ (.ite (v# 2) (.f32 wMOne32) (.f32 wOne32))
  (.let_ (.ite (v# 3) (.f32 wPI2h) (.f32 wZero32))
  (.let_ (.ite (v# 4) (.f32 wPI2l) (.f32 wZero32))
  -- t: [t, D, C, k, q, …]
  (.let_ (.fma (v# 3) (v# 3) (.f32 wNS0))
  -- t2, t4: [t4, t2, t, D, C, k, q, …]
  (.let_ (.mul (v# 0) (v# 0))
  (.let_ (.mul (v# 0) (v# 0))
  -- P: [P, t4, t2, t, D, C, k, q, …]
  (.let_ (.fma (v# 2) (.fma (.mul (v# 0) (v# 0)) (.fma (v# 2) (.f32 wB10) (.f32 wB9))
      (.fma (v# 0)
        (.fma (v# 1) (.fma (v# 2) (.f32 wB8) (.f32 wB7)) (.fma (v# 2) (.f32 wB6) (.f32 wB5)))
        (.fma (v# 1) (.fma (v# 2) (.f32 wB4) (.f32 wB3)) (.fma (v# 2) (.f32 wB2) (.f32 wB1)))))
      (.f32 wB0))
  -- d: [d, P, t4, t2, t, D, C, k, q, …]
  (.let_ (.fma (.mul (v# 7) (.mul (v# 6) (.mul (v# 7) (v# 7)))) (v# 0) (v# 4))
  -- c: [c, d, …]
  (.let_ (.fma (v# 7) (v# 8) (v# 6))
  (.add (v# 0) (v# 1))))))))))))))

/-- The shell of `asinf` around a kernel on `[ax, ux, x]`. -/
def asinfIR (ker : Exp [.u32, .u32, .f32] .f32) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x39800000#32))
    (.flag .underflow (v# 2) (v# 2))
    (.ite (.ult (v# 0) (.word 0x3f800001#32))
      (.ofBits (.xor (.bits (.abs ker)) (.and (v# 1) (.word 0x80000000#32))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))))))

/-- The shell of `acosf`. -/
def acosfIR (ker : Exp [.u32, .u32, .f32] .f32) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x32800000#32))
    (.ofBits (.word wPI2f))
    (.ite (.ult (v# 0) (.word 0x3f800001#32))
      (.abs ker)
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))))))

/-- The shell of `atanf`. -/
def atanfIR (ker : Exp [.u32, .u32, .f32] .f32) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x39800000#32))
    (.flag .underflow (v# 2) (v# 2))
    (.ite (.ult (v# 0) (.word 0x4b800000#32))
      (.ofBits (.xor (.bits (.abs ker)) (.and (v# 1) (.word 0x80000000#32))))
      (.ite (.ult (v# 0) (.word 0x7f800001#32))
        (.ofBits (.xor (.word wPI2f) (.and (v# 1) (.word 0x80000000#32))))
        (.ofBits (.word 0x7fc00000#32))))))

def asinfFn (name : String) : Fn1 := ⟨name, asinfIR asinKIR⟩
def acosfFn (name : String) : Fn1 := ⟨name, acosfIR acosKIR⟩
def atanfFn (name : String) : Fn1 := ⟨name, atanfIR atanKIR⟩

/-! ## The programs are the models -/

theorem asinfFn_run (name : String) (x : Binary32) : (asinfFn name).run x = asinfG x := by
  unfold asinfFn Fn1.run Exp.eval asinfIR asinKIR sqTailIR asinfG asinK sqKerF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem acosfFn_run (name : String) (x : Binary32) : (acosfFn name).run x = acosfG x := by
  unfold acosfFn Fn1.run Exp.eval acosfIR acosKIR sqTailIR acosfG acosK sqKerF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem atanfFn_run (name : String) (x : Binary32) : (atanfFn name).run x = atanfG x := by
  unfold atanfFn Fn1.run Exp.eval atanfIR atanKIR atanfG atanK atKerF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Atan.P1
