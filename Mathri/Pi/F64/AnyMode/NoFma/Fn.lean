/-
The binary64 `sinpi`, `cospi` and `tanpi` of every rounding mode without FMA, as MathriIR programs and their
Lean models, for every `x` but NaN and the infinities: `|x| >= 2^27` is first reduced exactly mod 2
(`piArg`), then the reduction and the kernels of `Mathri.Pi.F64.AnyMode.Fn` run without FMA. The `…NfFn`
end with `Mathri.F64.fixDD`, faithful: the directed modes of every `_pN` (`Mathri.AltMode64`); the `…NfCRFn`
end with `Mathri.F64.zivDDN`, rounded in the mode or NaN: a fast path of `_cr` (`Mathri.AltDir64`). Below
`2^-60`, the `_cr` of `sinpi` and `tanpi` rounds `π·(x·2^560)` as a double-double, and scales back.
The faithful programs skip the kernel for tiny arguments and for even integers from `2^53` on.
Inside the main range they choose the exact points by selects.
-/
module

public import Mathri.Pi.F64.AnyMode.Fn
public import Mathri.Pi.F64.AnyMode.Spec
public import Mathri.F64.QuotNoFmaM
public import Mathri.F64.ModeEnds
public import Mathri.F64.TinyStep
public import Mathri.F64.TruncMul
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 100000

/-! ## The reduction of the huge arguments -/

/-- The word of `|x|` for `x`'s word. -/
def piAx (x : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64

/-- `2^53`. -/
def wPiNfAll : BitVec 64 := 0x4340000000000000#64

/-- How many low bits of `x` are worth less than 2: `1076` minus the exponent. -/
def piArgS (ax : BitVec 64) : BitVec 64 :=
  if ax.toNat < wPiNfAll.toNat then 1076#64 - ax >>> 52 else 0#64

/-- `x` without its bits worth 2 or more. -/
def piArgHi (x : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
    (0xffffffffffffffff#64 <<< ((piArgS (piAx x)).toNat % 64))

/-- `x` mod 2, exactly, from `2^27`. -/
noncomputable def piArg (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wAnPiHi x then x
  else ExecFloat.Binary.sub x (ExecFloat.Binary.ofNatBits (piArgHi x).toNat) m

/-! ## The tiny arguments of the rounded versions -/

/-- `2^560` and `2^-560`. -/
def wPiNfUp : Nat := 0x62f0000000000000

@[inherit_doc wPiNfUp]
def wPiNfDown : Nat := 0x1cf0000000000000

/-- `π·X` as a double-double, for a scaled tiny `X`. -/
noncomputable def piTinyH (m : Mode) (X : Binary64) : Binary64 :=
  ExecFloat.Binary.mul X (ExecFloat.Binary.ofNatBits wAnPIh) m

/-- The low part, with FMA (`f`) or without. -/
noncomputable def piTinyL (m : Mode) (X : Binary64) (f : Bool := false) : Binary64 :=
  maM m f X (ExecFloat.Binary.ofNatBits wAnPIl)
    (peM m f X (ExecFloat.Binary.ofNatBits wAnPIh) (piTinyH m X))

/-- `x·2^560`. -/
noncomputable def piUp (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits wPiNfUp) m

/-- `πx`, or `sin(πx)` or `tan(πx)` which are that close, rounded in the mode or NaN, for a tiny `x`. -/
noncomputable def piTinyR (m : Mode) (w : Nat) (x : Binary64) (f : Bool := false) : Binary64 :=
  ExecFloat.Binary.mul (zivDDN m (ExecFloat.Binary.ofNatBits w) (piTinyH m (piUp m x))
    (piTinyL m (piUp m x) f)) (ExecFloat.Binary.ofNatBits wPiNfDown) m

/-! ## The Lean models -/

/-- Whether `y` is an exact point. -/
abbrev piNfEx (m : Mode) (mask want : BitVec 32) (y : Binary64) : Prop :=
  piExW (piAnyRed m false y).2.1 (piAnyRed m false y).1 mask want = 0#64

/-! ### The exact values

`sinpi` and `cospi` at the multiples of `1/2`, `tanpi` at those of `1/4`, on the reduction's `k`. The
rounding test would not decide `±1`. -/

/-- The sign bit of `1`, from the bit `64 - n` of `k`. -/
def piNfOneW (k : BitVec 32) (n : Nat) : BitVec 64 :=
  0x3ff0000000000000#64 ||| ((k.setWidth 64 <<< n) &&& 0x8000000000000000#64)

/-- `sin(πx)` at `x = k/128` mod 2, a multiple of `1/2`. -/
def piNfSinW (x : Binary64) (k : BitVec 32) : BitVec 64 :=
  if k &&& 64#32 = 0#32 then
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64
  else piNfOneW k 56

/-- `cos(πx)` at a multiple of `1/2`. -/
def piNfCosW (k : BitVec 32) : BitVec 64 :=
  if k &&& 64#32 = 0#32 then piNfOneW k 56 else 0#64

/-- `tan(πx)` at a multiple of `1/4`. -/
def piNfTanW (x : Binary64) (k : BitVec 32) : BitVec 64 :=
  if k &&& 32#32 = 0#32 then piTanW x k else piNfOneW k 57

/-- The word of the quiet NaN. -/
def wPiNfNaN : BitVec 64 := 0x7ff8000000000000#64

/-- `piNfTanW` for the rounded version: NaN at the poles, where the slow path raises the flag. -/
def piNfTanCW (x : Binary64) (k : BitVec 32) : BitVec 64 :=
  if k &&& 32#32 = 0#32 then
    if piTanW x k &&& 0x7fffffffffffffff#64 = 0#64 then piTanW x k else wPiNfNaN
  else piNfOneW k 57

/-- `(q, t)` close to `tan(πy)`. -/
noncomputable def piNfQT (ws : List (BitVec 64)) (m : Mode) (y : Binary64) : Binary64 × Binary64 :=
  qtNf m (piHL ws m false y 0#32).1 (piHL ws m false y 0#32).2 (piHL ws m false y 64#32).1
    (piHL ws m false y 64#32).2

/-- The binary64 number immediately above `π`. -/
def wPiNfAbove : ℕ := 0x400921fb54442d19

/-- For the faithful programs on tiny inputs, round the product toward zero. -/
def piNfSmall (m : Mode) (x : Binary64) : Binary64 :=
  truncMul m (ExecFloat.Binary.ofNatBits wPiNfAbove) x

/-- The faithful `sin(πx)`. -/
noncomputable def sinpiNfF (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if ¬alt64Cond wPiNfAll x then
    ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat
  else if alt64Cond wAnPiTiny x then
    piNfSmall m x
  else if piNfEx m 63#32 0#32 (piArg m x) then
    ExecFloat.Binary.ofNatBits (piNfSinW x (piAnyRed m false (piArg m x)).1).toNat
  else fixDD m (piHL ws m false (piArg m x) 0#32).1 (piHL ws m false (piArg m x) 0#32).2

/-- The faithful `cos(πx)`. -/
noncomputable def cospiNfF (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if ¬alt64Cond wPiNfAll x then
    ExecFloat.Binary.ofNatBits wAnOne
  else if alt64Cond wAnCosTiny x then ExecFloat.Binary.ofNatBits wAnOne
  else if piNfEx m 63#32 0#32 (piArg m x) then
    ExecFloat.Binary.ofNatBits (piNfCosW (piAnyRed m false (piArg m x)).1).toNat
  else fixDD m (piHL ws m false (piArg m x) 64#32).1 (piHL ws m false (piArg m x) 64#32).2

/-- The faithful `tan(πx)`. -/
noncomputable def tanpiNfF (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if ¬alt64Cond wPiNfAll x then
    ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat
  else if alt64Cond wAnPiTiny x then
    piNfSmall m x
  else if piNfEx m 31#32 0#32 (piArg m x) then
    ExecFloat.Binary.ofNatBits (piNfTanW x (piAnyRed m false (piArg m x)).1).toNat
  else fixDD m (piNfQT ws m (piArg m x)).1 (piNfQT ws m (piArg m x)).2

/-- `sin(πx)` rounded in the mode, or NaN. -/
noncomputable def sinpiNfCR (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wAnPiTiny x then piTinyR m wAnE x
  else if piNfEx m 63#32 0#32 (piArg m x) then
    ExecFloat.Binary.ofNatBits (piNfSinW x (piAnyRed m false (piArg m x)).1).toNat
  else zivDDN m (ExecFloat.Binary.ofNatBits wAnE) (piHL ws m false (piArg m x) 0#32).1
    (piHL ws m false (piArg m x) 0#32).2

/-- `0` at `±0`, else `2^-60`: what `cos(πx)` is below `1` by, as rounding sees it. -/
def piNfEps (x : Binary64) : Binary64 :=
  if piAx x = 0#64 then ExecFloat.Binary.ofNatBits 0 else ExecFloat.Binary.ofNatBits wAnEps

/-- `cos(πx)` rounded in the mode, or NaN. -/
noncomputable def cospiNfCR (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wAnCosTiny x then
    ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits wAnOne) (piNfEps x) m
  else if piNfEx m 63#32 0#32 (piArg m x) then
    ExecFloat.Binary.ofNatBits (piNfCosW (piAnyRed m false (piArg m x)).1).toNat
  else zivDDN m (ExecFloat.Binary.ofNatBits wAnE) (piHL ws m false (piArg m x) 64#32).1
    (piHL ws m false (piArg m x) 64#32).2

/-- `tan(πx)` rounded in the mode, or NaN. -/
noncomputable def tanpiNfCR (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wAnPiTiny x then piTinyR m wTanE x
  else if piNfEx m 31#32 0#32 (piArg m x) then
    ExecFloat.Binary.ofNatBits (piNfTanCW x (piAnyRed m false (piArg m x)).1).toNat
  else zivDDN m (ExecFloat.Binary.ofNatBits wTanE) (piNfQT ws m (piArg m x)).1
    (piNfQT ws m (piArg m x)).2

/-! ## The programs -/

/-- `piArg` of the value on `x`. -/
def piArgIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (.expect (.ult (.and (.bits64 x) (.word (0x7fffffffffffffff#64))) (.word wAnPiHi)) true) x
    (.note (.rem "From 2^27, take off the bits of x worth 2 or more: x mod 2, exactly.")
      (.sub64 x (.ofBits64 (.and (.bits64 x) (.shlv (.word (0xffffffffffffffff#64))
        (.ite (.ult (.and (.bits64 x) (.word (0x7fffffffffffffff#64))) (.word wPiNfAll))
          (.isub (.word (1076#64)) (.shr (.and (.bits64 x) (.word (0x7fffffffffffffff#64))) 52))
          (.word (0#64))))))))

theorem piArgIR_evalM {Γ : List Ty} (x : Exp Γ .f64) (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (piArgIR x).evalM m pool ρ = piArg m (x.evalM m pool ρ) := by
  simp only [piArgIR, Exp.evalM]
  unfold piArg piArgHi piArgS piAx alt64Cond
  by_cases h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x.evalM m pool ρ)) &&&
      0x7fffffffffffffff#64).toNat < wAnPiHi.toNat <;>
    by_cases h' : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x.evalM m pool ρ)) &&&
      0x7fffffffffffffff#64).toNat < wPiNfAll.toNat <;>
    simp only [h, h', decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]

/-- `|x|` below the word `b`, on the word `ax`. -/
def piNfLt {Γ : List Ty} (ax : Exp Γ .u64) (b : BitVec 64) : Exp Γ .bool :=
  .expect (.ult ax (.word b)) false

/-- A context `[ax, ux, x]`, then `body` on `[c, v, rh, r0, k, y, t, ax, ux, x]`: the reduction of
`t`, which is `x`, or `1` below `b`. -/
def piNfHead (b : BitVec 64)
    (body : Exp [.f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64) :
    Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
  (.let_ "t" (.ite (piNfLt (v# 0) b) (.f64 wAnOne) (v# 2))
  (.let_ "y" (piArgIR (v# 0))
    (piRedCall false (v# 0) body))))

/-- The context after `piNfHead`. -/
noncomputable def piNfEnv (m : Mode) (b : BitVec 64) (x : Binary64) :
    Env [.f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] :=
  let t := if alt64Cond b x then ExecFloat.Binary.ofNatBits wAnOne else x
  let y := piArg m t
  .cons (piAnyRed m false y).2.2.2.2 (.cons (piAnyRed m false y).2.2.2.1
    (.cons (piAnyRed m false y).2.2.1 (.cons (piAnyRed m false y).2.1 (.cons (piAnyRed m false y).1
      (.cons y (.cons t (.cons (piAx x)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)))))))))

theorem piNfHead_evalM (b : BitVec 64)
    (body : Exp [.f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64) (m : Mode)
    (pool : Nat → Binary32) (x : Binary64) :
    (piNfHead b body).evalM m pool (.cons x .nil) = body.evalM m pool (piNfEnv m b x) := by
  simp only [piNfHead, piNfLt, Exp.evalM, Env.get, piRedCall_evalM, piArgIR_evalM, piNfEnv, piAx,
    alt64Cond, decide_eq_true_eq]

/-- `piNfOneW`. -/
def piNfOneIR {Γ : List Ty} (k : Exp Γ .u32) (n : Nat) : Exp Γ .u64 :=
  .or (.word (0x3ff0000000000000#64)) (.and (.shl (.zext k) n) (.word (0x8000000000000000#64)))

/-- `piNfSinW` as a binary64. -/
def piNfSinIR {Γ : List Ty} (x : Exp Γ .f64) (k : Exp Γ .u32) : Exp Γ .f64 :=
  .note (.rem "Multiples of 1/2: a zero with the sign of x, or +-1.") <|
  .ofBits64 (.ite (.eq (.and k (.word (64#32))) (.word (0#32)))
    (.and (.bits64 x) (.word (0x8000000000000000#64))) (piNfOneIR k 56))

/-- `piNfCosW` as a binary64. -/
def piNfCosIR {Γ : List Ty} (k : Exp Γ .u32) : Exp Γ .f64 :=
  .note (.rem "Multiples of 1/2: +0 or +-1.") <|
  .ofBits64 (.ite (.eq (.and k (.word (64#32))) (.word (0#32))) (piNfOneIR k 56) (.word (0#64)))

/-- `piNfTanW` as a binary64. -/
def piNfTanIR {Γ : List Ty} (x : Exp Γ .f64) (k : Exp Γ .u32) : Exp Γ .f64 :=
  .note (.rem "Multiples of 1/4: a zero or a pole of tanpi, or +-1.") <|
  .ite (.eq (.and k (.word (32#32))) (.word (0#32))) (piTanIR x k) (.ofBits64 (piNfOneIR k 57))

/-- `piNfTanCW` as a binary64. -/
def piNfTanCIR {Γ : List Ty} (x : Exp Γ .f64) (k : Exp Γ .u32) : Exp Γ .f64 :=
  .note (.rem "Multiples of 1/4: +-1, or a zero; NaN (the slow path) at the poles, for their flag.") <|
  .ofBits64 (.ite (.eq (.and k (.word (32#32))) (.word (0#32)))
    (.ite (.eq (.and (.bits64 (piTanIR x k)) (.word (0x7fffffffffffffff#64))) (.word (0#64)))
      (.bits64 (piTanIR x k)) (.word wPiNfNaN))
    (piNfOneIR k 57))

/-- `z` on the row `k + off`, chosen against the exact value `e`; then `last`. -/
def piNfOne (ws : List (BitVec 64)) (off mask want : BitVec 32)
    (z : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64)
    (e : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64)
    (last : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64]
      .f64) : Exp [.f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  anRowCall ws false (.iadd (v# 4) (.word off)) (v# 2) (v# 1) (v# 0)
    (.let_ "z" z
    (.let_ "r" (.ite (piExIR (v# 6) (v# 7) mask want) e (v# 0)) last))

/-- One unsigned comparison keeps both extremes out of the reduction and the table. -/
def piNfRange (b : BitVec 64) (mid ends : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "Tiny inputs and even integers from 2^53 on need no reduction.") <|
  .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word b))
    (.word (wPiNfAll - b))) true) mid ends

/-- One path for small arguments and even integers, passing zero for the latter. -/
def piNfOddEnds : Exp [.f64] .f64 :=
  .note (.rem "Below 2^-60 use pi rounded up and truncate the product. From 2^53 on use signed zero.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .let_ "a" (.ofBits64 (.ite (.ult (v# 0) (.word wAnPiTiny)) (v# 0) (.word 0#64))) <|
  .let_ "r" (mulLowerIR wPiNfAbove) <|
  .ofBits64 (.xor (.bits64 (v# 0)) (.and (v# 3) (.word wSgn64)))

/-- The faithful `sinpi`. -/
def sinpiNfFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  piNfRange wAnPiTiny
    (piNfHead wAnPiTiny (piNfOne ws 0#32 63#32 0#32 fixDDIR (piNfSinIR (v# 12) (v# 7)) (v# 0)))
    piNfOddEnds⟩

/-- The faithful `cospi`. -/
def cospiNfFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  piNfRange wAnCosTiny
    (piNfHead wAnCosTiny (piNfOne ws 64#32 63#32 0#32 fixDDIR (piNfCosIR (v# 7)) (v# 0)))
    (.f64 wAnOne)⟩

/-- The context of the quotient: `[t, q, cl, ch, sl, sh, c, v, rh, r0, k, y, t, ax, ux, x]`. -/
abbrev PiNfQ : List Ty := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .f64, .f64,
  .u64, .u64, .f64]

/-- The two rows and the quotient, on the cosine `1` at the exact points; then `body`. -/
def piNfTwo (ws : List (BitVec 64)) (body : Exp (.f64 :: .f64 :: PiNfQ) .f64) :
    Exp [.f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  anRowCall ws false (v# 4) (v# 2) (v# 1) (v# 0)
    (anRowCall ws false (.iadd (v# 6) (.word (64#32))) (v# 4) (v# 3) (v# 2)
    (.note (.rem "At the exact points the cosine is put to 1: no division by zero.") <|
    .let_ "ch" (.ite (piExIR (v# 7) (v# 8) 63#32 0#32) (.f64 wAnOne) (v# 1))
    (.let_ "cl" (.ite (piExIR (v# 8) (v# 9) 63#32 0#32) (.f64 0) (v# 1))
      (qtNfCall (v# 5) (v# 4) (v# 1) (v# 0) body))))

/-- The faithful `tanpi`. -/
def tanpiNfFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  piNfRange wAnPiTiny
    (piNfHead wAnPiTiny
      (piNfTwo ws
        (.let_ "z" fixDDIR
          (.ite (piExIR (v# 12) (v# 13) 31#32 0#32) (piNfTanIR (v# 18) (v# 13)) (v# 0)))))
    piNfOddEnds⟩

/-- `πx` as a scaled double-double: `body` on `[tl, th, X, …]`, `X = x·2^560` in the tiny lanes and
`0` elsewhere. -/
def piNfTiny {Γ : List Ty} {t : Ty} (c : Exp Γ .bool) (x : Exp Γ .f64)
    (body : Exp (.f64 :: .f64 :: .f64 :: Γ) t) (f : Bool := false) : Exp Γ t :=
  .note (.rem "Below 2^-60, sin(pi*x) and tan(pi*x) round as pi*x: take pi*X for X = x*2^560, and \
      scale the rounded value back.") <|
    .let_ "X" (.mul64 (.ite c x (.f64 0)) (.f64 wPiNfUp))
    (.let_ "th" (.mul64 (v# 0) (.f64 wAnPIh))
    (.let_ "tl" (maIR f (v# 1) (.f64 wAnPIl) (peIR f (v# 1) (.f64 wAnPIh) (v# 0))) body))

/-- The rounded `sinpi` or `tanpi` of a tiny `x`, on the context of `piNfHead`: `πX` rounded with
the error `w`, scaled back. -/
def piNfTinyArm (w : Nat) : Exp [.f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  piNfTiny (piNfLt (v# 7) wAnPiTiny) (v# 9)
    (.let_ "z" (zivDDNIR w) (.mul64 (v# 0) (.f64 wPiNfDown)))

/-- The rounded `sinpi`. -/
def sinpiNfCRFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  piNfHead wAnPiTiny
    (.ite (piNfLt (v# 7) wAnPiTiny) (piNfTinyArm wAnE)
      (anRowCall ws false (.iadd (v# 4) (.word (0#32))) (v# 2) (v# 1) (v# 0)
      (.let_ "z" (zivDDNIR wAnE)
      (.ite (piExIR (v# 6) (v# 7) 63#32 0#32) (piNfSinIR (v# 12) (v# 7)) (v# 0)))))⟩

/-- The rounded `cospi`. -/
def cospiNfCRFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  piNfHead wAnCosTiny
    (piNfOne ws 64#32 63#32 0#32 (zivDDNIR wAnE) (piNfCosIR (v# 7))
      (.ite (piNfLt (v# 11) wAnCosTiny)
        (.note (.rem "cos(pi*x) is just below 1 but at 0: 1 - 2^-60 rounds alike.")
          (.sub64 (.f64 wAnOne) (.ite (.eq (v# 11) (.word (0#64))) (.f64 0) (.f64 wAnEps))))
        (v# 0)))⟩

/-- The rounded `tanpi`. -/
def tanpiNfCRFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  piNfHead wAnPiTiny
    (.ite (piNfLt (v# 7) wAnPiTiny) (piNfTinyArm wTanE)
      (piNfTwo ws
        (.let_ "z" (zivDDNIR wTanE)
        (.ite (piExIR (v# 12) (v# 13) 31#32 0#32) (piNfTanCIR (v# 18) (v# 13)) (v# 0)))))⟩

/-! ## The programs compute the models -/

private theorem pnf_dite (p : Prop) [Decidable p] {α : Type} (a b : α) :
    (if decide p = true then a else b) = if p then a else b := by
  by_cases h : p <;> simp [h]

theorem piNfExIR_evalM {Γ : List Ty} (r0 : Exp Γ .f64) (k : Exp Γ .u32) (mask want : BitVec 32)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (piExIR r0 k mask want).evalM m pool ρ =
      decide (piExW (r0.evalM m pool ρ) (k.evalM m pool ρ) mask want = 0#64) := by
  simp only [piExIR, piExW, Exp.evalM]
  rfl

private theorem piNfTanIR0 {Γ : List Ty} (x : Exp Γ .f64) (k : Exp Γ .u32)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (piTanIR x k).evalM m pool ρ =
      ExecFloat.Binary.ofNatBits (piTanW (x.evalM m pool ρ) (k.evalM m pool ρ)).toNat := by
  simp only [piTanIR, piTanW, Exp.evalM]
  by_cases h : k.evalM m pool ρ &&& 64#32 = 0#32
  · simp only [h, decide_true, ite_true]
  · simp only [h, decide_false, ite_false, Bool.false_eq_true]

theorem piNfSinIR_evalM {Γ : List Ty} (x : Exp Γ .f64) (k : Exp Γ .u32)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (piNfSinIR x k).evalM m pool ρ =
      ExecFloat.Binary.ofNatBits (piNfSinW (x.evalM m pool ρ) (k.evalM m pool ρ)).toNat := by
  simp only [piNfSinIR, piNfOneIR, piNfSinW, piNfOneW, Exp.evalM]
  by_cases h : k.evalM m pool ρ &&& 64#32 = 0#32 <;>
    simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]

theorem piNfCosIR_evalM {Γ : List Ty} (k : Exp Γ .u32)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (piNfCosIR k).evalM m pool ρ =
      ExecFloat.Binary.ofNatBits (piNfCosW (k.evalM m pool ρ)).toNat := by
  simp only [piNfCosIR, piNfOneIR, piNfCosW, piNfOneW, Exp.evalM]
  by_cases h : k.evalM m pool ρ &&& 64#32 = 0#32 <;>
    simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]

private theorem piNfTanIR_evalM {Γ : List Ty} (x : Exp Γ .f64) (k : Exp Γ .u32)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (piNfTanIR x k).evalM m pool ρ =
      ExecFloat.Binary.ofNatBits (piNfTanW (x.evalM m pool ρ) (k.evalM m pool ρ)).toNat := by
  simp only [piNfTanIR, piNfOneIR, piNfTanW, piNfOneW, Exp.evalM, piNfTanIR0]
  by_cases h : k.evalM m pool ρ &&& 32#32 = 0#32 <;>
    simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]

/-- The bits of a zero or pole of `tan`, unchanged by the trip through a binary64. -/
private theorem piNfTan_bits (x : Binary64) (k : BitVec 32) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.ofNatBits (piTanW x k).toNat : Binary64)) = piTanW x k := by
  rw [toNatBits_ofNatBits64 _ (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem piNfTanCIR_evalM {Γ : List Ty} (x : Exp Γ .f64) (k : Exp Γ .u32)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (piNfTanCIR x k).evalM m pool ρ =
      ExecFloat.Binary.ofNatBits (piNfTanCW (x.evalM m pool ρ) (k.evalM m pool ρ)).toNat := by
  simp only [piNfTanCIR, piNfOneIR, piNfTanCW, piNfOneW, Exp.evalM, piNfTanIR0, piNfTan_bits]
  by_cases h : k.evalM m pool ρ &&& 32#32 = 0#32 <;>
    by_cases h' : piTanW (x.evalM m pool ρ) (k.evalM m pool ρ) &&& 0x7fffffffffffffff#64 = 0#64 <;>
    simp only [h, h', decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]

/-- The row and the choice of `piNfOne`. -/
private theorem piNfOne_evalM (ws : List (BitVec 64)) (off mask want : BitVec 32)
    (z : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64)
    (e : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64)
    (last : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64]
      .f64) (m : Mode) (pool : Nat → Binary32) (b : BitVec 64) (x y : Binary64)
    (hy : y = piArg m (if alt64Cond b x then ExecFloat.Binary.ofNatBits wAnOne else x))
    (Z : Binary64 → Binary64 → Binary64) (hz : ∀ ρ, z.evalM m pool ρ =
      Z (ρ.get (.succ .zero)) (ρ.get .zero)) (E : Binary64)
    (he : ∀ zv l h : Binary64,
      e.evalM m pool (.cons zv (.cons l (.cons h (piNfEnv m b x)))) = E) :
    (piNfOne ws off mask want z e last).evalM m pool (piNfEnv m b x) =
      last.evalM m pool (.cons (if piNfEx m mask want y then E
          else Z (piHL ws m false y off).1 (piHL ws m false y off).2)
        (.cons (Z (piHL ws m false y off).1 (piHL ws m false y off).2)
          (.cons (piHL ws m false y off).2 (.cons (piHL ws m false y off).1
            (piNfEnv m b x))))) := by
  have hr : (anRowCall ws false (.iadd (v# 4) (.word off)) (v# 2) (v# 1) (v# 0)
      (.let_ "z" z (.let_ "r" (.ite (piExIR (v# 6) (v# 7) mask want) e (v# 0)) last))).evalM m pool
        (piNfEnv m b x) = (Exp.let_ "z" z (.let_ "r" (.ite (piExIR (v# 6) (v# 7) mask want) e (v# 0))
          last)).evalM m pool (.cons (piHL ws m false y off).2 (.cons (piHL ws m false y off).1
            (piNfEnv m b x))) := by
    rw [anRowCall_evalM, hy]
    rfl
  unfold piNfOne
  rw [hr]
  have hz1 : z.evalM m pool (.cons (piHL ws m false y off).2 (.cons (piHL ws m false y off).1
      (piNfEnv m b x))) = Z (piHL ws m false y off).1 (piHL ws m false y off).2 := by
    rw [hz]; rfl
  have hx : ∀ zv : Binary64, (piExIR (Γ := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .f64,
      .f64, .u64, .u64, .f64]) (v# 6) (v# 7) mask want).evalM m pool
      (.cons zv (.cons (piHL ws m false y off).2 (.cons (piHL ws m false y off).1
        (piNfEnv m b x)))) = decide (piNfEx m mask want y) := by
    intro zv
    rw [piNfExIR_evalM, hy]
    rfl
  simp only [Exp.evalM]
  rw [hz1]
  simp only [hx, he, pnf_dite]
  rfl

theorem piNfLt_evalM {Γ : List Ty} (ax : Exp Γ .u64) (b : BitVec 64)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) (x : Binary64) (h : ax.evalM m pool ρ = piAx x) :
    (piNfLt ax b).evalM m pool ρ = decide (alt64Cond b x) := by
  simp only [piNfLt, Exp.evalM, h]
  rfl

theorem piNfRange_evalM (b : BitVec 64) (hb : b.toNat ≤ wPiNfAll.toNat)
    (mid ends : Exp [.f64] .f64) (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (piNfRange b mid ends).evalM m pool (.cons x .nil) =
      if ¬alt64Cond b x ∧ alt64Cond wPiNfAll x then mid.evalM m pool (.cons x .nil)
      else ends.evalM m pool (.cons x .nil) := by
  have window (u : BitVec 64) : (u - b).toNat < (wPiNfAll - b).toNat ↔
      ¬u.toNat < b.toNat ∧ u.toNat < wPiNfAll.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub]
    have := u.isLt
    have := b.isLt
    have := wPiNfAll.isLt
    omega
  simp only [piNfRange, Exp.evalM, Env.get, decide_eq_true_eq, window, alt64Cond]
  rfl

theorem piNfProduct_zero (m : Mode) :
    bits64 (mulLower m (ExecFloat.Binary.ofNatBits wPiNfAbove) (ExecFloat.Binary.ofNatBits 0)) = 0#64 := by
  cases m <;> decide +kernel

theorem piNfOddEnds_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    piNfOddEnds.evalM m pool (.cons x .nil) =
      if alt64Cond wAnPiTiny x then piNfSmall m x
      else ExecFloat.Binary.ofNatBits
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat := by
  let a := if alt64Cond wAnPiTiny x then absW x else 0#64
  have he : piNfOddEnds.evalM m pool (.cons x .nil) =
      a64Sgn (mulLower m (ExecFloat.Binary.ofNatBits wPiNfAbove) (ExecFloat.Binary.ofNatBits a.toNat)) x := by
    simp only [piNfOddEnds, Exp.evalM, Env.get, decide_eq_true_eq, mulLowerIR_evalM,
      a64Sgn, bits64, a, absW, alt64Cond]
  rw [he]
  unfold piNfSmall truncMul
  dsimp only [a]
  split
  · rw [abs_eq_word, sp64_absW]
  · unfold a64Sgn
    rw [show (0#64).toNat = 0 from rfl, piNfProduct_zero, BitVec.zero_xor]
    rfl

theorem sinpiNfFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (sinpiNfFn ws name).runM m x = sinpiNfF ws m x := by
  unfold sinpiNfFn Fn1D.runM sinpiNfF
  rw [piNfRange_evalM _ (by decide +kernel), piNfOddEnds_evalM]
  by_cases big : ¬alt64Cond wPiNfAll x
  · have h : ¬alt64Cond wAnPiTiny x := fun h =>
      big (lt_trans h (show wAnPiTiny.toNat < wPiNfAll.toNat by decide +kernel))
    simp only [big, h, not_false_eq_true, ite_true, and_false, ite_false]
  have small := not_not.mp big
  by_cases h : alt64Cond wAnPiTiny x
  · simp only [small, h, not_true_eq_false, false_and, ite_false, ite_true]
  rw [ite_eq_left ⟨h, small⟩, ite_eq_right big, ite_eq_right h]
  rw [piNfHead_evalM, piNfOne_evalM ws 0#32 63#32 0#32 _ _ _ m _ wAnPiTiny x
    (piArg m (if alt64Cond wAnPiTiny x then ExecFloat.Binary.ofNatBits wAnOne else x)) rfl
    (fixDD m) (fun ρ => by cases ρ with | cons a ρ => cases ρ with | cons b ρ => exact fixDDIR_evalM ..)
    (ExecFloat.Binary.ofNatBits (piNfSinW x (piAnyRed m false (piArg m (if alt64Cond wAnPiTiny x then ExecFloat.Binary.ofNatBits wAnOne else x))).1).toNat) (fun zv l h => by rw [piNfSinIR_evalM]; rfl)]
  simp only [Exp.evalM, Env.get, h, ↓reduceIte]

theorem cospiNfFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (cospiNfFn ws name).runM m x = cospiNfF ws m x := by
  unfold cospiNfFn Fn1D.runM cospiNfF
  rw [piNfRange_evalM _ (by decide +kernel)]
  by_cases big : ¬alt64Cond wPiNfAll x
  · simp only [big, not_false_eq_true, ite_true, and_false, ite_false, Exp.evalM]
  have small := not_not.mp big
  by_cases h : alt64Cond wAnCosTiny x
  · simp only [small, h, not_true_eq_false, false_and, ite_false, ite_true, Exp.evalM]
  rw [ite_eq_left ⟨h, small⟩, ite_eq_right big, ite_eq_right h]
  rw [piNfHead_evalM, piNfOne_evalM ws 64#32 63#32 0#32 _ _ _ m _ wAnCosTiny x
    (piArg m (if alt64Cond wAnCosTiny x then ExecFloat.Binary.ofNatBits wAnOne else x)) rfl
    (fixDD m) (fun ρ => by cases ρ with | cons a ρ => cases ρ with | cons b ρ => exact fixDDIR_evalM ..)
    (ExecFloat.Binary.ofNatBits (piNfCosW (piAnyRed m false (piArg m (if alt64Cond wAnCosTiny x then ExecFloat.Binary.ofNatBits wAnOne else x))).1).toNat) (fun zv l h => by rw [piNfCosIR_evalM]; rfl)]
  simp only [Exp.evalM, Env.get, h, ↓reduceIte]

theorem cospiNfCRFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (cospiNfCRFn ws name).runM m x = cospiNfCR ws m x := by
  unfold cospiNfCRFn Fn1D.runM cospiNfCR
  rw [piNfHead_evalM, piNfOne_evalM ws 64#32 63#32 0#32 _ _ _ m _ wAnCosTiny x
    (piArg m (if alt64Cond wAnCosTiny x then ExecFloat.Binary.ofNatBits wAnOne else x)) rfl
    (zivDDN m (ExecFloat.Binary.ofNatBits wAnE))
    (fun ρ => by cases ρ with | cons a ρ => cases ρ with | cons b ρ => exact zivDDNIR_evalM ..)
    (ExecFloat.Binary.ofNatBits (piNfCosW (piAnyRed m false (piArg m
      (if alt64Cond wAnCosTiny x then ExecFloat.Binary.ofNatBits wAnOne else x))).1).toNat)
    (fun zv l h => by rw [piNfCosIR_evalM]; rfl)]
  simp only [Exp.evalM]
  rw [piNfLt_evalM _ _ _ _ _ x rfl]
  by_cases h : alt64Cond wAnCosTiny x
  · simp only [h, decide_true, ite_true, piNfEps]
    have e : ∀ a b : Binary64, (if decide (piAx x = 0#64) = true then a else b) =
        if piAx x = 0#64 then a else b := fun a b => by
      by_cases h : piAx x = 0#64 <;> simp [h]
    exact congrArg (fun p => ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits wAnOne) p m) (e _ _)
  simp only [h, decide_false, ite_false, Bool.false_eq_true]
  rfl

/-- The branch on the tiny arguments, on the context of `piNfHead`. -/
private theorem piNfTop_evalM (a b : Exp [.f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64]
    .f64) (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (Exp.ite (piNfLt (v# 7) wAnPiTiny) a b).evalM m pool (piNfEnv m wAnPiTiny x) =
      if alt64Cond wAnPiTiny x then a.evalM m pool (piNfEnv m wAnPiTiny x)
      else b.evalM m pool (piNfEnv m wAnPiTiny x) := by
  simp only [Exp.evalM]
  rw [piNfLt_evalM _ _ _ _ _ x rfl]
  exact pnf_dite _ _ _

private theorem piNfTinyArm_evalM (w : Nat) (m : Mode) (x : Binary64) (h : alt64Cond wAnPiTiny x) :
    (piNfTinyArm w).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (piNfEnv m wAnPiTiny x) =
      piTinyR m w x := by
  have h' : decide ((piAx x).toNat < wAnPiTiny.toNat) = true := decide_eq_true h
  simp only [piNfTinyArm, piNfTiny, Exp.evalM, Env.get, piNfEnv, piNfLt, maIR_evalM, peIR_evalM,
    zivDDNIR_evalM, h', ite_true, piTinyR, piTinyH, piTinyL, piUp]

theorem sinpiNfCRFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (sinpiNfCRFn ws name).runM m x = sinpiNfCR ws m x := by
  unfold sinpiNfCRFn Fn1D.runM sinpiNfCR
  rw [piNfHead_evalM, piNfTop_evalM]
  by_cases h : alt64Cond wAnPiTiny x
  · rw [ite_eq_left h, ite_eq_left h]; exact piNfTinyArm_evalM _ _ _ h
  rw [ite_eq_right h, ite_eq_right h, anRowCall_evalM]
  simp only [Exp.evalM, Env.get, piNfEnv, piNfExIR_evalM, piNfSinIR_evalM, zivDDNIR_evalM,
    ite_eq_right h, pnf_dite, piNfEx, piHL]

/-- What `piNfTwo` does after its rows, on any values of them. -/
private theorem piNfRest_evalM (body : Exp (.f64 :: .f64 :: PiNfQ) .f64) (m : Mode)
    (pool : Nat → Binary32) (l2 h2 l1 h1 c0 v rh r0 : Binary64) (k : BitVec 32)
    (ρ : Env [.f64, .f64, .u64, .u64, .f64]) :
    let E : Env [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] :=
      .cons l2 (.cons h2 (.cons l1 (.cons h1 (.cons c0 (.cons v (.cons rh (.cons r0
        (.cons k ρ))))))))
    let c := if piExW r0 k 63#32 0#32 = 0#64 then ExecFloat.Binary.ofNatBits wAnOne else h2
    let d := if piExW r0 k 63#32 0#32 = 0#64 then ExecFloat.Binary.ofNatBits 0 else l2
    (Exp.let_ "ch" (.ite (piExIR (v# 7) (v# 8) 63#32 0#32) (.f64 wAnOne) (v# 1))
      (.let_ "cl" (.ite (piExIR (v# 8) (v# 9) 63#32 0#32) (.f64 0) (v# 1))
        (qtNfCall (v# 5) (v# 4) (v# 1) (v# 0) body))).evalM m pool E =
      body.evalM m pool (.cons (qtNf m h1 l1 c d).2 (.cons (qtNf m h1 l1 c d).1
        (.cons d (.cons c E)))) := by
  intro E c d
  simp only [E, c, d, Exp.evalM, Env.get, piNfExIR_evalM, qtNfCall_evalM, pnf_dite]

/-- `piNfTwo` on any values of its context. -/
private theorem piNfRows_evalM (ws : List (BitVec 64)) (body : Exp (.f64 :: .f64 :: PiNfQ) .f64)
    (m : Mode) (pool : Nat → Binary32) (c0 v rh r0 : Binary64) (k : BitVec 32)
    (ρ : Env [.f64, .f64, .u64, .u64, .f64]) :
    let E : Env [.f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] :=
      .cons c0 (.cons v (.cons rh (.cons r0 (.cons k ρ))))
    let S := anRow ws m false k rh v c0
    let C := anRow ws m false (k + 64#32) rh v c0
    let c := if piExW r0 k 63#32 0#32 = 0#64 then ExecFloat.Binary.ofNatBits wAnOne else C.1
    let d := if piExW r0 k 63#32 0#32 = 0#64 then ExecFloat.Binary.ofNatBits 0 else C.2
    (piNfTwo ws body).evalM m pool E =
      body.evalM m pool (.cons (qtNf m S.1 S.2 c d).2 (.cons (qtNf m S.1 S.2 c d).1
        (.cons d (.cons c (.cons C.2 (.cons C.1 (.cons S.2 (.cons S.1 E)))))))) := by
  intro E S C c d
  unfold piNfTwo
  rw [anRowCall_evalM]
  have e1 : (v# 4 : Exp [.f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .u32).evalM m
      pool E = k := rfl
  have e2 : (v# 2 : Exp [.f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64).evalM m
      pool E = rh := rfl
  have e3 : (v# 1 : Exp [.f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64).evalM m
      pool E = v := rfl
  have e4 : (v# 0 : Exp [.f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64).evalM m
      pool E = c0 := rfl
  rw [e1, e2, e3, e4, anRowCall_evalM]
  exact piNfRest_evalM body m pool C.2 C.1 S.2 S.1 c0 v rh r0 k ρ

/-- The two rows, the protected cosine and the quotient of `piNfTwo`. -/
private theorem piNfTwo_evalM (ws : List (BitVec 64)) (body : Exp (.f64 :: .f64 :: PiNfQ) .f64)
    (m : Mode) (pool : Nat → Binary32) (b : BitVec 64) (x y c d : Binary64)
    (hy : y = piArg m (if alt64Cond b x then ExecFloat.Binary.ofNatBits wAnOne else x))
    (hc : c = if piNfEx m 63#32 0#32 y then ExecFloat.Binary.ofNatBits wAnOne
      else (piHL ws m false y 64#32).1)
    (hd : d = if piNfEx m 63#32 0#32 y then ExecFloat.Binary.ofNatBits 0
      else (piHL ws m false y 64#32).2) :
    (piNfTwo ws body).evalM m pool (piNfEnv m b x) = body.evalM m pool
      (.cons (qtNf m (piHL ws m false y 0#32).1 (piHL ws m false y 0#32).2 c d).2
        (.cons (qtNf m (piHL ws m false y 0#32).1 (piHL ws m false y 0#32).2 c d).1
        (.cons d (.cons c (.cons (piHL ws m false y 64#32).2 (.cons (piHL ws m false y 64#32).1
        (.cons (piHL ws m false y 0#32).2 (.cons (piHL ws m false y 0#32).1
        (piNfEnv m b x))))))))) := by
  unfold piNfEx at hc hd
  unfold piHL at *
  dsimp only [piNfEnv]
  simp only [← hy]
  generalize piAnyRed m false y = R at hc hd ⊢
  obtain ⟨k, r0, rh, v, c0⟩ := R
  dsimp only at hc hd ⊢
  simp only [BitVec.add_zero] at hc hd ⊢
  subst hc hd
  exact piNfRows_evalM ws body m pool _ _ _ _ _ _

private theorem piNfEx_half {m : Mode} {y : Binary64}
    (h : ¬ piExW (piAnyRed m false y).2.1 (piAnyRed m false y).1 31#32 0#32 = 0#64) :
    ¬ piExW (piAnyRed m false y).2.1 (piAnyRed m false y).1 63#32 0#32 = 0#64 := by
  refine fun e => h ?_
  unfold piExW at e ⊢
  rw [BitVec.or_eq_zero_iff] at e ⊢
  refine ⟨e.1, ?_⟩
  have e2 := congrArg BitVec.toNat e.2
  rw [BitVec.xor_zero, BitVec.toNat_setWidth, BitVec.toNat_and] at e2
  change (_ &&& (2 ^ 6 - 1)) % 2 ^ 64 = 0 at e2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.xor_zero, BitVec.toNat_setWidth, BitVec.toNat_and]
  change (_ &&& (2 ^ 5 - 1)) % 2 ^ 64 = 0
  rw [Nat.and_two_pow_sub_one_eq_mod] at e2 ⊢
  omega

theorem tanpiNfFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tanpiNfFn ws name).runM m x = tanpiNfF ws m x := by
  unfold tanpiNfFn Fn1D.runM tanpiNfF
  rw [piNfRange_evalM _ (by decide +kernel), piNfOddEnds_evalM]
  by_cases big : ¬alt64Cond wPiNfAll x
  · have h : ¬alt64Cond wAnPiTiny x := fun h =>
      big (lt_trans h (show wAnPiTiny.toNat < wPiNfAll.toNat by decide +kernel))
    simp only [big, h, not_false_eq_true, ite_true, and_false, ite_false]
  have small := not_not.mp big
  by_cases h : alt64Cond wAnPiTiny x
  · simp only [small, h, not_true_eq_false, false_and, ite_false, ite_true]
  rw [ite_eq_left ⟨h, small⟩, ite_eq_right big, ite_eq_right h]
  rw [piNfHead_evalM, piNfTwo_evalM ws _ m _ wAnPiTiny x
    (piArg m (if alt64Cond wAnPiTiny x then ExecFloat.Binary.ofNatBits wAnOne else x)) _ _ rfl
    rfl rfl]
  simp only [Exp.evalM, Env.get, piNfEnv, piNfExIR_evalM, piNfTanIR_evalM, fixDDIR_evalM,
    pnf_dite, h, ↓reduceIte, piNfEx, piNfQT]
  by_cases h31 : piExW (piAnyRed m false (piArg m x)).2.1 (piAnyRed m false (piArg m x)).1
      31#32 0#32 = 0#64
  · simp only [ite_eq_left h31]
  · simp only [ite_eq_right h31, ite_eq_right (piNfEx_half h31)]

theorem tanpiNfCRFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tanpiNfCRFn ws name).runM m x = tanpiNfCR ws m x := by
  unfold tanpiNfCRFn Fn1D.runM tanpiNfCR
  rw [piNfHead_evalM, piNfTop_evalM]
  by_cases h : alt64Cond wAnPiTiny x
  · rw [ite_eq_left h, ite_eq_left h]; exact piNfTinyArm_evalM _ _ _ h
  rw [ite_eq_right h, ite_eq_right h, piNfTwo_evalM ws _ m _ wAnPiTiny x
    (piArg m (if alt64Cond wAnPiTiny x then ExecFloat.Binary.ofNatBits wAnOne else x)) _ _ rfl
    rfl rfl]
  simp only [Exp.evalM, Env.get, piNfEnv, piNfExIR_evalM, piNfTanCIR_evalM, zivDDNIR_evalM,
    ite_eq_right h, pnf_dite, piNfEx, piNfQT]
  by_cases h31 : piExW (piAnyRed m false (piArg m x)).2.1 (piAnyRed m false (piArg m x)).1
      31#32 0#32 = 0#64
  · simp only [ite_eq_left h31]
  · simp only [ite_eq_right h31, ite_eq_right (piNfEx_half h31)]

end Mathri.Pi
