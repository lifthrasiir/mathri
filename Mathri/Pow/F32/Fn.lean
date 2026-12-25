/-
The binary32 powers `powf`, `pownf` and `powrf` as MathriIR programs, and their Lean models.

All three share one core (`pwMag`) on the word `ax` of `|x|` (finite, nonzero) and the exponent as
a binary64 `yd` (`y` converted, or `n` rounded to binary64):

    L  = log2|x|                      the binary64 kernel of `log2f` (`Mathri.Log2.l2KerF`)
    t  = yd·L                         binary64
    t < -151                          → +0 (|x|^y < 2^-150, rounds to +0)
    t ≥ 128                           → +∞ (|x|^y beyond the overflow threshold)
    otherwise                         → the tail on E ≈ 2^t, from the core of `exp2f`:
                                        s = t + SH, r = t - (s - SH), E = core(s, r)

The tail turns `E` into the magnitude word of the result: `RN32(E)` for the faithful programs.
Each shell handles the special inputs of Annex F, decides the sign, and calls the core on
`(ax, yd)`:

    powf:   y = ±0 or x = +1 → 1; a NaN → NaN; x = ±0, x = ±∞, y = ±∞ by Annex F;
            x < 0 and y not an integer → NaN; else core(ax, y), negated for x < 0 and y odd
    pownf:  n = 0 → 1; NaN → NaN; x = ±0, x = ±∞ by Annex F; else core(ax, (double)n),
            negated for x < 0 and n odd
    powrf:  a NaN → NaN; x < 0 (not -0) → NaN; x = ±0, x = +∞, y = ±0, x = +1, y = ±∞ by
            Annex F; else core(ax, y)

Whether `y` is an integer, and an odd one, is read off its word (`yIntW`, `yOddW`): with `be` the
biased exponent and `s = (150 - be) mod 32`, `y` is an integer when `be ≥ 150`, or `be ≥ 127` and
its low `s` bits are zero; odd when moreover `be ≤ 150` and bit `s` is set.
-/
module

public import Mathri.Log2.F32.Fn
public import Mathri.Exp2.F32.Fn
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf)
open Mathri.Log2 (L2Words L2Ctx l2KerF l2KerIR l2KerG l2KerIRG)
open Mathri.Exp2 (E2Words e2CoreF e2CoreIR wSH wBias e2TabF e2ScaleF)

/-- The binary32 value of a word. -/
abbrev ofW32 (w : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits w.toNat

/-- `-151` and `128` in binary64. -/
def wM151 : Nat := 0xc062e00000000000
def w128 : Nat := 0x4060000000000000

/-! ## Integer exponents, from the word -/

/-- `s = (150 - be) mod 32` for the biased exponent `be` of the word `ay`. -/
def yShift (ay : BitVec 32) : BitVec 32 := (150#32 - (ay >>> 23)) &&& 31#32

/-- The low `s` bits of `ay` are zero. -/
def yFracZero (ay : BitVec 32) : Bool :=
  decide ((ay &&& ((1#32 <<< ((yShift ay).toNat % 32)) - 1#32)) = 0#32)

/-- `y` (finite, nonzero, magnitude word `ay`) is an integer. -/
def yIntW (ay : BitVec 32) : Bool :=
  if decide ((149#32).toNat < (ay >>> 23).toNat) then true
  else if decide ((126#32).toNat < (ay >>> 23).toNat) then yFracZero ay
  else false

/-- `y` (finite, nonzero, magnitude word `ay`) is not an integer. -/
def yNotIntW (ay : BitVec 32) : Bool :=
  if decide ((ay >>> 23).toNat < (150#32).toNat) then
    (if decide ((126#32).toNat < (ay >>> 23).toNat) then
      decide ((0#32).toNat < (ay &&& ((1#32 <<< ((yShift ay).toNat % 32)) - 1#32)).toNat)
    else true)
  else false

theorem yNotIntW_eq (ay : BitVec 32) : yNotIntW ay = if yIntW ay then false else true := by
  unfold yNotIntW yIntW yFracZero
  generalize ay &&& ((1#32 <<< ((yShift ay).toNat % 32)) - 1#32) = m
  generalize (ay >>> 23).toNat = e
  have hz : decide ((0#32).toNat < m.toNat) = !decide (m = 0#32) := by
    rw [Bool.eq_iff_iff]
    simp [BitVec.toNat_eq, Nat.pos_iff_ne_zero]
  rw [hz]
  simp only [BitVec.toNat_ofNat]
  by_cases h1 : e < 150 <;> by_cases h2 : 126 < e <;> by_cases h3 : 149 < e <;>
    simp [h1, h2, h3] <;> omega

/-- `y` (finite, nonzero, magnitude word `ay`) is an odd integer. -/
def yOddW (ay : BitVec 32) : Bool :=
  if decide ((ay >>> 23).toNat < (151#32).toNat) then
    (if decide ((126#32).toNat < (ay >>> 23).toNat) then
      (if yFracZero ay then decide (((ay >>> ((yShift ay).toNat % 32)) &&& 1#32) = 1#32) else yFracZero ay)
    else decide ((126#32).toNat < (ay >>> 23).toNat))
  else decide ((ay >>> 23).toNat < (151#32).toNat)

/-! ## Estrin polynomials for `powf` (no FMA) -/

/-- Estrin degree-7 polynomial for `log2(1 + w)` on `L2Words`:
`w·(C1 + w·((C2 + w·C3) + w²·((C4 + w·C5) + w²·(C6 + w·C7))))`. -/
def pwLogPoly (W : L2Words) (w : Binary64) : Binary64 :=
  let w2 := w * w
  let p23 := f64w W.wC2 + w * f64w W.wC3
  let p45 := f64w W.wC4 + w * f64w W.wC5
  let p67 := f64w W.wC6 + w * f64w W.wC7
  w * (f64w W.wC1 + w * (p23 + w2 * (p45 + w2 * p67)))

/-- The Estrin tail of the logarithm: `pwLogPoly W w + ll`. -/
def pwLogTail (W : L2Words) (w ll : Binary64) : Binary64 := pwLogPoly W w + ll

/-- The Estrin logarithm kernel on `L2Words`. -/
abbrev pwLog (W : L2Words) : Binary32 → Binary64 := l2KerG W (pwLogTail W)

/-- The Estrin tail as a program with `w` on top of `L2Ctx`. -/
def pwLogTailIR (W : L2Words) (ll : Exp L2Ctx .f64) : Exp L2Ctx .f64 :=
  .note (.rem "log2|x| = w*(C1 + w*p(w)) + ll, p by Estrin's scheme; ll is the table part.") <|
  .add64
    (.let_ "w2" (.mul64 (v# 0) (v# 0))
      (.mul64 (v# 1)
        (.add64 (.f64 W.wC1)
          (.mul64 (v# 1)
            (.add64 (.add64 (.f64 W.wC2) (.mul64 (v# 1) (.f64 W.wC3)))
              (.mul64 (v# 0)
                (.add64 (.add64 (.f64 W.wC4) (.mul64 (v# 1) (.f64 W.wC5)))
                  (.mul64 (v# 0) (.add64 (.f64 W.wC6) (.mul64 (v# 1) (.f64 W.wC7)))))))))))
    ll

/-- The Estrin logarithm program on `[ux, x]`. -/
abbrev pwLogIR (W : L2Words) : Exp [.u32, .f32] .f64 := l2KerIRG W (pwLogTailIR W)

/-- Estrin degree-5 polynomial for `2^r - 1` on `E2Words`:
`r·C1 + r²·((C2 + r·C3) + r²·(C4 + r·C5))`. -/
def pwE2Poly (W : E2Words) (r : Binary64) : Binary64 :=
  let r2 := r * r
  let q23 := f64w W.wC2 + r * f64w W.wC3
  let q45 := f64w W.wC4 + r * f64w W.wC5
  r * f64w W.wC1 + r2 * (q23 + r2 * q45)

/-- The Estrin exponential core: `te + te·pwE2Poly W r`. -/
def pwE2Core (W : E2Words) (sb : BitVec 64) (r : Binary64) : Binary64 :=
  let te := e2TabF W sb * e2ScaleF sb
  te + te * pwE2Poly W r

/-- The Estrin exponential core as a program on `[sb, r, …]`. -/
def pwE2CoreIR (W : E2Words) {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) .f64 :=
  -- te: [te, sb, r, …]
  .note (.rem "2^t = te*(1 + P(r)): te = table value of 2^(j/N) times 2^k from the word sb,") <|
  .note (.rem "P(r) about 2^r - 1 by Estrin's scheme.") <|
  .let_ "te" (.mul64 (.ofBits64 (.table "" W.T (.trunc (v# 0))))
      (.ofBits64 (.iadd (.shl (.shr (v# 0) 6) 52) (.word wBias))))
  -- r2: [r2, te, sb, r, …]
  (.let_ "r2" (.mul64 (v# 2) (v# 2))
    (.add64 (v# 1) (.mul64 (v# 1)
      (.add64 (.mul64 (v# 3) (.f64 W.wC1))
        (.mul64 (v# 0)
          (.add64 (.add64 (.f64 W.wC2) (.mul64 (v# 3) (.f64 W.wC3)))
            (.mul64 (v# 0) (.add64 (.f64 W.wC4) (.mul64 (v# 3) (.f64 W.wC5))))))))))

theorem pwE2CoreIR_eval (W : E2Words) (pool : Nat → Binary32) {Γ : List Ty} (sb : BitVec 64)
    (r : Binary64) (ρ : Env Γ) :
    (pwE2CoreIR W (Γ := Γ)).evalP pool (.cons sb (.cons r ρ)) = pwE2Core W sb r := by
  simp only [pwE2CoreIR, Exp.evalP, Env.get, pwE2Core, pwE2Poly]
  rfl

/-! ## The core -/

/-- `t = yd·log2|x|`, with the logarithm `lg`. -/
def pwT (lg : Binary32 → Binary64) (ax : BitVec 32) (yd : Binary64) : Binary64 := yd * lg (ofW32 ax)

/-- `E ≈ 2^t`, by the Estrin core of `exp2f`. -/
def pwE (E : E2Words) (t : Binary64) : Binary64 :=
  let s := t + f64w wSH
  pwE2Core E (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) (t - (s - f64w wSH))

/-- The magnitude word of `|x|^y`, with the tail `tl E yd ax`. -/
def pwMag (lg : Binary32 → Binary64) (E : E2Words)
    (tl : Binary64 → Binary64 → BitVec 32 → BitVec 32) (ax : BitVec 32) (yd : Binary64) :
    BitVec 32 :=
  let t := pwT lg ax yd
  if decide (t < f64w wM151) then 0#32
  else if decide (t < f64w w128) then tl (pwE E t) yd ax
  else 0x7f800000#32

/-- The faithful tail: `E` rounded to binary32. -/
def pwTailP0 (e _yd : Binary64) (_ax : BitVec 32) : BitVec 32 := wordOf (rndF e)

/-! ## The shells -/

/-- `powf(x, y)` around the core `mag ax yd`. -/
def powfG (mag : BitVec 32 → Binary64 → BitVec 32) (x y : Binary32) : Binary32 :=
  let ux := wordOf x
  let uy := wordOf y
  let ax := ux &&& 0x7fffffff#32
  let ay := uy &&& 0x7fffffff#32
  if decide (ay.toNat < (1#32).toNat) then ofW32 0x3f800000#32
  else if decide (ux = 0x3f800000#32) then ofW32 0x3f800000#32
  else if decide ((0x7f800000#32).toNat < ax.toNat) then ofW32 0x7fc00000#32
  else if decide ((0x7f800000#32).toNat < ay.toNat) then ofW32 0x7fc00000#32
  else
    let yneg := decide ((0x7fffffff#32).toNat < uy.toNat)
    let xneg := decide ((0x7fffffff#32).toNat < ux.toNat)
    let fy := decide (ay.toNat < (0x7f800000#32).toNat)
    -- `y` finite and an odd integer
    let yo := if fy then yOddW ay else fy
    if decide (ax.toNat < (1#32).toNat) then
      (if yneg then (if yo then ofW32 ((ux &&& 0x80000000#32) ||| 0x7f800000#32) else ofW32 0x7f800000#32)
        else (if yo then x else ofW32 0#32))
    else if decide (ax = 0x7f800000#32) then
      (if (if xneg then yo else xneg) then (if yneg then ofW32 0x80000000#32 else ofW32 0xff800000#32)
        else (if yneg then ofW32 0#32 else ofW32 0x7f800000#32))
    else if fy then
      (if (if xneg then yNotIntW ay else xneg) then
        ofW32 0x7fc00000#32
        else ofW32 (mag ax (extF y) ||| (if (if xneg then yo else xneg) then 0x80000000#32 else 0#32)))
    else if decide (ax = 0x3f800000#32) then ofW32 0x3f800000#32
    else if decide ((if decide (ax.toNat < (0x3f800000#32).toNat) then 1#32 else 0#32) =
        (if yneg then 1#32 else 0#32)) then ofW32 0x7f800000#32
    else ofW32 0#32

/-- `pownf(x, n)` around the core `mag ax yd`. -/
def pownfG (mag : BitVec 32 → Binary64 → BitVec 32) (x : Binary32) (n : BitVec 64) : Binary32 :=
  let ux := wordOf x
  let ax := ux &&& 0x7fffffff#32
  if decide (n = 0#64) then ofW32 0x3f800000#32
  else if decide ((0x7f800000#32).toNat < ax.toNat) then ofW32 0x7fc00000#32
  else
    let nneg := decide ((0x7fffffffffffffff#64).toNat < n.toNat)
    let odd := decide ((n &&& 1#64) = 1#64)
    let sx := ux &&& 0x80000000#32
    if decide (ax.toNat < (1#32).toNat) then
      (if nneg then (if odd then ofW32 (sx ||| 0x7f800000#32) else ofW32 0x7f800000#32)
        else (if odd then x else ofW32 0#32))
    else if decide (ax = 0x7f800000#32) then
      (if nneg then (if odd then ofW32 sx else ofW32 0#32)
        else (if odd then x else ofW32 0x7f800000#32))
    else ofW32 (mag ax (cvt64F n) ||| (if odd then sx else 0#32))

/-- `powrf(x, y)` around the core `mag ax yd`. -/
def powrfG (mag : BitVec 32 → Binary64 → BitVec 32) (x y : Binary32) : Binary32 :=
  let ux := wordOf x
  let uy := wordOf y
  let ax := ux &&& 0x7fffffff#32
  let ay := uy &&& 0x7fffffff#32
  if decide ((0x7f800000#32).toNat < ax.toNat) then ofW32 0x7fc00000#32
  else if decide ((0x7f800000#32).toNat < ay.toNat) then ofW32 0x7fc00000#32
  else if decide ((0x80000000#32).toNat < ux.toNat) then ofW32 0x7fc00000#32
  else
    let yneg := decide ((0x7fffffff#32).toNat < uy.toNat)
    let yz := decide (ay.toNat < (1#32).toNat)
    if decide (ax.toNat < (1#32).toNat) then
      (if yz then ofW32 0x7fc00000#32 else if yneg then ofW32 0x7f800000#32 else ofW32 0#32)
    else if decide (ax = 0x7f800000#32) then
      (if yz then ofW32 0x7fc00000#32 else if yneg then ofW32 0#32 else ofW32 0x7f800000#32)
    else if yz then ofW32 0x3f800000#32
    else if decide (ay.toNat < (0x7f800000#32).toNat) then
      (if decide (ax = 0x3f800000#32) then ofW32 0x3f800000#32 else ofW32 (mag ax (extF y)))
    else if decide (ax = 0x3f800000#32) then ofW32 0x7fc00000#32
    else if decide ((if decide (ax.toNat < (0x3f800000#32).toNat) then 1#32 else 0#32) =
        (if yneg then 1#32 else 0#32)) then ofW32 0x7f800000#32
    else ofW32 0#32

/-! ## The programs -/

/-- The context of a tail: `[E, yd, ax, …]`. -/
abbrev PwTailCtx (Γ : List Ty) : List Ty := .f64 :: .f64 :: .u32 :: Γ

/-- The faithful tail. -/
def pwTailP0IR {Γ : List Ty} : Exp (PwTailCtx Γ) .u32 := .bits (.rnd (v# 0))

/-- `yFracZero`, `yIntW` and `yOddW` on `ay` (`v# 0`): the context `[s, be, ay, …]` after two
lets. -/
def yFracZeroIR {Γ : List Ty} : Exp (.u32 :: .u32 :: .u32 :: Γ) .bool :=
  .eq (.and (v# 2) (.isub (.shlv (.word 1#32) (v# 0)) (.word 1#32))) (.word 0#32)

def yIntIR {Γ : List Ty} (ay : Exp Γ .u32) : Exp Γ .bool :=
  .note (.rem "Is y (finite, nonzero, magnitude ay) an integer? be: biased exponent; it is") <|
  .note (.rem "an integer if be >= 150, or be >= 127 and its low s = 150 - be bits are zero.") <|
  .let_ "ay" ay (.let_ "be" (.shr (v# 0) 23)
    (.let_ "s" (.and (.isub (.word 150#32) (v# 0)) (.word 31#32))
    (.ite (.ult (.word 149#32) (v# 1)) (.bconst true)
      (.ite (.ult (.word 126#32) (v# 1)) yFracZeroIR (.bconst false)))))

/-- `!yIntW ay`. -/
def yNotIntIR {Γ : List Ty} (ay : Exp Γ .u32) : Exp Γ .bool :=
  .note (.rem "Is y (finite, nonzero, magnitude bits ay) not an integer?") <|
  .let_ "ay" ay (.let_ "be" (.shr (v# 0) 23)
    (.let_ "s" (.and (.isub (.word 150#32) (v# 0)) (.word 31#32))
    (.ite (.ult (v# 1) (.word 150#32))
      (.ite (.ult (.word 126#32) (v# 1))
        (.ult (.word 0#32) (.and (v# 2) (.isub (.shlv (.word 1#32) (v# 0)) (.word 1#32))))
        (.bconst true))
      (.bconst false))))

def yOddIR {Γ : List Ty} (ay : Exp Γ .u32) : Exp Γ .bool :=
  .note (.rem "Is y (finite, nonzero) an odd integer? As for integers, then bit s of ay") <|
  .note (.rem "(s = 150 - be) is the units bit; be > 150 is always even.") <|
  .let_ "ay" ay (.let_ "be" (.shr (v# 0) 23)
    (.let_ "s" (.and (.isub (.word 150#32) (v# 0)) (.word 31#32))
    (.ite (.ult (v# 1) (.word 151#32))
      (.ite (.ult (.word 126#32) (v# 1))
        (.ite yFracZeroIR (.eq (.and (.shrv (v# 2) (v# 0)) (.word 1#32)) (.word 1#32)) yFracZeroIR)
        (.ult (.word 126#32) (v# 1)))
      (.ult (v# 1) (.word 151#32)))))

/-- The core, as the body of a function of `(ax, yd)` (context `[yd, ax]`), with the tail `tl`. -/
def pwMagIR (lg : Exp [.u32, .f32] .f64) (E : E2Words)
    (tl : ∀ {Γ' : List Ty}, Exp (PwTailCtx Γ') .u32) : Exp [.f64, .u32] .u32 :=
  -- L: [yd, ax]
  .note (.rem "Magnitude of |x|^y, as binary32 bits: 2^(yd*log2|x|) with its special ranges.") <|
  .let_ "L" (.call (ps := [.f32, .u32]) (params := ["x", "ux"]) "powf_log2" .hot lg
    (.tcons (.ofBits (v# 1)) (.tcons (v# 1) .tnil)))
  -- t: [L, yd, ax]
  (.note (.rem "t = yd*log2|x|, the binary exponent of the result.") <|
  .let_ "t" (.mul64 (v# 1) (v# 0))
  -- [t, L, yd, ax]
  (.note (.rem "t < -151: |x|^y < 2^-150 rounds to zero.") <|
  .ite (.lt64 (v# 0) (.f64 wM151)) (.flag .underflow (.f32 1) (.word 0#32))
    (.ite (.lt64 (v# 0) (.f64 w128))
      -- s: [t, L, yd, ax]; r: [s, t, …]; sb: [r, s, t, …]
      (.note (.rem "s = t + SH rounds t for the exp2 core; r = t - (s - SH) is what remains.") <|
      .let_ "s" (.add64 (v# 0) (.f64 wSH))
      (.let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH)))
      (.let_ "sb" (.bits64 (v# 1))
      -- E: [sb, r, s, t, L, yd, ax]
      (.note (.rem "E = 2^t by the exp2f core; the tail turns it into the result.") <|
      .let_ "E" (pwE2CoreIR E)
      -- [E, sb, r, s, t, L, yd, ax] → [ax, …] → [yd, ax, …] → [E, yd, ax, …]
      (.let_ "" (v# 7) (.let_ "" (v# 7) (.let_ "" (v# 2) tl)))))))
      (.note (.rem "t >= 128: overflow to infinity.") <|
      .flag .overflow (.f32 0x7f000000) (.word 0x7f800000#32)))))

/-- The call of the core on `(ax, yd)`, as the C function `name` (one per tail). -/
def pwCallIR (name : String) (lg : Exp [.u32, .f32] .f64) (E : E2Words)
    (tl : ∀ {Γ' : List Ty}, Exp (PwTailCtx Γ') .u32) {Γ : List Ty} (ax : Exp Γ .u32)
    (yd : Exp Γ .f64) : Exp Γ .u32 :=
  .call (ps := [.u32, .f64]) (params := ["ax", "yd"]) name .hot (pwMagIR lg E tl)
    (.tcons ax (.tcons yd .tnil))

/-- `powf`, in the context `[y, x]` of `Mathri.IR.Fn2` (`x` is the first argument), with the core
`mag` in a context `[ux, uy, ax, ay, y, x]` taking `(ax, yd)` as `v# 2`, `yd`. -/
def powfIR (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32) : Exp [.f32, .f32] .f32 :=
  -- ux: [y, x]; uy: [ux, y, x]; ax: [uy, ux, y, x]; ay: [ax, uy, ux, y, x]
  .note (.rem "powf: the special cases of C23 Annex F on the bits, then |x|^y with the sign.") <|
  .let_ "ux" (.bits (v# 1))
  (.let_ "uy" (.bits (v# 1))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffff#32))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffff#32))
  -- [ay, ax, uy, ux, y, x]
  (.note (.rem "y = +-0 or x = +1 give 1, even for a NaN; then NaN arguments give NaN.") <|
  .ite (.ult (v# 0) (.word 1#32)) (.ofBits (.word 0x3f800000#32))
  (.ite (.eq (v# 3) (.word 0x3f800000#32)) (.ofBits (.word 0x3f800000#32))
  (.ite (.ult (.word 0x7f800000#32) (v# 1)) (.ofBits (.word 0x7fc00000#32))
  (.ite (.ult (.word 0x7f800000#32) (v# 0)) (.ofBits (.word 0x7fc00000#32))
  -- yneg: [ay, ax, uy, ux, y, x]
  (.note (.rem "\nSigns of y and x, y finite, and y an odd integer (that keeps the sign of x).") <|
  .let_ "yneg" (.ult (.word 0x7fffffff#32) (v# 2))
  -- xneg: [yneg, ay, ax, uy, ux, y, x]
  (.let_ "xneg" (.ult (.word 0x7fffffff#32) (v# 4))
  -- fy: [xneg, yneg, ay, ax, uy, ux, y, x]
  (.let_ "fy" (.ult (v# 2) (.word 0x7f800000#32))
  -- yo: [fy, xneg, yneg, ay, ax, uy, ux, y, x]
  (.let_ "yo" (.ite (v# 0) (yOddIR (v# 3)) (v# 0))
  -- [yo, fy, xneg, yneg, ay, ax, uy, ux, y, x]
  (.note (.rem "x = +-0: infinity for y < 0, else zero; signed like x if y is an odd integer.") <|
  .ite (.ult (v# 5) (.word 1#32))
    -- divide-by-zero for finite `y` only: `pow(±0, -∞) = +∞` raises nothing
    (.ite (v# 3)
      (.ite (v# 0)
        (.flag .divByZero (v# 9) (.ofBits (.or (.and (v# 7) (.word 0x80000000#32)) (.word 0x7f800000#32))))
        (.ite (v# 1) (.flag .divByZero (v# 9) (.ofBits (.word 0x7f800000#32)))
          (.ofBits (.word 0x7f800000#32))))
      (.ite (v# 0) (v# 9) (.ofBits (.word 0#32))))
  (.note (.rem "x = +-infinity: zero or infinity by the sign of y; negative for x < 0, y odd.") <|
  .ite (.eq (v# 5) (.word 0x7f800000#32))
    (.ite (.ite (v# 2) (v# 0) (v# 2))
      (.ite (v# 3) (.ofBits (.word 0x80000000#32)) (.ofBits (.word 0xff800000#32)))
      (.ite (v# 3) (.ofBits (.word 0#32)) (.ofBits (.word 0x7f800000#32))))
  (.note (.rem "Finite y: NaN for x < 0, non-integer y; else |x|^y, negated for x < 0, y odd.") <|
  .ite (v# 1)
    (.ite (.ite (v# 2) (yNotIntIR (v# 4)) (v# 2))
      (.flag .invalid (v# 9) (.ofBits (.word 0x7fc00000#32)))
      (.ofBits (.or (mag (v# 5) (.ext (v# 8)))
        (.ite (.ite (v# 2) (v# 0) (v# 2)) (.word 0x80000000#32) (.word 0#32)))))
  (.note (.rem "y = +-infinity: 1 for |x| = 1; infinity if |x| < 1 matches y < 0, else zero.") <|
  .ite (.eq (v# 5) (.word 0x3f800000#32)) (.ofBits (.word 0x3f800000#32))
  (.ite (.eq (.ite (.ult (v# 5) (.word 0x3f800000#32)) (.word 1#32) (.word 0#32))
      (.ite (v# 3) (.word 1#32) (.word 0#32)))
    (.ofBits (.word 0x7f800000#32)) (.ofBits (.word 0#32))))))))))))))))))

/-- `pownf`, in the context `[n, x]`. -/
def pownfIR (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32) :
    Exp [.u64, .f32] .f32 :=
  -- ux: [n, x]; ax: [ux, n, x]
  .note (.rem "pownf: the special cases of C23 Annex F, then |x|^n with the sign.") <|
  .let_ "ux" (.bits (v# 1))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  -- [ax, ux, n, x]
  (.note (.rem "n = 0 gives 1, even for a NaN x; then a NaN x gives NaN.") <|
  .ite (.eq (v# 2) (.word 0#64)) (.ofBits (.word 0x3f800000#32))
  (.ite (.ult (.word 0x7f800000#32) (v# 0)) (.ofBits (.word 0x7fc00000#32))
  -- nneg: [ax, ux, n, x]; odd: [nneg, …]; sx: [odd, nneg, …]
  (.let_ "nneg" (.ult (.word 0x7fffffffffffffff#64) (v# 2))
  (.let_ "odd" (.eq (.and (v# 3) (.word 1#64)) (.word 1#64))
  (.let_ "sx" (.and (v# 3) (.word 0x80000000#32))
  -- [sx, odd, nneg, ax, ux, n, x]
  (.note (.rem "x = +-0: infinity for n < 0, else zero; signed like x if n is odd.") <|
  .ite (.ult (v# 3) (.word 1#32))
    (.ite (v# 2)
      (.flag .divByZero (v# 6)
        (.ite (v# 1) (.ofBits (.or (v# 0) (.word 0x7f800000#32))) (.ofBits (.word 0x7f800000#32))))
      (.ite (v# 1) (v# 6) (.ofBits (.word 0#32))))
  (.note (.rem "x = +-infinity: zero for n < 0, else infinity; signed like x if n is odd.") <|
  .ite (.eq (v# 3) (.word 0x7f800000#32))
    (.ite (v# 2)
      (.ite (v# 1) (.ofBits (v# 0)) (.ofBits (.word 0#32)))
      (.ite (v# 1) (v# 6) (.ofBits (.word 0x7f800000#32))))
  (.note (.rem "Finite nonzero x: |x|^n (n rounded to binary64), with the sign of x for odd n.") <|
  .ofBits (.or (mag (v# 3) (.cvt64 (v# 5))) (.ite (v# 1) (v# 0) (.word 0#32))))))))))))

/-- `powrf`, in the context `[y, x]`. -/
def powrfIR (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32) :
    Exp [.f32, .f32] .f32 :=
  .note (.rem "powrf = exp(y*log x), x >= 0 only; the special cases of C23 Annex F first.") <|
  .let_ "ux" (.bits (v# 1))
  (.let_ "uy" (.bits (v# 1))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffff#32))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffff#32))
  -- [ay, ax, uy, ux, y, x]
  (.note (.rem "NaN arguments give NaN; so does x < 0 (not -0), raising invalid.") <|
  .ite (.ult (.word 0x7f800000#32) (v# 1)) (.ofBits (.word 0x7fc00000#32))
  (.ite (.ult (.word 0x7f800000#32) (v# 0)) (.ofBits (.word 0x7fc00000#32))
  (.ite (.ult (.word 0x80000000#32) (v# 3)) (.flag .invalid (v# 5) (.ofBits (.word 0x7fc00000#32)))
  -- yneg: [ay, ax, uy, ux, y, x]; yz: [yneg, …]
  (.let_ "yneg" (.ult (.word 0x7fffffff#32) (v# 2))
  (.let_ "yz" (.ult (v# 1) (.word 1#32))
  -- [yz, yneg, ay, ax, uy, ux, y, x]
  (.note (.rem "x = +-0: NaN if y = +-0, +infinity if y < 0, else +0.") <|
  .ite (.ult (v# 3) (.word 1#32))
    (.ite (v# 0) (.flag .invalid (v# 7) (.ofBits (.word 0x7fc00000#32)))
      (.ite (v# 1)
        -- divide-by-zero for finite `y` only: `powr(±0, -∞) = +∞` raises nothing
        (.ite (.ult (v# 2) (.word 0x7f800000#32)) (.flag .divByZero (v# 7) (.ofBits (.word 0x7f800000#32)))
          (.ofBits (.word 0x7f800000#32)))
        (.ofBits (.word 0#32))))
  (.note (.rem "x = +infinity: NaN if y = +-0, +0 if y < 0, else +infinity.") <|
  .ite (.eq (v# 3) (.word 0x7f800000#32))
    (.ite (v# 0) (.flag .invalid (v# 7) (.ofBits (.word 0x7fc00000#32)))
      (.ite (v# 1) (.ofBits (.word 0#32)) (.ofBits (.word 0x7f800000#32))))
  (.note (.rem "y = +-0 gives 1.") <|
  .ite (v# 0) (.ofBits (.word 0x3f800000#32))
  (.note (.rem "Finite y: 1 for x = 1, else x^y.") <|
  .ite (.ult (v# 2) (.word 0x7f800000#32))
    (.ite (.eq (v# 3) (.word 0x3f800000#32)) (.ofBits (.word 0x3f800000#32))
      (.ofBits (mag (v# 3) (.ext (v# 6)))))
  (.note (.rem "y = +-infinity: NaN for x = 1; infinity if x < 1 matches y < 0, else zero.") <|
  .ite (.eq (v# 3) (.word 0x3f800000#32)) (.flag .invalid (v# 7) (.ofBits (.word 0x7fc00000#32)))
  (.ite (.eq (.ite (.ult (v# 3) (.word 0x3f800000#32)) (.word 1#32) (.word 0#32))
      (.ite (v# 1) (.word 1#32) (.word 0#32)))
    (.ofBits (.word 0x7f800000#32)) (.ofBits (.word 0#32))))))))))))))))

/-! ## The programs compute the models -/

section
variable (pool : Nat → Binary32)

/-- A tail program computes its model. -/
def PwTailOK (tl : ∀ {Γ' : List Ty}, Exp (PwTailCtx Γ') .u32)
    (tF : Binary64 → Binary64 → BitVec 32 → BitVec 32) : Prop :=
  ∀ {Γ' : List Ty} (e yd : Binary64) (ax : BitVec 32) (ρ : Env Γ'),
    tl.evalP pool (.cons e (.cons yd (.cons ax ρ))) = tF e yd ax

theorem pwTailP0_ok : PwTailOK pool pwTailP0IR pwTailP0 := by
  intro Γ' e yd ax ρ
  rfl

private theorem yIntIR_eval {Γ : List Ty} (ay : Exp Γ .u32) (ρ : Env Γ) :
    (yIntIR ay).evalP pool ρ = yIntW (ay.evalP pool ρ) := by
  simp only [yIntIR, yIntW, yFracZeroIR, yFracZero, yShift, Exp.evalP, Env.get]
  rfl

private theorem yNotIntIR_eval {Γ : List Ty} (ay : Exp Γ .u32) (ρ : Env Γ) :
    (yNotIntIR ay).evalP pool ρ = yNotIntW (ay.evalP pool ρ) := by
  simp only [yNotIntIR, yNotIntW, yShift, Exp.evalP, Env.get]
  rfl

private theorem yOddIR_eval {Γ : List Ty} (ay : Exp Γ .u32) (ρ : Env Γ) :
    (yOddIR ay).evalP pool ρ = yOddW (ay.evalP pool ρ) := by
  simp only [yOddIR, yOddW, yFracZeroIR, yFracZero, yShift, Exp.evalP, Env.get]
  rfl

/-- The core's call, for any body (the kernel then never unfolds it). -/
private theorem pwCall_eval (name : String) (B : Exp [.f64, .u32] .u32) {Γ : List Ty}
    (ax : Exp Γ .u32) (yd : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.call (ps := [.u32, .f64]) (params := ["ax", "yd"]) name .hot B
      (.tcons ax (.tcons yd .tnil))).evalP pool ρ =
      B.evalP pool (.cons (yd.evalP pool ρ) (.cons (ax.evalP pool ρ) .nil)) := rfl

end

/-- A logarithm program on `[ux, x]` computes its model. -/
def PwLogOK (lg : Exp [.u32, .f32] .f64) (lgF : Binary32 → Binary64) : Prop :=
  ∀ (ux : BitVec 32) (x : Binary32),
    lg.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = lgF x

private theorem pwMagIR_eval {lg : Exp [.u32, .f32] .f64} {lgF : Binary32 → Binary64}
    (hlg : PwLogOK lg lgF) (E : E2Words) {tl : ∀ {Γ' : List Ty}, Exp (PwTailCtx Γ') .u32}
    {tF : Binary64 → Binary64 → BitVec 32 → BitVec 32}
    (htl : PwTailOK (fun w => ExecFloat.Binary.ofNatBits w) tl tF) (yd : Binary64) (ax : BitVec 32) :
    (pwMagIR lg E tl).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons yd (.cons ax .nil)) =
      pwMag lgF E tF ax yd := by
  unfold PwTailOK at htl
  unfold PwLogOK at hlg
  simp only [pwMagIR, Exp.evalP, Env.get, Env.pushT, htl, pwE2CoreIR_eval]
  erw [hlg]
  rfl

/-- The core's model, for the shells. -/
abbrev PwMagOK (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32)
    (magF : BitVec 32 → Binary64 → BitVec 32) : Prop :=
  ∀ {Γ' : List Ty} (ax : Exp Γ' .u32) (yd : Exp Γ' .f64) (ρ : Env Γ'),
    (mag ax yd).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      magF (ax.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (yd.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)

theorem pwCallIR_ok (name : String) {lg : Exp [.u32, .f32] .f64} {lgF : Binary32 → Binary64}
    (hlg : PwLogOK lg lgF) (E : E2Words) {tl : ∀ {Γ' : List Ty}, Exp (PwTailCtx Γ') .u32}
    {tF : Binary64 → Binary64 → BitVec 32 → BitVec 32}
    (htl : PwTailOK (fun w => ExecFloat.Binary.ofNatBits w) tl tF) :
    PwMagOK (fun ax yd => pwCallIR name lg E tl ax yd) (pwMag lgF E tF) := by
  intro Γ' ax yd ρ
  unfold pwCallIR
  rw [pwCall_eval, pwMagIR_eval hlg E htl]

theorem l2KerIR_ok (W : L2Words) : PwLogOK (l2KerIR W) (l2KerF W) := Mathri.Log2.l2KerIR_eval W

theorem pwLogIR_ok (W : L2Words) : PwLogOK (pwLogIR W) (pwLog W) := fun ux x =>
  Mathri.Log2.l2KerIRG_eval W (tlF := pwLogTail W) (fun e ρ => by
    cases ρ
    simp only [pwLogTailIR, Exp.evalP, Env.get, pwLogTail, pwLogPoly]) ux x

theorem powfIR_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32}
    {magF : BitVec 32 → Binary64 → BitVec 32} (hm : PwMagOK mag magF) (x y : Binary32) :
    (powfIR mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powfG magF x y := by
  simp only [powfIR, Exp.evalP, Env.get, hm, yOddIR_eval, yNotIntIR_eval, ite_self]
  simp only [powfG, wordOf, ofW32, extF]

theorem pownfIR_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32}
    {magF : BitVec 32 → Binary64 → BitVec 32} (hm : PwMagOK mag magF) (x : Binary32)
    (n : BitVec 64) :
    (pownfIR mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      pownfG magF x n := by
  simp only [pownfIR, Exp.evalP, Env.get, hm]
  rfl

theorem powrfIR_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32}
    {magF : BitVec 32 → Binary64 → BitVec 32} (hm : PwMagOK mag magF) (x y : Binary32) :
    (powrfIR mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powrfG magF x y := by
  simp only [powrfIR, Exp.evalP, Env.get, hm, ite_self]
  rfl
end Mathri.Pow
