/-
The correctly rounded binary64 `2^x - 1` (`mathri_exp2m1_cr`) as a MathriIR program and its Lean
model, around any kernel of `exp2` (`Mathri.Exp2.Ker64`), any Horner scheme and product error of
`expm1`'s polynomial path (`Mathri.Expm1.HorGood`, `Mathri.Expm1.LoGood`) and any four accurate
paths (words → binary64, `Mathri.Exp2.AccIR`):

    ux = bits(x), ax = ux without its sign
    ax = 0                         x
    ax < 2^-53                     the accurate path `tiny` (cold)
    ax < 23/256                    the small path
    23/256 ≤ x < 1024              an integer from 1 to 54: 2^x - 1 from the word; else the exp path
    x ≥ 1024, +∞                   +∞                         (overflow raised for a finite x)
    -54 < x ≤ -23/256              an integer from -53 to -1: 2^x - 1 from the word; else the exp path
    x ≤ -54                        -1 + 2^-60, which is -1     (inexact)
    -∞                             -1
    NaN                            NaN

The small path keeps `2^x - 1 = e^z - 1`, `z = x·log 2`, as a pair: `zh = x·C1`, `zl = x·C1L + lo`
(`lo = x·C1 - zh` exactly, by an FMA or Dekker's product), `(s, l₀, w₀)` `expm1`'s polynomial path
on `zh` (`Mathri.Expm1.emPolyP`), and

    l = l₀ + (zl + zl·RN(s + l₀)),   w = w₀·(2 + 2^-46) + |zh|·2^-100

since `e^(zh + zl) - 1 ≈ (e^zh - 1) + zl·(1 + (e^zh - 1))`. The exp path is `expm1`'s
(`Mathri.Expm1.emExpP`, `Mathri.Expm1.emExpCRF`) on the kernel of `exp2`. Both end in Ziv's test
(`Mathri.Expm1.emZiv`). At the integers where `2^x - 1` is a binary64, and at `54`, where it is a
tie, the result is `2^n - 1` rounded, from the word: no inexact flag where it is exact.
-/
module

public import Mathri.Expm1.F64.Fn
public import Mathri.Exp2.F64.Fn
public import Mathri.Exp2m1.Poly

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64 wOne64)
open Mathri.Exp2 (Ker64 Ker64IR AccIR)
open Mathri.Expm1 (emPolyP emPolyIR emAbs emZiv emExpCRF emExpCRIR wordOf mlo64)

/-! ## The words -/

/-- `2^-53`: below it, the tiny accurate path. -/
def wT53 : BitVec 64 := 0x3ca0000000000000#64
/-- `23/256`: below it, the small path. -/
def wSm : BitVec 64 := 0x3fb7000000000000#64
/-- `-54`: from its word up, `-1`. -/
def wN54 : BitVec 64 := 0xc04b000000000000#64
/-- `54`, the magnitude of `wN54`: below it, the exp path whatever the sign. -/
def wA54 : BitVec 64 := 0x404b000000000000#64
/-- `RN(log 2 - C1)`. -/
def wL2L : Nat := 0x3c7abc9e3b39803f
/-- `2^-100`. -/
def wK100 : Nat := 0x39b0000000000000
/-- `2 + 2^-46`: the small path's width relative to the polynomial path's. -/
def wK2 : Nat := 0x4000000000000020
/-- Below it in magnitude, a result of the tiny path raises underflow. -/
def wUf : BitVec 64 := 0x00171547652b82fe#64

/-! ## The integers -/

/-- `M = 2^52 + f`, the significand of `ax` as an integer. -/
def intM (ax : BitVec 64) : BitVec 64 := (ax &&& 0x000fffffffffffff#64) ||| 0x0010000000000000#64

/-- `1075 - e`: `|x| = M·2^-(1075 - e)`. -/
def intS (ax : BitVec 64) : BitVec 64 := 0x433#64 - (ax >>> 52)

/-- `⌊M/2^(1075 - e)⌋`. -/
def intK (ax : BitVec 64) : BitVec 64 := intM ax >>> ((intS ax).toNat % 64)

/-- `ax - 2^0` below it: `1 ≤ |x| < 54` (`x > 0`) or `1 ≤ |x| < 53` (`x < 0`), as one unsigned test. -/
def intB (ux : BitVec 64) : BitVec 64 :=
  if ux.toNat < (0x8000000000000000#64).toNat then 0x005b000000000001#64 else 0x005a800000000001#64

/-- `⌊M/2^s⌋·2^s` when `|x|` is in the range of `intB`, else `0`: it is `M` exactly when `x` is an
integer in that range. -/
def intR (ux : BitVec 64) : BitVec 64 :=
  let ax := ux &&& 0x7fffffffffffffff#64
  if (ax - 0x3ff0000000000000#64).toNat < (intB ux).toNat then intK ax <<< ((intS ax).toNat % 64)
  else 0#64

/-- Whether `x` (word `ux`, `|x| ≥ 23/256`) is an integer `n` with `1 ≤ n ≤ 54` or `-53 ≤ n ≤ -1`;
the first test is a cheap filter. -/
def intOK (ux : BitVec 64) : Bool :=
  decide (ux <<< 17 = 0#64) && decide (intR ux = intM (ux &&& 0x7fffffffffffffff#64))

/-- `2^n - 1` rounded, `n = ±intK`, from the word of `2^n`. -/
def intV (ux : BitVec 64) : Binary64 :=
  let ax := ux &&& 0x7fffffffffffffff#64
  let e : BitVec 64 := if ux.toNat < (0x8000000000000000#64).toNat then 0x3ff#64 + intK ax
    else 0x3ff#64 - intK ax
  ExecFloat.Binary.ofNatBits (e <<< 52).toNat - d64 wOne64

/-! ## The model -/

/-- The small path's pair and width `(s, l, w)`, for `expm1`'s Horner scheme `hor` and product error
`lo`. -/
def smP (hor : Binary64 → Binary64) (lo : Binary64 → Binary64 → Binary64 → Binary64)
    (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let zh := x * d64 wC1
  let zl := x * d64 wL2L + lo x (d64 wC1) zh
  let p := emPolyP hor lo zh
  let q := p.1 + p.2.1
  (p.1, p.2.1 + (zl + zl * q), p.2.2 * d64 wK2 + emAbs zh * d64 wK100)

/-- The small path: Ziv's test on `smP`, or the accurate path `acc` on the word of `x`. -/
def smCRF (hor : Binary64 → Binary64) (lo : Binary64 → Binary64 → Binary64 → Binary64)
    (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  let p := smP hor lo x
  emZiv id acc (wordOf x) p.1 p.2.1 p.2.2

/-- The integers, or the exp path `ex`. -/
def exI (ex : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if intOK (wordOf x) then intV (wordOf x) else ex x

/-- The whole function around the paths. -/
def crG (tiny small ex : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ux := wordOf x
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < wT53.toNat then (if ax.toNat < (1#64).toNat then x else tiny x)
  else if ax.toNat < wSm.toNat then small x
  else if ux.toNat < Exp2.wHi64.toNat then exI ex x
  else if ux.toNat < (0x8000000000000000#64).toNat then
    if ux.toNat < (0x7ff0000000000000#64).toNat then ExecFloat.Binary.ofNatBits 0x7ff0000000000000
    else if ux.toNat < (0x7ff0000000000001#64).toNat then ExecFloat.Binary.ofNatBits 0x7ff0000000000000
    else ExecFloat.Binary.ofNatBits 0x7ff8000000000000
  else if ux.toNat < wN54.toNat then exI ex x
  else if ux.toNat < (0xfff0000000000000#64).toNat then mlo64
  else if ux.toNat < (0xfff0000000000001#64).toNat then Mathri.Expm1.mone64
  else ExecFloat.Binary.ofNatBits 0x7ff8000000000000

/-- `cr`, with the accurate paths `accT` (`|x| < 2^-53`), `accS` (`|x| < 23/256`), `accP` and
`accN` (the exp path, by sign). -/
def crF64 (ker : Ker64) (hor : Binary64 → Binary64) (lo : Binary64 → Binary64 → Binary64 → Binary64)
    (accT accS accP accN : BitVec 64 → Binary64) : Binary64 → Binary64 :=
  crG (fun x => accT (wordOf x)) (smCRF hor lo accS) (emExpCRF ker accP accN)

/-! ## The program -/

/-- The context of the paths: `x`, then `ax`, `ux` and `x`. -/
abbrev CrCtx : List Ty := [.f64, .u64, .u64, .f64]

/-- `intV` on the word on top of the context. -/
def intVIR {Γ : List Ty} : Exp (.u64 :: Γ) .f64 :=
  -- ax: [ax, ux]
  .note (.rem "x is a nonzero integer n: k = |n|, returns 2^n - 1 rounded, from the bits of") <|
  .note (.rem "2^n") <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- k: [k, ax, ux]
  (.let_ "k" (.shrv (.or (.and (v# 0) (.word 0x000fffffffffffff#64)) (.word 0x0010000000000000#64))
      (.isub (.word 0x433#64) (.shr (v# 0) 52)))
  (.sub64
    (.ofBits64 (.shl (.ite (.ult (v# 2) (.word 0x8000000000000000#64))
      (.iadd (.word 0x3ff#64) (v# 0)) (.isub (.word 0x3ff#64) (v# 0))) 52))
    (.f64 wOne64)))

/-- `intOK` past the filter, on the word on top of the context. -/
def intRestIR {Γ : List Ty} : Exp (.u64 :: Γ) .bool :=
  -- ax: [ax, ux]
  .note (.rem "Test that x is an integer with 1 <= x <= 54 or -53 <= x <= -1: (M >> s) << s") <|
  .note (.rem "== M") <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- M: [M, ax, ux]
  (.let_ "M" (.or (.and (v# 0) (.word 0x000fffffffffffff#64)) (.word 0x0010000000000000#64))
  -- s: [s, M, ax, ux]
  (.let_ "s" (.isub (.word 0x433#64) (.shr (v# 1) 52))
  (.eq (.ite (.ult (.isub (v# 2) (.word 0x3ff0000000000000#64))
        (.ite (.ult (v# 3) (.word 0x8000000000000000#64)) (.word 0x005b000000000001#64)
          (.word 0x005a800000000001#64)))
      (.shlv (.shrv (v# 1) (v# 0)) (v# 0)) (.word 0#64))
    (v# 1))))

/-- The integers or the exp path `ex`, on `x` on top of the context. -/
def exIIR (ex : Exp CrCtx .f64) : Exp CrCtx .f64 :=
  .note (.rem "Exact and tie cases: integer x, where 2^x - 1 is taken from the bits (cheap") <|
  .note (.rem "filter first)") <|
  .ite (.eq (.shl (v# 2) 17) (.word 0#64))
    (.ite (.let_ "ux" (v# 2) intRestIR) (.let_ "ux" (v# 2) intVIR) ex)
    ex

/-- The whole program around the paths, as `crG`; `tiny` runs on the word on top of `[ax, ux, x]`. -/
def crIRG (tiny : Exp [.u64, .u64, .u64, .f64] .f64) (small ex : Exp CrCtx .f64) : Exp [.f64] .f64 :=
  .note (.rem "Correctly rounded 2^x - 1: choose the path by |x|") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, x]
  (.note (.rem "|x| < 2^-53: x = 0 returns x, else the tiny accurate path (underflow raised") <|
  .note (.rem "if the result is subnormal)") <|
    .ite (.ult (v# 0) (.word wT53))
    (.ite (.ult (v# 0) (.word 1#64)) (v# 2)
      (.let_ "y" (.let_ "ux" (v# 1) tiny)
        (.ite (.ult (v# 1) (.word wUf)) (.flag .underflow (v# 0) (v# 0))
          (.flag .underflow (.f64 0x3ff8000000000000) (v# 0)))))
    (.note (.rem "\n|x| < 23/256: the small path") <|
      .ite (.ult (v# 0) (.word wSm)) (.let_ "x" (v# 2) small)
      -- `|x| < 54` first, so that the branch does not depend on the sign
      (.note (.rem "\n23/256 <= |x|: the exp path (or an integer)") <|
        .ite (.ult (v# 0) (.word wA54)) (.let_ "x" (v# 2) (exIIR ex))
      (.ite (.ult (v# 1) (.word Exp2.wHi64)) (.let_ "x" (v# 2) (exIIR ex))
        (.note (.rem "\nx >= 1024: overflow; +inf and NaN") <|
          .ite (.ult (v# 1) (.word 0x8000000000000000#64))
          (.ite (.ult (v# 1) (.word 0x7ff0000000000000#64))
            (.flag .overflow (.f64 0x7fe0000000000000) (.ofBits64 (.word 0x7ff0000000000000#64)))
            (.ite (.ult (v# 1) (.word 0x7ff0000000000001#64)) (.ofBits64 (.word 0x7ff0000000000000#64))
              (.ofBits64 (.word 0x7ff8000000000000#64))))
          (.note (.rem "Negative x: x > -54 takes the exp path; x <= -54 gives -1 + 2^-60") <|
          .note (.rem "(inexact); -inf gives -1") <|
            .ite (.ult (v# 1) (.word wN54)) (.let_ "x" (v# 2) (exIIR ex))
            (.ite (.ult (v# 1) (.word 0xfff0000000000000#64))
              (.add64 (.f64 0xbff0000000000000) (.opq64 (.f64 0x3c30000000000000)))
              (.ite (.ult (v# 1) (.word 0xfff0000000000001#64))
                (.ofBits64 (.word 0xbff0000000000000#64))
                (.ofBits64 (.word 0x7ff8000000000000#64)))))))))))

theorem intVIR_eval {Γ : List Ty} (ux : BitVec 64) (ρ : Env Γ) :
    (intVIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) = intV ux := by
  simp only [intVIR, intV, intK, intM, intS, Exp.evalP, Env.get, decide_eq_true_eq]

theorem intRestIR_eval {Γ : List Ty} (ux : BitVec 64) (ρ : Env Γ) :
    (intRestIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      decide (intR ux = intM (ux &&& 0x7fffffffffffffff#64)) := by
  simp only [intRestIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem exIIR_eval {ex : Exp CrCtx .f64} {exF : Binary64 → Binary64}
    (he : ∀ (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      ex.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = exF a) (x : Binary64) (ax : BitVec 64) :
    (exIIR ex).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x (.cons ax (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)))) =
      exI exF x := by
  simp only [exIIR, exI, intOK, Exp.evalP, Env.get, he, intRestIR_eval, intVIR_eval]
  by_cases h : wordOf x <<< 17 = 0#64 <;> simp [h]

/-- Below `|x| < 54` the shell takes the exp path whatever the sign: `x < 1024`, or `-54 < x < 0`. -/
theorem wA54_skip (u : BitVec 64) (h : (u &&& 0x7fffffffffffffff#64).toNat < wA54.toNat) :
    u.toNat < Exp2.wHi64.toNat ∨
      (¬ u.toNat < (0x8000000000000000#64).toNat ∧ u.toNat < wN54.toNat) := by
  have hm : (u &&& 0x7fffffffffffffff#64).toNat = u.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 by rfl]
    exact Nat.and_two_pow_sub_one_eq_mod _ 63
  have hu := u.isLt
  simp only [wA54, Exp2.wHi64, wN54, BitVec.toNat_ofNat, hm] at h ⊢
  omega

theorem crIRG_eval {tiny : Exp [.u64, .u64, .u64, .f64] .f64} {small ex : Exp CrCtx .f64}
    {tinyF smallF exF : Binary64 → Binary64}
    (ht : ∀ (x : Binary64) (ax : BitVec 64),
      tiny.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordOf x) (.cons ax (.cons (wordOf x)
        (.cons x .nil)))) = tinyF x)
    (hs : ∀ (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      small.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = smallF a)
    (he : ∀ (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      ex.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = exF a) (x : Binary64) :
    (crIRG tiny small ex).eval (.cons x .nil) = crG tinyF smallF exF x := by
  unfold crIRG crG Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hs, ht, ite_self, exIIR_eval he]
  rw [Mathri.Expm1.ite_skip (wA54_skip _)]
  rfl

/-- The small path on `x` on top of the context, for a Horner program `horIR`, a product error
program `loIR` and an accurate path program `acc` on the word. -/
def smCRIR (horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
    (loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64)
    (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- c: [c, x]
  .note (.rem "Small path: 2^x - 1 = e^z - 1 with z = x*log 2 = zh + zl") <|
  .let_ "c" (.f64 wC1)
  -- zh: [zh, c, x]
  (.note (.rem "zh = x*C1 (C1 = RN(log 2)); zl = x*(log 2 - C1) + the exact error of zh") <|
    .let_ "zh" (.mul64 (v# 1) (v# 0))
  -- zl: [zl, zh, c, x]
  (.let_ "zl" (.add64 (.mul64 (v# 2) (.f64 wL2L)) loIR)
  -- [w0, l0, s, zl, zh, c, x]
  (.note (.rem "\n(s + l0) ~ e^zh - 1 by the polynomial of expm1, w0 its error bound") <|
    .unpack (names := ["s", "l0", "w0"]) (.let_ "zh" (v# 1) (emPolyIR horIR loIR))
  -- q: [q, w0, l0, s, zl, zh, c, x]
  (.note (.rem "\ne^(zh + zl) - 1 ~ (e^zh - 1) + zl*(1 + (e^zh - 1))") <|
    .let_ "q" (.add64 (v# 2) (v# 1))
  -- l: [l, q, w0, l0, s, zl, zh, c, x]
  (.let_ "l" (.add64 (v# 2) (.add64 (v# 4) (.mul64 (v# 4) (v# 0))))
  -- w: [w, l, q, w0, l0, s, zl, zh, c, x]
  (.note (.rem "w: error bound of s + l, the polynomial one widened plus |zh|*2^-100") <|
    .let_ "w" (.add64 (.mul64 (v# 2) (.f64 wK2))
      (.mul64 (.ofBits64 (.and (.bits64 (v# 6)) (.word 0x7fffffffffffffff#64))) (.f64 wK100)))
  -- lb: [lb, w, l, q, w0, l0, s, zl, zh, c, x]
  (.note (.rem "Ziv's test: if s + (l - w) and s + (l + w) round alike, that is the result") <|
    .let_ "lb" (.add64 (v# 5) (.sub64 (v# 1) (v# 0)))
  -- ub: [ub, lb, w, l, q, w0, l0, s, zl, zh, c, x]
  (.let_ "ub" (.add64 (v# 6) (.add64 (v# 2) (v# 1)))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ "ux" (.bits64 (v# 11)) (acc _))
    (v# 1))))))))))

theorem smCRIR_eval {horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64} {hor : Binary64 → Binary64}
    (hh : ∀ {Γ : List Ty} (x : Binary64) (ρ : Env Γ),
      (horIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = hor x)
    {loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64}
    {lo : Binary64 → Binary64 → Binary64 → Binary64}
    (hl : ∀ {Γ : List Ty} (x hx x2h : Binary64) (ρ : Env Γ),
      (loIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x2h (.cons hx (.cons x ρ))) =
        lo x hx x2h)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64} (ha : AccIR acc accF)
    {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (smCRIR horIR loIR acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) =
      smCRF hor lo accF x := by
  unfold AccIR at ha
  simp only [smCRIR, smCRF, smP, emZiv, Exp.evalP, Env.get, hl, Mathri.Expm1.emPolyIR_eval hh hl,
    Env.pushT, List.reverseAux, decide_eq_true_eq, ha, emAbs]
  rfl

/-- `cr`, with the accurate path programs `accT` (the cold function on the word), `accS`, `accP`
and `accN`. -/
def crFn64 (kerIR : Ker64IR) (horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
    (loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64)
    (accT accS accP accN : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, crIRG (accT _) (smCRIR horIR loIR accS) (emExpCRIR kerIR accP accN)⟩

theorem crFn64_run {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker)
    {horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64} {hor : Binary64 → Binary64}
    (hh : ∀ {Γ : List Ty} (x : Binary64) (ρ : Env Γ),
      (horIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = hor x)
    {loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64}
    {lo : Binary64 → Binary64 → Binary64 → Binary64}
    (hl : ∀ {Γ : List Ty} (x hx x2h : Binary64) (ρ : Env Γ),
      (loIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x2h (.cons hx (.cons x ρ))) =
        lo x hx x2h)
    {accT accS accP accN : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accTF accSF accPF accNF : BitVec 64 → Binary64} (hT : AccIR accT accTF) (hS : AccIR accS accSF)
    (hP : AccIR accP accPF) (hN : AccIR accN accNF) (name : String) (x : Binary64) :
    (crFn64 kerIR horIR loIR accT accS accP accN name).run x = crF64 ker hor lo accTF accSF accPF accNF x := by
  have hT' := hT
  unfold AccIR at hT'
  refine crIRG_eval (fun x ax => ?_) (fun a ρ => smCRIR_eval hh hl hS a ρ) (fun a ρ => ?_) x
  · exact hT' _ _ _
  · unfold AccIR at hP hN
    have hk' := hk
    unfold Ker64IR.Eval at hk'
    simp only [emExpCRIR, emExpCRF, emZiv, Exp.evalP, Mathri.Expm1.emExpIR_eval hk, Env.pushT,
      List.reverseAux, Env.get, decide_eq_true_eq, hP, hN, Mathri.Expm1.emFin_xor]
    rfl

end Mathri.Exp2m1
