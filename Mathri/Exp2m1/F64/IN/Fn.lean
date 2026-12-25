/-
The binary64 `exp2m1_in` as a MathriIR program, and its Lean model: `cr`'s shell, paths and words
(`Mathri.Exp2m1.F64.CR.Fn`), with the step toward zero of the interval versions in place of Ziv's
test and of the rounding (`Mathri.Expm1.emZS`), and the ends `endsSF z e` of a truncation `z` (`e`
its word, or that of `x` on the tiny path) or of an exact result (`e = 0`, `Mathri.F64.EndsS`):

    ux = bits(x), ax = ux without its sign
    x not finite                   → [-1, -1] for -∞, [x, x] for +∞ and NaN
    otherwise                      → endsSF(z, e), with (z, e):
      ax = 0                       → (x, 0): [x, x]
      ax < 2^-53                   → (the tiny accurate path, ux)
      ax < 23/256                  → the small path (s, l, w), then the step
      23/256 ≤ x < 1024            → an integer n from 1 to 53: (2^n - 1, 0); from 54 to 1023:
                                     the binary64 below 2^n, (z, bits z); else the exp path
                                     (s, l, w, K), then the step, scaled by 2^ie through the word
                                     and with the sign of x
      x ≥ 1024                     → the largest finite binary64
      -54 < x ≤ -23/256            → an integer n from -53 to -1: (2^n - 1, 0); else the exp path
      x ≤ -54                      → -1 + 2^-53

The step on `(w, s, l)`: `y = s + l`, `d = (s - y) + l`; when `|d| > |w|`, `stepZ y d` (`y`, or the
binary64 next to it toward zero when `d` has the other sign), else the accurate path of the range on
`ux`, which returns the truncation itself.

The integer test is `cr`'s, with the range `1 ≤ x ≤ 1023` above zero (`intOKIn`) and a filter on
the low 43 bits.
-/
module

public import Mathri.Exp2m1.F64.CR.Fn
public import Mathri.Exp2m1.F64.IN.Step
public import Mathri.Expm1.F64.IN.Fn
public import Mathri.F64.EndsS
public import Mathri.F64.EndsSIR
public import Mathri.F64.EndsZ

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.Exp2 Mathri.F64 FloatLib.Floats
open Mathri.Expm1 (emZS emFin emExpZ emExpIR emPolyIR wordOf wMaxZ wM1Z)

/-! ## The integers -/

/-- `ax - 2^0` below it: `1 ≤ |x| ≤ 1023` (`x > 0`) or `1 ≤ |x| < 53.5` (`x < 0`). -/
def intBIn (ux : BitVec 64) : BitVec 64 :=
  if ux.toNat < (0x8000000000000000#64).toNat then 0x009ff80000000001#64 else 0x005a800000000001#64

/-- `intR` with the range of `intBIn`. -/
def intRIn (ux : BitVec 64) : BitVec 64 :=
  let ax := ux &&& 0x7fffffffffffffff#64
  if (ax - 0x3ff0000000000000#64).toNat < (intBIn ux).toNat then intK ax <<< ((intS ax).toNat % 64)
  else 0#64

/-- Whether `x` (word `ux`, `|x| ≥ 23/256`) is an integer `n` with `1 ≤ n ≤ 1023` or
`-53 ≤ n ≤ -1`; the first test (the low 43 bits) is a cheap filter. -/
def intOKIn (ux : BitVec 64) : Bool :=
  decide (ux <<< 21 = 0#64) && decide (intRIn ux = intM (ux &&& 0x7fffffffffffffff#64))

/-- The word of `2^n`, `n = intK > 0`. -/
def intPW (ux : BitVec 64) : BitVec 64 := (0x3ff#64 + intK (ux &&& 0x7fffffffffffffff#64)) <<< 52

/-- A truncation with its word. -/
def tagZ (z : Binary64) : Binary64 × BitVec 64 := (z, wordOf z)

/-- The integers: `(2^n - 1, 0)` up to `|n| = 53`, the binary64 below `2^n` from `54` up. -/
def intPair (ux : BitVec 64) : Binary64 × BitVec 64 :=
  if (ux &&& 0x7fffffffffffffff#64).toNat < (0x404b000000000000#64).toNat then (intV ux, 0#64)
  else tagZ (ExecFloat.Binary.ofNatBits (intPW ux - 1#64).toNat)

/-- The integers, or the exp path `ex`. -/
def exIIn (ex : Binary64 → Binary64) (x : Binary64) : Binary64 × BitVec 64 :=
  if intOKIn (wordOf x) then intPair (wordOf x) else tagZ (ex x)

/-! ## The Lean model -/

/-- The truncation (or the exact result) and its sign word, on a finite `x`. -/
def inZ (tiny small ex : Binary64 → Binary64) (x : Binary64) : Binary64 × BitVec 64 :=
  let ux := wordOf x
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < wT53.toNat then (if ax.toNat < (1#64).toNat then (x, 0#64) else (tiny x, ux))
  else if ax.toNat < wSm.toNat then tagZ (small x)
  else if ux.toNat < Exp2.wHi64.toNat then exIIn ex x
  else if ux.toNat < (0x8000000000000000#64).toNat then tagZ (d64 wMaxZ)
  else if ux.toNat < wN54.toNat then exIIn ex x
  else tagZ (d64 wM1Z)

/-- The whole function around the paths. -/
def inG (tiny small ex : Binary64 → Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if (wordOf x &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat then
    endsSF (inZ tiny small ex x).1 (inZ tiny small ex x).2
  else if wordOf x = 0xfff0000000000000#64 then (Mathri.Expm1.mone64, Mathri.Expm1.mone64) else (x, x)

/-- `exp2m1_in`, around a kernel of `exp2`, a Horner scheme, a product error and four accurate
paths. -/
def inF (ker : Ker64) (hor : Binary64 → Binary64) (lo : Binary64 → Binary64 → Binary64 → Binary64)
    (accT accS accP accN : BitVec 64 → Binary64) : Binary64 → Binary64 × Binary64 :=
  inG (fun x => accT (wordOf x)) (smZ hor lo accS) (emExpZ ker accP accN)

/-! ## The program -/

/-- `(z, bits z)` from `z` on top. -/
def tagIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .u64]) :=
  .tcons (v# 0) (.tcons (.bits64 (v# 0)) .tnil)

/-- `intOKIn` past the filter, on the word on top of the context. -/
def intRestInIR {Γ : List Ty} : Exp (.u64 :: Γ) .bool :=
  -- ax: [ax, ux]
  .note (.rem "Test that x is an integer with 1 <= x <= 1023 or -53 <= x <= -1: (M >> s) <<") <|
  .note (.rem "s == M") <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- M: [M, ax, ux]
  (.let_ "M" (.or (.and (v# 0) (.word 0x000fffffffffffff#64)) (.word 0x0010000000000000#64))
  -- s: [s, M, ax, ux]
  (.let_ "s" (.isub (.word 0x433#64) (.shr (v# 1) 52))
  (.eq (.ite (.ult (.isub (v# 2) (.word 0x3ff0000000000000#64))
        (.ite (.ult (v# 3) (.word 0x8000000000000000#64)) (.word 0x009ff80000000001#64)
          (.word 0x005a800000000001#64)))
      (.shlv (.shrv (v# 1) (v# 0)) (v# 0)) (.word 0#64))
    (v# 1))))

/-- `intPair` on the word on top of the context. -/
def intPairIR {Γ : List Ty} : Exp (.u64 :: Γ) (.tup [.f64, .u64]) :=
  .note (.rem "Integer x: 2^n - 1 exactly (e = 0) for |n| < 54, else the number below 2^n") <|
  .note (.rem "(inexact)") <|
  .ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0x404b000000000000#64))
    (.tcons intVIR (.tcons (.word 0#64) .tnil))
    -- ax: [ax, ux]
    (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
    -- k: [k, ax, ux]
    (.let_ "k" (.shrv (.or (.and (v# 0) (.word 0x000fffffffffffff#64)) (.word 0x0010000000000000#64))
        (.isub (.word 0x433#64) (.shr (v# 0) 52)))
      (.let_ "z" (.ofBits64 (.isub (.shl (.iadd (.word 0x3ff#64) (v# 0)) 52) (.word 1#64))) tagIR)))

/-- The integers or the exp path `ex`, on `x` on top of the context. -/
def exIInIR (ex : Exp CrCtx .f64) : Exp CrCtx (.tup [.f64, .u64]) :=
  .ite (.eq (.shl (v# 2) 21) (.word 0#64))
    (.ite (.let_ "ux" (v# 2) intRestInIR) (.let_ "ux" (v# 2) intPairIR) (.let_ "z" ex tagIR))
    (.let_ "z" ex tagIR)

/-- The whole program around the paths, as `inG`; `tiny` runs on the word on top of
`[ax, ux, x]`. -/
def inIRG (tiny : Exp [.u64, .u64, .u64, .f64] .f64) (small ex : Exp CrCtx .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "2^x - 1 rounded down and up: returns [lo, hi]; (z, e) is the truncation") <|
  .note (.rem "toward zero and a word with its sign") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, x]
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.unpack (names := ["z", "e"])
      (.note (.rem "|x| < 2^-53: the accurate path (e = x); x = 0 is exact") <|
        .ite (.ult (v# 0) (.word wT53))
        (.ite (.ult (v# 0) (.word 1#64)) (.tcons (v# 2) (.tcons (.word 0#64) .tnil))
          (.tcons (.let_ "ux" (v# 1) tiny) (.tcons (v# 1) .tnil)))
        (.note (.rem "\n|x| < 23/256: the small path; else the exp path or an integer") <|
          .ite (.ult (v# 0) (.word wSm)) (.let_ "z" (.let_ "x" (v# 2) small) tagIR)
          (.ite (.ult (v# 1) (.word Exp2.wHi64)) (.let_ "x" (v# 2) (exIInIR ex))
            (.note (.rem "x >= 1024: the largest finite double") <|
              .ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.let_ "z" (.f64 wMaxZ) tagIR)
              (.note (.rem "x <= -54: just above -1") <|
                .ite (.ult (v# 1) (.word wN54)) (.let_ "x" (v# 2) (exIInIR ex))
                (.let_ "z" (.f64 wM1Z) tagIR))))))
      endsSIR)
    (.note (.rem "\nNot finite: -inf gives [-1, -1], +inf and NaN give [x, x]") <|
      .ite (.eq (v# 1) (.word 0xfff0000000000000#64))
      (.tcons (.f64 0xbff0000000000000) (.tcons (.f64 0xbff0000000000000) .tnil))
      (.tcons (v# 2) (.tcons (v# 2) .tnil)))))

/-- The small path to its truncation, on `x` on top of the context. -/
def smZIR (horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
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
  (.let_ "w" (.add64 (.mul64 (v# 2) (.f64 wK2))
      (.mul64 (.ofBits64 (.and (.bits64 (v# 6)) (.word 0x7fffffffffffffff#64))) (.f64 wK100)))
  -- y: [y, w, l, q, w0, l0, s, zl, zh, c, x]
  (.note (.rem "\ny = RN(s + l), d = RN(s + l - y): the sign of the error of y") <|
    .let_ "y" (.add64 (v# 5) (v# 1))
  -- d: [d, y, w, l, q, w0, l0, s, zl, zh, c, x]
  (.let_ "d" (.add64 (.sub64 (v# 6) (v# 0)) (v# 2))
  (.note (.rem "If |d| > |w| the truncation is y, or the number next to it toward zero when") <|
  .note (.rem "d has the other sign; else the accurate path") <|
    .ite (.ult (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))
      (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    (.ofBits64 (.isub (.bits64 (v# 1)) (.shr (.xor (.bits64 (v# 0)) (.bits64 (v# 1))) 63)))
    (.let_ "ux" (.bits64 (v# 11)) (acc _)))))))))))

/-- `exp2m1_in`, with the accurate path programs `accT` (the cold function on the word), `accS`,
`accP` and `accN`. -/
def inFn (kerIR : Ker64IR) (horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
    (loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64)
    (accT accS accP accN : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1DI :=
  ⟨name, inIRG (accT _) (smZIR horIR loIR accS) (Mathri.Expm1.emExpInIR kerIR accP accN)⟩

/-! ## The program is the model -/

theorem intRestInIR_eval {Γ : List Ty} (ux : BitVec 64) (ρ : Env Γ) :
    (intRestInIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      decide (intRIn ux = intM (ux &&& 0x7fffffffffffffff#64)) := by
  simp only [intRestInIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem intPairIR_eval {Γ : List Ty} (ux : BitVec 64) (ρ : Env Γ) :
    (intPairIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      ((intPair ux).1, (intPair ux).2, ()) := by
  simp only [intPairIR, intPair, intPW, intK, intM, intS, tagZ, tagIR, Exp.evalP, Env.get,
    decide_eq_true_eq, intVIR_eval]
  split_ifs <;> rfl

theorem exIInIR_eval {ex : Exp CrCtx .f64} {exF : Binary64 → Binary64}
    (he : ∀ (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      ex.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = exF a) (x : Binary64)
    (ax : BitVec 64) :
    (exIInIR ex).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x (.cons ax (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)))) =
      ((exIIn exF x).1, (exIIn exF x).2, ()) := by
  simp only [exIInIR, exIIn, intOKIn, tagZ, tagIR, Exp.evalP, Env.get, he, intRestInIR_eval,
    intPairIR_eval]
  by_cases h : wordOf x <<< 21 = 0#64
  · simp [h, wordOf]; split_ifs <;> rfl
  · simp [h, wordOf]

theorem inIRG_eval {tiny : Exp [.u64, .u64, .u64, .f64] .f64} {small ex : Exp CrCtx .f64}
    {tinyF smallF exF : Binary64 → Binary64}
    (ht : ∀ (x : Binary64) (ax : BitVec 64),
      tiny.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordOf x) (.cons ax (.cons (wordOf x)
        (.cons x .nil)))) = tinyF x)
    (hs : ∀ (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      small.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = smallF a)
    (he : ∀ (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      ex.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = exF a) (x : Binary64) :
    (inIRG tiny small ex).eval (.cons x .nil) =
      ((inG tinyF smallF exF x).1, (inG tinyF smallF exF x).2, ()) := by
  unfold inIRG inG inZ Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hs, ht, exIInIR_eval he, tagZ, tagIR,
    endsSIR_eval, Env.pushT, List.reverseAux, wordOf, d64]
  split_ifs
  all_goals first | (dsimp only; done) | (unfold Mathri.Expm1.mone64; dsimp only)

theorem smZIR_eval {horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64} {hor : Binary64 → Binary64}
    (hh : ∀ {Γ : List Ty} (x : Binary64) (ρ : Env Γ),
      (horIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = hor x)
    {loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64}
    {lo : Binary64 → Binary64 → Binary64 → Binary64}
    (hl : ∀ {Γ : List Ty} (x hx x2h : Binary64) (ρ : Env Γ),
      (loIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x2h (.cons hx (.cons x ρ))) =
        lo x hx x2h)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64} (ha : AccIR acc accF)
    {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (smZIR horIR loIR acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) =
      smZ hor lo accF x := by
  unfold AccIR at ha
  simp only [smZIR, smZ, smP, emZS, stepZ, Exp.evalP, Env.get, hl, Mathri.Expm1.emPolyIR_eval hh hl,
    Env.pushT, List.reverseAux, decide_eq_true_eq, ha, Mathri.Expm1.emAbs]
  rfl

set_option maxRecDepth 4000 in
theorem inFn_run {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker)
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
    (inFn kerIR horIR loIR accT accS accP accN name).run x = inF ker hor lo accTF accSF accPF accNF x := by
  have hT' := hT
  unfold AccIR at hT'
  have := inIRG_eval (tiny := accT _) (small := smZIR horIR loIR accS)
    (ex := Mathri.Expm1.emExpInIR kerIR accP accN) (tinyF := fun x => accTF (wordOf x))
    (smallF := smZ hor lo accSF) (exF := emExpZ ker accPF accNF) (fun x ax => hT' _ _ _)
    (fun a ρ => smZIR_eval hh hl hS a ρ) (fun a ρ => ?_) x
  · unfold Fn1DI.run inFn inF
    simp only [this]
  · unfold AccIR at hP hN
    simp only [Mathri.Expm1.emExpInIR, emExpZ, emZS, stepZ, Exp.evalP,
      Mathri.Expm1.emExpIR_eval hk, Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq, hP, hN,
      Mathri.Expm1.emFin_xor]

end Mathri.Exp2m1
