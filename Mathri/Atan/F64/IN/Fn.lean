/-
The binary64 `acos_in` as a MathriIR program, and its Lean model.

    |x| < 2^-55                → [RN(π/2), its successor]
    2^-55 ≤ |x| < 1            → the main path, then the ends endsSF(c, e) (`Mathri.F64.EndsS`)
    x = 1, x = -1              → [+0, +0], [RN(π), its successor]
    otherwise                  → [NaN, NaN]

The main path runs the fast path of `cr` (`Mathri.Atan.a64AcosFIR`): a double-double `(h, l)` around
`acos x`. With `y = RN(h + l)` and `d = (h - y) + l`, as in `log2_in` (`Mathri.Log2.l64InFast`):

    |y|·2^-62 < |d|   → c = y, e = bits(d)
    otherwise         → c = the accurate path on bits(x), e = bits(c)

The accurate path truncates (`Mathri.Atan.F64.IN.AccOut`): `c` is `RZ(acos x)`, and `acos x - c` is
positive. Without FMA (`fm = false`) the fast path is `cr`'s FMA-free one.

The selection (`arc64InSel`), the pairs and the ends are shared with `atan_in` and `asin_in`
(`Mathri.Atan.F64.IN.FnAtan`, `FnAsin`), whose fast paths compute `f(|x|)` and take the sign of `x`
on both words (`arcSgnPair`).
-/
module

public import Mathri.Atan.F64.CR.FnRun
public import Mathri.Log2.F64.IN.Fn
public import Mathri.F64.EndsSIR
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The word of the successor of `RN(π/2)`. -/
def wPI2hU : Nat := 0x3ff921fb54442d19

/-- The word of the successor of `RN(π)`. -/
def wPIhU : Nat := 0x400921fb54442d19

/-- The word of `-RN(π/2)`. -/
def wNPI2h : Nat := 0xbff921fb54442d18

/-- The word of the predecessor of `-RN(π/2)`. -/
def wNPI2hU : Nat := 0xbff921fb54442d19

/-! ## The Lean model -/

/-- The fast path's test on `k = (h, l)`: `(y, bits(d))`, or `(ca, bits(ca))` for the accurate
path's result `ca`. -/
def arc64InSel (k : Binary64 × Binary64) (ca : Binary64) : Binary64 × BitVec 64 :=
  let y := k.1 + k.2
  let d := k.1 - y + k.2
  if Mathri.Exp2.absF y * d64 Mathri.Exp2.wE62 < Mathri.Exp2.absF d then
    (y, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d))
  else Mathri.Log2.withBits ca

/-- The fast path's pair `k` with the sign of `x` on both words. -/
def arcSgnPair (k : Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  (a64Sgn k.1 x, a64Sgn k.2 x)

/-- The main path of `acos_in` on `x`, `2^-55 ≤ |x| < 1`: `(c, e)`. -/
def acos64InMainF (fm : Bool) (W : A64CRWords) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × BitVec 64 :=
  arc64InSel (a64AcosF fm W (d64 (absW x).toNat) (!decide ((bits64 x).toNat < 2 ^ 63))) (acc (bits64 x))

/-- `acos_in`, around the accurate path `acc`. -/
def acos64InF (fm : Bool) (W : A64CRWords) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3c80000000000000 then (d64 wPI2h, d64 wPI2hU)
    else endsSF (acos64InMainF fm W acc x).1 (acos64InMainF fm W acc x).2
  else if (absW x).toNat < wOne64 + 1 then
    if (bits64 x).toNat < 2 ^ 63 then (d64 wZero64, d64 wZero64) else (d64 wPIh, d64 wPIhU)
  else (d64 wNaN64, d64 wNaN64)

/-! ## The program -/

section
variable {Γ : List Ty}

/-- The pair `(a, b)`. -/
def arcPairIR (a b : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) := .tcons a (.tcons b .tnil)

/-- The fast path's test on `k`, on `[ux, …]`, with the accurate path `acc` on `ux`. -/
def arc64InSelIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (k : Exp (.u64 :: Γ) (.tup [.f64, .f64])) :
    Exp (.u64 :: Γ) (.tup [.f64, .u64]) :=
  -- [l, h, ux, …]
  .unpack (names := ["h", "l"]) k
  -- [y, l, h, ux, …]
  (.note (.rem "Rounding test on the double-double (h, l) of the fast path: y = RN(h + l), and") <|
   .note (.rem "d is what y misses of h + l.") <|
  .let_ "y" (.add64 (v# 1) (v# 0))
  -- [d, y, l, h, ux, …]
  (.let_ "d" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    (.note (.rem "If |d| > |y| * 2^-62, d exceeds the error of h + l, so its sign is the side") <|
     .note (.rem "of y on which the function value lies: return y and the word of d. Otherwise") <|
     .note (.rem "take the accurate path: its result c is the value rounded toward zero.") <|
    .ite (.lt64 (.mul64 (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
          (.f64 Mathri.Exp2.wE62))
        (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))))
      (.tcons (v# 1) (.tcons (.bits64 (v# 0)) .tnil))
      (Mathri.Log2.withBitsIR (.let_ "ux" (v# 4) (acc _))))))

theorem arc64InSelIR_eval {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF)
    (k : Exp (.u64 :: Γ) (.tup [.f64, .f64])) (x : Binary64) (ρ : Env Γ) {H L : Binary64}
    (hk : k.evalP a64Pool (.cons (bits64 x) ρ) = (H, L, ())) :
    (arc64InSelIR acc k).evalP a64Pool (.cons (bits64 x) ρ) =
      ((arc64InSel (H, L) (accF (bits64 x))).1, (arc64InSel (H, L) (accF (bits64 x))).2, ()) := by
  unfold arc64InSelIR arc64InSel
  rw [a64unpack_eval, hk]
  unfold ArcAccIR at hacc
  simp only [Exp.evalP, Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq, hacc,
    Mathri.Log2.withBitsIR_eval, Mathri.Log2.withBits, Mathri.Exp2.absF]
  by_cases hc : Mathri.Exp2.absF (H + L) * d64 Mathri.Exp2.wE62 < Mathri.Exp2.absF (H - (H + L) + L) <;>
  · simp only [Mathri.Exp2.absF] at hc
    simp only [hc, ↓reduceIte]

/-- The ends `endsSF c e` of a main path `m` giving `(c, e)`. -/
def arcEndsIR (m : Exp Γ (.tup [.f64, .u64])) : Exp Γ (.tup [.f64, .f64]) :=
  .unpack (names := ["c", "e"]) m Mathri.F64.endsSIR

theorem arcEndsIR_eval (m : Exp Γ (.tup [.f64, .u64])) (ρ : Env Γ) {c : Binary64} {e : BitVec 64}
    (hm : m.evalP a64Pool ρ = (c, e, ())) :
    (arcEndsIR m).evalP a64Pool ρ = ((endsSF c e).1, (endsSF c e).2, ()) := by
  show Mathri.F64.endsSIR.evalP a64Pool (Env.pushT (m.evalP a64Pool ρ) ρ) = _
  rw [hm]
  exact Mathri.F64.endsSIR_eval c e ρ

/-- The pair `k` with the sign of `ux` on both words, on `[ux, …]`. -/
def sgnPairIR (k : Exp (.u64 :: Γ) (.tup [.f64, .f64])) : Exp (.u64 :: Γ) (.tup [.f64, .f64]) :=
  -- [l, h, ux, …]
  .unpack (names := ["h", "l"]) k
    (.note (.rem "f is odd: give both words of the pair the sign of x.") <|
    arcPairIR (a64SgnIR (v# 1) (v# 2)) (a64SgnIR (v# 0) (v# 2)))

theorem sgnPairIR_eval (k : Exp (.u64 :: Γ) (.tup [.f64, .f64])) (x : Binary64) (ρ : Env Γ)
    {H L : Binary64} (hk : k.evalP a64Pool (.cons (bits64 x) ρ) = (H, L, ())) :
    (sgnPairIR k).evalP a64Pool (.cons (bits64 x) ρ) =
      ((arcSgnPair (H, L) x).1, (arcSgnPair (H, L) x).2, ()) := by
  unfold sgnPairIR
  rw [a64unpack_eval, hk]
  rfl

end

/-- `acos_in` with FMA in the fast path (`fm`) or without. -/
def acos64InIR (fm : Bool) (W : A64CRWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.note (.rem "acos_in: the interval [lo, hi] of binary64 around acos x.") <|
              .note (.rem "ux: the bits of x; ax: those of |x|.")
      (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.note (.rem "|x| < 2^-55: acos x is between RN(pi/2) and the next binary64.") <|
        (.ult (v# 0) (.word 0x3c80000000000000#64)))
      (arcPairIR (.f64 wPI2h) (.f64 wPI2hU))
      -- [ux, ax, ux, x], then [a, ux, ax, ux, x] for the fast path
      (.let_ "ux" (v# 1) (arcEndsIR (arc64InSelIR acc (.let_ "a"
        (.note (.rem "\nMain path, |x| < 1: the fast path of acos gives a double-double around") <|
         .note (.rem "acos x; then the rounding test, and the two ends from its result.")
            (.ofBits64 (v# 1)))
        (a64AcosFIR fm W))))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.note (.rem "\n|x| = 1: acos 1 = 0 exactly; acos -1 = pi lies between RN(pi) and") <|
             .note (.rem "the next binary64.")
          (.ult (v# 1) (.word 0x8000000000000000#64))) (arcPairIR (.f64 wZero64) (.f64 wZero64))
        (arcPairIR (.f64 wPIh) (.f64 wPIhU)))
      (.let_ "nan" (.note (.rem "\n|x| > 1 or NaN: both ends are NaN.")
          (.ofBits64 (.word 0x7ff8000000000000#64)))
        (arcPairIR (v# 0) (v# 0))))))

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

private theorem acos64InIR_eval (W : A64CRWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (x : Binary64) :
    (acos64InIR fm W acc).evalP a64Pool (.cons x .nil) =
      ((acos64InF fm W accF x).1, (acos64InF fm W accF x).2, ()) := by
  unfold acos64InIR acos64InF
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3c80000000000000
    · iteT h3; rw [ite_eq_left h3]; rfl
    · iteF h3; rw [ite_eq_right h3, a64let_eval]
      exact arcEndsIR_eval _ _ (arc64InSelIR_eval hacc _ x _
        ((a64let_eval _ _ _ _).trans (a64AcosFIR_eval (fm := fm) _ W _ (bits64 x) _)))
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]
      by_cases hs : (bits64 x).toNat < 2 ^ 63
      · iteT hs; rw [ite_eq_left hs]; rfl
      · iteF hs; rw [ite_eq_right hs]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

/-- `acos_in` as a function. -/
def acos64InFn (fm : Bool) (W : A64CRWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) :
    Fn1DI :=
  ⟨name, acos64InIR fm W acc⟩

theorem acos64InFn_run (W : A64CRWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (name : String) (x : Binary64) :
    (acos64InFn fm W acc name).run x = acos64InF fm W accF x := by
  rw [Fn1DI.run, show (acos64InFn fm W acc name).body = acos64InIR fm W acc from rfl, Exp.eval,
    acos64InIR_eval W hacc x]

end Mathri.Atan
