/-
The binary64 `expm1_in` as a MathriIR program, and its Lean model: `cr`'s shell, paths and words
(`Mathri.Expm1.F64.Fn`), with the step toward zero of the interval versions in place of Ziv's test
and of the rounding (`emZS`, as `Mathri.Sinh.zStepWF`), and the ends `endsSF z (bits z)` of a
truncation `z` (`Mathri.F64.EndsS`):

    ux = bits(x), ax = ux without its sign
    x not finite                       → [-1, -1] for -∞, [x, x] for +∞ and NaN
    ax < 2^-54                         → endsSF(x, ax): [x, x] at ±0, else [x, the next above]
    otherwise                          → endsSF(z, bits z), with z:
      ax < 1/16                        → the polynomial path (s, l, w), then the step
      1/16 ≤ x < 0x1.62e42fefa39fp9    → the exp path (s, l, w, K), then the step, scaled by 2^ie
                                         through the word and with the sign of x
      x ≥ 0x1.62e42fefa39fp9           → the largest finite binary64
      -0x1.2b708872320e2p5 < x ≤ -1/16 → the exp path
      x ≤ -0x1.2b708872320e2p5         → -1 + 2^-53

The step on `(w, s, l)`: `y = s + l`, `d = (s - y) + l`; when `|d| > |w|`, `stepZ y d` (`y`, or the
binary64 next to it toward zero when `d` has the other sign), else the accurate path of the range
on `ux`, which returns the truncation itself.
-/
module

public import Mathri.Expm1.F64.Fn
public import Mathri.F64.EndsS
public import Mathri.F64.EndsSIR
public import Mathri.F64.EndsZ

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.Exp2 Mathri.F64 FloatLib.Floats

/-- The largest finite binary64, the truncation of `e^x - 1` from `1024·log 2` up. -/
def wMaxZ : Nat := 0x7fefffffffffffff
/-- `-1 + 2^-53`, the truncation of `e^x - 1` from the lower end down. -/
def wM1Z : Nat := 0xbfefffffffffffff

/-! ## The Lean model -/

/-- The step on `(W, h, l)`: `fin y (bits d)` when `|d| > |W|` (on the magnitude words), else
`acc`. -/
def emZS (fin : Binary64 → BitVec 64 → Binary64) (acc : Binary64) (W h l : Binary64) : Binary64 :=
  let y := h + l
  let d := h - y + l
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits W) &&& 0x7fffffffffffffff#64).toNat <
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d) &&& 0x7fffffffffffffff#64).toNat then
    fin y (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d))
  else acc

/-- The truncation on the polynomial path, with the accurate path `accS`. -/
def emPolyZ (hor : Binary64 → Binary64) (lo : Binary64 → Binary64 → Binary64 → Binary64)
    (accS : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  let p := emPolyP hor lo x
  emZS stepZ (accS (wordOf x)) p.2.2 p.1 p.2.1

/-- The truncation on the exp path, with the accurate paths `accP` (`x > 0`) and `accN`. -/
def emExpZ (ker : Ker64) (accP accN : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  let p := emExpP ker x
  emZS (fun y d => emFin x p.2.2.2 (stepZ y d))
    (if (wordOf x).toNat < (0x8000000000000000#64).toNat then accP (wordOf x) else accN (wordOf x))
    p.2.2.1 p.1 p.2.1

/-- The truncation `z` on a finite `x` from `2^-54` up in magnitude. -/
def emInZ (poly ex : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if ((wordOf x) &&& 0x7fffffffffffffff#64).toNat < wPolyE.toNat then poly x
  else if 0 < ((if ((wordOf x) &&& 0x7fffffffffffffff#64).toNat < wLoAbsE.toNat then 1#64 else 0#64) |||
      (if (wordOf x).toNat < wHiE.toNat then 1#64 else 0#64)).toNat then ex x
  else if (wordOf x).toNat < (0x8000000000000000#64).toNat then d64 wMaxZ
  else d64 wM1Z

/-- The whole function around the two truncations. -/
def emInG (poly ex : Binary64 → Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if ((wordOf x) &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat then
    if ((wordOf x) &&& 0x7fffffffffffffff#64).toNat < wTinyE.toNat then
      endsSF x ((wordOf x) &&& 0x7fffffffffffffff#64)
    else endsSF (emInZ poly ex x) (wordOf (emInZ poly ex x))
  else if wordOf x = 0xfff0000000000000#64 then (mone64, mone64) else (x, x)

/-- `expm1_in`, around a kernel, a Horner scheme, a product error and three accurate paths. -/
def em64InF (ker : Ker64) (hor : Binary64 → Binary64) (lo : Binary64 → Binary64 → Binary64 → Binary64)
    (accS accP accN : BitVec 64 → Binary64) : Binary64 → Binary64 × Binary64 :=
  emInG (emPolyZ hor lo accS) (emExpZ ker accP accN)

/-! ## The program -/

/-- The whole program around the two truncations. -/
def emInIRG (poly ex : {Γ : List Ty} → Exp (.f64 :: Γ) .f64) : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "expm1_in: the interval [lo, hi] around e^x - 1. z below is its truncation") <|
  .note (.rem "toward zero, from which the two ends follow.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, x]
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.note (.rem "|x| < 2^-54: the truncation is x itself.") <|
     .ite (.ult (v# 0) (.word wTinyE))
      (.let_ "z" (v# 2) (.let_ "uz" (v# 1) endsSIR))
      (.note (.rem "z: polynomial path for |x| < 1/16; exp path for |x| < 0x1.2b708872320e2p5") <|
       .note (.rem "or x below 1024*log(2); else the largest double (x > 0) or -1 + 2^-53.") <|
       .let_ "z"
        (.ite (.ult (v# 0) (.word wPolyE)) (.let_ "x" (v# 2) poly)
          (.let_ "zero" (.word 0#64)
          (.let_ "one" (.word 1#64)
          (.let_ "small" (.ite (.ult (v# 2) (.word wLoAbsE)) (v# 0) (v# 1))
          (.let_ "below" (.ite (.ult (v# 4) (.word wHiE)) (v# 1) (v# 2))
          (.ite (.ult (v# 3) (.or (v# 1) (v# 0)))
            (.let_ "x" (v# 6) ex)
            (.ite (.ult (v# 5) (.word 0x8000000000000000#64)) (.f64 wMaxZ) (.f64 wM1Z))))))))
        (.let_ "uz" (.bits64 (v# 0)) endsSIR)))
    (.note (.rem "x not finite: [-1, -1] for -inf, [x, x] for +inf and NaN.") <|
     .ite (.eq (v# 1) (.word 0xfff0000000000000#64))
      (.tcons (.f64 0xbff0000000000000) (.tcons (.f64 0xbff0000000000000) .tnil))
      (.tcons (v# 2) (.tcons (v# 2) .tnil)))))

theorem emInIRG_eval {poly ex : {Γ : List Ty} → Exp (.f64 :: Γ) .f64} {polyF exF : Binary64 → Binary64}
    (hp : ∀ {Γ : List Ty} (a : Binary64) (ρ : Env Γ),
      (poly (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = polyF a)
    (he : ∀ {Γ : List Ty} (a : Binary64) (ρ : Env Γ),
      (ex (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = exF a) (x : Binary64) :
    (emInIRG poly ex).eval (.cons x .nil) = ((emInG polyF exF x).1, (emInG polyF exF x).2, ()) := by
  unfold emInIRG emInG emInZ Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hp, he, endsSIR_eval]
  by_cases h1 : (wordOf x &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat
  · simp only [wordOf] at h1; simp only [h1, ↓reduceIte]
    by_cases h2 : (wordOf x &&& 0x7fffffffffffffff#64).toNat < wTinyE.toNat
    · simp only [wordOf] at h2; simp only [h2, ↓reduceIte]
    · simp only [wordOf] at h2; simp only [h2, ↓reduceIte]; rfl
  · simp only [wordOf] at h1; simp only [h1, ↓reduceIte]
    by_cases h3 : wordOf x = 0xfff0000000000000#64
    · simp only [wordOf] at h3; simp only [h3, ↓reduceIte]; rfl
    · simp only [wordOf] at h3; simp only [h3, ↓reduceIte]

/-- The polynomial path to its truncation, on `x` on top of the context. -/
def emPolyInIR (horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
    (loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64)
    (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [w, l, s, x, …]
  .unpack (names := ["s", "l", "w"]) (emPolyIR horIR loIR)
  -- y: [y, w, l, s, x, …]
  (.note (.rem "y + tail = s + l; d is that tail. If |d| > w the sign of d is certain, and y") <|
   .note (.rem "(or its neighbour toward zero when d has the other sign) is the truncation.") <|
   .note (.rem "Else the accurate path on the word of x.") <|
   .let_ "y" (.add64 (v# 2) (v# 1))
  -- d: [d, y, w, l, s, x, …]
  (.let_ "d" (.add64 (.sub64 (v# 3) (v# 0)) (v# 2))
  (.ite (.ult (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))
      (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    (.ofBits64 (.isub (.bits64 (v# 1)) (.shr (.xor (.bits64 (v# 0)) (.bits64 (v# 1))) 63)))
    (.let_ "u" (.bits64 (v# 5)) (acc _)))))

/-- The exp path to its truncation, on `x` on top of the context. -/
def emExpInIR (kerIR : Ker64IR) (accP accN : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.f64 :: Γ) .f64 :=
  -- [K, w, l, s, x, …]
  .unpack (names := ["s", "l", "w", "K"]) (emExpIR kerIR)
  -- y: [y, K, w, l, s, x, …]
  (.note (.rem "The same step on the exp path; z is then scaled by 2^ie and gets the sign of x.") <|
   .let_ "y" (.add64 (v# 3) (v# 2))
  -- d: [d, y, K, w, l, s, x, …]
  (.let_ "d" (.add64 (.sub64 (v# 4) (v# 0)) (v# 3))
  (.ite (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
      (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    -- z: [z, d, y, K, w, l, s, x, …]
    (.let_ "z" (.ofBits64 (.isub (.bits64 (v# 1)) (.shr (.xor (.bits64 (v# 0)) (.bits64 (v# 1))) 63)))
      (.ofBits64 (.xor (.iadd (.bits64 (v# 0)) (v# 3))
        (.and (.bits64 (v# 7)) (.word 0x8000000000000000#64)))))
    (.let_ "u" (.bits64 (v# 6))
      (.ite (.ult (v# 0) (.word 0x8000000000000000#64)) (accP _) (accN _))))))

/-- `expm1_in`. -/
def em64InFn (kerIR : Ker64IR) (horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
    (loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64)
    (accS accP accN : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1DI :=
  ⟨name, emInIRG (fun {_} => emPolyInIR horIR loIR accS) (fun {_} => emExpInIR kerIR accP accN)⟩

theorem em64InFn_run {kerIR : Ker64IR} {ker : Ker64} (hk : Ker64IR.Eval kerIR ker)
    {horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64} {hor : Binary64 → Binary64}
    (hh : ∀ {Γ : List Ty} (x : Binary64) (ρ : Env Γ),
      (horIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = hor x)
    {loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64}
    {lo : Binary64 → Binary64 → Binary64 → Binary64}
    (hl : ∀ {Γ : List Ty} (x hx x2h : Binary64) (ρ : Env Γ),
      (loIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x2h (.cons hx (.cons x ρ))) =
        lo x hx x2h)
    {accS accP accN : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accSF accPF accNF : BitVec 64 → Binary64} (hS : AccIR accS accSF) (hP : AccIR accP accPF)
    (hN : AccIR accN accNF) (name : String) (x : Binary64) :
    (em64InFn kerIR horIR loIR accS accP accN name).run x = em64InF ker hor lo accSF accPF accNF x := by
  unfold AccIR at hS hP hN
  have := emInIRG_eval (poly := fun {_} => emPolyInIR horIR loIR accS)
    (ex := fun {_} => emExpInIR kerIR accP accN)
    (polyF := emPolyZ hor lo accSF) (exF := emExpZ ker accPF accNF)
    (fun {Γ} a ρ => ?_) (fun {Γ} a ρ => ?_) x
  · unfold Fn1DI.run em64InFn em64InF
    simp only [this]
  · simp only [emPolyInIR, emPolyZ, emZS, stepZ, Exp.evalP, emPolyIR_eval hh hl, Env.pushT,
      List.reverseAux, Env.get, decide_eq_true_eq, hS]
  · simp only [emExpInIR, emExpZ, emZS, stepZ, Exp.evalP, emExpIR_eval hk, Env.pushT,
      List.reverseAux, Env.get, decide_eq_true_eq, hP, hN, emFin_xor]

end Mathri.Expm1
