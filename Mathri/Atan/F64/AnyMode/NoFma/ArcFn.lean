/-
**The binary64 `asin` and `acos` in every rounding mode without FMA**, on the kernel `Mathri.Atan.anfK`: the
reduction of `Mathri.Atan.arQ` with `1 - a²` from a product and Dekker's error of it, and the two
residuals that cancel by `anfE`. `anfAsinHL` and `anfAcosHL` compute on `|x|` held in `[2^-27, 1)`, so
every input runs the same operations. The `_cr` and `_pN` endings are those of the programs with FMA.
-/
module

public import Mathri.Atan.F64.AnyMode.ArcFn
public import Mathri.Atan.F64.AnyMode.AcosFn
public import Mathri.Atan.F64.AnyMode.NoFma.Kernel
public import Mathri.F64.ModeEnds
public import Mathri.F64.TinyStep
public import Mathri.Atan.F64.AnyMode.NoFma.Guard

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000

/-! ## The reduction -/

/-- `arQB` without FMA. -/
noncomputable def anfArQB (m : Mode) (lo : Bool) (a y z : Binary64) : Binary64 × Binary64 :=
  let p := ExecFloat.Binary.mul y y m
  let wh := ExecFloat.Binary.sub z p m
  let wl := ExecFloat.Binary.sub (ExecFloat.Binary.sub (ExecFloat.Binary.sub z wh m) p m)
    (dkPM m y y p) m
  let sh := ExecFloat.Binary.sqrt wh m
  let ish := ExecFloat.Binary.mul sh (ExecFloat.Binary.div (d64 wOne64) wh m) m
  let sl := ExecFloat.Binary.mul (ExecFloat.Binary.add (anfE m (-sh) sh wh) wl m)
    (ExecFloat.Binary.mul (d64 wArHalf) ish m) m
  let ia := ExecFloat.Binary.div (d64 wOne64) a m
  let num := if lo then a else sh
  let den := if lo then sh else a
  let R := if lo then ish else ia
  let qh := ExecFloat.Binary.mul num R m
  let rem := anfE m (-qh) den num
  (qh, ExecFloat.Binary.mul (if lo then maM m false (-qh) sl rem
    else ExecFloat.Binary.add rem sl m) R m)

/-- `arQ` without FMA. -/
noncomputable def anfArQ (m : Mode) (a : Binary64) : Binary64 × Binary64 :=
  let u := ExecFloat.Binary.sub (d64 wOne64) a m
  if (bits64 a).toNat < wArMid then anfArQB m true a a (d64 wOne64)
  else anfArQB m false a u (ExecFloat.Binary.add u u m)

/-- `arK` without FMA. -/
noncomputable def anfArK (m : Mode) (a : Binary64) : Binary64 × Binary64 :=
  anfK m (anfArQ m a).1 (anfArQ m a).2

/-- The word `|x|` held in `[2^-27, 1 - 2^-53]`. -/
def anfArcClamp (ax : BitVec 64) : BitVec 64 :=
  if ax.toNat < (0x3e40000000000000#64).toNat then 0x3e40000000000000#64
  else if ax.toNat < (0x3ff0000000000000#64).toNat then ax else 0x3fefffffffffffff#64

/-- `|x|`, held in `[2^-27, 1)`. -/
noncomputable def anfArcA (x : Binary64) : Binary64 :=
  d64 (anfArcClamp (bits64 x &&& 0x7fffffffffffffff#64)).toNat

/-- `asinHL` without FMA. -/
noncomputable def anfAsinHL (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let a := anfArcA x
  let k := anfArK m a
  let c := if (bits64 a).toNat < wArMid then arComb m (d64 wZero64) (d64 wZero64) k.1 k.2
    else arComb m (d64 wPI2h) (d64 wPI2l) (-k.1) (-k.2)
  (a64Sgn c.1 x, a64Sgn c.2 x)

/-- `acosHL` without FMA. -/
noncomputable def anfAcosHL (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let a := anfArcA x
  let k := anfArK m a
  let c :=
    if (bits64 x).toNat < (0x8000000000000000#64).toNat then
      if (bits64 a).toNat < wArMid then arComb m (d64 wPI2h) (d64 wPI2l) (-k.1) (-k.2)
      else arComb m (d64 wZero64) (d64 wZero64) k.1 k.2
    else
      if (bits64 a).toNat < wArMid then arComb m (d64 wPI2h) (d64 wPI2l) k.1 k.2
      else arComb m (d64 wPIh) (d64 wPIl) (-k.1) (-k.2)
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat then
    (d64 wPI2h, ExecFloat.Binary.sub (d64 wPI2l) x m)
  else c

/-! ## The endings -/

/-- `asin` rounded, or NaN, for `2^-1020 ≤ |x| < 1`. -/
noncomputable def anfAsinCR (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat then subStepM m true x
  else
    let hl := anfAsinHL m x
    zivDDN m (ExecFloat.Binary.ofNatBits wAmE) hl.1 hl.2

/-- `arccos x` rounded, below `2^-55`: `x` stays between the same two neighbours of `pi/2 - x`. -/
noncomputable def anfAcosTiny (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.add (d64 wPI2h) (ExecFloat.Binary.sub (d64 wPI2l) x m) m

/-- `acos` rounded, or NaN, for `|x| < 1`. -/
noncomputable def anfAcosCR (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c80000000000000#64).toNat then anfAcosTiny m x
  else
    let hl := anfAcosHL m x
    zivDDN m (ExecFloat.Binary.ofNatBits wAmE) hl.1 hl.2

/-- The faithful `asin` on every finite `x`. -/
noncomputable def anfAsinF (m : Mode) (x : Binary64) : Binary64 :=
  let hl := anfAsinHL m x
  let r := guardDD m hl.1 hl.2
  let r1 := if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat then x else r
  let one := fixDD m (a64Sgn (d64 wPI2h) x) (a64Sgn (d64 wPI2l) x)
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000000#64).toNat then r1
  else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000001#64).toNat then one
  else d64 wNaN64

/-- The faithful `acos` on every finite `x`. -/
noncomputable def anfAcosF (m : Mode) (x : Binary64) : Binary64 :=
  let hl := anfAcosHL m x
  let r := guardDD m hl.1 hl.2
  let pi := fixDD m (d64 wPIh) (d64 wPIl)
  let one := if (bits64 x).toNat < (0x8000000000000000#64).toNat then d64 wZero64 else pi
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c80000000000000#64).toNat then anfAcosTiny m x
  else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000000#64).toNat then r
  else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000001#64).toNat then one
  else d64 wNaN64

/-! ## The programs -/

/-- The reduction and the kernel, on `[a]`. -/
def anfArKIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "For 2^-27 <= a < 1, in any rounding mode, without FMA: h + l ~ arctan of \
      a/sqrt(1 - a^2) below 0.7, of sqrt(1 - a^2)/a from there.\n1 - a^2 = z - y^2, with y = a, \
      z = 1 below 0.7 and y = 1 - a, z = 2 y (both exact) above.") <|
    .let_ "u" (.sub64 (.f64 wOne64) (v# 0))
  (.let_ "uu" (.add64 (v# 0) (v# 0))
  (.let_ "y" (.ite (arLo (v# 2)) (v# 2) (v# 1))
  (.let_ "z" (.ite (arLo (v# 3)) (.f64 wOne64) (v# 1))
  (.note (.rem "wh + wl = 1 - a^2: p = y^2 rounded, z - wh exact, and Dekker's error of p.") <|
    .let_ "p" (.mul64 (v# 1) (v# 1))
  (.let_ "wh" (.sub64 (v# 1) (v# 0))
  (.let_ "wl" (.sub64 (.sub64 (.sub64 (v# 2) (v# 0)) (v# 1)) (dkPCall (v# 3) (v# 3) (v# 1)))
  (.note (.rem "sh + sl = sqrt(wh + wl): wh - sh^2 is exact from the rounded square.") <|
    .let_ "sh" (.sqrt64 (v# 1))
  (.let_ "ish" (.mul64 (v# 0) (.div64 (.f64 wOne64) (v# 2)))
  (.let_ "msh" (.neg64 (v# 1))
  (.let_ "ps" (.mul64 (v# 0) (v# 2))
  (.let_ "sr" (.add64 (.add64 (v# 0) (v# 5)) (dkPCall (v# 1) (v# 3) (v# 0)))
  (.let_ "sl" (.mul64 (.add64 (v# 0) (v# 5)) (.mul64 (.f64 wArHalf) (v# 3)))
  (.note (.rem "\nThe quotient num/den, den = sh + sl below 0.7 and num = sh + sl above, with R ~ \
      1/den: qh = num R, ql = the remainder times R.") <|
    .let_ "ia" (.div64 (.f64 wOne64) (v# 13))
  (.let_ "num" (.ite (arLo (v# 14)) (v# 14) (v# 6))
  (.let_ "den" (.ite (arLo (v# 15)) (v# 7) (v# 15))
  (.let_ "R" (.ite (arLo (v# 16)) (v# 7) (v# 2))
  (.let_ "qh" (.mul64 (v# 2) (v# 0))
  (.let_ "mq" (.neg64 (v# 0))
  (.let_ "pr" (.mul64 (v# 0) (v# 3))
  (.let_ "rem" (.add64 (.add64 (v# 0) (v# 5)) (dkPCall (v# 1) (v# 4) (v# 0)))
  (.let_ "c1" (.add64 (.mul64 (v# 2) (v# 8)) (v# 0))
  (.let_ "c2" (.add64 (v# 1) (v# 9))
  (anfCall (v# 5) (.mul64 (.ite (arLo (v# 23)) (v# 1) (v# 0)) (v# 6))
    (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))))))))))))))))))))

theorem anfArKIR_evalM (m : Mode) (pool : Nat → Binary32) (a : Binary64) :
    anfArKIR.evalM m pool (.cons a .nil) = ((anfArK m a).1, (anfArK m a).2, ()) := by
  unfold anfArKIR anfArK anfArQ
  by_cases h : (bits64 a).toNat < wArMid
  · have h' : decide ((bits64 a).toNat < (0x3fe6666666666666#64).toNat) = true := decide_eq_true h
    simp only [Exp.evalM, Env.get, anfCall_evalM, dkPCall_evalM, arLo, h, h', anfArQB, anfE,
      maM, d64, ↓reduceIte, Bool.false_eq_true]
  · have h' : decide ((bits64 a).toNat < (0x3fe6666666666666#64).toNat) = false :=
      decide_eq_false h
    simp only [Exp.evalM, Env.get, anfCall_evalM, dkPCall_evalM, arLo, h, h', anfArQB, anfE,
      d64, ↓reduceIte, Bool.false_eq_true]

/-- `(h, l)` by a call of `atan_red_any_nf` on `a`, then `body` on `[l, h, …]`. -/
def anfArCall {Γ : List Ty} {t : Ty} (a : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t) : Exp Γ t :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"])
    (.call (ps := [.f64]) (params := ["a"]) "atan_red_any_nf" .hot anfArKIR (.tcons a .tnil)) body

theorem anfArCall_evalM {Γ : List Ty} {t : Ty} (a : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (anfArCall a body).evalM m pool ρ =
      body.evalM m pool (.cons (anfArK m (a.evalM m pool ρ)).2
        (.cons (anfArK m (a.evalM m pool ρ)).1 ρ)) :=
  arPair_evalM "atan_red_any_nf" "a" anfArKIR a body m pool ρ _ _ (anfArKIR_evalM m pool _)

/-- The clamped `|x|`, on `[ax, …]`. -/
def anfArcClampIR {Γ : List Ty} : Exp (.u64 :: Γ) .f64 :=
  .ofBits64 (.ite (.ult (v# 0) (.word 0x3e40000000000000#64)) (.word 0x3e40000000000000#64)
    (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64)) (v# 0) (.word 0x3fefffffffffffff#64)))

theorem anfArcClampIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (ax : BitVec 64)
    (ρ : Env Γ) : (anfArcClampIR (Γ := Γ)).evalM m pool (.cons ax ρ) = d64 (anfArcClamp ax).toNat := by
  unfold anfArcClampIR anfArcClamp
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]

/-- `anfAsinHL`, on `[x]`. -/
def anfAsinHLIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "In any rounding mode, without FMA: h + l ~ arcsin x, for 2^-27 <= |x| < 1.") <|
    .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.let_ "a" anfArcClampIR
  (anfArCall (v# 0)
    -- [kl, kh, a, ax, x]
    (.note (.rem "arcsin a = atan below 0.7, pi/2 - atan above: C + H.") <|
      .let_ "nh" (.neg64 (v# 1))
    (.let_ "nl" (.neg64 (v# 1))
    (.let_ "H" (.ite (arLo (v# 4)) (v# 3) (v# 1))
    (.let_ "L" (.ite (arLo (v# 5)) (v# 3) (v# 1))
    (.let_ "Ch" (.ite (arLo (v# 6)) (.f64 wZero64) (.f64 wPI2h))
    (.let_ "Cl" (.ite (arLo (v# 7)) (.f64 wZero64) (.f64 wPI2l))
    (.let_ "s" (.add64 (v# 1) (v# 3))
    (.note (.rem "arcsin is odd: the sign of x on both parts.") <|
      .tcons (amSgnIR (v# 0) (v# 11))
        (.tcons (amSgnIR (.add64 (.add64 (.sub64 (v# 2) (v# 0)) (v# 4)) (.add64 (v# 1) (v# 3)))
          (v# 11)) .tnil)))))))))))

theorem anfAsinHLIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    anfAsinHLIR.evalM m pool (.cons x .nil) = ((anfAsinHL m x).1, (anfAsinHL m x).2, ()) := by
  unfold anfAsinHLIR anfAsinHL anfArcA
  simp only [Exp.evalM, Env.get, anfArcClampIR_evalM, anfArCall_evalM, amSgnIR, arLo, arComb,
    wArMid, decide_eq_true_eq]
  by_cases h : (bits64 (d64 (anfArcClamp (bits64 x &&& 0x7fffffffffffffff#64)).toNat)).toNat <
      0x3fe6666666666666
  · simp only [h, ↓reduceIte, show (0x3fe6666666666666#64).toNat = 0x3fe6666666666666 from rfl]
    rfl
  · simp only [h, ↓reduceIte, show (0x3fe6666666666666#64).toNat = 0x3fe6666666666666 from rfl]
    rfl

/-- `anfAcosHL`, on `[x]`. -/
def anfAcosHLIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "In any rounding mode, without FMA: h + l ~ arccos x, for |x| < 1.") <|
    .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.let_ "a" anfArcClampIR
  (anfArCall (v# 0)
    -- [kl, kh, a, ax, x]
    (.note (.rem "arccos x = C + H: pi/2 -+ atan below 0.7; atan or pi - atan above.") <|
      .let_ "nh" (.neg64 (v# 1))
    (.let_ "nl" (.neg64 (v# 1))
    (.let_ "H1" (.ite (.ult (.bits64 (v# 6)) (.word 0x8000000000000000#64)) (v# 1) (v# 3))
    (.let_ "L1" (.ite (.ult (.bits64 (v# 7)) (.word 0x8000000000000000#64)) (v# 1) (v# 3))
    (.let_ "H2" (.ite (.ult (.bits64 (v# 8)) (.word 0x8000000000000000#64)) (v# 5) (v# 3))
    (.let_ "L2" (.ite (.ult (.bits64 (v# 9)) (.word 0x8000000000000000#64)) (v# 5) (v# 3))
    (.let_ "H" (.ite (arLo (v# 8)) (v# 3) (v# 1))
    (.let_ "L" (.ite (arLo (v# 9)) (v# 3) (v# 1))
    (.let_ "Cn" (.ite (.ult (.bits64 (v# 12)) (.word 0x8000000000000000#64))
      (.f64 wZero64) (.f64 wPIh))
    (.let_ "Ch" (.ite (arLo (v# 11)) (.f64 wPI2h) (v# 0))
    (.let_ "Dn" (.ite (.ult (.bits64 (v# 14)) (.word 0x8000000000000000#64))
      (.f64 wZero64) (.f64 wPIl))
    (.let_ "Cl" (.ite (arLo (v# 13)) (.f64 wPI2l) (v# 0))
    (.let_ "s" (.add64 (v# 2) (v# 5))
    (.let_ "e" (.add64 (.add64 (.sub64 (v# 3) (v# 0)) (v# 6)) (.add64 (v# 1) (v# 5)))
    (.note (.rem "Below 2^-27: arccos x = pi/2 - x up to x^3.") <|
      .let_ "tl" (.sub64 (.f64 wPI2l) (v# 18))
    (.tcons (.ite (.ult (v# 18) (.word 0x3e40000000000000#64)) (.f64 wPI2h) (v# 2))
      (.tcons (.ite (.ult (v# 18) (.word 0x3e40000000000000#64)) (v# 0) (v# 1))
        .tnil)))))))))))))))))))

theorem anfAcosHLIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    anfAcosHLIR.evalM m pool (.cons x .nil) = ((anfAcosHL m x).1, (anfAcosHL m x).2, ()) := by
  unfold anfAcosHLIR anfAcosHL anfArcA
  have e : wArMid = (0x3fe6666666666666#64).toNat := rfl
  simp only [Exp.evalM, Env.get, anfArcClampIR_evalM, anfArCall_evalM, arLo, arComb, e,
    decide_eq_true_eq]
  generalize d64 (anfArcClamp (bits64 x &&& 0x7fffffffffffffff#64)).toNat = a
  by_cases h : (bits64 a).toNat < (0x3fe6666666666666#64).toNat <;>
    by_cases hx : (bits64 x).toNat < (0x8000000000000000#64).toNat <;>
    by_cases ht : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat <;>
    simp only [h, hx, ht, ↓reduceIte]

/-- `(h, l)` by a call of `asin_hl_any_nf` on `x`, then `body` on `[l, h, …]`. -/
def anfAsinCall {Γ : List Ty} {t : Ty} (x : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t) :
    Exp Γ t :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"])
    (.call (ps := [.f64]) (params := ["x"]) "asin_hl_any_nf" .hot anfAsinHLIR (.tcons x .tnil)) body

theorem anfAsinCall_evalM {Γ : List Ty} {t : Ty} (x : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (anfAsinCall x body).evalM m pool ρ =
      body.evalM m pool (.cons (anfAsinHL m (x.evalM m pool ρ)).2
        (.cons (anfAsinHL m (x.evalM m pool ρ)).1 ρ)) :=
  arPair_evalM "asin_hl_any_nf" "x" anfAsinHLIR x body m pool ρ _ _ (anfAsinHLIR_evalM m pool _)

/-- `(h, l)` by a call of `acos_hl_any_nf` on `x`, then `body` on `[l, h, …]`. -/
def anfAcosCall {Γ : List Ty} {t : Ty} (x : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t) :
    Exp Γ t :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"])
    (.call (ps := [.f64]) (params := ["x"]) "acos_hl_any_nf" .hot anfAcosHLIR (.tcons x .tnil)) body

theorem anfAcosCall_evalM {Γ : List Ty} {t : Ty} (x : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (anfAcosCall x body).evalM m pool ρ =
      body.evalM m pool (.cons (anfAcosHL m (x.evalM m pool ρ)).2
        (.cons (anfAcosHL m (x.evalM m pool ρ)).1 ρ)) :=
  arPair_evalM "acos_hl_any_nf" "x" anfAcosHLIR x body m pool ρ _ _ (anfAcosHLIR_evalM m pool _)

/-- The rounded `asin`, `2^-1020 ≤ |x| < 1`. -/
def anfAsinCRFn (name : String) : Fn1D := ⟨name,
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3e40000000000000#64))
    (.note (.rem "|x| < 2^-27: arcsin x is just outside x.") (subStepIR true (.bits64 (v# 0)) (v# 0)))
    (anfAsinCall (v# 0) (zivDDNIR wAmE))⟩

theorem anfAsinCRFn_runM (name : String) (m : Mode) (x : Binary64) :
    (anfAsinCRFn name).runM m x = anfAsinCR m x := by
  unfold anfAsinCRFn Fn1D.runM anfAsinCR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs
  · exact subStepIR_evalM m _ true _ _ _ rfl
  · simp only [anfAsinCall_evalM, zivDDNIR_evalM, Exp.evalM, Env.get]

/-- `anfAcosTiny`, on `[x]`. -/
def anfAcosTinyIR : Exp [.f64] .f64 :=
  .note (.rem "|x| < 2^-55: arccos x and pi/2 - x lie between the same two neighbours.")
    (.add64 (.f64 wPI2h) (.sub64 (.f64 wPI2l) (v# 0)))

theorem anfAcosTinyIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    anfAcosTinyIR.evalM m pool (.cons x .nil) = anfAcosTiny m x := by
  simp only [anfAcosTinyIR, Exp.evalM, Env.get, anfAcosTiny, d64]

/-- The rounded `acos`, `|x| < 1`. -/
def anfAcosCRFn (name : String) : Fn1D := ⟨name,
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3c80000000000000#64))
    anfAcosTinyIR
  (.ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3e40000000000000#64))
      false)
    (.note (.rem "arccos x = pi/2 - x up to x^3 below 2^-27.") <|
      .let_ "h" (.f64 wPI2h) (.let_ "l" (.sub64 (.f64 wPI2l) (v# 1)) (zivDDNIR wAmE)))
    (anfAcosCall (v# 0) (zivDDNIR wAmE)))⟩

theorem anfAcosCRFn_runM (name : String) (m : Mode) (x : Binary64) :
    (anfAcosCRFn name).runM m x = anfAcosCR m x := by
  unfold anfAcosCRFn Fn1D.runM anfAcosCR
  simp only [Exp.evalM, Env.get, anfAcosTinyIR_evalM, decide_eq_true_eq]
  split_ifs with t h
  · rfl
  · have e : anfAcosHL m x = (d64 wPI2h, ExecFloat.Binary.sub (d64 wPI2l) x m) := by
      unfold anfAcosHL; exact ite_eq_left h
    rw [e, zivDDNIR_evalM]
  · simp only [anfAcosCall_evalM, zivDDNIR_evalM, Exp.evalM, Env.get]

/-- The faithful `asin` on every finite input. -/
def anfAsinFn (name : String) : Fn1D := ⟨name,
  .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3e40000000000000#64))
      false)
    (.note (.rem "asin x rounds to x or its neighbour below 2^-27.") (v# 0))
  (anfAsinCall (v# 0)
    -- [l, h, x]
    (.let_ "r" guardDDIR
    -- [r, l, h, x]
    (.let_ "ax" (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
    (.note (.rem "asin x rounds to x or its neighbour below 2^-27.") <|
      .let_ "r1" (.ite (.ult (v# 0) (.word 0x3e40000000000000#64)) (v# 4) (v# 1))
    -- [r1, ax, r, l, h, x]
    (.note (.rem "|x| = 1: +-pi/2.") <|
      .let_ "ph" (amSgnIR (.f64 wPI2h) (v# 5))
    (.let_ "pl" (amSgnIR (.f64 wPI2l) (v# 6))
    (.let_ "one" fixDDIR
    -- [one, pl, ph, r1, ax, r, l, h, x]
    (.note (.rem "NaN beyond 1.") <|
      .let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64))
    (.let_ "far" (.ite (.ult (v# 5) (.word 0x3ff0000000000001#64)) (v# 1) (v# 0))
    (.ite (.ult (v# 6) (.word 0x3ff0000000000000#64)) (v# 5) (v# 0)))))))))))⟩

theorem anfAsinFn_runM (name : String) (m : Mode) (x : Binary64) :
    (anfAsinFn name).runM m x = anfAsinF m x := by
  unfold anfAsinFn Fn1D.runM anfAsinF
  simp only [Exp.evalM, Env.get, anfAsinCall_evalM, fixDDIR_evalM, guardDDIR_evalM, amSgnIR,
    decide_eq_true_eq]
  by_cases h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat
  · have h1 : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000000#64).toNat :=
      h.trans (by decide)
    simp only [h, h1, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    rfl

/-- The faithful `acos` on every finite input. -/
def anfAcosFn (name : String) : Fn1D := ⟨name,
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3c80000000000000#64))
    anfAcosTinyIR
  (.ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3e40000000000000#64))
      false)
    (.note (.rem "arccos x = pi/2 - x up to x^3 below 2^-27.") <|
      .let_ "h" (.f64 wPI2h) (.let_ "l" (.sub64 (.f64 wPI2l) (v# 1)) guardDDIR))
  (anfAcosCall (v# 0)
    (.let_ "r" guardDDIR
    -- [r, l, h, x]
    (.let_ "ax" (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
    (.note (.rem "|x| = 1: +0 or pi.") <|
      .let_ "ph" (.f64 wPIh)
    (.let_ "pl" (.f64 wPIl)
    (.let_ "pi" fixDDIR
    -- [pi, pl, ph, ax, r, l, h, x]
    (.let_ "one" (.ite (.ult (.bits64 (v# 7)) (.word 0x8000000000000000#64)) (.f64 wZero64) (v# 0))
    (.note (.rem "NaN beyond 1.") <|
      .let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64))
    (.let_ "far" (.ite (.ult (v# 5) (.word 0x3ff0000000000001#64)) (v# 1) (v# 0))
    (.ite (.ult (v# 6) (.word 0x3ff0000000000000#64)) (v# 7) (v# 0))))))))))))⟩

theorem anfAcosFn_runM (name : String) (m : Mode) (x : Binary64) :
    (anfAcosFn name).runM m x = anfAcosF m x := by
  unfold anfAcosFn Fn1D.runM anfAcosF
  simp only [Exp.evalM, Env.get, anfAcosTinyIR_evalM, anfAcosCall_evalM, fixDDIR_evalM,
    guardDDIR_evalM, decide_eq_true_eq]
  by_cases t : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c80000000000000#64).toNat
  · simp only [t, ↓reduceIte]
  by_cases h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat
  · have h1 : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000000#64).toNat :=
      h.trans (by decide)
    have e : anfAcosHL m x = (d64 wPI2h, ExecFloat.Binary.sub (d64 wPI2l) x m) := by
      unfold anfAcosHL; exact ite_eq_left h
    simp only [t, h, h1, e, ↓reduceIte]
  · simp only [t, h, ↓reduceIte]
    rfl

end Mathri.Atan
