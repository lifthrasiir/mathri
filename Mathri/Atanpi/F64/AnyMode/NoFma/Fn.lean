/-
**The binary64 `atanpi`, `asinpi` and `acospi` in every rounding mode without FMA**: the double-doubles of
`Mathri.Atan.anfHL`, `anfAsinHL` and `anfAcosHL` times `1/π` (`ivMulN`). The arcs below `2^-27` of
`atan` and `asin` are `x - x³/3` and `x + x³/6`, and below `2^-890` the integer toward-zero value of
`|x|/π` (`atpTiny`).
* `anpF`, `ansF`, `ancF` are faithful on every finite input: the directed modes of every `_pN`
  (`Mathri.AltMode64`);
* `anpCR`, `ansCR`, `ancCR` are rounded in the mode or NaN: those of `_cr` (`Mathri.AltDir64`).
-/
module

public import Mathri.Atanpi.F64.AnyMode.ArcFn
public import Mathri.Atanpi.F64.AnyMode.NoFma.Mul
public import Mathri.F64.ModeEnds
public import Mathri.F64.TruncMul
public import Mathri.Atan.F64.AnyMode.NoFma.ArcFn
public import Mathri.Atan.F64.AnyMode.NoFma.Fn

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000

/-- The word of `-1/3`. -/
def wIvNThird : Nat := 0xbfd5555555555555

/-- The word of `2^-890`: from here on the products of the arc with `1/π` stay clear of underflow. -/
def wAnTiny : Nat := 0x0850000000000000

/-! ## The Lean models -/

/-- `w x³` for `2^-300 ≤ |x| < 2^-27`, and `0` elsewhere, where the cube would underflow or overflow. -/
noncomputable def anpCube (m : Mode) (w : Nat) (x : Binary64) : Binary64 :=
  let y := if ((bits64 x &&& 0x7fffffffffffffff#64) - 0x2d30000000000000#64).toNat <
      (0x1110000000000000#64).toNat then x else d64 wZero64
  ExecFloat.Binary.mul (ExecFloat.Binary.mul (ExecFloat.Binary.mul y y m) y m) (d64 w) m

/-- `±1/4` with the sign of `x`: `atanpi ±1`. -/
noncomputable def anpQuarter (x : Binary64) : Binary64 :=
  .ofNatBits (0x3fd0000000000000#64 ^^^ (bits64 x &&& 0x8000000000000000#64)).toNat

/-- `(h, l)` close to `arctan x`. -/
noncomputable def anpArc (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat then
    (x, anpCube m wIvNThird x)
  else anfHL m x

/-- The double-double of `atanpi x`. -/
noncomputable def anpHL (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  ivMulN m (anpArc m x).1 (anpArc m x).2

/-- `acospi x` rounded, for `|x| < 2^-53`: `1/2 - y` between the same two neighbours, `y = x`, or
`x/4` from `2^-54` on. -/
noncomputable def ancNear (m : Mode) (x : Binary64) : Binary64 :=
  let y := if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c90000000000000#64).toNat then x
    else ExecFloat.Binary.mul x (d64 0x3fd0000000000000) m
  ExecFloat.Binary.sub (d64 0x3fe0000000000000) y m

/-- The faithful `atanpi`. -/
noncomputable def anpF (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat then
    truncMul m (ExecFloat.Binary.ofNatBits wIvH) x
  else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvBig then
    if (bits64 x &&& 0x7fffffffffffffff#64).toNat = wOne64 then anpQuarter x
    else fixDD m (anpHL m x).1 (anpHL m x).2
  else atpFar m x

/-- The rounded `atanpi`, or NaN. -/
noncomputable def anpCR (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wAnTiny then
    ExecFloat.Binary.add (atpTiny x) (atpEta x) m
  else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvBig then
    if (bits64 x &&& 0x7fffffffffffffff#64).toNat = wOne64 then anpQuarter x
    else zivDDN m (ExecFloat.Binary.ofNatBits wIvE) (anpHL m x).1 (anpHL m x).2
  else atpFar m x

/-- `(h, l)` close to `arcsin x`. -/
noncomputable def ansArc (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat then
    (x, anpCube m wIvSixth x)
  else anfAsinHL m x

/-- The double-double of `asinpi x`. -/
noncomputable def ansHL (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  ivMulN m (ansArc m x).1 (ansArc m x).2

/-- `±1/2` with the sign of `x`. -/
noncomputable def ansEnd (x : Binary64) : Binary64 :=
  .ofNatBits (wIvHalf ^^^ (bits64 x &&& 0x8000000000000000#64)).toNat

/-- The faithful `asinpi`, on every input. -/
noncomputable def ansF (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wAnTiny then atpTiny x
  else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000000#64).toNat then
    fixDD m (ansHL m x).1 (ansHL m x).2
  else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000001#64).toNat then ansEnd x
  else d64 wNaN64

/-- The rounded `asinpi`, or NaN. -/
noncomputable def ansCR (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wAnTiny then
    ExecFloat.Binary.add (atpTiny x) (atpEta x) m
  else zivDDN m (ExecFloat.Binary.ofNatBits wIvE) (ansHL m x).1 (ansHL m x).2

/-- The double-double of `acospi x`. -/
noncomputable def ancHL (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  ivMulN m (anfAcosHL m x).1 (anfAcosHL m x).2

/-- The faithful `acospi`, on every input. -/
noncomputable def ancF (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ca0000000000000#64).toNat then
    ancNear m x
  else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000000#64).toNat then
    fixDD m (ancHL m x).1 (ancHL m x).2
  else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000001#64).toNat then
    if (bits64 x).toNat < (0x8000000000000000#64).toNat then d64 wZero64 else d64 wOne64
  else d64 wNaN64

/-- The rounded `acospi`, or NaN. -/
noncomputable def ancCR (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ca0000000000000#64).toNat then
    ancNear m x
  else zivDDN m (ExecFloat.Binary.ofNatBits wIvE) (ancHL m x).1 (ancHL m x).2

/-! ## The programs -/

/-- `ivMulN` of the arc on `[l, h]`, then `body` on `[s, p, l, h, …]`. -/
def anpMid {Γ : List Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) :
    Exp (.f64 :: .f64 :: Γ) .f64 :=
  .unpack (ts := [.f64, .f64]) (names := ["p", "s"]) ivMulNIR body

/-- `(x, w x³)`, the arc below `2^-27`. -/
def anpSmallIR (w : Nat) : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "|x| < 2^-27: the arc is x + w x^3 up to x^5.") <|
    .let_ "y" (.ite (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
        (.word 0x2d30000000000000#64)) (.word 0x1110000000000000#64)) (v# 0) (.f64 wZero64))
    (.tcons (v# 1) (.tcons (.mul64 (.mul64 (.mul64 (v# 0) (v# 0)) (v# 0)) (.f64 w)) .tnil))

theorem anpSmallIR_evalM (m : Mode) (pool : Nat → Binary32) (w : Nat) (x : Binary64) :
    (anpSmallIR w).evalM m pool (.cons x .nil) = (x, anpCube m w x, ()) := by
  simp only [anpSmallIR, Exp.evalM, Env.get, anpCube, d64, decide_eq_true_eq]

/-- `anpArc`, on `[x]`. Only the middle range needs the double-double of `atan`. -/
def anpArcIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
      (.word 0x3e40000000000000#64)) false)
    (anpSmallIR wIvNThird)
    (anfHLCall (v# 0) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

theorem anpArcIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    anpArcIR.evalM m pool (.cons x .nil) = ((anpArc m x).1, (anpArc m x).2, ()) := by
  unfold anpArcIR anpArc
  by_cases h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat <;>
    simp only [Exp.evalM, Env.get, decide_eq_true_eq, h, ↓reduceIte, anfHLCall_evalM, anpSmallIR_evalM]

/-- `±1/4` with the sign of `x`. -/
def anpQuarterIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.xor (.word 0x3fd0000000000000#64) (.and (.bits64 x) (.word 0x8000000000000000#64)))

/-- The faithful or rounded `atanpi` with the endings `tiny` and `mid`. A single unsigned comparison
selects the middle range. Neither end needs the double-double of `atan`. -/
def anpIR (lo : BitVec 64) (arc : Exp [.f64] (.tup [.f64, .f64]))
    (tiny : Exp [.f64] .f64) (mid : Exp [.f64, .f64, .f64, .f64, .f64] .f64) :
    Exp [.f64] .f64 :=
  .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
      (.word lo)) (.word (BitVec.ofNat 64 wIvBig - lo))) true)
    (.unpack (ts := [.f64, .f64]) (names := ["h", "l"]) arc (anpMid
      -- [s, p, l, h, x]
      (.ite (.eq (.and (.bits64 (v# 4)) (.word 0x7fffffffffffffff#64))
          (.word 0x3ff0000000000000#64)) (anpQuarterIR (v# 4)) mid)))
    (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
        (.word lo))
      tiny (atpFarIR (v# 0)))

/-- The faithful program. -/
def anpFn (name : String) : Fn1D := ⟨name,
  anpIR 0x3e40000000000000#64
    (anfHLCall (v# 0) (.tcons (v# 1) (.tcons (v# 0) .tnil))) (truncMulIR wIvH) fixDDIR⟩

/-- The rounded program. -/
def anpCRFn (name : String) : Fn1D :=
  ⟨name, anpIR 0x0850000000000000#64 anpArcIR
    (.add64 atpTinyIR (atpEtaIR (v# 0))) (zivDDNIR wIvE)⟩

private theorem anp_middle (lo w : BitVec 64) (h : lo.toNat ≤ wIvBig) :
    (w - lo).toNat < (BitVec.ofNat 64 wIvBig - lo).toNat ↔
      lo.toNat ≤ w.toNat ∧ w.toNat < wIvBig := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub, show (BitVec.ofNat 64 wIvBig).toNat = wIvBig from rfl]
  have := w.isLt
  have := lo.isLt
  unfold wIvBig at *
  omega

private theorem anp_runM (lo : BitVec 64) (hlo : lo.toNat ≤ wIvBig)
    (arc : Exp [.f64] (.tup [.f64, .f64])) (tiny : Exp [.f64] .f64)
    (mid : Exp [.f64, .f64, .f64, .f64, .f64] .f64)
    (m : Mode) (x : Binary64) (t : Binary64) (g : Binary64 → Binary64 → Binary64)
    (ha : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < lo.toNat →
      arc.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        ((anpArc m x).1, (anpArc m x).2, ()))
    (ht : (bits64 x &&& 0x7fffffffffffffff#64).toNat < lo.toNat →
      tiny.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = t)
    (hm : mid.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (anpHL m x).2 (.cons (anpHL m x).1 (.cons (anpArc m x).2 (.cons (anpArc m x).1
        (.cons x .nil))))) = g (anpHL m x).1 (anpHL m x).2) :
    (anpIR lo arc tiny mid).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if (bits64 x &&& 0x7fffffffffffffff#64).toNat < lo.toNat then t
      else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvBig then
        if (bits64 x &&& 0x7fffffffffffffff#64).toNat = wOne64 then anpQuarter x
        else g (anpHL m x).1 (anpHL m x).2
      else atpFar m x := by
  have far_eq : (atpFarIR (Γ := [.f64]) (v# 0)).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = atpFar m x := by
    simp only [atpFarIR, Exp.evalM, Env.get, atpFar]
  have q_eq : ∀ (a b c d : Binary64),
      (anpQuarterIR (Γ := [.f64, .f64, .f64, .f64, .f64]) (v# 4)).evalM m
        (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons a (.cons b (.cons c (.cons d (.cons x .nil))))) = anpQuarter x := by
    intros
    simp only [anpQuarterIR, Exp.evalM, Env.get, anpQuarter]
  have one : (bits64 x &&& 0x7fffffffffffffff#64) = 0x3ff0000000000000#64 ↔
      (bits64 x &&& 0x7fffffffffffffff#64).toNat = wOne64 := BitVec.toNat_inj.symm
  unfold anpIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, anp_middle lo _ hlo]
  by_cases h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < lo.toNat
  · simp only [not_le.mpr h, false_and, h, ↓reduceIte]
    exact ht h
  · simp only [le_of_not_gt h, true_and, h, ↓reduceIte, ha h, Env.pushT, List.reverseAux,
      anpMid, Exp.evalM, Env.get, ivMulNIR_evalM, decide_eq_true_eq, one]
    unfold anpHL at hm ⊢
    rw [hm]
    simp only [q_eq, far_eq]

theorem anpFn_runM (name : String) (m : Mode) (x : Binary64) : (anpFn name).runM m x = anpF m x :=
  anp_runM 0x3e40000000000000#64 (by decide) _ _ _ m x _ (fixDD m)
    (fun h => by
      simp only [anfHLCall_evalM, Exp.evalM, Env.get, anpArc, ite_eq_right h])
    (fun _ => truncMulIR_evalM ..) (by simp only [fixDDIR_evalM])

theorem anpCRFn_runM (name : String) (m : Mode) (x : Binary64) :
    (anpCRFn name).runM m x = anpCR m x :=
  anp_runM 0x0850000000000000#64 (by decide) _ _ _ m x _ (zivDDN m (ExecFloat.Binary.ofNatBits wIvE))
    (fun _ => anpArcIR_evalM ..) (fun h => by
      simp only [Exp.evalM, atpTinyIR_evalM m _ x (h.trans (by decide)), atpEtaIR, Env.get, atpEta])
    (by simp only [zivDDNIR_evalM])

/-- `ansArc`, on `[x]`. -/
def ansArcIR : Exp [.f64] (.tup [.f64, .f64]) :=
  anfAsinCall (v# 0)
    -- [l, h, x]
    (.let_ "small" (.ult (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))
        (.word 0x3e40000000000000#64))
    (.note (.rem "|x| < 2^-27: the arc is x + x^3/6 up to x^5.") <|
      .let_ "y" (.ite (.ult (.isub (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
          (.word 0x2d30000000000000#64)) (.word 0x1110000000000000#64)) (v# 3) (.f64 wZero64))
    (.let_ "c" (.mul64 (.mul64 (.mul64 (v# 0) (v# 0)) (v# 0)) (.f64 0x3fc5555555555555))
    (.tcons (.ite (v# 2) (v# 5) (v# 4)) (.tcons (.ite (v# 2) (v# 0) (v# 3)) .tnil)))))

theorem ansArcIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    ansArcIR.evalM m pool (.cons x .nil) = ((ansArc m x).1, (ansArc m x).2, ()) := by
  unfold ansArcIR ansArc anpCube
  rw [anfAsinCall_evalM]
  by_cases h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat
  · simp only [Exp.evalM, Env.get, h, decide_true, ↓reduceIte, decide_eq_true_eq]
    rfl
  · simp only [Exp.evalM, Env.get, h, decide_false, ↓reduceIte, Bool.false_eq_true]

/-- `±1/2` with the sign of `x`. -/
def ansEndIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.xor (.word wIvHalf) (.and (.bits64 x) (.word 0x8000000000000000#64)))

/-- The faithful program. -/
def ansFn (name : String) : Fn1D := ⟨name,
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3e40000000000000#64))
    (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x0850000000000000#64))
      atpTinyIR
      (.unpack (ts := [.f64, .f64]) (names := ["h", "l"]) (anpSmallIR wIvSixth) (anpMid (fixDDIR))))
    (.unpack (ts := [.f64, .f64]) (names := ["h", "l"]) ansArcIR (anpMid
      -- [s, p, l, h, x]
      (.let_ "r" fixDDIR
      (.let_ "end" (ansEndIR (v# 5))
      -- [end, r, s, p, l, h, x]
      (.let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64))
      (.let_ "ax" (.and (.bits64 (v# 7)) (.word 0x7fffffffffffffff#64))
      (.note (.rem "asinpi +-1 = +-1/2, and NaN beyond.") <|
        .let_ "far" (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64)) (v# 2) (v# 1))
        (.ite (.ult (v# 1) (.word 0x3ff0000000000000#64)) (v# 4) (v# 0)))))))))⟩

theorem ansFn_runM (name : String) (m : Mode) (x : Binary64) : (ansFn name).runM m x = ansF m x := by
  unfold ansFn Fn1D.runM ansF
  simp only [Exp.evalM, anpMid, ansArcIR_evalM, anpSmallIR_evalM, ivMulNIR_evalM, Env.pushT,
    List.reverseAux]
  change (if _ then _ else _) = _
  simp only [Env.get, decide_eq_true_eq]
  rw [show (0x0850000000000000#64).toNat = wAnTiny from rfl]
  by_cases s : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat
  · have o40 : (0x3e40000000000000#64).toNat < (0x3ff0000000000000#64).toNat := by decide
    rw [ite_eq_left s]
    by_cases h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wAnTiny
    · rw [ite_eq_left h, ite_eq_left h]
      exact atpTinyIR_evalM m _ x (h.trans (by decide))
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (s.trans o40)]
      have a : ansArc m x = (x, anpCube m wIvSixth x) := by unfold ansArc; exact ite_eq_left s
      unfold ansHL
      rw [a]
      simp only [fixDDIR_evalM]
  · have h : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < wAnTiny :=
      fun c => s (c.trans (by decide))
    rw [ite_eq_right s, ite_eq_right h]
    simp only [fixDDIR_evalM, ansEndIR, ansEnd, ansHL, d64, Exp.evalM, Env.get]
    rfl

/-- `ancNear`, on `[x]`. -/
def ancNearIR : Exp [.f64] .f64 :=
  .note (.rem "|x| < 2^-53: acospi x and 1/2 - y lie between the same two neighbours, y = x, or x/4 \
      from 2^-54 on.") <|
    .sub64 (.f64 0x3fe0000000000000)
      (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3c90000000000000#64))
        (v# 0) (.mul64 (v# 0) (.f64 0x3fd0000000000000)))

theorem ancNearIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    ancNearIR.evalM m pool (.cons x .nil) = ancNear m x := by
  simp only [ancNearIR, Exp.evalM, Env.get, ancNear, d64, decide_eq_true_eq]

/-- The faithful program. -/
def ancFn (name : String) : Fn1D := ⟨name,
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3ca0000000000000#64))
    ancNearIR
  (anfAcosCall (v# 0) (anpMid
    -- [s, p, l, h, x]
    (.let_ "r" fixDDIR
    (.let_ "end" (.ite (.ult (.bits64 (v# 5)) (.word 0x8000000000000000#64))
        (.f64 wZero64) (.f64 wOne64))
    (.let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64))
    (.let_ "ax" (.and (.bits64 (v# 7)) (.word 0x7fffffffffffffff#64))
    (.note (.rem "acospi 1 = 0, acospi -1 = 1, and NaN beyond.") <|
      .let_ "far" (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64)) (v# 2) (v# 1))
      (.ite (.ult (v# 1) (.word 0x3ff0000000000000#64)) (v# 4) (v# 0)))))))))⟩

theorem ancFn_runM (name : String) (m : Mode) (x : Binary64) : (ancFn name).runM m x = ancF m x := by
  unfold ancFn Fn1D.runM ancF
  simp only [Exp.evalM, Env.get, ancNearIR_evalM, decide_eq_true_eq]
  rw [anfAcosCall_evalM]
  simp only [Exp.evalM, Env.get, anpMid, ivMulNIR_evalM, Env.pushT, List.reverseAux,
    fixDDIR_evalM, ancHL, d64, decide_eq_true_eq]
  rfl

/-- The rounded program. -/
def ansCRFn (name : String) : Fn1D := ⟨name,
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3e40000000000000#64))
    (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x0850000000000000#64))
      (.add64 atpTinyIR (atpEtaIR (v# 0)))
      (.unpack (ts := [.f64, .f64]) (names := ["h", "l"]) (anpSmallIR wIvSixth) (anpMid (zivDDNIR wIvE))))
    (.unpack (ts := [.f64, .f64]) (names := ["h", "l"]) ansArcIR (anpMid (zivDDNIR wIvE)))⟩

theorem ansCRFn_runM (name : String) (m : Mode) (x : Binary64) :
    (ansCRFn name).runM m x = ansCR m x := by
  unfold ansCRFn Fn1D.runM ansCR
  simp only [Exp.evalM, anpMid, ansArcIR_evalM, anpSmallIR_evalM, ivMulNIR_evalM, Env.pushT,
    List.reverseAux]
  change (if _ then _ else _) = _
  simp only [Env.get, decide_eq_true_eq]
  rw [show (0x0850000000000000#64).toNat = wAnTiny from rfl]
  by_cases s : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat
  · rw [ite_eq_left s]
    by_cases h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wAnTiny
    · rw [ite_eq_left h, ite_eq_left h]
      simp only [atpTinyIR_evalM m _ x (h.trans (by decide)), atpEtaIR, Exp.evalM, Env.get, atpEta]
    · rw [ite_eq_right h, ite_eq_right h]
      have a : ansArc m x = (x, anpCube m wIvSixth x) := by unfold ansArc; exact ite_eq_left s
      unfold ansHL
      rw [a]
      simp only [zivDDNIR_evalM]
  · have h : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < wAnTiny :=
      fun c => s (c.trans (by decide))
    rw [ite_eq_right s, ite_eq_right h]
    simp only [zivDDNIR_evalM, ansHL]

/-- `acospi` with the ending `mid`. -/
def ancIR (mid : Exp [.f64, .f64, .f64, .f64, .f64] .f64) : Exp [.f64] .f64 :=
  anfAcosCall (v# 0) (anpMid mid)

/-- The rounded program. -/
def ancCRFn (name : String) : Fn1D := ⟨name,
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3ca0000000000000#64))
    ancNearIR
    (ancIR (zivDDNIR wIvE))⟩

theorem ancCRFn_runM (name : String) (m : Mode) (x : Binary64) :
    (ancCRFn name).runM m x = ancCR m x := by
  have mid : (ancIR (zivDDNIR wIvE)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      zivDDN m (ExecFloat.Binary.ofNatBits wIvE) (ancHL m x).1 (ancHL m x).2 := by
    unfold ancIR
    rw [anfAcosCall_evalM]
    simp only [anpMid, Exp.evalM, Env.get, ivMulNIR_evalM, Env.pushT, List.reverseAux, zivDDNIR_evalM,
      ancHL]
  unfold ancCRFn Fn1D.runM ancCR
  simp only [Exp.evalM, Env.get, ancNearIR_evalM, decide_eq_true_eq]
  split_ifs
  · rfl
  · exact mid

end Mathri.Atanpi.F64.AnyMode
