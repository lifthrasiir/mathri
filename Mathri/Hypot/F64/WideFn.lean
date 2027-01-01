/-
The programs of `hypot` to nearest with FMA whose far and near pairs of any magnitude need no slow program
(`Mathri.Hypot.F64.Wide`).

* SPMD (`vFn`): one test takes the near pairs away from the ends of the range to the kernel of the accuracy; the
  rest of `wideF` follows for the other lanes. Typical lanes pay for two comparisons, and a vector of arguments of
  all magnitudes, whose lanes are far pairs mostly, for two predictable branches.
* Scalar (`sFn`): the far pairs first, then the kernel in the middle of the range, and `wideF` by a call. Not for
  the M4, where the maximum of two magnitudes takes longer than the sum that `QuickInst` returns.
-/
module

public import Mathri.Hypot.F64.Wide
public import Mathri.Hypot.F64.Quick
public import Mathri.Hypot.F64.P1.Fn
public import Mathri.IR.Rename

@[expose] public section

namespace Mathri.Hypot.F64.Wide

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats
open Mathri.Rsqrt.F64 (fRange)

set_option maxRecDepth 8000

/-! ## The programs -/

/-- `2^-600`, `1` or `2^600` by the word `h` (`c`, `b`, `a`). -/
def scaleIR {Γ : List Ty} (h : Exp Γ .u64) (a b c : Nat) : Exp Γ .f64 :=
  .ite (.ult h (.word 0x5f30000000000000#64)) (.ite (.ult h (.word 0x26f0000000000000#64)) (.f64 a) (.f64 b)) (.f64 c)

/-- The kernel of `nearF` on the scaled `A`, `B`, in `[B, A, ki, k, l, h, c, wy, wx, y, x]`. -/
def nearKer : Exp (.f64 :: .f64 :: .f64 :: .f64 :: SCtx) .f64 :=
  .let_ "x2" (.mul64 (v# 1) (v# 1))
  (.let_ "y2" (.mul64 (v# 1) (v# 1))
  (.let_ "r" (.add64 (v# 1) (v# 0))
  (nLetsIR
    (.let_ "lo" (.fma64 (v# 0) (v# 1) (v# 7))
      (.ite (.expect (.ite (.ult (.isub (.bits64 (v# 9)) (.word 0x07b0000000000000#64)) (.word 0x76c0000000000000#64))
          (.eq (.bits64 (v# 0)) (.bits64 (.fma64 (v# 1) (.mul64 (v# 2) (.f64 wC)) (v# 8)))) (.bconst false)) true)
        (.mul64 (v# 0) (v# 14))
        (crSlowCall false (v# 22) (v# 21)))))))

/-- `nearF`, past the sorting. -/
def nearIR : Exp SCtx .f64 :=
  -- [l, h, c, wy, wx, y, x]
  .ite (.expect (.ult (.isub (v# 1) (.word 0x03d0000000000000#64)) (.word 0x7c00000000000000#64)) true)
    (.note (.rem "2^-962 <= h < 2^1022: the kernel of hypot_cr on both scaled by k, exactly.") <|
     .let_ "k" (scaleIR (v# 1) 0x6570000000000000 0x3ff0000000000000 0x1a70000000000000)
    (.let_ "ki" (scaleIR (v# 2) 0x1a70000000000000 0x3ff0000000000000 0x6570000000000000)
    (.let_ "A" (.mul64 (.ofBits64 (v# 3)) (v# 1))
    (.let_ "B" (.mul64 (.ofBits64 (v# 3)) (v# 2)) nearKer))))
    (crSlowCall false (v# 6) (v# 5))

/-- `wideF`. -/
def wideIR : Exp [.f64, .f64] .f64 := farIR (.ofBits64 (v# 1)) nearIR

def up2 : Ren [.f64, .f64] KCtx := fun v => .succ (.succ v)
def up3 : Ren KCtx SCtx := fun v => .succ (.succ (.succ v))

/-- `ker` on the near pairs in the middle of the range, `wideF` elsewhere. -/
def vFn (name : String) (ker : Exp KCtx .f64) : Fn2D := ⟨name,
  .note (.rem "The exponents of x and y at most 27 apart, and away from the ends of the range.") <|
  .let_ "wx" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "wy" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ite
      (.ult (.iadd (.isub (v# 1) (v# 0)) (.word 0x01b0000000000000#64)) (.word 0x0360000000000000#64))
      (.ult (.isub (v# 1) (.word 0x26f0000000000000#64)) (.word 0x3630000000000000#64)) (.bconst false)) true)
    ker (wideIR.rename up2)))⟩

/-- `wideF` as a function of its own, for the scalar programs. -/
def wideFn : Fn2D := ⟨"mathri_hypot_wide", wideIR⟩

/-- The far pairs, `ker` in the middle of the range, and `wideF`. -/
def sIR (ker : Exp KCtx .f64) : Exp [.f64, .f64] .f64 :=
  farIR (.ite (.lt64 (.ofBits64 (qwxE (v# 6))) (.ofBits64 (qwxE (v# 5)))) (.ofBits64 (qwxE (v# 5)))
      (.ofBits64 (qwxE (v# 6))))
    (.ite (.expect (.ult (.isub (v# 1) (.word 0x26f0000000000000#64)) (.word 0x3630000000000000#64)) true)
      (ker.rename up3) (wideFn.plain "hypot_wide" (v# 6) (v# 5)))

def sFn (name : String) (ker : Exp KCtx .f64) : Fn2D := ⟨name ++ "_wide", sIR ker⟩

/-! ## The kernels, on `[wy, wx, y, x]` -/

/-- `nK`. -/
def crKer : Exp KCtx .f64 :=
  .note (.rem "hypot with FMA: r = RN(x2 + y2), th = sqrt(r) and a correction, evaluated with a lower") <|
  .note (.rem "and an upper factor: the true root is between lo and the other, or all round to lo.") <|
  .let_ "X" (v# 3) (.let_ "Y" (v# 3)
  (.let_ "x2" (.mul64 (v# 1) (v# 1))
  (.let_ "y2" (.mul64 (v# 1) (v# 1))
  (.let_ "r" (.add64 (v# 1) (v# 0))
  (nLetsIR
    (.let_ "lo" (.fma64 (v# 0) (v# 1) (v# 7))
      (.ite (.expect (.eq (.bits64 (v# 0)) (.bits64 (.fma64 (v# 1) (.mul64 (v# 2) (.f64 wC)) (v# 8)))) true)
        (v# 0) (crSlowCall false (v# 17) (v# 16)))))))))

/-- `qK`. -/
def p0Ker : Exp KCtx .f64 :=
  .note (.rem "hypot within 1 ulp: r ~ x^2 + y^2, th = sqrt(r) and a correction.") <|
  .let_ "y2" (.mul64 (v# 2) (v# 2))
  (.let_ "r" (.fma64 (v# 4) (v# 4) (v# 0))
  (.let_ "th" (.sqrt64 (v# 0))
  (.let_ "d" (.note (.rem "d ~ x^2 + y^2 - th^2; the result is th + d*w, w ~ 1/(2 sqrt r) by a bit trick.") <|
      .sub64 (.fma64 (v# 5) (v# 5) (.neg64 (v# 2))) (.fma64 (v# 0) (v# 0) (.neg64 (v# 1))))
    (.fma64 (v# 0) (.ofBits64 (.isub (.word 0x5fd6ec85e0000000#64) (.shr (.bits64 (v# 2)) 1))) (v# 1)))))

/-- `nTh`. -/
def p1Ker : Exp KCtx .f64 :=
  .note (.rem "hypot within 2 ulp: the root of the sum of the squares.") <|
  .let_ "r" (.add64 (.mul64 (v# 3) (v# 3)) (.mul64 (v# 2) (v# 2))) (.sqrt64 (v# 0))

/-! ## What they compute -/

local notation "pl" => (fun w => ExecFloat.Binary.ofNatBits w : Nat → Binary32)

/-- The words of `|x|` and `|y|` before `y`, `x`. -/
abbrev kEnv (x y : Binary64) : Env KCtx := .cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))

theorem crKer_eval (x y : Binary64) : crKer.evalP pl (kEnv x y) = nK x y := by
  unfold crKer nLetsIR nK
  simp only [Exp.evalP, Env.get, crSlowCall_eval, decide_eq_true_eq]
  rfl

theorem p0Ker_eval (x y : Binary64) : p0Ker.evalP pl (kEnv x y) = qK x y := rfl

theorem p1Ker_eval (x y : Binary64) : p1Ker.evalP pl (kEnv x y) = nTh x y := rfl

private theorem scale_ite (w u v : BitVec 64) (A B C : Binary64) :
    (if decide (w.toNat < u.toNat) = true then if decide (w.toNat < v.toNat) = true then A else B else C) =
      if w.toNat < u.toNat then if w.toNat < v.toNat then A else B else C := by
  simp only [decide_eq_true_eq]

private theorem scaleIR_k {Γ : List Ty} (h : Exp Γ .u64) (ρ : Env Γ) :
    (scaleIR h 0x6570000000000000 0x3ff0000000000000 0x1a70000000000000).evalP pl ρ = AnyMode.anK (h.evalP pl ρ) :=
  scale_ite _ _ _ _ _ _

private theorem scaleIR_ki {Γ : List Ty} (h : Exp Γ .u64) (ρ : Env Γ) :
    (scaleIR h 0x1a70000000000000 0x3ff0000000000000 0x6570000000000000).evalP pl ρ = AnyMode.anKi (h.evalP pl ρ) :=
  scale_ite _ _ _ _ _ _

theorem and_ite (a b : Prop) [Decidable a] [Decidable b] :
    ((if decide a = true then decide b else false) = true) ↔ a ∧ b := by
  by_cases h : a <;> simp [h]

private theorem nearKer_eval (A B ki k : Binary64) (l h wy wx : BitVec 64) (c : Bool) (y x : Binary64) :
    nearKer.evalP pl (.cons B (.cons A (.cons ki (.cons k (.cons l (.cons h (.cons c (.cons wy (.cons wx
      (.cons y (.cons x .nil))))))))))) =
      if fRange (nR A B) ∧ bits64 (nLo A B) = bits64 (nHi A B) then nLo A B * ki else hypotCR false x y := by
  unfold nearKer nLetsIR
  simp only [Exp.evalP, Env.get, crSlowCall_eval]
  exact if_congr (and_ite (fRange (nR A B)) (bits64 (nLo A B) = bits64 (nHi A B))) rfl rfl

private theorem nearIR_eval (x y : Binary64) : nearIR.evalP pl (sEnv x y) = nearF x y := by
  unfold nearIR nearF sEnv
  simp only [Exp.evalP, Env.get, crSlowCall_eval, scaleIR_k, scaleIR_ki, nearKer_eval]
  exact if_congr decide_eq_true_iff rfl rfl

theorem wideIR_eval (x y : Binary64) : wideIR.evalP pl (.cons y (.cons x .nil)) = wideF x y := by
  unfold wideIR wideF
  rw [farIR_eval, nearIR_eval]; rfl

theorem wide_up (x y : Binary64) : (wideIR.rename up2).evalP pl (kEnv x y) = wideF x y :=
  (Exp.rename_evalP pl wideIR up2 (.cons y (.cons x .nil)) (kEnv x y) fun _ => rfl).trans (wideIR_eval x y)

theorem ker_up (ker : Exp KCtx .f64) (x y : Binary64) :
    (ker.rename up3).evalP pl (sEnv x y) = ker.evalP pl (kEnv x y) :=
  Exp.rename_evalP pl ker up3 (kEnv x y) (sEnv x y) fun _ => rfl

theorem wide_plain (x y : Binary64) :
    (wideFn.plain "hypot_wide" (v# 6) (v# 5) : Exp SCtx .f64).evalP pl (sEnv x y) = wideF x y := by
  unfold Fn2D.plain wideFn
  simp only [Exp.evalP, Env.pushT]
  exact wideIR_eval x y

end Mathri.Hypot.F64.Wide
