/-
The binary32 `log1p` `p0` programs in any rounding mode (`log1pf_p0` with FMA and `log1pf_p0NoFma`
without), built around the shared division-free reduction (`Mathri.Log1p.F32.FastRed`) and the
128-entry base-`e` tables `IT`, `LH` and `L2H` of `CPWords`:

    ax - 2^-25 < 2^128 - 2^-25  ∧  ux < -1:   (single unified fast-path guard)
      z  = 1 + (double)x
      uz = bits(z),  ur = uz + 2^44
      r  = (m - tj)·IT[j],   kd = cvt(ur >> 52) - 1023
      s  = r + r²·((-1/2 + r·C3) + r²·(-1/4))
      y  = (kd·L2H + LH[j]) + s
      return rndBF(y)
    |x| < 2^-25:                              x
    x = +∞:                                   +∞
    x = -1:                                   -∞ (divide-by-zero)
    otherwise (x < -1, -∞, NaN):              NaN (invalid for non-NaN)
-/
module

public import Mathri.Log1p.F32.FastRed
public import Mathri.F32.RndB

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Asinh FloatLib.Floats
open Mathri.F32 (nan32 wordOf)

/-- `RN(1/3)`, `-1/2` and `-1/4`. -/
def wThird : Nat := 0x3fd5555555555555
def wMHalfP0 : Nat := 0xbfe0000000000000
def wMQuartP0 : Nat := 0xbfd0000000000000

/-! ## The Lean models -/

section
variable (m : Mode)

/-- FMA fast kernel on `x` (`2^-25 ≤ |x|`, `-1 < x`): `y ≈ log(1 + x)` (signed). -/
noncomputable def log1pfP0FmaM (W : CPWords) (x : Binary32) : Binary64 :=
  let uz := lpUz m x
  let ur := lpUr uz
  let r := lpRed m W uz ur
  let kd := lpKd m ur
  let r2 := mul64M m r r
  let p1 := fma64M m r (f64w wThird) (f64w wMHalfP0)
  let p2 := fma64M m r2 (f64w wMQuartP0) p1
  let s := fma64M m r2 p2 r
  let A := fma64M m kd (f64w W.wL2H) (cpTab W.LH ur)
  add64M m A s

/-- FMA-free fast kernel on `x`: `y ≈ log(1 + x)` (signed). -/
noncomputable def log1pfP0NfM (W : CPWords) (x : Binary32) : Binary64 :=
  let uz := lpUz m x
  let ur := lpUr uz
  let r := lpRed m W uz ur
  let kd := lpKd m ur
  let r2 := mul64M m r r
  let p1 := add64M m (f64w wMHalfP0) (mul64M m r (f64w wThird))
  let p2 := add64M m p1 (mul64M m r2 (f64w wMQuartP0))
  let s := add64M m r (mul64M m r2 p2)
  let A := add64M m (mul64M m kd (f64w W.wL2H)) (cpTab W.LH ur)
  add64M m A s

/-- The shell of `log1pf_p0` around a signed binary64 kernel `ker`. -/
noncomputable def log1pfP0M (ker : Binary32 → Binary64) (x : Binary32) : Binary32 :=
  let ux := wordOf x
  let ax := ux &&& 0x7fffffff#32
  let fast :=
    (if (ax - 0x33000000#32).toNat < (0x4c800000#32).toNat then 1#32 else 0#32) &&&
    (if ux.toNat < (0xbf800000#32).toNat then 1#32 else 0#32)
  if fast = 1#32 then
    F32.rndBF m (ker x)
  else if ax.toNat < (0x33000000#32).toNat then x
  else if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits 0x7f800000
  else if ux = 0xbf800000#32 then ExecFloat.Binary.ofNatBits 0xff800000
  else nan32

end

/-! ## The MathriIR programs -/

/-- Shared reduction prefix in MathriIR: takes `x` in `v# 0` and binds `[kd, r, ur, uz, x, …]`. -/
def lpRedPrefixIR {Γ : List Ty} (W : CPWords)
    (k : Exp (.f64 :: .f64 :: .u64 :: .u64 :: .f32 :: Γ) .f64) : Exp (.f32 :: Γ) .f64 :=
  .note (.rem "\nReduction: 1 + x = 2^kd * m, tj near m by its bits, r = (m - tj) * IT[j].") <|
  -- [uz, x, …]
  .let_ "uz" (.bits64 (.add64 (.f64 wOne64) (.ext (v# 0))))
  -- [ur, uz, x, …]
  (.let_ "ur" (.iadd (v# 0) (.word wHalfStep))
  -- [r, ur, uz, x, …]
  (.let_ "r" (.mul64 (.sub64
      (.ofBits64 (.isub (.iadd (v# 1) (.word wBias64)) (.and (v# 0) (.word wExpMask))))
      (.ofBits64 (.or (.word wBias64) (.and (v# 0) (.word wIdxMask)))))
    (.ofBits64 (.table "" W.IT (.and (.trunc (.shr (v# 0) 45)) (.word 127#32)))))
  -- [kd, r, ur, uz, x, …]
  (.let_ "kd" (.sub64 (.cvt64 (.shr (v# 1) 52)) (.f64 w1023)) k)))

/-- FMA kernel IR on `x` in `v# 0`. -/
def log1pfP0FmaIR {Γ : List Ty} (W : CPWords) : Exp (.f32 :: Γ) .f64 :=
  lpRedPrefixIR W
    -- [r2, kd, r, ur, uz, x, …]
    (.note (.rem "s = r + r^2*((-1/2 + r/3) - r^2/4) ~ log(1 + r), y = kd*log(2) + log(tj) + s.") <|
     .let_ "r2" (.mul64 (v# 1) (v# 1))
    (.let_ "p1" (.fma64 (v# 2) (.f64 wThird) (.f64 wMHalfP0))
    (.let_ "p2" (.fma64 (v# 1) (.f64 wMQuartP0) (v# 0))
    (.let_ "s" (.fma64 (v# 2) (v# 0) (v# 4))
    (.let_ "A" (.fma64 (v# 4) (.f64 W.wL2H)
        (.ofBits64 (.table "" W.LH (.and (.trunc (.shr (v# 6) 45)) (.word 127#32)))))
    (.add64 (v# 0) (v# 1)))))))

/-- FMA-free kernel IR on `x` in `v# 0`. -/
def log1pfP0NfIR {Γ : List Ty} (W : CPWords) : Exp (.f32 :: Γ) .f64 :=
  lpRedPrefixIR W
    -- [r2, kd, r, ur, uz, x, …]
    (.note (.rem "s = r + r^2*((-1/2 + r/3) - r^2/4) ~ log(1 + r), y = kd*log(2) + log(tj) + s.") <|
     .let_ "r2" (.mul64 (v# 1) (v# 1))
    (.let_ "p1" (.add64 (.f64 wMHalfP0) (.mul64 (v# 2) (.f64 wThird)))
    (.let_ "p2" (.add64 (v# 0) (.mul64 (v# 1) (.f64 wMQuartP0)))
    (.let_ "s" (.add64 (v# 4) (.mul64 (v# 2) (v# 0)))
    (.let_ "A" (.add64 (.mul64 (v# 4) (.f64 W.wL2H))
        (.ofBits64 (.table "" W.LH (.and (.trunc (.shr (v# 6) 45)) (.word 127#32)))))
    (.add64 (v# 0) (v# 1)))))))

/-- Shell IR for `log1pf_p0`. -/
def log1pfP0IR (ker : ∀ {Γ : List Ty}, Exp (.f32 :: Γ) .f64) : Exp [.f32] .f32 :=
  .note (.rem "log(1 + x), faithfully rounded. ux: bits of x, ax: bits of |x|.") <|
  -- [ux, x]
  .let_ "ux" (.bits (v# 0))
  -- [ax, ux, x]
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  -- [fast, ax, ux, x]
  (.note (.rem "One test for the fast path: 2^-25 <= |x| < inf and x > -1.") <|
   .let_ "fast" (.and
      (.ite (.ult (.isub (v# 0) (.word 0x33000000#32)) (.word 0x4c800000#32)) (.word 1#32) (.word 0#32))
      (.ite (.ult (v# 1) (.word 0xbf800000#32)) (.word 1#32) (.word 0#32)))
  (.ite (.eq (v# 0) (.word 1#32))
    (F32.rndBIR (.let_ "x" (v# 3) ker))
    (.note (.rem "\n|x| < 2^-25: x itself.") <|
     .ite (.ult (v# 1) (.word 0x33000000#32))
      (v# 3)
      (.note (.rem "\n+inf, then x = -1 (-inf, divide-by-zero), then NaN: x < -1 or x is a NaN.") <|
       .ite (.eq (v# 2) (.word 0x7f800000#32))
        (.ofBits (.word 0x7f800000#32))
        (.ite (.eq (v# 2) (.word 0xbf800000#32))
          (.flag .divByZero (.f32 0) (.ofBits (.word 0xff800000#32)))
          (.flag .invalid (v# 3) (.ofBits (.word 0x7fc00000#32)))))))))

/-- `mathri_log1pf_p0`. -/
def log1pfP0FnFma (W : CPWords) (name : String) : Fn1 := ⟨name, log1pfP0IR (log1pfP0FmaIR W)⟩
/-- `mathri_log1pf_p0` without FMA. -/
def log1pfP0FnNf (W : CPWords) (name : String) : Fn1 := ⟨name, log1pfP0IR (log1pfP0NfIR W)⟩

/-! ## The programs run as their models -/

theorem lpRedPrefixIR_evalM (m : Mode) (pool : Nat → Binary32) (W : CPWords) {Γ : List Ty}
    (k : Exp (.f64 :: .f64 :: .u64 :: .u64 :: .f32 :: Γ) .f64) (x : Binary32) (ρ : Env Γ) :
    (lpRedPrefixIR W k).evalM m pool (.cons x ρ) =
      k.evalM m pool (.cons (lpKd m (lpUr (lpUz m x))) (.cons (lpRed m W (lpUz m x) (lpUr (lpUz m x)))
        (.cons (lpUr (lpUz m x)) (.cons (lpUz m x) (.cons x ρ))))) := by
  simp only [lpRedPrefixIR, Exp.evalM, Env.get, lpUz, lpUr, lpRed, lpM, lpTj, lpKd, lpZ, cpTab]
  rfl

private theorem log1pfP0FmaIR_evalM (m : Mode) (pool : Nat → Binary32) (W : CPWords) {Γ : List Ty}
    (x : Binary32) (ρ : Env Γ) :
    (log1pfP0FmaIR W).evalM m pool (.cons x ρ) = log1pfP0FmaM m W x := by
  unfold log1pfP0FmaIR log1pfP0FmaM
  rw [lpRedPrefixIR_evalM]
  simp only [Exp.evalM, Env.get, cpTab]

private theorem log1pfP0NfIR_evalM (m : Mode) (pool : Nat → Binary32) (W : CPWords) {Γ : List Ty}
    (x : Binary32) (ρ : Env Γ) :
    (log1pfP0NfIR W).evalM m pool (.cons x ρ) = log1pfP0NfM m W x := by
  unfold log1pfP0NfIR log1pfP0NfM
  rw [lpRedPrefixIR_evalM]
  simp only [Exp.evalM, Env.get, cpTab]

private theorem log1pfP0IR_evalM (m : Mode) (pool : Nat → Binary32)
    {ker : ∀ {Γ : List Ty}, Exp (.f32 :: Γ) .f64} {kerM : Binary32 → Binary64}
    (hk : ∀ {Γ : List Ty} (x : Binary32) (ρ : Env Γ), ker.evalM m pool (.cons x ρ) = kerM x)
    (x : Binary32) :
    (log1pfP0IR ker).evalM m pool (.cons x .nil) = log1pfP0M m kerM x := by
  unfold log1pfP0IR log1pfP0M
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, hk, decide_eq_true_eq]
  rfl

theorem log1pfP0FnFma_runM (m : Mode) (W : CPWords) (name : String) (x : Binary32) :
    (log1pfP0FnFma W name).runM m x = log1pfP0M m (log1pfP0FmaM m W) x :=
  log1pfP0IR_evalM m _ (log1pfP0FmaIR_evalM m _ W) x

theorem log1pfP0FnNf_runM (m : Mode) (W : CPWords) (name : String) (x : Binary32) :
    (log1pfP0FnNf W name).runM m x = log1pfP0M m (log1pfP0NfM m W) x :=
  log1pfP0IR_evalM m _ (log1pfP0NfIR_evalM m _ W) x

end Mathri.Log1p
