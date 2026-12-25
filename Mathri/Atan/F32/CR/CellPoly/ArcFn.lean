/-
The binary32 arcsine and arccosine with one polynomial, correctly rounded in every rounding mode
(`mathri_asinf_cr`, `mathri_acosf_cr` after RLIBM; docs/atanf.md "CellPoly"), as MathriIR programs
and their Lean models in the mode `m`. Both run the kernel of `mathri_atanf_cr`
(`Mathri.Atan.F32.CR.CellPoly.Fn`) on a binary64 `t`, with `a = |x|`:

    s = √(1 - a·a)                     (a·a exact)
    t = a/s   (asin),   t = s/a   (acos)
    k = bits(t)/2^48
    i = 0           for k < 16272        (t < 2^-6)
      = k - 16271   for k < 16464        (t < 64: binade and the top four bits of t)
      = 193         otherwise
    h = (t - C[i])/(1 + t·C[i])  for t < 64 (`t - C[i]` exact),   h = -1/t otherwise
    v = h + h·q,  q = h²·(c2 + h²·(c4 + h²·c6))

`asinf` returns `rnd(±(T[i] + v))`; `acosf` returns `rnd(T[i] + v)` for `x > 0` and
`rnd(Tn[i] - v)` for `x < 0`, `Tn[i] ≈ π - arctan C[i]`. The special inputs:

    asinf: |x| < 2^-12 → rnd(x·(1 + 2^-26)),  ±1 → rnd(±RN(π/2)),  else outside [-1, 1] → NaN
    acosf: ±0 → rnd(RN(π/2)),  1 → +0,  -1 → rnd(RN(π)),  else outside [-1, 1] → NaN

and the exceptions `E` by a perfect hash (`Mathri.CellPoly.cpExc`). Every binary64 operation
rounds in the caller's mode, the final conversion included.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.Fn

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (wordOf)

/-- `1 + 2^-26`. -/
def wArcTiny : Nat := 0x3ff0000004000000

/-- `RN(π)`. -/
def wArcPi : Nat := 0x400921fb54442d18

/-- `k = bits(t)/2^48`, the exponent field and the top four bits of the significand of `t ≥ 0`. -/
def arcK (t : Binary64) : BitVec 32 :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) >>> 48).setWidth 32

/-- The table index of `t` from `k`. -/
def arcIdx (k : BitVec 32) : BitVec 32 :=
  if k.toNat < (16272#32).toNat then 0#32
  else if k.toNat < (16464#32).toNat then k - 16271#32
  else 193#32

section
variable (m : Mode)

/-- The reduced argument `h` of `t` in the mode `m`. -/
def arcRedM (W : ACPWords) (t : Binary64) : Binary64 :=
  let c := acpTab W.C (arcIdx (arcK t))
  if (arcK t).toNat < (16464#32).toNat then
    div64M m (sub64M m t c) (add64M m (f64w wACPOne) (mul64M m t c))
  else div64M m (f64w wACPM1) t

/-- `v = h + h·q`. -/
def arcVM (W : ACPWords) (t : Binary64) : Binary64 :=
  let h := arcRedM m W t
  add64M m h (mul64M m h (acpPolyM m W h))

/-- The kernel on `t`: `T[i] + v`, or `T[i] - v` with `neg`. -/
def arcKerM (W : ACPWords) (T : List (BitVec 64)) (neg : Bool) (t : Binary64) : Binary64 :=
  add64M m (acpTab T (arcIdx (arcK t))) (if neg then -arcVM m W t else arcVM m W t)

/-- `s = √(1 - a·a)`. -/
def arcSM (a : Binary64) : Binary64 := sqrt64M m (sub64M m (f64w wACPOne) (mul64M m a a))

/-- `t = a/s` of the word `ax` of `a`. -/
def asinTM (ax : BitVec 32) : Binary64 :=
  let a := extM m (ExecFloat.Binary.ofNatBits ax.toNat)
  div64M m a (arcSM m a)

/-- `t = s/a` of the word `ax` of `a`. -/
def acosTM (ax : BitVec 32) : Binary64 :=
  let a := extM m (ExecFloat.Binary.ofNatBits ax.toNat)
  div64M m (arcSM m a) a

/-- The kernel of `acosf` on the word `ux` of `x`: by the sign of `x`, `T[i] + v` or
`Tn[i] - v`. -/
def acosKerCPM (W : ACPWords) (Tn : List (BitVec 64)) (ux : BitVec 32) : Binary64 :=
  if ux.toNat < (0x80000000#32).toNat then arcKerM m W W.T false (acosTM m (ux &&& 0x7fffffff#32))
  else arcKerM m W Tn true (acosTM m (ux &&& 0x7fffffff#32))

end

/-- The model of `asinCPIR` in the mode `m`. -/
def asinCPF (m : Mode) (W : ACPWords) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := wordOf x
  if (ux &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then
    rndM m (mul64M m (extM m x) (f64w wArcTiny))
  else if (ux &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat then
    cpExc m E ux (rndM m (acpSgn ux (arcKerM m W W.T false (asinTM m (ux &&& 0x7fffffff#32)))))
  else if (ux &&& 0x7fffffff#32) = 0x3f800000#32 then rndM m (acpSgn ux (f64w wACPPi2))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The model of `acosCPIR` in the mode `m`. -/
def acosCPF (m : Mode) (W : ACPWords) (Tn : List (BitVec 64)) (E : List (Nat × Nat))
    (x : Binary32) : Binary32 :=
  let ux := wordOf x
  if (ux &&& 0x7fffffff#32) = 0#32 then rndM m (f64w wACPPi2)
  else if (ux &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat then
    cpExc m E ux (rndM m (acosKerCPM m W Tn ux))
  else if ux = 0x3f800000#32 then ExecFloat.Binary.ofNatBits (0#32).toNat
  else if ux = 0xbf800000#32 then rndM m (f64w wArcPi)
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The programs -/

/-- The index in a context `[k, …]`. -/
def arcIdxIR {Γ : List Ty} : Exp (.u32 :: Γ) .u32 :=
  .ite (.ult (v# 0) (.word 16272#32)) (.word 0#32)
    (.ite (.ult (v# 0) (.word 16464#32)) (.isub (v# 0) (.word 16271#32)) (.word 193#32))

/-- The kernel on `t`, in a context `[t, …]`: `fin` continues with `[v, q, r2, h, c, i, k, t, …]`. -/
def arcKIR {Γ : List Ty} (W : ACPWords)
    (fin : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .u32 :: .f64 :: Γ) .f64) :
    Exp (.f64 :: Γ) .f64 :=
  -- k: [k, t, …]
  .note (.rem "arctan(t), one polynomial for all cells.
      k = exponent and top four bits of t; i = the cell (0 below 2^-6, 193 from 64 up).") <|
  .let_ "k" (.trunc (.shr (.bits64 (v# 0)) 48))
  -- i: [i, k, t, …]
  (.let_ "i" (.let_ "k" (v# 0) arcIdxIR)
  -- c: [c, i, k, t, …]
  (.let_ "c" (.ofBits64 (.table "" W.C (v# 0)))
  -- h: [h, c, i, k, t, …]
  (.note (.rem "\nWith c = C[i]: atan(t) = atan(c) + atan(h), h = (t - c)/(1 + t*c) (t - c
      exact); h = -1/t from t = 64 up, where atan(c) is pi/2.") <|
   .let_ "h" (.ite (.ult (v# 2) (.word 16464#32))
      (.div64 (.sub64 (v# 3) (v# 0)) (.add64 (.f64 wACPOne) (.mul64 (v# 3) (v# 0))))
      (.div64 (.f64 wACPM1) (v# 3)))
  -- r2: [r2, h, c, i, k, t, …]
  (.let_ "r2" (.mul64 (v# 0) (v# 0))
  -- q: [q, r2, h, c, i, k, t, …]
  (.note (.rem "atan(h) = h + h*q, q = r2*(c2 + r2*(c4 + r2*c6)), r2 = h^2.") <|
   .let_ "q" (.mul64 (v# 0) (.add64 (.f64 W.wC2) (.mul64 (v# 0) (.add64 (.f64 W.wC4)
      (.mul64 (v# 0) (.f64 W.wC6))))))
  -- v: [v, q, r2, h, c, i, k, t, …]
  (.let_ "v" (.add64 (v# 2) (.mul64 (v# 2) (v# 0))) fin))))))

/-- `a` and `s` in a context `[ux, x]`, then `body` in `[s, a, ax, ux, x]`. -/
def arcSIR (body : Exp [.f64, .f64, .u32, .u32, .f32] .f64) : Exp [.u32, .f32] .f64 :=
  -- ax: [ax, ux, x]
  .note (.rem "a = |x| and s = sqrt(1 - a^2).") <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  -- a: [a, ax, ux, x]
  (.let_ "a" (.ext (.ofBits (v# 0)))
  -- s: [s, a, ax, ux, x]
  (.let_ "s" (.sqrt64 (.sub64 (.f64 wACPOne) (.mul64 (v# 0) (v# 0)))) body))

/-- The kernel of `asinf` in a context `[ux, x]`: `T[i] + v` on `t = a/s`. -/
def asinKerCPIR (W : ACPWords) : Exp [.u32, .f32] .f64 :=
  arcSIR (.note (.rem "asin(a) = atan(a/s) = T[i] + v.") <|
    .let_ "t" (.div64 (v# 1) (v# 0)) (arcKIR W (.add64 (.ofBits64 (.table "" W.T (v# 5))) (v# 0))))

/-- The kernel of `acosf` in a context `[ux, x]`: on `t = s/a`, `T[i] + v` for `x > 0`, `Tn[i] - v`
for `x < 0`; both are computed, and the sign selects one. -/
def acosKerCPIR (W : ACPWords) (Tn : List (BitVec 64)) : Exp [.u32, .f32] .f64 :=
  arcSIR (.note (.rem "acos(a) = atan(s/a): T[i] + v for x > 0; for x < 0, pi - that = Tn[i] -
      v.") <|
    .let_ "t" (.div64 (v# 0) (v# 1)) (arcKIR W
    -- [v, q, r2, h, c, i, k, t, s, a, ax, ux, x]
    (.let_ "yp" (.add64 (.ofBits64 (.table "" W.T (v# 5))) (v# 0))
    (.let_ "yn" (.add64 (.ofBits64 (.table "" Tn (v# 6))) (.neg64 (v# 1)))
    -- [yn, yp, v, q, r2, h, c, i, k, t, s, a, ax, ux, x]
    (.ite (.ult (v# 13) (.word 0x80000000#32)) (v# 1) (v# 0))))))

/-- The MathriIR of `asinf`. -/
def asinCPIR (W : ACPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "asinf, correctly rounded in every rounding mode: |x| < 2^-12 is x*(1 + 2^-26);
      |x| < 1 the kernel, with listed exceptions; +-1 gives +-pi/2; else NaN.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32))
    (.rnd (.mul64 (.ext (v# 1)) (.f64 wArcTiny)))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3f800000#32))
      (cpExcIR H E (.rnd (acpSgnIR (asinKerCPIR W))))
      (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3f800000#32))
        (.rnd (acpSgnIR (.opq64 (.f64 wACPPi2))))
        (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))))

/-- The MathriIR of `acosf`. -/
def acosCPIR (W : ACPWords) (Tn : List (BitVec 64)) (E : List (Nat × Nat)) (H : ExHash) :
    Exp [.f32] .f32 :=
  .note (.rem "acosf, correctly rounded in every rounding mode: +-0 gives pi/2; |x| < 1 the
      kernel, with listed exceptions; 1 gives +0, -1 gives pi; else NaN.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
    (.rnd (.opq64 (.f64 wACPPi2)))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3f800000#32))
      (cpExcIR H E (.rnd (acosKerCPIR W Tn)))
      (.ite (.eq (v# 0) (.word 0x3f800000#32)) (.ofBits (.word 0#32))
        (.ite (.eq (v# 0) (.word 0xbf800000#32)) (.rnd (.opq64 (.f64 wArcPi)))
          (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))))))

/-- The program of `asinf`. -/
def asinCPFn (W : ACPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, asinCPIR W E H⟩

/-- The program of `acosf`. -/
def acosCPFn (W : ACPWords) (Tn : List (BitVec 64)) (E : List (Nat × Nat)) (H : ExHash)
    (name : String) : Fn1 :=
  ⟨name, acosCPIR W Tn E H⟩

/-- The kernel's body on an abstract `t`, for `asinf`. -/
private theorem arcKIR_asin (m : Mode) (W : ACPWords) {Γ : List Ty} (t : Binary64) (ρ : Env Γ) :
    (arcKIR W (.add64 (.ofBits64 (.table "" W.T (v# 5))) (v# 0))).evalM m
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons t ρ) = arcKerM m W W.T false t := by
  simp only [arcKIR, arcIdxIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold arcKerM arcVM arcRedM acpPolyM acpTab arcIdx arcK
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- The kernel's body on an abstract `t`, for `acosf`. -/
private theorem arcKIR_acos (m : Mode) (W : ACPWords) (Tn : List (BitVec 64)) (t s a : Binary64)
    (ax ux : BitVec 32) (x : Binary32) :
    (arcKIR (Γ := [.f64, .f64, .u32, .u32, .f32]) W
      (.let_ "yp" (.add64 (.ofBits64 (.table "" W.T (v# 5))) (v# 0))
      (.let_ "yn" (.add64 (.ofBits64 (.table "" Tn (v# 6))) (.neg64 (v# 1)))
      (.ite (.ult (v# 13) (.word 0x80000000#32)) (v# 1) (v# 0))))).evalM m
        (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons t (.cons s (.cons a (.cons ax (.cons ux (.cons x .nil)))))) =
      if ux.toNat < (0x80000000#32).toNat then arcKerM m W W.T false t
      else arcKerM m W Tn true t := by
  simp only [arcKIR, arcIdxIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold arcKerM arcVM arcRedM acpPolyM acpTab arcIdx arcK
  simp only [Bool.false_eq_true, ↓reduceIte]

private theorem asinKerCPIR_evalM (m : Mode) (W : ACPWords) (ux : BitVec 32) (x : Binary32) :
    (asinKerCPIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      arcKerM m W W.T false (asinTM m (ux &&& 0x7fffffff#32)) := by
  unfold asinKerCPIR arcSIR
  simp only [Exp.evalM]
  rw [arcKIR_asin]
  rfl

private theorem acosKerCPIR_evalM (m : Mode) (W : ACPWords) (Tn : List (BitVec 64))
    (ux : BitVec 32) (x : Binary32) :
    (acosKerCPIR W Tn).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      acosKerCPM m W Tn ux := by
  unfold acosKerCPIR arcSIR
  simp only [Exp.evalM]
  rw [arcKIR_acos]
  rfl

private theorem acpSgnIR_evalM' (m : Mode) {Γ : List Ty} (y : Exp (.u32 :: Γ) .f64)
    (ux : BitVec 32) (ρ : Env Γ) :
    (acpSgnIR y).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      acpSgn ux (y.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ)) := by
  simp only [acpSgnIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold acpSgn
  rfl

/-- **`asinf` in the mode `m` is its model.** -/
theorem asinCPFn_runM (m : Mode) (W : ACPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (asinCPFn W E H name).runM m x = asinCPF m W E x := by
  unfold asinCPFn Fn1.runM asinCPIR asinCPF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, acpSgnIR_evalM',
    asinKerCPIR_evalM]
  rfl

/-- **`acosf` in the mode `m` is its model.** -/
theorem acosCPFn_runM (m : Mode) (W : ACPWords) (Tn : List (BitVec 64)) {E : List (Nat × Nat)}
    {H : ExHash} (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (acosCPFn W Tn E H name).runM m x = acosCPF m W Tn E x := by
  unfold acosCPFn Fn1.runM acosCPIR acosCPF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, acosKerCPIR_evalM]
  rfl

end Mathri.Atan
