/-
**The binary64 `acospi` in the directed modes on one polynomial**: the program of `mathri_acospi_p0`
(`Mathri.Atanpi.acospiArcGIR`) with every operation in the caller's mode `m`, and its last sum moved
against the direction of the mode. With `C`, `m + ml`, `w` and `g` as there,

    p = m·K,  s = C + p,  σ = fma(fma(w, 2^-60, 1), -(1/2 - 2^-54), 1/2)
    s + fma(m, g(w), fma(ml, K', fma(σ, s, fma(m, K, -p))) + ((C - s) + p))

`K'` is halfway between the least and the largest `S(w) ≈ K + g(w)`. `σ` is `2^-54` in round-down and toward zero and `-2^-54(1 - 2^-52)` in round-up: what is rounded last is
then on the side of the result from which the rounding comes back, and by less than an ulp, so that one
rounding is faithful (`Mathri.Atanpi.F64.AnyMode.QuickSpec`).
-/
module

public import Mathri.Atanpi.F64.ArcFn
public import Mathri.Atanpi.F64.P0.AsinPoly
public import Mathri.IR.Mode
public import Mathri.IR.Mode64
public import Mathri.Atanpi.F64.AnyMode.AsinPoly

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open Mathri.IR (Mode)

/-- `2^-60`, and `-(1/2 - 2^-54)`. -/
def wQk60 : Nat := 0x3c30000000000000
def wQkC : Nat := 0xbfdfffffffffffff

/-- `0.3258`. -/
def wQkK : Nat := 0x3fd4da0000000000

/-- `σ`, from any `w` of `(0, 1]`. -/
noncomputable def qkSg (m : Mode) (w : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.fma w (d64 wQk60) (d64 wOne64) m) (d64 wQkC) (d64 wHalf64) m

/-- What the last sum adds to `s`, on `g ≈ g(w)`. -/
noncomputable def qkLow (m : Mode) (sg g mm ml C : Binary64) : Binary64 × Binary64 :=
  let p := ExecFloat.Binary.mul mm (d64 wIPh) m
  let pl := ExecFloat.Binary.fma mm (d64 wIPh) (-p) m
  let s := ExecFloat.Binary.add C p m
  (s, ExecFloat.Binary.fma mm g (ExecFloat.Binary.add
    (ExecFloat.Binary.fma ml (d64 wQkK) (ExecFloat.Binary.fma sg s pl m) m)
    (ExecFloat.Binary.add (ExecFloat.Binary.sub C s m) p m) m) m)

/-- The kernel. -/
noncomputable def qkKer (m : Mode) (w mm ml C : Binary64) : Binary64 :=
  let k := qkLow m (qkSg m w) (AsinPoly.peM m w) mm ml C
  ExecFloat.Binary.add k.1 k.2 m

section
variable {Γ : List Ty}

/-- The kernel, on `[C, ml, m, w, …]`. -/
def qkKerIR (pB : Exp [.f64] .f64) (pname : String) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- [g, C, ml, m, w]
  .let_ "g" (.note (.rem "C + (m + ml)/pi + m*g(w): p + pl = m/pi, s = C + p; the rest is added last.")
      (.call (ps := [.f64]) pname .hot pB (.tcons (v# 3) .tnil)))
  -- [d, g, C, ml, m, w]
  (.let_ "d" (.note (.rem "sg is 2^-54, or -2^-54 when rounding up: sg*s moves the sum against the \
      last rounding.") (.fma64 (v# 4) (.f64 wQk60) (.f64 wOne64)))
  -- [sg, d, g, C, ml, m, w]
  (.let_ "sg" (.fma64 (v# 0) (.f64 wQkC) (.f64 wHalf64))
  -- [p, sg, d, g, C, ml, m, w]
  (.let_ "p" (.mul64 (v# 5) (.f64 wIPh))
  -- [pl, p, sg, d, g, C, ml, m, w]
  (.let_ "pl" (.fma64 (v# 6) (.f64 wIPh) (.neg64 (v# 0)))
  -- [s, pl, p, sg, d, g, C, ml, m, w]
  (.let_ "s" (.add64 (v# 5) (v# 1))
  (.add64 (v# 0) (.fma64 (v# 8) (v# 5) (.add64
    (.fma64 (v# 7) (.f64 wQkK) (.fma64 (v# 3) (v# 0) (v# 1)))
    (.add64 (.sub64 (v# 6) (v# 0)) (v# 2))))))))))

theorem qkKerIR_evalM (m : Mode) (pool : Nat → Binary32) (pname : String) (w mm ml C : Binary64)
    (ρ : Env Γ) : (qkKerIR P0.AsinPoly.peB pname).evalM m pool
      (.cons C (.cons ml (.cons mm (.cons w ρ)))) = qkKer m w mm ml C := by
  unfold qkKerIR qkKer qkLow qkSg
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, AsinPoly.peB_evalM]

end

/-! ## The reduction -/

/-- `1 - a`, `q = 2·(1 - a)`, its root and the correction of the root. -/
noncomputable def qkOma (m : Mode) (a : Binary64) : Binary64 := ExecFloat.Binary.sub (d64 wOne64) a m
noncomputable def qkQ (m : Mode) (a : Binary64) : Binary64 := ExecFloat.Binary.add (qkOma m a) (qkOma m a) m
noncomputable def qkM (m : Mode) (a : Binary64) : Binary64 := ExecFloat.Binary.sqrt (qkQ m a) m
noncomputable def qkMl (m : Mode) (a : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (ExecFloat.Binary.fma (-qkM m a) (qkM m a) (qkQ m a) m)
    (ExecFloat.Binary.mul (qkM m a) (ExecFloat.Binary.div (d64 wHalf64) (qkQ m a) m) m) m

/-- `w`, from `a`. -/
noncomputable def qkW (m : Mode) (a : Binary64) : Binary64 :=
  if rkLo a = true then ExecFloat.Binary.mul a a m else ExecFloat.Binary.mul (qkOma m a) (d64 wHalf64) m

/-- `acospi` on `x`, `a = |x|`, around a kernel. -/
noncomputable def acqArc (m : Mode) (ker : ArcKer) (a x : Binary64) : Binary64 :=
  let neg := decide (x < d64 wZero64)
  ker (qkW m a) (if rkLo a = true then -x else if neg = true then -qkM m a else qkM m a)
    (if rkLo a = true then d64 wZero64 else if neg = true then -qkMl m a else qkMl m a)
    (if rkLo a = true then d64 wHalf64 else if neg = true then d64 wOne64 else d64 wZero64)

/-- The function: `1/2` off `2^-55 ≤ |x| < 1`. -/
noncomputable def acqF (m : Mode) (x : Binary64) : Binary64 :=
  if (absW x - 0x3c80000000000000#64).toNat < (0x0370000000000000#64).toNat then
    acqArc m (qkKer m) (d64 (absW x).toNat) x
  else d64 wHalf64

theorem acospiSelIR_evalM {m : Mode} {pool : Nat → Binary32} {Γ : List Ty} {k : ArcKer}
    {ker : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
      .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64}
    (hk : ∀ w mm ml C ρ, ker.evalM m pool (.cons C (.cons ml (.cons mm (.cons w ρ)))) = k w mm ml C)
    (a x : Binary64) (ρ : Env Γ) :
    (rkSqrtIR (acospiSelIR ker)).evalM m pool (.cons a (.cons x ρ)) = acqArc m k a x := by
  unfold rkSqrtIR acospiSelIR
  simp only [Exp.evalM, Env.get, hk]
  rfl

/-- The program around the kernel. -/
def acqFn (name poly : String) : Fn1D :=
  ⟨name, quickAcospiIR (rkSqrtIR (acospiSelIR (qkKerIR P0.AsinPoly.peB poly)))⟩

section
variable {m : Mode} {pool : Nat → Binary32} {Γ : List Ty} {t u : Ty}

theorem qk_let (n : String) (a : Exp Γ u) (b : Exp (u :: Γ) t) (ρ : Env Γ) :
    (Exp.let_ n a b).evalM m pool ρ = b.evalM m pool (.cons (a.evalM m pool ρ) ρ) := by
  simp only [Exp.evalM]

theorem qk_T {c : Exp Γ .bool} (a b : Exp Γ t) {ρ : Env Γ} (h : c.evalM m pool ρ = true) :
    (Exp.ite c a b).evalM m pool ρ = a.evalM m pool ρ := by
  simp only [Exp.evalM, h, ↓reduceIte]

theorem qk_F {c : Exp Γ .bool} (a b : Exp Γ t) {ρ : Env Γ} (h : c.evalM m pool ρ = false) :
    (Exp.ite c a b).evalM m pool ρ = b.evalM m pool ρ := by
  simp only [Exp.evalM, h, Bool.false_eq_true, ↓reduceIte]

end

private theorem coreArgs_evalM {m : Mode} {lo len : BitVec 64} {c : Nat}
    {K : Exp [.f64, .f64, .u64, .u64, .f64] .f64} {k : Binary64 → Binary64 → Binary64}
    (pool : Nat → Binary32)
    (hK : ∀ (a x : Binary64) (ρ : Env [.u64, .u64, .f64]), K.evalM m pool (.cons a (.cons x ρ)) = k a x)
    (w u : BitVec 64) (x : Binary64) (h : (w - lo).toNat < len.toNat) :
    (Exp.let_ "x" (.ite (.ult (.isub (v# 0) (.word lo)) (.word len)) (v# 2) (.f64 c))
      (.let_ "a" (.ofBits64 (.ite (.ult (.isub (v# 1) (.word lo)) (.word len)) (v# 1) (.word lo))) K)).evalM
      m pool (Env.cons (t := .u64) w (Env.cons (t := .u64) u (Env.cons (t := .f64) x .nil))) =
      k (d64 w.toNat) x := by
  rw [qk_let, qk_let, hK]
  refine congrArg₂ (fun (v : BitVec 64) y => k (d64 v.toNat) y) ?_ ?_
  · exact qk_T _ _ (decide_eq_true h)
  · exact qk_T _ _ (decide_eq_true h)

/-- The program for scalar code (`Mathri.Atanpi.quickAcospiSIR`). -/
def acqSFn (name poly : String) : Fn1D :=
  ⟨name, quickAcospiSIR (rkSqrtIR (acospiSelIR (qkKerIR P0.AsinPoly.peB poly)))⟩

/-- **The program computes `acqF`** for `|x| < 1`. -/
theorem acqFn_runM (name poly : String) (m : Mode) {x : Binary64} (hx : (absW x).toNat < 0x3ff0000000000000) :
    (acqFn name poly).runM m x = acqF m x := by
  show (quickAcospiIR _).evalM m _ (.cons x .nil) = _
  unfold quickAcospiIR acqF
  rw [qk_let, qk_let]
  by_cases h : (absW x - 0x3c80000000000000#64).toNat < (0x0370000000000000#64).toNat
  · rw [ite_eq_left h]
    refine (qk_T _ _ ?_).trans ?_
    · exact decide_eq_true h
    exact coreArgs_evalM _ (fun a x ρ => acospiSelIR_evalM
      (fun w mm ml C ρ => qkKerIR_evalM m _ poly w mm ml C ρ) a x ρ) (absW x) (bits64 x) x h
  · rw [ite_eq_right h]
    have h1 : (absW x).toNat < 0x3c80000000000000 := by
      rw [BitVec.toNat_sub] at h
      simp only [BitVec.toNat_ofNat] at h
      omega
    refine (qk_F _ _ ?_).trans ?_
    · exact decide_eq_false h
    refine (qk_T _ _ ?_).trans rfl
    exact decide_eq_true h1

/-- The same for scalar code. -/
theorem acqSFn_runM (name poly : String) (m : Mode) {x : Binary64} (hx : (absW x).toNat < 0x3ff0000000000000) :
    (acqSFn name poly).runM m x = acqF m x := by
  show (quickAcospiSIR _).evalM m _ (.cons x .nil) = _
  unfold quickAcospiSIR acqF
  rw [qk_let, qk_let]
  by_cases h : (absW x - 0x3c80000000000000#64).toNat < (0x0370000000000000#64).toNat
  · rw [ite_eq_left h]
    refine (qk_T _ _ ?_).trans ?_
    · exact decide_eq_true h
    rw [qk_let, qk_let]
    exact acospiSelIR_evalM (fun w mm ml C ρ => qkKerIR_evalM m _ poly w mm ml C ρ) (d64 (absW x).toNat) x _
  · rw [ite_eq_right h]
    have h1 : (absW x).toNat < 0x3c80000000000000 := by
      rw [BitVec.toNat_sub] at h
      simp only [BitVec.toNat_ofNat] at h
      omega
    refine (qk_F _ _ ?_).trans ?_
    · exact decide_eq_false h
    refine (qk_T _ _ ?_).trans rfl
    exact decide_eq_true h1

end Mathri.Atanpi.F64.AnyMode
