/-
What `Mathri.Erf.erfNfDirFn` and `Mathri.Erf.erfNfInFn` compute in the mode `m`, as Lean functions.
-/
module

public import Mathri.Erf.F64.AnyMode.NoFma.Tiny
public import Mathri.Erf.F64.IN.Fn
public import Mathri.Erf.F64.IN.Row.Fn
public import Mathri.IR.ModeIn
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats

variable {Γ : List Ty}

theorem zivVIR_evalM (m : Mode) (pool : Nat → Binary32) (k l h : Binary64) (ρ : Env Γ) :
    zivVIR.evalM m pool (.cons k (.cons l (.cons h ρ))) = zivDDN m k h l := by
  simp only [zivVIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold zivDDN
  by_cases hc : zivEq m (ExecFloat.Binary.mul h k m) h l
  · rw [ite_eq_left hc]; exact ite_eq_left hc
  · rw [ite_eq_right hc]; exact ite_eq_right hc

private theorem endsSIR_free : (endsSIR (Γ := Γ)).noRnd = true := rfl

theorem endsVIR_evalM (m : Mode)
    (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]))
    (k h l : Binary64) (ρ : Env Γ) (s : Binary64 × Binary64)
    (hs : ∀ d ub lb w : Binary64, slow.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons d (.cons ub (.cons lb (.cons w (.cons k (.cons l (.cons h ρ))))))) = (s.1, s.2, ())) :
    (endsVIR slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons k (.cons l (.cons h ρ))) =
      ((endsDD m k h l s).1, (endsDD m k h l s).2, ()) := by
  simp only [endsVIR, Exp.evalM, Env.get, hs, decide_eq_true_eq, Exp.evalM_of_noRnd m _ _ endsSIR_free,
    endsSIR_eval]
  unfold endsDD endsOKDD zivEq lbDD ubDD errDD
  dsimp only
  by_cases h1 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add h (ExecFloat.Binary.sub l
      (ExecFloat.Binary.mul h k m) m) m)) = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
        (ExecFloat.Binary.add h (ExecFloat.Binary.add l (ExecFloat.Binary.mul h k m) m) m))
  · simp only [h1, true_and, ite_true]
    split_ifs <;> rfl
  · simp only [h1, false_and, ite_false, show (0#64).toNat = 0 from rfl, Nat.not_lt_zero]

theorem nfRowIR_evalM (f : Bool) (m : Mode) (T : List (BitVec 64)) (am : BitVec 64) (ρ : Env Γ) :
    (nfRowIR f T).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons am ρ) =
      ((nfRow f m T am).1, (nfRow f m T am).2.1, (nfRow f m T am).2.2, ()) := by
  have hj : ∀ (e : Env (.u64 :: Γ)), e = .cons am ρ →
      (nfJIR (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) e = nfJ am := by
    rintro e rfl
    simp only [nfJIR, nfJ, Exp.evalM, Env.get, decide_eq_true_eq]
    rfl
  simp only [nfRowIR, nfRowOf, Exp.evalM, Env.get, hj _ rfl, rowKerMIR_evalM, rwIR]
  rfl

/-- The sign of `x` as `±1`. -/
def nfOne (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (bits64 x &&& 0x8000000000000000#64 ||| 0x3ff0000000000000#64).toNat

/-- `erf_cr`'s fast path, as a function. -/
noncomputable def nfDirM (f : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  let ax := bits64 x &&& 0x7fffffffffffffff#64
  if (ax - BitVec.ofNat 64 wTiny64).toNat < wBig64 - wTiny64 then
    zivDDN m (nfRow f m T ax).2.2 (a64Sgn (nfRow f m T ax).1 x) (a64Sgn (nfRow f m T ax).2.1 x)
  else if ax.toNat < wTiny64 then
    ExecFloat.Binary.mul (zivDDN m (f64w nfEt) (nfTiny m x).1 (nfTiny m x).2) (nfIk ax) m
  else stepM m false (nfOne x)

theorem erfNfDirFn_runM (f : Bool) (m : Mode) (T : List (BitVec 64)) (name : String) (x : Binary64) :
    (erfNfDirFn f T name).runM m x = nfDirM f m T x := by
  unfold Fn1D.runM erfNfDirFn nfDirM
  simp only [erfNfDirIR, Exp.evalM, Env.get, decide_eq_true_eq]
  have e1 : (BitVec.ofNat 64 (wBig64 - wTiny64)).toNat = wBig64 - wTiny64 := rfl
  have e2 : (BitVec.ofNat 64 wTiny64).toNat = wTiny64 := rfl
  simp only [e1, e2]
  by_cases h1 : ((bits64 x &&& 0x7fffffffffffffff#64) - BitVec.ofNat 64 wTiny64).toNat < wBig64 - wTiny64
  · simp only [h1, ite_true, nfRowIR_evalM, zivVIR_evalM]
    rfl
  · simp only [h1, ite_false]

    by_cases h2 : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wTiny64
    · simp only [h2, ite_true, nfTinyIR, Exp.evalM, Env.get, zivVIR_evalM, decide_eq_true_eq]
      rfl
    · simp only [h2, ite_false]
      rfl

end Mathri.Erf

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The accurate path's ends with the sign word `sg`. -/
noncomputable abbrev nfAcc (sg : BitVec 64) (x : Binary64) : Binary64 × Binary64 := cellEndsF sg (eaNR x)

/-- The ends of the tiny arm. -/
noncomputable def nfTinyEnds (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let ax := bits64 x &&& 0x7fffffffffffffff#64
  let sc := nfSc_ ax
  let a := nfAcc (bits64 x &&& 0x8000000000000000#64) x
  let p := endsDD m (f64w nfEt) (nfTiny m x).1 (nfTiny m x).2
    (ExecFloat.Binary.mul a.1 sc m, ExecFloat.Binary.mul a.2 sc m)
  (ExecFloat.Binary.mul p.1 (nfIk ax) m, ExecFloat.Binary.mul p.2 (nfIk ax) m)

/-- `erf_in` in the mode `m`, as a function. -/
noncomputable def nfInM (f : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  let ax := bits64 x &&& 0x7fffffffffffffff#64
  if ax.toNat < 0x7ff0000000000000 then
    if ax.toNat < wBig64 then
      if (ax - BitVec.ofNat 64 wTiny64).toNat < wBig64 - wTiny64 then
        oddEnds x (endsDD m (nfRow f m T ax).2.2 (nfRow f m T ax).1 (nfRow f m T ax).2.1 (nfAcc 0#64 x))
      else if ax.toNat < nfMin then
        if ax = 0#64 then (x, x) else nfAcc (bits64 x &&& 0x8000000000000000#64) x
      else nfTinyEnds m x
    else cellEndsF (bits64 x &&& 0x8000000000000000#64) (BitVec.ofNat 64 nOneW)
  else if ax = 0x7ff0000000000000#64 then
    if (bits64 x).toNat < 0x8000000000000000 then (f64w eOne64, f64w eOne64) else (f64w eMOne64, f64w eMOne64)
  else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat)

private theorem call_eval {Γ : List Ty} (m : Mode) (x : Exp Γ .f64) (ρ : Env Γ)
    (h : ExecFloat.Binary.toNatBits (x.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) % 2 ^ 63 < wBig64) :
    (accNCall eaNBody x).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      eaNR (x.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  unfold accNCall
  simp only [Exp.evalM]
  rw [eaNR_eq _ h]
  exact eaNBody_evalM m _ _ h

theorem erfNfInFn_runM (f : Bool) (m : Mode) (T : List (BitVec 64)) (name : String) (x : Binary64) :
    (erfNfInFn f T name).runM m x = nfInM f m T x := by
  unfold Fn1DI.runM erfNfInFn nfInM
  have e0 : (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 := rfl
  have e1 : (BitVec.ofNat 64 (wBig64 - wTiny64)).toNat = wBig64 - wTiny64 := rfl
  have e2 : (BitVec.ofNat 64 wBig64).toNat = wBig64 := rfl
  have e3 : (BitVec.ofNat 64 nfMin).toNat = nfMin := rfl
  have e4 : (0x8000000000000000#64).toNat = 0x8000000000000000 := rfl
  have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
  simp only [erfNfInIR, Exp.evalM, Env.get, decide_eq_true_eq, e0, e1, e2, e3, e4]
  by_cases h1 : (bits64 x &&& 0x7fffffffffffffff#64).toNat < 0x7ff0000000000000
  swap
  · simp only [h1, ite_false]
    split_ifs <;> rfl
  simp only [h1, ite_true]
  by_cases h2 : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wBig64
  swap
  · simp only [h2, ite_false, bigEndsIR, Exp.evalM, Env.get, cellInIR_evalM]
    rfl
  simp only [h2, ite_true]
  have hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64 := hax ▸ h2
  by_cases h3 : ((bits64 x &&& 0x7fffffffffffffff#64) - BitVec.ofNat 64 wTiny64).toNat < wBig64 - wTiny64
  · simp only [h3, ite_true, nfRowIR_evalM]
    have hs := endsVIR_evalM (Γ := [.u64, .u64, .u64, .f64]) m
      (.note (.rem "Undecided: the accurate path.") <|
        .let_ "n" (accNCall eaNBody (v# 10)) <| .let_ "sg" (.word 0#64) cellInIR)
      (nfRow f m T (bits64 x &&& 0x7fffffffffffffff#64)).2.2
      (nfRow f m T (bits64 x &&& 0x7fffffffffffffff#64)).1
      (nfRow f m T (bits64 x &&& 0x7fffffffffffffff#64)).2.1
      (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x &&& 0x7fffffffffffffff#64)
        (.cons (bits64 x) (.cons x .nil)))) (nfAcc 0#64 x) (fun d ub lb w => by
          simp only [Exp.evalM]
          rw [call_eval m _ _ (by exact hb), cellInIR_evalM]
          rfl)
    simp only [show ∀ y : Binary64, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) = bits64 y from fun _ => rfl,
      Env.pushT]
    erw [hs]
    generalize endsDD m (nfRow f m T (bits64 x &&& 0x7fffffffffffffff#64)).2.2 (nfRow f m T
      (bits64 x &&& 0x7fffffffffffffff#64)).1 (nfRow f m T (bits64 x &&& 0x7fffffffffffffff#64)).2.1
      (nfAcc 0#64 x) = D
    generalize nfRow f m T (bits64 x &&& 0x7fffffffffffffff#64) = R
    have key : ∀ (ρ : Env [.f64, .f64, .f64, .f64, .f64, .u64, .u64, .u64, .f64])
        (a b : Var [.f64, .f64, .f64, .f64, .f64, .u64, .u64, .u64, .f64] .f64),
        ρ.get (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) = bits64 x →
        (oddEndIR a b (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))).evalM m
            (fun w => ExecFloat.Binary.ofNatBits w) ρ =
          if ExecFloat.Binary.toNatBits x < 2 ^ 63 then ρ.get a else -ρ.get b := by
      intro ρ a b h
      simp only [oddEndIR, Exp.evalM, decide_eq_true_eq, h, e4, sp64_bits]
      rfl
    exact Prod.ext (key _ _ _ rfl) (key _ _ _ rfl)
  simp only [h3, ite_false]
  by_cases h4 : (bits64 x &&& 0x7fffffffffffffff#64).toNat < nfMin
  · simp only [h4, ite_true]
    by_cases h5 : bits64 x &&& 0x7fffffffffffffff#64 = 0#64
    · simp only [h5, ite_true]
    · simp only [h5, ite_false]
      rw [call_eval m _ _ (by exact hb), cellInIR_evalM]
      rfl
  simp only [h4, ite_false]
  have h6 : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wTiny64 := by
    rw [BitVec.toNat_sub] at h3
    have : (BitVec.ofNat 64 wTiny64).toNat = wTiny64 := rfl
    rw [this] at h3
    unfold wTiny64 wBig64 at *
    omega
  have h7 : ((bits64 x &&& 0x7fffffffffffffff#64) - BitVec.ofNat 64 nfMin).toNat < wTiny64 - nfMin := by
    rw [BitVec.toNat_sub, e3]
    have := (bits64 x &&& 0x7fffffffffffffff#64).isLt
    unfold nfMin wTiny64 at *
    omega
  have e5 : (BitVec.ofNat 64 (wTiny64 - nfMin)).toNat = wTiny64 - nfMin := rfl
  simp only [nfTinyIR, Exp.evalM, Env.get, decide_eq_true_eq, e5, h7, ite_true]
  unfold nfTinyEnds
  dsimp only
  rw [endsVIR_evalM m _ _ _ _ _ (ExecFloat.Binary.mul (nfAcc (bits64 x &&& 0x8000000000000000#64) x).1
      (nfSc_ (bits64 x &&& 0x7fffffffffffffff#64)) m,
    ExecFloat.Binary.mul (nfAcc (bits64 x &&& 0x8000000000000000#64) x).2
      (nfSc_ (bits64 x &&& 0x7fffffffffffffff#64)) m)]
  · rfl
  · intro d ub lb w
    simp only [Exp.evalM, Env.get]
    rw [call_eval m _ _ (by exact hb), cellInIR_evalM]
    rfl

end Mathri.Erf
