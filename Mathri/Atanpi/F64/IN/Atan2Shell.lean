/-
The binary64 `atan2pi_in` as a Lean model and a MathriIR program: the shell of `atan2pi`
(`Mathri.Atanpi.atan2pG`, whose special values are exact) with ends in place of values. The
magnitude's ends `[lo, hi]` take the sign of `y` as `[-hi, -lo]`:

    NaN in                 → [NaN, NaN]
    y = ±∞, x = ±∞, y = ±0, x = ±0
                           → [c, c] for the exact value `c` of `atan2pi`'s shell
    |y| = |x|              → [1/4, 1/4] (x > 0), [3/4, 3/4] (x < 0)
    otherwise              → the general case of `atan2` (`Mathri.Atan2.a2GenK`) with the clamps
                             `[pred(1/2), 1/2]` (x > 0, |y| > |x|), `[1/2, succ(1/2)]` (x < 0,
                             |y| > |x|), `[pred 1, 1]` (x < 0, |y| < |x|), the tiny branch `tn` and
                             the tail `tl`

The model takes each end from `atan2pG` around the general case's end of the same side
(`atan2pGIn`), which gives the special values of both ends at once.

The general case runs `a2GenK` on functions of the sign of `x`, so that a clamp can depend on it.
-/
module

public import Mathri.Atanpi.F64.Atan2Shell
public import Mathri.Atan2.F64.IN.Fn

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (wPI2h wPIh)
open Mathri.Atan2 (a2GenK a2GenK_map a2Norm a2NormIR wSc wScT wTiny Tail64Ctx Tiny64Ctx Tail64InOK
  Tiny64InOK a2PairIR)

/-- `pred(1/2)`, `succ(1/2)` and `pred 1`. -/
def wHalfM64 : Nat := 0x3fdfffffffffffff
def wHalfP64 : Nat := 0x3fe0000000000001
def wOneM64 : Nat := 0x3fefffffffffffff

/-! ## The Lean model -/

/-- The clamps' ends on `c` (`RN(π/2)` or `RN(π)` in `atan2`'s general case) for the sign `xp` of
`x`: `[pred(1/2), 1/2]` (`x > 0`), `[1/2, succ(1/2)]` (`c = RN(π/2)`, `x < 0`), `[pred 1, 1]`. -/
def a2pClampIn (c : Binary64) (xp : Bool) : Binary64 × Binary64 :=
  if xp then (d64 wHalfM64, d64 wHalf64)
  else if ExecFloat.Binary.toNatBits c = wPI2h then (d64 wHalf64, d64 wHalfP64)
  else (d64 wOneM64, d64 wOne64)

theorem a2pClampIn_pi2 (xp : Bool) :
    a2pClampIn (d64 wPI2h) xp =
      if xp then (d64 wHalfM64, d64 wHalf64) else (d64 wHalf64, d64 wHalfP64) := by
  unfold a2pClampIn; rw [toNatBits_ofNatBits_lt _ (by unfold wPI2h; norm_num)]; simp

theorem a2pClampIn_pi (xp : Bool) :
    a2pClampIn (d64 wPIh) xp =
      if xp then (d64 wHalfM64, d64 wHalf64) else (d64 wOneM64, d64 wOne64) := by
  unfold a2pClampIn; rw [toNatBits_ofNatBits_lt _ (by unfold wPIh; norm_num)]; simp [wPIh, wPI2h]

/-- The `x`-sign of `ux`. -/
abbrev a2pXp (ux : BitVec 64) : Bool := decide (ux.toNat < (0x8000000000000000#64).toNat)

/-- **The general case of `atan2pi_in`** on `ux`, `ax`, `ay` (finite, nonzero): `[1/4, 1/4]` or
`[3/4, 3/4]` at `|y| = |x|`, otherwise `atan2`'s general case with the clamps `a2pClampIn`, the tiny
branch `tn` and the tail `tl`. -/
def a2pGenIn (tn : Binary64 → Binary64 → Binary64 × Binary64)
    (tl : Binary64 → Binary64 → Bool → Bool → Binary64 × Binary64) (ux ax ay : BitVec 64) :
    Binary64 × Binary64 :=
  if ax = ay then
    (if ux.toNat < (0x8000000000000000#64).toNat then (d64 wQ64, d64 wQ64) else (d64 wQ3_64, d64 wQ3_64))
  else a2GenK a2pClampIn (fun a b _ => tn a b) (fun A B xp iv _ => tl A B xp iv) ux ax ay (a2pXp ux)

/-- **`atan2pi_in(y, x)`** around the general case `gen`: each end is `atan2pG` around the general
case's end of the same side, `[lo, hi]` for `y` with a clear sign bit and `[hi, lo]` otherwise. -/
def atan2pGIn (gen : BitVec 64 → BitVec 64 → BitVec 64 → Binary64 × Binary64) (y x : Binary64) :
    Binary64 × Binary64 :=
  (atan2pG (fun u a b => if a2pXp (bits64 y) then (gen u a b).1 else (gen u a b).2) y x,
    atan2pG (fun u a b => if a2pXp (bits64 y) then (gen u a b).2 else (gen u a b).1) y x)

/-! ## The program -/

section
variable {Γ : List Ty}

/-- `[w, w]`. -/
def a2pDupIR (w : Nat) : Exp Γ (.tup [.f64, .f64]) := a2PairIR (.f64 w) (.f64 w)

/-- The general case of `atan2pi_in`, in a context `[ux, ax, ay, …]`. -/
def a2pGenInIR (tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') (.tup [.f64, .f64]))
    (tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') (.tup [.f64, .f64])) :
    Exp (.u64 :: .u64 :: .u64 :: Γ) (.tup [.f64, .f64]) :=
  .ite (.eq (v# 1) (v# 2))
    (.ite (.note (.rem "|y| = |x|: the angle is pi/4 or 3*pi/4.")
      (.ult (v# 0) (.word 0x8000000000000000#64))) (a2pDupIR wQ64) (a2pDupIR wQ3_64))
  -- [inv, ux, ax, ay]
  (.let_ "inv" (.note (.rem "\nGeneral case: mn, mx = the smaller and larger of |y|, |x|.")
      (.ult (v# 1) (v# 2)))
  -- [mn, inv, ux, ax, ay]
  (.let_ "mn" (.ite (v# 0) (v# 2) (v# 3))
  -- [mx, mn, inv, ux, ax, ay]
  (.let_ "mx" (.ite (v# 1) (v# 4) (v# 3))
  -- [xpos, mx, mn, inv, ux, ax, ay]
  (.let_ "xpos" (.ult (v# 3) (.word 0x8000000000000000#64))
  -- [sc, xpos, mx, mn, inv, …]
  (.let_ "sc" (.note (.rem "Scale both up when mx is tiny.")
      (.ult (v# 1) (.word (BitVec.ofNat 64 wScT))))
  -- [a, sc, xpos, mx, mn, inv, …]
  (.let_ "a" (.ite (v# 0) (.mul64 (.ofBits64 (v# 3)) (.f64 wSc)) (.ofBits64 (v# 3)))
  -- [b, a, sc, xpos, mx, mn, inv, …]
  (.let_ "b" (.ite (v# 1) (.mul64 (.ofBits64 (v# 3)) (.f64 wSc)) (.ofBits64 (v# 3)))
  -- [aw, b, a, sc, xpos, mx, mn, inv, …]
  (.let_ "aw" (.bits64 (v# 1))
  -- [bw, aw, b, a, sc, xpos, mx, mn, inv, …]
  (.let_ "bw" (.bits64 (v# 1))
  (.ite (.note (.rem "\nThe quotient mn/mx is not tiny: table reduction and tail.")
      (.ult (.isub (v# 0) (v# 1)) (.word (BitVec.ofNat 64 wTiny))))
    (.let_ "xv" (.ofBits64 (v# 9)) (.let_ "yv" (.ofBits64 (v# 12)) (.let_ "inv" (v# 10)
      (.let_ "xpos" (v# 8)
      (.let_ "B" (a2NormIR (v# 4) (v# 4)) (.let_ "A" (a2NormIR (v# 6) (v# 5)) tl))))))
    (.ite (.note (.rem "Tiny quotient: the angle is next to 0, pi/2 or pi.")
        (v# 5)) (.ite (v# 8) (a2PairIR (.f64 wHalfM64) (.f64 wHalf64)) tn)
      (.ite (v# 8) (a2PairIR (.f64 wHalf64) (.f64 wHalfP64))
        (a2PairIR (.f64 wOneM64) (.f64 wOne64))))))))))))))

/-- The magnitude's ends, in a context `[ax, ay, ux, …]`. -/
def a2pMagInIR (gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') (.tup [.f64, .f64])) :
    Exp (.u64 :: .u64 :: .u64 :: Γ) (.tup [.f64, .f64]) :=
  .ite (.note (.rem "Magnitude ends of atan2(|y|, x)/pi; zeros and infinities give exact values.")
      (.ult (v# 1) (.word 0x7ff0000000000000#64)))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 1) (.word 1#64))
        (.ite (.ult (v# 2) (.word 0x8000000000000000#64)) (a2pDupIR wZero64) (a2pDupIR wOne64))
        (.ite (.ult (v# 0) (.word 1#64)) (a2pDupIR wHalf64)
          (.let_ "ay" (v# 1) (.let_ "ax" (v# 1) (.let_ "ux" (v# 4) gen)))))
      (.ite (.ult (v# 2) (.word 0x8000000000000000#64)) (a2pDupIR wZero64) (a2pDupIR wOne64)))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64)) (a2pDupIR wHalf64)
      (.ite (.ult (v# 2) (.word 0x8000000000000000#64)) (a2pDupIR wQ64) (a2pDupIR wQ3_64)))

end

/-- **`atan2pi_in`**, in the context `[x, y]` of `Mathri.IR.Fn2DI`. -/
def atan2pInIR (gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') (.tup [.f64, .f64])) :
    Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  -- [uy, x, y], [ux, uy, x, y], [ay, ux, uy, x, y], [ax, ay, ux, uy, x, y]
  .let_ "uy" (.note (.rem "atan2pi_in(y, x): [lo, hi] around atan2(y, x)/pi.") (.bits64 (v# 1)))
  (.let_ "ux" (.bits64 (v# 1))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 1) (.word 0x7ff0000000000001#64))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
      -- [hi, lo, ax, ay, ux, uy, …]
      (.unpack (names := ["lo", "hi"]) (a2pMagInIR gen)
        -- [s, hi, lo, …]
        (.let_ "s" (.note (.rem "For y < 0 the ends are negated and swapped.")
            (.and (v# 5) (.word 0x8000000000000000#64)))
        -- [pos, s, hi, lo, …]
        (.let_ "pos" (.ult (v# 6) (.word 0x8000000000000000#64))
          (a2PairIR
            (.ofBits64 (.or (.and (.bits64 (.ite (v# 0) (v# 3) (v# 2))) (.word 0x7fffffffffffffff#64))
              (v# 1)))
            (.ofBits64 (.or (.and (.bits64 (.ite (v# 0) (v# 2) (v# 3))) (.word 0x7fffffffffffffff#64))
              (v# 1)))))))
      (.let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64)) (a2PairIR (v# 0) (v# 0))))
    (.let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64)) (a2PairIR (v# 0) (v# 0)))))))

/-! ## The program computes the model -/

section
variable (pool : Nat → Binary32)

/-- The tuple of a pair. -/
private abbrev tupP (p : Binary64 × Binary64) : Binary64 × Binary64 × Unit := (p.1, p.2, ())

private theorem a2pGenInIR_eval {tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') (.tup [.f64, .f64])}
    {tnF : Binary64 → Binary64 → Binary64 × Binary64} (htn : Tiny64InOK pool tn tnF)
    {tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') (.tup [.f64, .f64])}
    {tF : Binary64 → Binary64 → Bool → Bool → Binary64 × Binary64} (htl : Tail64InOK pool tl tF)
    {Γ : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ) :
    (a2pGenInIR tn tl).evalP pool (.cons ux (.cons ax (.cons ay ρ))) =
      tupP (a2pGenIn tnF tF ux ax ay) := by
  unfold a2pGenIn
  by_cases he : ax = ay
  · simp only [a2pGenInIR, a2pDupIR, a2PairIR, Exp.evalP, Env.get, he, decide_true, ite_true,
      decide_eq_true_eq]
    split_ifs <;> rfl
  · rw [ite_eq_right he]
    refine Eq.trans ?_ (a2GenK_map (fun g => tupP (g (a2pXp ux))) a2pClampIn
      (fun a b _ => tnF a b) (fun A B xp iv _ => tF A B xp iv) ux ax ay).symm
    unfold Tail64InOK at htl
    unfold Tiny64InOK at htn
    simp only [a2pGenInIR, a2NormIR, a2PairIR, Exp.evalP, Env.get, htl, htn, he, decide_false,
      Bool.false_eq_true, ite_false, a2GenK, a2pClampIn_pi2, a2pClampIn_pi]
    by_cases hx : ux.toNat < (0x8000000000000000#64).toNat <;>
      simp only [a2pXp, hx, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;>
      rfl

private theorem a2pMagInIR_eval {Γ : List Ty}
    {gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') (.tup [.f64, .f64])}
    {genF : BitVec 64 → BitVec 64 → BitVec 64 → Binary64 × Binary64}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ'),
      gen.evalP pool (.cons ux (.cons ax (.cons ay ρ))) = tupP (genF ux ax ay))
    (ax ay ux : BitVec 64) (ρ : Env Γ) :
    (a2pMagInIR gen).evalP pool (.cons ax (.cons ay (.cons ux ρ))) =
      (a2pMag (fun u a b => (genF u a b).1) ux ax ay, a2pMag (fun u a b => (genF u a b).2) ux ax ay, ()) := by
  simp only [a2pMagInIR, a2pDupIR, a2PairIR, Exp.evalP, Env.get, hgen, decide_eq_true_eq]
  unfold a2pMag
  split_ifs <;> rfl

private theorem atan2pInIR_eval
    {gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') (.tup [.f64, .f64])}
    {genF : BitVec 64 → BitVec 64 → BitVec 64 → Binary64 × Binary64}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ'),
      gen.evalP pool (.cons ux (.cons ax (.cons ay ρ))) = tupP (genF ux ax ay))
    (y x : Binary64) :
    (atan2pInIR gen).evalP pool (.cons x (.cons y .nil)) = tupP (atan2pGIn genF y x) := by
  simp only [atan2pInIR, a2PairIR, Exp.evalP, Env.pushT, List.reverseAux, Env.get,
    a2pMagInIR_eval pool hgen, decide_eq_true_eq]
  unfold atan2pGIn atan2pG
  simp only [a2pXp, decide_eq_true_eq]
  split_ifs <;> rfl

end

/-! ## The function -/

/-- `atan2pi_in` with the tiny branch `tn` and the tail `tl`, as a function of two arguments (`y`
first). -/
def atan2pInFn (tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') (.tup [.f64, .f64]))
    (tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') (.tup [.f64, .f64])) (name : String) : Fn2DI :=
  ⟨name, atan2pInIR (a2pGenInIR tn tl)⟩

theorem atan2pInFn_run {tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') (.tup [.f64, .f64])}
    {tnF : Binary64 → Binary64 → Binary64 × Binary64}
    (htn : Tiny64InOK (fun w => ExecFloat.Binary.ofNatBits w) tn tnF)
    {tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') (.tup [.f64, .f64])}
    {tF : Binary64 → Binary64 → Bool → Bool → Binary64 × Binary64}
    (htl : Tail64InOK (fun w => ExecFloat.Binary.ofNatBits w) tl tF) (name : String) (y x : Binary64) :
    (atan2pInFn tn tl name).run y x = atan2pGIn (a2pGenIn tnF tF) y x := by
  have h := atan2pInIR_eval (fun w => ExecFloat.Binary.ofNatBits w) (gen := a2pGenInIR tn tl)
    (genF := a2pGenIn tnF tF)
    (fun {Γ'} ux ax ay ρ => a2pGenInIR_eval _ (Γ := Γ') htn htl ux ax ay ρ) y x
  exact congrArg (fun r : Binary64 × Binary64 × Unit => (r.1, r.2.1)) h

end Mathri.Atanpi
