/-
The shell of the binary64 `atan2pi`, first argument `y`: the shell of the binary64 `atan2`
(`Mathri.Atan2.atan2G`, `Mathri.Atan2.a2GenK`) with the exact values `1`, `1/2`, `1/4`, `3/4` in
the places of `RN(π)`, `RN(π/2)`, `RN(π/4)`, `RN(3π/4)`:

    NaN in                 → NaN
    y = ±∞                 → 1/2 (x finite), 1/4 (x = +∞), 3/4 (x = -∞)
    x = ±∞, y finite       → 0 (x = +∞), 1 (x = -∞)
    y = ±0, x finite       → 0 (x with a clear sign bit), 1 otherwise
    x = ±0, y ≠ 0 finite   → 1/2
    otherwise              → the general case of `atan2` on `ux`, `ax`, `ay`, with the clamps
                             `1/2` and `1` (`a2pK`), the tiny branch `tn` and the tail `tl`

and the sign of `y` on the magnitude.
-/
module

public import Mathri.Atan2.F64.Fn
public import Mathri.Atanpi.F64.Fn

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (wPI2h wPIh)
open Mathri.Atan2 (a2GenK a2Norm a2NormIR wSc wScT wTiny Tail64Ctx Tiny64Ctx Tail64OK Tiny64OK)

/-- `1/4` and `3/4`. -/
def wQ64 : Nat := 0x3fd0000000000000
def wQ3_64 : Nat := 0x3fe8000000000000

/-! ## The Lean model -/

/-- The clamps: `1/2` for `RN(π/2)`, `1` for `RN(π)`. -/
def a2pK (c : Binary64) : Binary64 :=
  if ExecFloat.Binary.toNatBits c = wPI2h then d64 wHalf64 else d64 wOne64

theorem a2pK_pi2 : a2pK (d64 wPI2h) = d64 wHalf64 := by
  unfold a2pK; rw [toNatBits_ofNatBits_lt _ (by unfold wPI2h; norm_num)]; simp

theorem a2pK_pi : a2pK (d64 wPIh) = d64 wOne64 := by
  unfold a2pK; rw [toNatBits_ofNatBits_lt _ (by unfold wPIh; norm_num)]; simp [wPIh, wPI2h]

/-- The magnitude on `ux`, `ax`, `ay` (no NaN), around the general case `gen ux ax ay`. -/
def a2pMag (gen : BitVec 64 → BitVec 64 → BitVec 64 → Binary64) (ux ax ay : BitVec 64) :
    Binary64 :=
  if ay.toNat < (0x7ff0000000000000#64).toNat then
    if ax.toNat < (0x7ff0000000000000#64).toNat then
      if ay.toNat < (1#64).toNat then
        (if ux.toNat < (0x8000000000000000#64).toNat then d64 wZero64 else d64 wOne64)
      else if ax.toNat < (1#64).toNat then d64 wHalf64 else gen ux ax ay
    else (if ux.toNat < (0x8000000000000000#64).toNat then d64 wZero64 else d64 wOne64)
  else if ax.toNat < (0x7ff0000000000000#64).toNat then d64 wHalf64
  else (if ux.toNat < (0x8000000000000000#64).toNat then d64 wQ64 else d64 wQ3_64)

/-- The whole `atan2pi(y, x)` around the general case. -/
def atan2pG (gen : BitVec 64 → BitVec 64 → BitVec 64 → Binary64) (y x : Binary64) : Binary64 :=
  let uy := bits64 y
  let ux := bits64 x
  let ay := uy &&& 0x7fffffffffffffff#64
  let ax := ux &&& 0x7fffffffffffffff#64
  if ay.toNat < (0x7ff0000000000001#64).toNat then
    if ax.toNat < (0x7ff0000000000001#64).toNat then
      ExecFloat.Binary.ofNatBits
        (((bits64 (a2pMag gen ux ax ay) &&& 0x7fffffffffffffff#64) |||
          (uy &&& 0x8000000000000000#64)).toNat)
    else d64 wNaN64
  else d64 wNaN64

/-! ## The program -/

/-- The general case, in a context `[ux, ax, ay, …]`: `Mathri.Atan2.a2GenIR` with the clamps
`1/2` and `1`. -/
def a2pGenIR (tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64)
    (tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') .f64) {Γ : List Ty} :
    Exp (.u64 :: .u64 :: .u64 :: Γ) .f64 :=
  -- [inv, ux, ax, ay]
  .note (.rem "General case: order |x|, |y| so that mn <= mx; inv: |y| > |x|.") <|
  .let_ "inv" (.ult (v# 1) (v# 2))
  -- [mn, inv, ux, ax, ay]
  (.let_ "mn" (.ite (v# 0) (v# 2) (v# 3))
  -- [mx, mn, inv, ux, ax, ay]
  (.let_ "mx" (.ite (v# 1) (v# 4) (v# 3))
  -- [xpos, mx, mn, inv, ux, ax, ay]
  (.let_ "xpos" (.ult (v# 3) (.word 0x8000000000000000#64))
  -- [sc, xpos, mx, mn, inv, …]
  (.note (.rem "Scale both by 2^968 (exact) when b is tiny, so that they become normal.") <|
  .let_ "sc" (.ult (v# 1) (.word (BitVec.ofNat 64 wScT)))
  -- [a, sc, xpos, mx, mn, inv, …]
  (.let_ "a" (.ite (v# 0) (.mul64 (.ofBits64 (v# 3)) (.f64 wSc)) (.ofBits64 (v# 3)))
  -- [b, a, sc, xpos, mx, mn, inv, …]
  (.let_ "b" (.ite (v# 1) (.mul64 (.ofBits64 (v# 3)) (.f64 wSc)) (.ofBits64 (v# 3)))
  -- [aw, b, a, sc, xpos, mx, mn, inv, …]
  (.note
    (.rem "\nUnless a/b <= about 2^-55, give A, B with B in [1/2, 1) and A/B = a/b to the tail.") <|
  .let_ "aw" (.bits64 (v# 1))
  -- [bw, aw, b, a, sc, xpos, mx, mn, inv, …]
  (.let_ "bw" (.bits64 (v# 1))
  (.ite (.ult (.isub (v# 0) (v# 1)) (.word (BitVec.ofNat 64 wTiny)))
    (.let_ "x" (.ofBits64 (v# 9)) (.let_ "ay" (.ofBits64 (v# 12)) (.let_ "inv" (v# 10) (.let_ "xpos" (v# 8)
      (.let_ "B" (a2NormIR (v# 4) (v# 4)) (.let_ "A" (a2NormIR (v# 6) (v# 5)) tl))))))
    (.note (.rem "a/b tiny: the tiny branch for x > 0 and |y| <= |x|, else exactly 1/2 or 1.") <|
    .ite (v# 5) (.ite (v# 8) (.f64 wHalf64) tn)
      (.ite (v# 8) (.f64 wHalf64) (.f64 wOne64))))))))))))

/-- The magnitude, in a context `[ax, ay, ux, …]`, around the general case `gen` (in a context
`[ux, ax, ay, …]`). -/
def a2pMagIR {Γ : List Ty} (gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') .f64) :
    Exp (.u64 :: .u64 :: .u64 :: Γ) .f64 :=
  .note (.rem "Infinities and zeros give exact multiples of 1/4; else the general case.") <|
  .ite (.ult (v# 1) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 1) (.word 1#64))
        (.ite (.ult (v# 2) (.word 0x8000000000000000#64)) (.f64 wZero64) (.f64 wOne64))
        (.ite (.ult (v# 0) (.word 1#64)) (.f64 wHalf64)
          (.let_ "ay" (v# 1) (.let_ "ax" (v# 1) (.let_ "ux" (v# 4) gen)))))
      (.ite (.ult (v# 2) (.word 0x8000000000000000#64)) (.f64 wZero64) (.f64 wOne64)))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64)) (.f64 wHalf64)
      (.ite (.ult (v# 2) (.word 0x8000000000000000#64)) (.f64 wQ64) (.f64 wQ3_64)))

/-- `atan2pi`, in the context `[x, y]` of `Mathri.IR.Fn2D` (the first argument is `y`). -/
def atan2pIR (gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') .f64) :
    Exp [.f64, .f64] .f64 :=
  .note (.rem "Words of y and x; the magnitude gets the sign of y; NaN in gives NaN.") <|
  .let_ "uy" (.bits64 (v# 1))
  (.let_ "ux" (.bits64 (v# 1))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 1) (.word 0x7ff0000000000001#64))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
      (.ofBits64 (.or (.and (.bits64 (a2pMagIR gen)) (.word 0x7fffffffffffffff#64))
        (.and (v# 3) (.word 0x8000000000000000#64))))
      (.ofBits64 (.word 0x7ff8000000000000#64)))
    (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-! ## The program computes the model -/

section
variable (pool : Nat → Binary32)

private theorem a2pGenIR_eval {tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64}
    {tnF : Binary64 → Binary64 → Binary64} (htn : Tiny64OK pool tn tnF)
    {tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') .f64}
    {tF : Binary64 → Binary64 → Bool → Bool → Binary64} (htl : Tail64OK pool tl tF)
    {Γ : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ) :
    (a2pGenIR tn tl).evalP pool (.cons ux (.cons ax (.cons ay ρ))) = a2GenK a2pK tnF tF ux ax ay := by
  unfold Tail64OK at htl
  unfold Tiny64OK at htn
  simp only [a2pGenIR, a2NormIR, Exp.evalP, Env.get, htl, htn, a2GenK, a2pK_pi2, a2pK_pi]
  rfl

private theorem a2pMagIR_eval {Γ : List Ty} {gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') .f64}
    {genF : BitVec 64 → BitVec 64 → BitVec 64 → Binary64}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ'),
      gen.evalP pool (.cons ux (.cons ax (.cons ay ρ))) = genF ux ax ay)
    (ax ay ux : BitVec 64) (ρ : Env Γ) :
    (a2pMagIR gen).evalP pool (.cons ax (.cons ay (.cons ux ρ))) = a2pMag genF ux ax ay := by
  simp only [a2pMagIR, Exp.evalP, Env.get, hgen, decide_eq_true_eq]
  rfl

private theorem atan2pIR_eval {gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') .f64}
    {genF : BitVec 64 → BitVec 64 → BitVec 64 → Binary64}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ'),
      gen.evalP pool (.cons ux (.cons ax (.cons ay ρ))) = genF ux ax ay)
    (y x : Binary64) :
    (atan2pIR gen).evalP pool (.cons x (.cons y .nil)) = atan2pG genF y x := by
  simp only [atan2pIR, Exp.evalP, Env.get, a2pMagIR_eval pool hgen, decide_eq_true_eq]
  rfl

end

/-! ## The functions -/

/-- `atan2pi` with the tiny branch `tn` and the tail `tl`, as a function of two arguments (`y`
first). -/
def atan2pFn (tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64)
    (tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') .f64) (name : String) : Fn2D :=
  ⟨name, atan2pIR (a2pGenIR tn tl)⟩

theorem atan2pFn_run {tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64}
    {tnF : Binary64 → Binary64 → Binary64}
    (htn : Tiny64OK (fun w => ExecFloat.Binary.ofNatBits w) tn tnF)
    {tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') .f64}
    {tF : Binary64 → Binary64 → Bool → Bool → Binary64}
    (htl : Tail64OK (fun w => ExecFloat.Binary.ofNatBits w) tl tF) (name : String) (y x : Binary64) :
    (atan2pFn tn tl name).run y x = atan2pG (a2GenK a2pK tnF tF) y x :=
  atan2pIR_eval _ (fun ux ax ay ρ => a2pGenIR_eval _ htn htl ux ax ay ρ) y x

end Mathri.Atanpi
