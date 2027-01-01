/-
The binary64 `sinpi` and `cospi` of every rounding mode with FMA, for every finite `x`: the reduction and the row
kernel of the programs for round-to-nearest (`Mathri.Pi.F64.RowKernel`), each operation in the caller's mode.

    y = x below 2^27, else x mod 2, exactly        (`piArg`)
    K = 128·y rounded to an integer, ties to even  (`Mathri.F64.rneD`, whatever the mode)
    t = y - K/128, exactly, |t| ≤ 1/256
    h + l = the kernel at the row K (sinpi) or K + 64 (cospi), within 336·2^-69 relatively

The sum with a large constant that reduces `x` in round-to-nearest would leave a `t` up to twice as long in the other
modes, and the kernel would lose its relative accuracy next to a zero. The last step is a parameter: `h + l` is within
`2^2` ulps (`rowSumIR`), `Mathri.F64.fixDD` is faithful, and `Mathri.F64.zivDD` is the rounded value or NaN.
-/
module

public import Mathri.Pi.F64.AnyMode.NoFma.Fn
public import Mathri.Pi.F64.AnyMode.RowKernel
public import Mathri.Pi.F64.RowFn
public import Mathri.F64.RoundInt

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 100000

/-! ## The Lean models -/

/-- `128·y` rounded to an integer. -/
def rowKM (m : Mode) (y : Binary64) : Binary64 :=
  rneD (ExecFloat.Binary.mul y (ExecFloat.Binary.ofNatBits wAn128) m)

/-- `y - K/128`. -/
def rowTM (m : Mode) (y : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (rowKM m y) (ExecFloat.Binary.ofNatBits wAnN128th) y m

/-- `K mod 2^32`. -/
def rowIM (m : Mode) (y : Binary64) : BitVec 32 :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
    (ExecFloat.Binary.add (rowKM m y) (ExecFloat.Binary.ofNatBits wCd) m))).setWidth 32

/-- The kernel's row. -/
def rowOff (cos : Bool) (i : BitVec 32) : BitVec 32 := if cos then i + 64#32 else i

/-- The main path: `E` of the index at the multiples of 1/2, else `Z` of the kernel's pair. -/
noncomputable def rowMidF (W : List (BitVec 64)) (m : Mode) (cos : Bool) (E : BitVec 32 → Binary64)
    (Z : Binary64 → Binary64 → Binary64) (y : Binary64) : Binary64 :=
  if piExW (rowTM m y) (rowIM m y) 63#32 0#32 = 0#64 then E (rowIM m y)
  else Z (rowKerM W m (rowOff cos (rowIM m y)) (rowTM m y)).1 (rowKerM W m (rowOff cos (rowIM m y)) (rowTM m y)).2

/-- `π·a` rounded once for `a = x` below `2^-60`, and for the zero of `x`'s sign from `2^53` on. -/
def rowTinyF (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
    (if alt64Cond wAnPiTiny x then 0xffffffffffffffff#64 else 0x8000000000000000#64)).toNat)
    (ExecFloat.Binary.ofNatBits wAnPIh) m

/-! ## The programs -/

/-- `h + l`, on `[l, h, …]`. -/
def rowSumIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 := .add64 (v# 1) (v# 0)

/-- The reduction and the kernel, on `[x]`: `ex` on `[i, t, K, y, x]`, `last` on `[l, h, i, t, K, y, x]`. -/
def rowMidIR (W : List (BitVec 64)) (cos : Bool) (ex : Exp [.u32, .f64, .f64, .f64, .f64] .f64)
    (last : Exp [.f64, .f64, .u32, .f64, .f64, .f64, .f64] .f64) : Exp [.f64] .f64 :=
  .let_ "y" (piArgIR (v# 0)) <|
  .note (.rem "y = K/128 + t with |t| <= 1/256, exactly, in every rounding mode; i = K mod 2^32.") <|
  .let_ "K" (rneIR (.mul64 (v# 0) (.f64 wAn128))) <|
  .let_ "t" (.fma64 (v# 0) (.f64 wAnN128th) (v# 1)) <|
  .let_ "i" (.trunc (.bits64 (.add64 (v# 1) (.f64 wCd)))) <|
  .ite (piExIR (v# 1) (v# 0) 63#32 0#32) ex
    (unpack2 (.call (ps := [.u32, .f64]) (params := ["i", "t"]) "pi64_row" .hot (rowKerIR W)
      (.tcons (if cos then .iadd (v# 0) (.word 64#32) else v# 0) (.tcons (v# 1) .tnil))) last)

/-- `rowTinyF`. -/
def rowTinyIR : Exp [.f64] .f64 :=
  .note (.rem "Below 2^-60, pi*x. From 2^53 on x is an even integer: pi times the zero of its sign.") <|
  .mul64 (.ofBits64 (.and (.bits64 (v# 0)) (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
    (.word wAnPiTiny)) (.word 0xffffffffffffffff#64) (.word 0x8000000000000000#64)))) (.f64 wAnPIh)

/-- `sinpi`, `ends` outside `[2^-60, 2^53)`. -/
def sinpiRowFn (W : List (BitVec 64)) (last : Exp [.f64, .f64, .u32, .f64, .f64, .f64, .f64] .f64)
    (ends : Exp [.f64] .f64) (name : String) : Fn1D := ⟨name,
  piNfRange wAnPiTiny (rowMidIR W false (piNfSinIR (v# 4) (v# 0)) last) ends⟩

/-- `cospi`, `ends` outside `[2^-30, 2^53)`. -/
def cospiRowFn (W : List (BitVec 64)) (last : Exp [.f64, .f64, .u32, .f64, .f64, .f64, .f64] .f64)
    (ends : Exp [.f64] .f64) (name : String) : Fn1D := ⟨name,
  piNfRange wAnCosTiny (rowMidIR W true (piNfCosIR (v# 0)) last) ends⟩

/-! ## The programs compute the models -/

/-- `last` is `Z` of the pair. -/
def LastIR (last : Exp [.f64, .f64, .u32, .f64, .f64, .f64, .f64] .f64) (m : Mode)
    (Z : Binary64 → Binary64 → Binary64) : Prop :=
  ∀ (pool : Nat → Binary32) (h l : Binary64) (ρ : Env [.u32, .f64, .f64, .f64, .f64]),
    last.evalM m pool (.cons l (.cons h ρ)) = Z h l

theorem rowSumIR_last (m : Mode) : LastIR rowSumIR m (fun h l => ExecFloat.Binary.add h l m) := fun _ _ _ _ => rfl

private theorem unpack2_evalM {Γ : List Ty} {t : Ty} (m : Mode) (pool : Nat → Binary32) (e : Exp Γ (.tup [.f64, .f64]))
    (body : Exp (.f64 :: .f64 :: Γ) t) (ρ : Env Γ) : (unpack2 e body).evalM m pool ρ =
      body.evalM m pool (.cons (e.evalM m pool ρ).2.1 (.cons (e.evalM m pool ρ).1 ρ)) := rfl

theorem rowMidIR_evalM (W : List (BitVec 64)) (cos : Bool) {ex : Exp [.u32, .f64, .f64, .f64, .f64] .f64}
    {last : Exp [.f64, .f64, .u32, .f64, .f64, .f64, .f64] .f64} {m : Mode} {Z : Binary64 → Binary64 → Binary64}
    (hZ : LastIR last m Z) (pool : Nat → Binary32) {x : Binary64} {E : BitVec 32 → Binary64}
    (hE : ∀ (i : BitVec 32) (t K y : Binary64),
      ex.evalM m pool (.cons i (.cons t (.cons K (.cons y (.cons x .nil))))) = E i) :
    (rowMidIR W cos ex last).evalM m pool (.cons x .nil) = rowMidF W m cos E Z (piArg m x) := by
  have hy : (piArgIR (v# 0) : Exp [.f64] .f64).evalM m pool (.cons x .nil) = piArg m x := piArgIR_evalM _ _ _ _
  have hk : ∀ i t : _, (Exp.call (ps := [.u32, .f64]) (params := ["i", "t"]) "pi64_row" .hot (rowKerIR W)
      (.tcons (if cos then .iadd (v# 0) (.word 64#32) else v# 0) (.tcons (v# 1) .tnil)) :
        Exp [.u32, .f64, .f64, .f64, .f64] (.tup [.f64, .f64])).evalM m pool
        (.cons i (.cons t (.cons (rowKM m (piArg m x)) (.cons (piArg m x) (.cons x .nil))))) =
      ((rowKerM W m (rowOff cos i) t).1, (rowKerM W m (rowOff cos i) t).2, ()) := fun i t => by
    cases cos <;> exact rowKerIR_evalM W m pool _ _
  unfold rowMidIR
  simp only [Exp.evalM, hy, rneIR_evalM, Env.get, piNfExIR_evalM, unpack2_evalM]
  have h : ∀ (i : BitVec 32) (t : Binary64), last.evalM m pool
      (.cons (rowKerM W m (rowOff cos i) t).2 (.cons (rowKerM W m (rowOff cos i) t).1 (.cons i (.cons t
        (.cons (rowKM m (piArg m x)) (.cons (piArg m x) (.cons x .nil))))))) =
      Z (rowKerM W m (rowOff cos i) t).1 (rowKerM W m (rowOff cos i) t).2 := fun i t => hZ pool _ _ _
  have key : ∀ (i : BitVec 32) (t : Binary64),
      (if decide (piExW t i 63#32 0#32 = 0#64) = true then ex.evalM m pool (.cons i (.cons t
          (.cons (rowKM m (piArg m x)) (.cons (piArg m x) (.cons x .nil)))))
        else last.evalM m pool (.cons (rowKerM W m (rowOff cos i) t).2 (.cons (rowKerM W m (rowOff cos i) t).1
          (.cons i (.cons t (.cons (rowKM m (piArg m x)) (.cons (piArg m x) (.cons x .nil)))))))) =
      if piExW t i 63#32 0#32 = 0#64 then E i
        else Z (rowKerM W m (rowOff cos i) t).1 (rowKerM W m (rowOff cos i) t).2 := fun i t => by
    rw [hE, h]; simp only [decide_eq_true_eq]
  unfold rowMidF
  rw [← key]
  exact congrArg (fun p : Binary64 × Binary64 × Unit =>
    if decide (piExW (rowTM m (piArg m x)) (rowIM m (piArg m x)) 63#32 0#32 = 0#64) = true then
      ex.evalM m pool (.cons (rowIM m (piArg m x)) (.cons (rowTM m (piArg m x))
        (.cons (rowKM m (piArg m x)) (.cons (piArg m x) (.cons x .nil)))))
    else last.evalM m pool (.cons p.2.1 (.cons p.1 (.cons (rowIM m (piArg m x)) (.cons (rowTM m (piArg m x))
      (.cons (rowKM m (piArg m x)) (.cons (piArg m x) (.cons x .nil)))))))) (hk _ _)

theorem rowTinyIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    rowTinyIR.evalM m pool (.cons x .nil) = rowTinyF m x := by
  simp only [rowTinyIR, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- What `sinpiRowFn` computes. -/
theorem sinpiRowFn_runM (W : List (BitVec 64)) {last : Exp [.f64, .f64, .u32, .f64, .f64, .f64, .f64] .f64} {m : Mode}
    {Z : Binary64 → Binary64 → Binary64} (hZ : LastIR last m Z) (ends : Exp [.f64] .f64) (name : String) (x : Binary64) :
    (sinpiRowFn W last ends name).runM m x =
      if ¬alt64Cond wAnPiTiny x ∧ alt64Cond wPiNfAll x then
        rowMidF W m false (fun i => ExecFloat.Binary.ofNatBits (piNfSinW x i).toNat) Z (piArg m x)
      else ends.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := by
  unfold sinpiRowFn Fn1D.runM
  rw [piNfRange_evalM _ (by decide +kernel), rowMidIR_evalM W false hZ _
    (E := fun i => ExecFloat.Binary.ofNatBits (piNfSinW x i).toNat) (fun i t K y => by rw [piNfSinIR_evalM]; rfl)]

/-- What `cospiRowFn` computes. -/
theorem cospiRowFn_runM (W : List (BitVec 64)) {last : Exp [.f64, .f64, .u32, .f64, .f64, .f64, .f64] .f64} {m : Mode}
    {Z : Binary64 → Binary64 → Binary64} (hZ : LastIR last m Z) (ends : Exp [.f64] .f64) (name : String) (x : Binary64) :
    (cospiRowFn W last ends name).runM m x =
      if ¬alt64Cond wAnCosTiny x ∧ alt64Cond wPiNfAll x then
        rowMidF W m true (fun i => ExecFloat.Binary.ofNatBits (piNfCosW i).toNat) Z (piArg m x)
      else ends.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := by
  unfold cospiRowFn Fn1D.runM
  rw [piNfRange_evalM _ (by decide +kernel), rowMidIR_evalM W true hZ _
    (E := fun i => ExecFloat.Binary.ofNatBits (piNfCosW i).toNat) (fun i t K y => by rw [piNfCosIR_evalM]; rfl)]

end Mathri.Pi
