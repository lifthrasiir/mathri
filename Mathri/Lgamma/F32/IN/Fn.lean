/-
`mathri_lgammaf_in` (`Mathri.Lgamma.lgInFn`) as a MathriIR program and its Lean model in every
rounding mode (`lgInF`, `lgInFn_runM`): the paths of `mathri_lgammaf_cr` (`Mathri.Lgamma.coreM`,
or the binary64 of an exception), then the binary32 ends of that binary64 in the caller's mode
(`Mathri.F32.tail2IR`: one comparison and two selects):

    ±0, negative integers, ±∞    [+∞, +∞]
    1, 2                         [+0, +0]
    NaN                          [NaN, NaN]
    other finite x               the ends of `y`, the binary64 listed for the word `x` among the
                                 exceptions of `mathri_lgammaf_cr`, else `coreM`
                                 (from `x₀ = 0x1.895f1cp121` on, `2^200`: [max finite, +∞])
-/
module

public import Mathri.Lgamma.F32.Fn
public import Mathri.F32.EndsSel
public import Mathri.F32.EndsEx
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR tail2FM tail2IR tail2IR_evalM)
open Mathri.Pow (yIntW yIntIR)
open Mathri.Tgamma (TgWords negInt fIR)

/-! ## The model -/

/-- The binary64 to take the ends of: the one listed for the word `ux`, else `y`. -/
noncomputable def lgInV (X : List (Nat × Nat)) (ux : BitVec 32) (y : Binary64) : Binary64 :=
  match cpLook X ux with
  | some z => f64w z
  | none => y

/-- `mathri_lgammaf_in` in the mode `m`. -/
noncomputable def lgInF (m : Mode) (W : CPWords) (TW : TgWords) (X : List (Nat × Nat))
    (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (ux &&& 0x7fffffff#32) = 0#32 then endsW 0x7f800000#32 0x7f800000#32
    else if negInt ux = true then endsW 0x7f800000#32 0x7f800000#32
    else if ux = 0x3f800000#32 then endsW 0#32 0#32
    else if ux = 0x40000000#32 then endsW 0#32 0#32
    else tail2FM m (lgInV X ux (coreM m W TW ux))
  else if (ux &&& 0x7fffffff#32) = 0x7f800000#32 then endsW 0x7f800000#32 0x7f800000#32
  else endsW 0x7fc00000#32 0x7fc00000#32

/-! ## The MathriIR -/

/-- The ends of `body` around the specials, in the context `[ux, …]`. -/
def lgInEndsIR {Γ : List Ty} (body : Exp (.u32 :: Γ) (.tup [.f32, .f32])) :
    Exp (.u32 :: Γ) (.tup [.f32, .f32]) :=
  .note (.rem "Special inputs: [+inf, +inf] at the poles and +-inf, [+0, +0] at 1 and 2, NaNs.") <|
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
      (endsWIR 0x7f800000#32 0x7f800000#32)
      (.ite (.ite (.ult (.word 0x7fffffff#32) (v# 0)) (yIntIR (.and (v# 0) (.word 0x7fffffff#32)))
          fIR)
        (endsWIR 0x7f800000#32 0x7f800000#32)
        (.ite (.eq (v# 0) (.word 0x3f800000#32)) (endsWIR 0#32 0#32)
          (.ite (.eq (v# 0) (.word 0x40000000#32)) (endsWIR 0#32 0#32) body))))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (endsWIR 0x7f800000#32 0x7f800000#32) (endsWIR 0x7fc00000#32 0x7fc00000#32))

/-- The binary64 of the exception for the word in `v# 0`, else `k`. -/
def lgInVIR {Γ : List Ty} (H : ExHash2) (K : List (BitVec 32)) (V : List (BitVec 64))
    (k : Exp (.u32 :: Γ) .f64) : Exp (.u32 :: Γ) .f64 :=
  .note (.rem "The binary64 of a listed exception, found by the two-level hash.") <|
  .ite (.eq (.table "" K (slot2IR H)) (v# 0)) (.ofBits64 (.table "" V (slot2IR H))) k

/-- The MathriIR of `mathri_lgammaf_in`. -/
def lgInIR (W : CPWords) (TW : TgWords) (H : ExHash2) (K : List (BitVec 32))
    (V : List (BitVec 64)) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "ux" (.bits (v# 0))
    (lgInEndsIR
      (.note (.rem
        "y: the binary64 of lgammaf_cr; its ends in the current rounding mode are returned.") <|
       .let_ "y" (lgInVIR H K V (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) (coreIR W TW)))
        tail2IR))

def lgInFn (W : CPWords) (TW : TgWords) (H : ExHash2) (K : List (BitVec 32))
    (V : List (BitVec 64)) (name : String) : Fn1I := ⟨name, lgInIR W TW H K V⟩

/-! ## The program is the model -/

private theorem yIntIR_evalM' {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (ay : Exp Γ .u32)
    (ρ : Env Γ) : (yIntIR ay).evalM m pool ρ = yIntW (ay.evalM m pool ρ) := by
  simp only [yIntIR, yIntW, Mathri.Pow.yFracZeroIR, Mathri.Pow.yFracZero, Mathri.Pow.yShift,
    Exp.evalM, Env.get]
  rfl

theorem lgInVIR_evalM (m : Mode) {H : ExHash2} {E : List (Nat × Nat)} {K : List (BitVec 32)}
    {V : List (BitVec 64)} (hok : H.ok E K V = true) {Γ : List Ty} (k : Exp (.u32 :: Γ) .f64)
    (ux : BitVec 32) (ρ : Env Γ) :
    (lgInVIR H K V k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      lgInV E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ)) := by
  have hfit : ∀ p ∈ E, p.2 < 2 ^ 64 := by
    simp only [ExHash2.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    exact fun p hp => (hok.1.1.2 p hp).2
  have hs : H.shapeOK = true ∧ K.length = H.size ∧ V.length = H.size := by
    simp only [ExHash2.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.1.1.1, hok.1.1.1.2⟩
  have hL := ExHash2.look hok ux
  have hlt := H.slot_lt hs.1 ux
  unfold lgInV
  simp only [lgInVIR, Exp.evalM, Env.get, slot2IR_evalM m _ hs.1, hs.2.1, hs.2.2,
    Nat.mod_eq_of_lt hlt, decide_eq_true_eq]
  by_cases hk : K.getD (H.slot ux).toNat 0 = ux
  · rw [ite_eq_left hk] at hL
    cases hz : cpLook E ux with
    | none => rw [hz] at hL; simp at hL
    | some z =>
      rw [hz, Option.map_some, Option.some_inj] at hL
      obtain ⟨q, hq, -, e⟩ := ExHash2.cpLook_some_mem' hz
      have hzq : z < 2 ^ 64 := e ▸ hfit q hq
      simp only [hk, ↓reduceIte, hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzq]
  · rw [ite_eq_right hk] at hL
    cases hz : cpLook E ux with
    | none => exact ite_eq_right hk
    | some z => rw [hz] at hL; simp at hL

/-- **`mathri_lgammaf_in` in the mode `m` is the model.** -/
theorem lgInFn_runM (m : Mode) (W : CPWords) (TW : TgWords) {X : List (Nat × Nat)} {H : ExHash2}
    {K : List (BitVec 32)} {V : List (BitVec 64)} (hok : H.ok X K V = true) (name : String)
    (x : Binary32) :
    (lgInFn W TW H K V name).runM m x = ((lgInF m W TW X x).1, (lgInF m W TW X x).2.1) := by
  unfold lgInFn Fn1I.runM lgInIR lgInF
  simp only [lgInEndsIR, endsWIR, endsW, negInt, fIR, Exp.evalM, Env.get, decide_eq_true_eq,
    yIntIR_evalM', lgInVIR_evalM m hok, tail2IR_evalM, coreIR_evalM]
  split_ifs <;> rfl

end Mathri.Lgamma
