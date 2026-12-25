/-
`mathri_tgammaf_in` on the kernel of `mathri_tgammaf_cr` (`Mathri.Tgamma.coreM`), in every rounding
mode, as a MathriIR program and its Lean model:

    ux = bits(x)
    ux listed among the exceptions of `_cr`   the ends of its binary64 `z`, with `tail3IR`
                                              (`[z, z]` where `z` is a binary32: 1 … 14)
    ±0                       [±∞, ±∞] (divide-by-zero)
    x < 0 an integer, -∞     [NaN, NaN] (invalid)
    +∞                       [+∞, +∞]
    NaN                      [NaN, NaN]
    otherwise                the ends of the binary64 of `_cr` (`coreM`), with `tail2IR`

`coreM` is the kernel, or the constant of an overflowing or underflowing input (`otherM`); its
ends in every mode are `[M, +∞]` and `[-∞, -M]` for `2^200`, `[+0, 2^-149]` and `[-2^-149, -0]`
for `±2^-160`, and one binary32 below `2^e` (above for `x < 0`) for `x = ±2^-e`.
-/
module

public import Mathri.Tgamma.F32.Fn
public import Mathri.F32.EndsSelEx
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR tail2FM tail2IR tail2IR_evalM tail3FM tail3IR tail3IR_evalM)
open Mathri.Pow (yIntW yIntIR yShift)

/-! ## The model -/

/-- `endsF` on both ends. -/
noncomputable def endsInF (ux : BitVec 32) (r : Ends32) : Ends32 :=
  (endsF ux r.1, endsF ux r.2.1, ())

/-- The model of `mathri_tgammaf_in` in the mode `m`. -/
noncomputable def tgInF (m : Mode) (W : TgWords) (X : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  match cpLook X ux with
  | some z => tail3FM m (f64w z)
  | none => endsInF ux (tail2FM m (coreM m W ux))

/-! ## The MathriIR -/

/-- `endsInF` around `body`, in the context `[ux, …]`, with the flags of `endsIR`. -/
def endsInIR {Γ : List Ty} (body : Exp (.u32 :: Γ) (.tup [.f32, .f32])) :
    Exp (.u32 :: Γ) (.tup [.f32, .f32]) :=
  .note (.rem "\nSpecial values: +-0 gives [+-inf, +-inf] (divide-by-zero); a negative integer") <|
  .note (.rem "or -inf") <|
  .note (.rem "gives [NaN, NaN] (invalid); +inf gives [inf, inf]; NaN gives [NaN, NaN].") <|
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
      (.flag .divByZero (.ofBits (.word 0#32))
        (.ite (.eq (v# 0) (.word 0#32)) (endsWIR 0x7f800000#32 0x7f800000#32)
          (endsWIR 0xff800000#32 0xff800000#32)))
      (.ite (.ite (.ult (.word 0x7fffffff#32) (v# 0)) (yIntIR (.and (v# 0) (.word 0x7fffffff#32)))
          fIR)
        (.flag .invalid (.ofBits (.word 0#32)) (endsWIR 0x7fc00000#32 0x7fc00000#32))
        body))
    (.ite (.eq (v# 0) (.word 0x7f800000#32)) (endsWIR 0x7f800000#32 0x7f800000#32)
      (.ite (.eq (v# 0) (.word 0xff800000#32))
        (.flag .invalid (.ofBits (.word 0#32)) (endsWIR 0x7fc00000#32 0x7fc00000#32))
        (endsWIR 0x7fc00000#32 0x7fc00000#32)))

/-- The MathriIR of `mathri_tgammaf_in`. -/
def tgInIR (W : TgWords) (X : List (Nat × Nat)) (H : ExHash) : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "Enclosure of tgamma(x): the ends from the binary64 of the correctly rounded") <|
  .note (.rem "kernel.") <|
  .let_ "ux" (.bits (v# 0))
    (match X with
    | [] => endsInIR (.let_ "y" (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) (coreIR W)) tail2IR)
    | _ :: _ =>
      .note (.rem "A listed hard input: the ends around its stored binary64 value.") <|
      .ite (.eq (.table "" (cpKeys H X) (cpSlotIR H)) (v# 0))
        (.let_ "z" (.ofBits64 (.table "" (cpVals H X) (cpSlotIR H))) tail3IR)
        (endsInIR (.let_ "y" (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) (coreIR W)) tail2IR)))

def tgInFn (W : TgWords) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, tgInIR W X H⟩

/-! ## The program is the model -/

private theorem yIntIR_evalM' {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (ay : Exp Γ .u32)
    (ρ : Env Γ) : (yIntIR ay).evalM m pool ρ = yIntW (ay.evalM m pool ρ) := by
  simp only [yIntIR, yIntW, Mathri.Pow.yFracZeroIR, Mathri.Pow.yFracZero, yShift, Exp.evalM,
    Env.get]
  rfl

theorem endsInIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (body : Exp (.u32 :: Γ) (.tup [.f32, .f32])) (ux : BitVec 32) (ρ : Env Γ) :
    (endsInIR body).evalM m pool (.cons ux ρ) =
      endsInF ux (body.evalM m pool (.cons ux ρ)) := by
  have hf : ∀ {Δ : List Ty} (σ : Env Δ), (fIR (Γ := Δ)).evalM m pool σ = false := fun _ => by
    simp [fIR, Exp.evalM]
  unfold endsInF
  simp only [endsInIR, Exp.evalM, Env.get, yIntIR_evalM', endsF, negInt, hf, decide_eq_true_eq,
    ite_self, endsWIR]
  split_ifs <;> rfl

/-- **`mathri_tgammaf_in` in the mode `m` is the model.** -/
theorem tgInFn_runM (m : Mode) (W : TgWords) {X : List (Nat × Nat)} {H : ExHash}
    (hok : X ≠ [] → cpHashOK H X = true) (name : String) (x : Binary32) :
    (tgInFn W X H name).runM m x = ((tgInF m W X x).1, (tgInF m W X x).2.1) := by
  unfold tgInFn Fn1I.runM tgInIR tgInF
  cases X with
  | nil =>
    simp only [cpLook, Exp.evalM, Env.get, endsInIR_evalM, tail2IR_evalM, coreIR_evalM]
  | cons p l =>
    have hok := hok (List.cons_ne_nil _ _)
    have hfit : ∀ p0 ∈ p :: l, p0.2 < 2 ^ 64 := by
      simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
      exact fun p0 hp => (hok.1.1.2 p0 hp).2
    have hb : H.bits ≤ 32 := by
      simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hok.1.1.1.2
    simp only [cpSlotIR, Exp.evalM, Env.get, cpKeys_length, cpVals_length, decide_eq_true_eq,
      endsInIR_evalM, tail2IR_evalM, tail3IR_evalM, coreIR_evalM]
    generalize BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = ux
    have hL := cpHash_look hok ux
    have hlt := H.slot_lt hb ux
    have hs : (ux * H.mul) >>> (32 - H.bits) = H.slot ux := rfl
    rw [hs, Nat.mod_eq_of_lt hlt]
    by_cases hk : (cpKeys H (p :: l)).getD (H.slot ux).toNat 0 = ux
    · rw [ite_eq_left hk] at hL
      rw [ite_eq_left hk]
      cases hz : cpLook (p :: l) ux with
      | none => rw [hz] at hL; simp at hL
      | some z =>
        rw [hz, Option.map_some, Option.some_inj] at hL
        obtain ⟨q, hq, -, e⟩ := F32.cpLook_some' hz
        have hzq : z < 2 ^ 64 := e ▸ hfit q hq
        rw [hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzq]
    · rw [ite_eq_right hk] at hL
      rw [ite_eq_right hk]
      cases hz : cpLook (p :: l) ux with
      | none => rfl
      | some z => rw [hz] at hL; simp at hL

end Mathri.Tgamma
