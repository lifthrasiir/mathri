/-
`sinpif_in` and `cospif_in` on the CellPoly kernels of `sinpif_cr` and `cospif_cr`
(`Mathri.Pi.F32.CR.CellPoly.Fn`), in every rounding mode:

    ux = bits(x), ax = ux & 0x7fffffff
    ux listed in E        → the binary32 ends (`Mathri.F32.tail2FM`) of its binary64 `z`
    sinpi, 0 < ax < 2^-29 → the ends of `x·π₆₄`
    cospi, 0 < ax < 2^-14 → the ends of `1 - 2^-31`: [1⁻, 1]
    ax < 2^23             → the reduction of `sinpi`, `cospi` (`pcRS`, `pcRC`, the sign words):
                            0 < r < 1/2: the ends of `±r·P(r²)`; r = 1/2: [±1, ±1];
                            r = 0: [±0, ±0] (sinpi, the sign of x), [+0, +0] (cospi)
    larger finite         → sinpi: [±0, ±0] (the sign of x); cospi: [±1, ±1] by the parity of
                            the word below 2^24, [1, 1] above
    NaN, ±∞               → [NaN, NaN]

`E` holds the exceptions of the correctly rounded programs and their hard inputs, each with a
binary64 strictly inside the cell of `|f(x)|`. The models are `pcInSinF`, `pcInCosF`;
`pcInSinFn_runM`, `pcInCosFn_runM` run the programs in the mode `m`.
-/
module

public import Mathri.Pi.F32.CR.CellPoly.Fn
public import Mathri.F32.EndsSel
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR)

/-! ## The models -/

/-- Both ends at `y`. -/
def pcBoth (y : Binary32) : Ends32 := (y, y, ())

/-- The reduced branch: the ends of the kernel for `0 < r < 1/2`, `±1` at `r = 1/2`, `zero` at
`r = 0`. -/
def pcBranchIn (m : Mode) (P : PCPoly) (r : Binary64) (sg : BitVec 32) (zero : Binary32) :
    Ends32 :=
  if (ExecFloat.Binary.ofNatBits 0 : Binary64) < r then
    if r < f64w wPCHalf then F32.tail2FM m (pcSigned sg (pcKer m (f64w P.c) (P.cs.map f64w) r))
    else pcBoth (pcOne sg)
  else pcBoth zero

/-- `sinpi` in the mode `m`, without the exceptions. -/
def pcInSinC (m : Mode) (P : PCPoly) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (0x30ffffff#32).toNat then
    F32.tail2FM m (mul64M m (extM m x) (f64w wPCPi))
  else if (ux &&& 0x7fffffff#32).toNat < (0x4b000000#32).toNat then
    pcBranchIn m P (pcRS m x) (pcSgS m x ux)
      (ExecFloat.Binary.ofNatBits (ux &&& 0x80000000#32).toNat)
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    pcBoth (ExecFloat.Binary.ofNatBits (ux &&& 0x80000000#32).toNat)
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- `cospi` in the mode `m`, without the exceptions. -/
def pcInCosC (m : Mode) (P : PCPoly) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (0x387fffff#32).toNat then
    F32.tail2FM m (f64w wPCCos1)
  else if (ux &&& 0x7fffffff#32).toNat < (0x4b000000#32).toNat then
    pcBranchIn m P (pcRC m x) (pcSgC m x) (ExecFloat.Binary.ofNatBits 0)
  else if (ux &&& 0x7fffffff#32).toNat < (0x4b800000#32).toNat then
    pcBoth (pcOne (ux &&& 1#32))
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    pcBoth (ExecFloat.Binary.ofNatBits 0x3f800000)
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- The exceptions `E` by the word `ux`: the ends of the listed `z`, else `k`. -/
def pcExcIn (m : Mode) (E : List (Nat × Nat)) (ux : BitVec 32) (k : Ends32) : Ends32 :=
  match cpLook E ux with
  | some z => F32.tail2FM m (f64w z)
  | none => k

/-- **The model of `sinpif_in`** in the mode `m`. -/
def pcInSinF (m : Mode) (P : PCPoly) (E : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  pcExcIn m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (pcInSinC m P x)

/-- **The model of `cospif_in`** in the mode `m`. -/
def pcInCosF (m : Mode) (P : PCPoly) (E : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  pcExcIn m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (pcInCosC m P x)

/-! ## The MathriIR -/

/-- Both ends at the binary32 `e`. -/
def pcBothIR {Γ : List Ty} (e : Exp Γ .f32) : Exp Γ (.tup [.f32, .f32]) :=
  .let_ e (.tcons (v# 0) (.tcons (v# 0) .tnil))

/-- The reduced branch on `r` (variable 1) and the sign word (variable 0). -/
def pcBranchInIR {Γ : List Ty} (P : PCPoly) (zero : Exp (.u32 :: .f64 :: Γ) .f32) :
    Exp (.u32 :: .f64 :: Γ) (.tup [.f32, .f32]) :=
  .ite (.lt64 (.f64 0) (v# 1))
    (.ite (.lt64 (v# 1) (.f64 wPCHalf))
      (.let_ (.let_ (.mul64 (v# 1) (v# 1))
          (.let_ (.mul64 (v# 2) (pcHornerIR P.c P.cs))
            (.ite (.eq (v# 2) (.word 1#32)) (.neg64 (v# 0)) (v# 0))))
        F32.tail2IR)
      (pcBothIR (.ite (.eq (v# 0) (.word 1#32)) (.f32 0xbf800000) (.f32 0x3f800000))))
    (pcBothIR zero)

/-- `pcRedIR` with ends. -/
def pcRedInIR {Γ : List Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .u32 :: .u32 :: .f32 :: Γ) (.tup [.f32, .f32])) :
    Exp (.u32 :: .u32 :: .f32 :: Γ) (.tup [.f32, .f32]) :=
  .let_ (.ext (.abs (v# 2)))
    (.let_ (.add64 (v# 0) (.f64 wPCSH))
      (.let_ (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wPCSH))) body))

/-- `pcInSinC` on `ux` and `x`. -/
def pcInSinCIR (P : PCPoly) : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  (.let_ (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x30ffffff#32))
      (.let_ (.mul64 (.ext (v# 2)) (.f64 wPCPi)) F32.tail2IR)
      (.ite (.ult (v# 0) (.word 0x4b000000#32))
        (pcRedInIR
          (.let_ (.sub64 (.f64 wPCHalf) (pcAbsIR (.sub64 (.f64 wPCHalf) (pcAbsIR (v# 0)))))
            (.let_ (.xor (.xor (.shr (v# 5) 31) (.and (.trunc (.bits64 (v# 2))) (.word 1#32)))
                (.ite (.lt64 (v# 1) (.f64 0)) (.word 1#32) (.word 0#32)))
              (pcBranchInIR P (.ofBits (.and (v# 6) (.word 0x80000000#32)))))))
        (.ite (.ult (v# 0) (.word 0x7f800000#32))
          (pcBothIR (.ofBits (.and (v# 1) (.word 0x80000000#32))))
          (endsWIR 0x7fc00000#32 0x7fc00000#32)))))

/-- `pcInCosC` on `ux` and `x`. -/
def pcInCosCIR (P : PCPoly) : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  (.let_ (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x387fffff#32))
      (.let_ (.f64 wPCCos1) F32.tail2IR)
      (.ite (.ult (v# 0) (.word 0x4b000000#32))
        (pcRedInIR
          (.let_ (.sub64 (.f64 wPCHalf) (pcAbsIR (v# 0)))
            (.let_ (pcAbsIR (v# 0))
              (.let_ (.xor (.and (.trunc (.bits64 (v# 3))) (.word 1#32))
                  (.ite (.lt64 (v# 1) (.f64 0)) (.word 1#32) (.word 0#32)))
                (pcBranchInIR P (.f32 0))))))
        (.ite (.ult (v# 0) (.word 0x4b800000#32))
          (pcBothIR (.ite (.eq (.and (v# 1) (.word 1#32)) (.word 1#32)) (.f32 0xbf800000)
            (.f32 0x3f800000)))
          (.ite (.ult (v# 0) (.word 0x7f800000#32))
            (pcBothIR (.f32 0x3f800000))
            (endsWIR 0x7fc00000#32 0x7fc00000#32))))))

/-- The exceptions by the perfect hash `H` on the word `ux` (variable 0), around `k`. -/
def pcExcInIR {Γ : List Ty} (H : ExHash) (E : List (Nat × Nat))
    (k : Exp (.u32 :: Γ) (.tup [.f32, .f32])) : Exp (.u32 :: Γ) (.tup [.f32, .f32]) :=
  match E with
  | [] => k
  | _ :: _ =>
    .ite (.eq (.table (cpKeys H E) (cpSlotIR H)) (v# 0))
      (.let_ (.ofBits64 (.table (cpVals H E) (cpSlotIR H))) F32.tail2IR) k

/-- The programs. -/
def pcInSinFn (P : PCPoly) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, .let_ (.bits (v# 0)) (pcExcInIR H E (pcInSinCIR P))⟩
def pcInCosFn (P : PCPoly) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, .let_ (.bits (v# 0)) (pcExcInIR H E (pcInCosCIR P))⟩

/-! ## The programs are the models -/

theorem pcExcInIR_evalM (m : Mode) {Γ : List Ty} {H : ExHash} {E : List (Nat × Nat)}
    (hok : cpHashOK H E = true) (k : Exp (.u32 :: Γ) (.tup [.f32, .f32])) (ux : BitVec 32)
    (ρ : Env Γ) :
    (pcExcInIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      pcExcIn m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ)) := by
  have hfit : ∀ p ∈ E, p.2 < 2 ^ 64 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    exact fun p hp => (hok.1.1.2 p hp).2
  have hb : H.bits ≤ 32 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  have hL := cpHash_look hok ux
  unfold pcExcIn
  cases E with
  | nil => rfl
  | cons p l =>
    have hlt := H.slot_lt hb ux
    have hs : (ux * H.mul) >>> (32 - H.bits) = H.slot ux := rfl
    simp only [pcExcInIR, cpSlotIR, Exp.evalM, Env.get, hs, cpKeys_length, cpVals_length,
      Nat.mod_eq_of_lt hlt, decide_eq_true_eq, F32.tail2IR_evalM]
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

private theorem pcInSinCIR_evalM (m : Mode) (P : PCPoly) (x : Binary32) :
    (pcInSinCIR P).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      pcInSinC m P x := by
  unfold pcInSinCIR pcInSinC pcRedInIR pcBranchInIR pcBranchIn pcAbsIR pcBothIR pcBoth
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, pcHornerIR_evalM, F32.tail2IR_evalM]
  rfl

private theorem pcInCosCIR_evalM (m : Mode) (P : PCPoly) (x : Binary32) :
    (pcInCosCIR P).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      pcInCosC m P x := by
  unfold pcInCosCIR pcInCosC pcRedInIR pcBranchInIR pcBranchIn pcAbsIR pcBothIR pcBoth
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, pcHornerIR_evalM, F32.tail2IR_evalM]
  rfl

/-- **`sinpif_in` in the mode `m` is the model.** -/
theorem pcInSinFn_runM (m : Mode) (P : PCPoly) {E : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (pcInSinFn P E H name).runM m x = ((pcInSinF m P E x).1, (pcInSinF m P E x).2.1) := by
  unfold pcInSinFn Fn1I.runM pcInSinF
  simp only [Exp.evalM, Env.get, pcExcInIR_evalM m hok, pcInSinCIR_evalM]

/-- **`cospif_in` in the mode `m` is the model.** -/
theorem pcInCosFn_runM (m : Mode) (P : PCPoly) {E : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (pcInCosFn P E H name).runM m x = ((pcInCosF m P E x).1, (pcInCosF m P E x).2.1) := by
  unfold pcInCosFn Fn1I.runM pcInCosF
  simp only [Exp.evalM, Env.get, pcExcInIR_evalM m hok, pcInCosCIR_evalM]

end Mathri.Pi
