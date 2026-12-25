/-
The ends of a CellPoly interval version whose exceptions include exact results: a listed input
takes the ends of its listed binary64 by `Mathri.F32.tailFM`, which gives `[c, c]` when that
binary64 is the binary32 `c` itself (`tailM_exact`), and every other input those of the kernel by
`Mathri.F32.tail2FM`, one comparison and two selects, right where the kernel's value is no binary32
(strictly inside a cell, `tail2FM_eq_cell`).

* `cpTailXIR`: the program, `cpTailXFM` its model (`cpTailXIR_evalM`).
* `cpTailEIR`, `cpTailEFM` (`cpTailEIR_evalM`): the ends of the listed or the kernel's binary64 by
  `Mathri.F32.tail3FM`, which is `tailFM` (`tail3FM_eq_max`), for a kernel exact at inputs whose
  result is a binary32 (`exp2m1f` at the integers): one comparison more than `tail2FM`.
-/
module

public import Mathri.F32.EndsSelEx

@[expose] public section

namespace Mathri.F32

open Mathri.IR Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The ends in the mode `m`: by `tailFM` of the binary64 listed in `E` for the word `ux`, or by
`tail2FM` of `v`. -/
def cpTailXFM (m : Mode) (E : List (Nat × Nat)) (ux : BitVec 32) (v : Binary64) : Ends32 :=
  match cpLook E ux with
  | some z => tailFM m (F64.f64w z)
  | none => tail2FM m v

/-- `cpTailXFM` as a program: the listed binary64 for `ux` (by the hash `H`) through `tailIR`, or
the kernel `k` (in the context `[ux, …]`) through `tail2IR`. -/
def cpTailXIR {Γ : List Ty} (H : ExHash) (E : List (Nat × Nat)) (k : Exp (.u32 :: Γ) .f64) :
    Exp (.u32 :: Γ) (.tup [.f32, .f32]) :=
  match E with
  | [] => .let_ "v" k tail2IR
  | _ :: _ =>
    .note (.rem "Hard input: ends from its listed double; else from the kernel.") <|
    .ite (.eq (.table "" (cpKeys H E) (cpSlotIR H)) (v# 0))
      (.let_ "z" (.ofBits64 (.table "" (cpVals H E) (cpSlotIR H))) tailIR) (.let_ "v" k tail2IR)

theorem cpTailXIR_evalM (m : Mode) {Γ : List Ty} {H : ExHash} {E : List (Nat × Nat)}
    (hok : cpHashOK H E = true) (k : Exp (.u32 :: Γ) .f64) (ux : BitVec 32) (ρ : Env Γ) :
    (cpTailXIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      cpTailXFM m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ)) := by
  have hfit : ∀ p ∈ E, p.2 < 2 ^ 64 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    exact fun p hp => (hok.1.1.2 p hp).2
  have hb : H.bits ≤ 32 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  have hL := cpHash_look hok ux
  unfold cpTailXFM
  cases E with
  | nil => exact tail2IR_evalM m _ _ _
  | cons p l =>
    have hlt := H.slot_lt hb ux
    have hs : (ux * H.mul) >>> (32 - H.bits) = H.slot ux := rfl
    simp only [cpTailXIR, cpSlotIR, Exp.evalM, Env.get, hs, cpKeys_length, cpVals_length,
      Nat.mod_eq_of_lt hlt, decide_eq_true_eq, tail2IR_evalM, tailIR_evalM]
    by_cases hk : (cpKeys H (p :: l)).getD (H.slot ux).toNat 0 = ux
    · rw [ite_eq_left hk] at hL
      rw [ite_eq_left hk]
      cases hz : cpLook (p :: l) ux with
      | none => rw [hz] at hL; simp at hL
      | some z =>
        rw [hz, Option.map_some, Option.some_inj] at hL
        obtain ⟨q, hq, -, e⟩ := cpLook_some' hz
        have hzq : z < 2 ^ 64 := e ▸ hfit q hq
        rw [hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzq]
    · rw [ite_eq_right hk] at hL
      rw [ite_eq_right hk]
      cases hz : cpLook (p :: l) ux with
      | none => rfl
      | some z => rw [hz] at hL; simp at hL

/-- The ends in the mode `m`: by `tailFM` of the binary64 listed in `E` for the word `ux`, or of
`v`. -/
def cpTailEFM (m : Mode) (E : List (Nat × Nat)) (ux : BitVec 32) (v : Binary64) : Ends32 :=
  match cpLook E ux with
  | some z => tail3FM m (F64.f64w z)
  | none => tail3FM m v

/-- `cpTailEFM` as a program: the listed binary64 for `ux` (by the hash `H`), or the kernel `k`
(in the context `[ux, …]`), through `tail3IR`. -/
def cpTailEIR {Γ : List Ty} (H : ExHash) (E : List (Nat × Nat)) (k : Exp (.u32 :: Γ) .f64) :
    Exp (.u32 :: Γ) (.tup [.f32, .f32]) :=
  match E with
  | [] => .let_ "v" k tail3IR
  | _ :: _ =>
    .note (.rem "v: the listed double of a hard input, else the kernel; its ends follow.") <|
    .let_ "v" (.ite (.eq (.table "" (cpKeys H E) (cpSlotIR H)) (v# 0))
      (.ofBits64 (.table "" (cpVals H E) (cpSlotIR H))) k) tail3IR

theorem cpTailEIR_evalM (m : Mode) {Γ : List Ty} {H : ExHash} {E : List (Nat × Nat)}
    (hok : cpHashOK H E = true) (k : Exp (.u32 :: Γ) .f64) (ux : BitVec 32) (ρ : Env Γ) :
    (cpTailEIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      cpTailEFM m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ)) := by
  have hfit : ∀ p ∈ E, p.2 < 2 ^ 64 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    exact fun p hp => (hok.1.1.2 p hp).2
  have hb : H.bits ≤ 32 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  have hL := cpHash_look hok ux
  unfold cpTailEFM
  cases E with
  | nil => exact tail3IR_evalM m _ _ _
  | cons p l =>
    have hlt := H.slot_lt hb ux
    have hs : (ux * H.mul) >>> (32 - H.bits) = H.slot ux := rfl
    simp only [cpTailEIR, cpSlotIR, Exp.evalM, Env.get, hs, cpKeys_length, cpVals_length,
      Nat.mod_eq_of_lt hlt, decide_eq_true_eq, tail3IR_evalM]
    by_cases hk : (cpKeys H (p :: l)).getD (H.slot ux).toNat 0 = ux
    · rw [ite_eq_left hk] at hL
      rw [ite_eq_left hk]
      cases hz : cpLook (p :: l) ux with
      | none => rw [hz] at hL; simp at hL
      | some z =>
        rw [hz, Option.map_some, Option.some_inj] at hL
        obtain ⟨q, hq, -, e⟩ := cpLook_some' hz
        have hzq : z < 2 ^ 64 := e ▸ hfit q hq
        rw [hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzq]
    · rw [ite_eq_right hk] at hL
      rw [ite_eq_right hk]
      cases hz : cpLook (p :: l) ux with
      | none => rfl
      | some z => rw [hz] at hL; simp at hL

end Mathri.F32
