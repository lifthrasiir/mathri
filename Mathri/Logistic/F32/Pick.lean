/-
What the binary32 programs of the family do with the binary64 value of their kernel, and its proof:

* `pick E ux y`: the binary64 listed for the word `ux` among the exceptions `E`, or `y`;
* `posEnds m v`: the ends of a positive result, `[+0, 2^-149]` below `2^-149`, where the cells of
  the 25-bit grid do not apply, and `Mathri.F32.tail2FM` from there on (`posEnds_cell`);
* `excOK`, `excCover`: the checks of the exceptions against the list of an axiom.

They are those of the binary32 `erfc` (`Mathri.Erfc.F32.IN.CellFn`), without its kernel and its
certificates.
-/
module

public import Mathri.F32.CellPoly
public import Mathri.F32.EndsSel
public import Mathri.IR.ModeIn
import Mathri.F32.EndsX
import Mathri.F32.InMin
import Mathri.F32.Class
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Logistic

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (Ends32 endsW endsWIR tail2FM tail2IR tail2IR_evalM)

/-- `2^-149` as a binary64 word. -/
def w149 : Nat := 0x36a0000000000000

/-- The binary64 of the exception listed for `ux`, or `y`. -/
def pick (E : List (Nat × Nat)) (ux : BitVec 32) (y : Binary64) : Binary64 :=
  match cpLook E ux with
  | some z => f64w z
  | none => y

/-- The ends of the binary64 `v` of a positive result: `[+0, 2^-149]` below `2^-149`, where the
cells of the 25-bit grid do not apply, and otherwise those of `Mathri.F32.tail2FM`. -/
def posEnds (m : Mode) (v : Binary64) : Ends32 :=
  if decide (v < f64w w149) then endsW 0#32 1#32 else tail2FM m v

/-- `pick`, as a program on `ux` in `v# 0`, the kernel `k`. -/
def pickIR {Γ : List Ty} (H : ExHash) (E : List (Nat × Nat)) (k : Exp (.u32 :: Γ) .f64) :
    Exp (.u32 :: Γ) .f64 :=
  match E with
  | [] => k
  | _ :: _ =>
    .ite (.eq (.table "" (cpKeys H E) (cpSlotIR H)) (v# 0))
      (.ofBits64 (.table "" (cpVals H E) (cpSlotIR H))) k

/-- `posEnds`, on the binary64 in front of the context. -/
def posEndsIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f32, .f32]) :=
  .ite (.lt64 (v# 0) (.f64 w149)) (endsWIR 0#32 1#32) tail2IR

theorem pickIR_evalM (m : Mode) {Γ : List Ty} {H : ExHash} {E : List (Nat × Nat)}
    (hok : cpHashOK H E = true) (k : Exp (.u32 :: Γ) .f64) (ux : BitVec 32) (ρ : Env Γ) :
    (pickIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      pick E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ)) := by
  have hfit : ∀ p ∈ E, p.2 < 2 ^ 64 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    exact fun p hp => (hok.1.1.2 p hp).2
  have hb : H.bits ≤ 32 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  have hL := cpHash_look hok ux
  unfold pick
  cases E with
  | nil => rfl
  | cons p l =>
    have hlt := H.slot_lt hb ux
    have hs : (ux * H.mul) >>> (32 - H.bits) = H.slot ux := rfl
    simp only [pickIR, cpSlotIR, Exp.evalM, Env.get, hs, cpKeys_length, cpVals_length,
      Nat.mod_eq_of_lt hlt, decide_eq_true_eq]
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

/-- Every exception `(w, z)` is a binary32 word listed in `near` with a cell `n` that holds `z`. -/
def excOK (X near : List (ℕ × ℕ)) : Bool :=
  X.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup p.1 with
    | some n => cpInCell n (f64w p.2)
    | none => false

/-- Every listed input is an exception. -/
def excCover (near X : List (ℕ × ℕ)) : Bool :=
  near.all fun p => (X.map Prod.fst).contains p.1

/-! ## The cells below `2^-149` -/

private theorem g25_le2 {n : ℕ} (h : n ≤ 2) : F32.g25 n ≤ 2 ^ (-149 : ℤ) := by
  unfold F32.g25
  rw [ite_eq_left (by omega)]
  have : (n : ℝ) ≤ 2 := by exact_mod_cast h
  calc (n : ℝ) * 2 ^ (-150 : ℤ) ≤ 2 * 2 ^ (-150 : ℤ) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = 2 ^ (-149 : ℤ) := by norm_num

private theorem g25_ge2 {n : ℕ} (h : 2 ≤ n) : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.g25 n := by
  unfold F32.g25
  by_cases hn : n < 2 ^ 24
  · rw [ite_eq_left hn]
    have : (2 : ℝ) ≤ n := by exact_mod_cast h
    calc (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by norm_num
      _ ≤ n * 2 ^ (-150 : ℤ) := mul_le_mul_of_nonneg_right this (by positivity)
  · rw [ite_eq_right hn]
    have h1 : (2 : ℝ) ^ 24 ≤ ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℝ) := by
      have : 2 ^ 24 ≤ 2 ^ 24 + n % 2 ^ 24 := Nat.le_add_right _ _
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ (-150 : ℤ) ≤ 2 ^ (((n / 2 ^ 24 : ℕ) : ℤ) - 151) :=
      zpow_le_zpow_right₀ (by norm_num) (by have : 1 ≤ n / 2 ^ 24 := by omega
                                            omega)
    calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ 24 * 2 ^ (-150 : ℤ) := by norm_num
      _ ≤ ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℝ) * 2 ^ (((n / 2 ^ 24 : ℕ) : ℤ) - 151) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)

/-- **The ends of a binary64 in the cell of `F`**: `[+0, 2^-149]` below `2^-149` (the cell and `F`
lie below it too), and the ends of `F` otherwise. -/
theorem posEnds_cell (m : Mode) {a : Binary64} (ha : Fin64 a) {F : ℝ} {n : ℕ}
    (ha1 : F32.g25 n < val a) (ha2 : val a < F32.g25 (n + 1)) (hmax : val a ≤ F32.maxR)
    (hF1 : F32.g25 n < F) (hF2 : F < F32.g25 (n + 1)) :
    F32.EnclX (posEnds m a).1 (posEnds m a).2.1 F := by
  have hg : 0 ≤ F32.g25 n := g25_nonneg n
  have hF0 : 0 < F := by linarith only [hg, hF1]
  have ha0 : 0 < val a := by linarith only [hg, ha1]
  obtain ⟨wf, wv⟩ := of_decodes (w := w149) (q := 1 / 2 ^ 149) (by unfold w149; decide +kernel)
  have wv' : val (f64w w149) = 2 ^ (-149 : ℤ) := by rw [wv]; push_cast; norm_num
  unfold posEnds
  by_cases hv : decide (a < f64w w149) = true
  · rw [ite_eq_left hv]
    have hlt : val a < 2 ^ (-149 : ℤ) := by
      have := (lt_iff ha wf).1 (of_decide_eq_true hv)
      rwa [wv'] at this
    have hn : n ≤ 1 := by
      by_contra hn
      have := g25_ge2 (n := n) (by omega)
      linarith only [this, ha1, hlt]
    have := g25_le2 (n := n + 1) (by omega)
    exact F32.enclX_min_pos hF0 (by linarith only [hF2, this])
  · rw [ite_eq_right hv]
    have hge : 2 ^ (-149 : ℤ) ≤ val a := by
      have : ¬ val a < val (f64w w149) := fun h => hv (decide_eq_true ((lt_iff ha wf).2 h))
      rw [wv'] at this; exact not_lt.1 this
    have hn : 2 ≤ n := by
      by_contra hn
      have := g25_le2 (n := n + 1) (by omega)
      linarith only [this, ha2, hge]
    have h149 := g25_ge2 hn
    exact F32.tail2M_enclX_cell_signed m ha (n := n)
      (by rw [abs_of_pos ha0]; exact hmax) (by rw [abs_of_pos hF0]; linarith only [h149, hF1])
      (by constructor <;> intro h <;> linarith only [h, ha0, hF0])
      (by rw [abs_of_pos ha0]; exact ha1) (by rw [abs_of_pos ha0]; exact ha2)
      (by rw [abs_of_pos hF0]; exact hF1) (by rw [abs_of_pos hF0]; exact hF2)

end Mathri.Logistic
