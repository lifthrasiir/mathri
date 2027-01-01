/-
The sines that the binary32 functions of `Mathri.Special` computed from a sine run outside round-to-nearest (`SinAny`):
in binary64 of a binary32 `x`, `|x| ≥ 2^-12`, in every rounding mode, within `2^-28` relatively.

* `SinAny.plain`: `Mathri.Special.F32.sinK`, without FMA;
* `SinAny.fma`: below `2^20` the row kernel of `sinf` in the caller's mode (`Mathri.Sin.Row.kerD`), about 20 cycles
  shorter on the Apple M4.
-/
module

public import Mathri.Special.F32.AnySin
public import Mathri.Sin.F32.AnyMode.RowDir
import Mathri.F32.Cmp
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.F32

open Mathri.IR Mathri.F64 Mathri.Sin Mathri.Sin.Row FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A sine of every mode: its call, and that it computes some `K` with the error wanted. -/
structure SinAny where
  call : {Γ : List Ty} → Exp Γ .f32 → Exp Γ .f64
  ok : ∃ K : Mode → Binary32 → Binary64,
    (∀ (m : Mode) {Γ : List Ty} (a : Exp Γ .f32) (ρ : Env Γ), (call a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      K m (a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)) ∧
    ∀ (m : Mode) {x : Binary32}, F32.Fin32 x → 1 / 4096 ≤ |F32.val x| →
      Fin64 (K m x) ∧ |val (K m x) - Real.sin (F32.val x)| ≤ 1 / 2 ^ 28 * |Real.sin (F32.val x)|

namespace SinAny

variable (S : SinAny)

/-- The function it computes in each mode. -/
noncomputable def K : Mode → Binary32 → Binary64 := S.ok.choose

theorem evalM (m : Mode) {Γ : List Ty} (a : Exp Γ .f32) (ρ : Env Γ) :
    (S.call a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      S.K m (a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := S.ok.choose_spec.1 m a ρ

theorem spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    Fin64 (S.K m x) ∧ |val (S.K m x) - Real.sin (F32.val x)| ≤ 1 / 2 ^ 28 * |Real.sin (F32.val x)| :=
  S.ok.choose_spec.2 m hx hlo

/-- Without FMA. -/
def plain : SinAny := ⟨sinCall, sinK, sinCall_evalM, sinK_spec⟩

end SinAny

/-- The sine with FMA, as a program of `x`. -/
def sinRowIR : Exp [.f32] .f64 :=
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.lt (.abs (v# 2)) (.f32 0x49800000))
      (.note (.rem "Below 2^20 the row kernel of sinf: row k mod 128, eight words each.") <|
       rdIR 0x40345f306dc9c883 0x3f90000000000000 (v# 2)
        (.let_ "i8" (.shl (.and (v# 1) (.word 127#32)) 3) ksinIR))
      sinSlowIR))

/-- `sinRowIR` in the mode `m`. -/
noncomputable def sinRow (m : Mode) (x : Binary32) : Binary64 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then kerD m false x else sinK m x

theorem sinRowIR_evalM (m : Mode) (x : Binary32) :
    sinRowIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = sinRow m x := by
  simp only [sinRowIR, Exp.evalM, Env.get, sinSlowIR_evalM, decide_eq_true_eq]
  unfold sinRow sinK
  split_ifs with h
  · rw [rdIR_evalM m _ _ _ _ _ x rfl]; rfl
  all_goals rfl

theorem sinRow_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    Fin64 (sinRow m x) ∧ |val (sinRow m x) - Real.sin (F32.val x)| ≤ 1 / 2 ^ 28 * |Real.sin (F32.val x)| := by
  unfold sinRow
  split_ifs with h
  · obtain ⟨f, v⟩ := F32.of_decodes (w := 0x49800000) (q := 2 ^ 20) (by decide +kernel)
    have h' := (F32.lt_iff (F32.abs_fin hx) f).1 h
    rw [F32.val_abs hx, v] at h'
    obtain ⟨a, -, b⟩ := kerD_err m false hx hlo (by push_cast at h'; norm_num at h' ⊢; exact h')
    exact ⟨a, b.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩
  · exact sinK_spec m hx hlo

/-- With FMA. -/
def SinAny.fma : SinAny where
  call a := .call (ps := [.f32]) "sinf_row_kernel_any" .hot sinRowIR (.tcons a .tnil)
  ok := ⟨sinRow, fun m _ _ _ => sinRowIR_evalM m _, sinRow_spec⟩

/-- The last rounding of these programs, of a value from `2^-90` on: to 24 bits on the word, then the conversion. -/
def snapIR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f32 := .rnd (.prim .snapd (.tcons a .tnil))

theorem snapIR_evalM (m : Mode) {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) :
    (snapIR a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      rndM m (Prim.snapdS (a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)) := rfl

end Mathri.Special.F32
