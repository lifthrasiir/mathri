/-
`mathri_erfcxf_in` (`Mathri.Special.Erfcx.inFn`) encloses `erfcx x` strictly in every rounding mode, from
the axiom and the checks of `mathri_erfcxf_cr`: the binary64 whose ends are taken lies in the cell of
`erfcx x` (`Mathri.Special.Erfcx.cell_main`, `cell_near0`), so its ends are those of `erfcx x`
(`Mathri.Erfc.erfcEnds_cell`); up to `-0x1.2c3cbep+3`, `erfcx x ≥ 2^128`.
-/
module

public import Mathri.Special.Erfcx.F32.IN.Fn
public import Mathri.Special.Erfcx.F32.CR.Spec
import Mathri.Erfc.F32.IN.CellSpec
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.EndsX
import Mathri.F32.EndsEx
import Mathri.F32.Special
import Mathri.F32.Dual
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.Erfcx

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Numerics
open Mathri.F32 (inf32 ninf32 zero32 endsW)
open Mathri.Erfc (erfcZ erfcEnds)
open Mathri.Erfc.F32.Data (words)
open Mathri.Exp2.F64.AnyMode.Data (T512)

set_option exponentiation.threshold 2000

/-- `[M, +∞]` encloses strictly every value from `2^128` up. -/
theorem enclX_big {f : ℝ} (h : 2 ^ 128 ≤ f) :
    F32.EnclX (ExecFloat.Binary.ofNatBits 0x7f7fffff) (ExecFloat.Binary.ofNatBits 0x7f800000) f := by
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
    (by decide +kernel)
  have hE := F32.encl_max (f := f) (by rw [hMv]; push_cast; linarith only [h])
  refine F32.enclX_of hE (fun z hz e => ?_) (fun _ _ e => ?_) (fun hn => absurd hn (by
    have : (0 : ℝ) < 2 ^ 128 := by positivity
    linarith only [this, h]))
  · have := F32.abs_val_le_max hz
    rw [F32.maxR, F32.posMax_eq, e, abs_of_pos (by linarith only [h, show (0 : ℝ) < 2 ^ 128 by positivity])] at this
    have h2 : (16777215 : ℝ) * 2 ^ (104 : ℤ) < 2 ^ 128 := by norm_num
    linarith only [this, h2, h]
  · rw [hMv] at e; norm_num at e

/-- **Every finite nonzero input.** -/
theorem inF_enclX {X near : List (ℕ × ℕ)} (h : CROK X near) (hax : Mathri.TMD.ErfcxfCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.EnclX (inF m Erf.F32.Data.words T512 words X x).1
      (inF m Erf.F32.Data.words T512 words X x).2.1 (erfcx (F32.val x)) := by
  have hw := F32.bits32_lt x
  have hnz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun hz =>
    h0 ((F32.val_word_sign x hx).2.2.2 hz)
  have hz' : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
    intro hz
    have := congrArg BitVec.toNat hz
    rw [F32.word_abs_toNat _ hw] at this
    exact hnz this
  have hf : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
    have := F32.fin_ax hx; rwa [F32.ax_toNat] at this
  unfold inF
  dsimp only
  rw [F32.word_abs_toNat _ hw, ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this),
    ite_eq_right hz', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  by_cases hin : ExecFloat.Binary.toNatBits x < 2 ^ 31 ∨
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x41161e5f
  · rw [ite_eq_right (by omega)]
    have hc : InCellOf (erfcZ X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (kval m x))
        (erfcx (F32.val x)) := by
      by_cases hlo : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x32800000
      · exact cell_near0 h m hx h0 hlo
      · exact cell_main h hax m hx (by omega) hin
    obtain ⟨zf, n, z1, z2, z3, f1, f2⟩ := hc
    exact Mathri.Erfc.erfcEnds_cell m zf z1 z2 z3 f1 f2
  · push Not at hin
    rw [ite_eq_left (by omega)]
    exact enclX_big (over_word hx hin.1 hin.2)

/-- The non-finite inputs: NaN to NaN, `+∞` to `[+0, +0]`, `-∞` to `[+∞, +∞]`. -/
theorem inF_special (m : Mode) (WE : Erf.ErfWords) (TE : List (BitVec 64))
    (W : Mathri.Erfc.ErfcWords) (X : List (ℕ × ℕ)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (inF m WE TE W X x).1 = true ∧
        ExecFloat.Binary.isNaN (inF m WE TE W X x).2.1 = true) ∧
    inF m WE TE W X inf32 = (zero32, zero32, ()) ∧
    inF m WE TE W X ninf32 = (inf32, inf32, ()) := by
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold inF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold inF inf32 zero32 endsW; simp +decide only [ite_true, ite_false]
  · unfold inF ninf32 inf32 endsW; simp +decide only [ite_true, ite_false]

/-- The signed zeros give `[1, 1]`. -/
theorem inF_zero (m : Mode) (WE : Erf.ErfWords) (TE : List (BitVec 64))
    (W : Mathri.Erfc.ErfcWords) (X : List (ℕ × ℕ)) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x = 0) : inF m WE TE W X x = (one32, one32, ()) := by
  have hw := F32.bits32_lt x
  have hz : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 :=
    BitVec.eq_of_toNat_eq (by rw [F32.word_abs_toNat _ hw, F32.word_zero hx h0]; rfl)
  unfold inF
  dsimp only
  rw [F32.word_abs_toNat _ hw, ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this),
    ite_eq_left hz]
  unfold endsW one32
  rfl

/-- **`mathri_erfcxf_in` in every mode**, from the checks and the axiom's statement. -/
theorem inFn_spec {X near : List (ℕ × ℕ)} (h : CROK X near) (hax : Mathri.TMD.ErfcxfCell near)
    {H : ExHash} (hH : cpHashOK H X = true) (name : String) (m : Mode) :
    ErfcxSpec32In ((inFn Erf.F32.Data.words T512 words X H name).runM m) := by
  rw [show (inFn Erf.F32.Data.words T512 words X H name).runM m =
      fun x => ((inF m Erf.F32.Data.words T512 words X x).1,
        (inF m Erf.F32.Data.words T512 words X x).2.1) from
    funext (inFn_runM m Erf.F32.Data.words T512 words hH name)]
  obtain ⟨s1, s2, s3⟩ := inF_special m Erf.F32.Data.words T512 words X
  refine ⟨fun x hx => ?_, ?_, ?_, s1, fun x hx h0 => ?_⟩
  · dsimp only
    by_cases h0 : F32.val x = 0
    · rw [inF_zero m _ _ _ X hx h0]
      obtain ⟨f1, v1⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      push_cast at v1
      have := F32.enclX_self f1
      rw [v1] at this
      rw [h0, erfcx_zero]
      exact this
    · exact inF_enclX h hax m hx h0
  · simp only [s2]
  · simp only [s3]
  · simp only [inF_zero m _ _ _ X hx h0]

end Mathri.Special.Erfcx
