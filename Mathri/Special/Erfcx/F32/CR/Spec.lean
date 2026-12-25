/-
`mathri_erfcxf_cr` (`Mathri.Special.Erfcx.crFn`) in every rounding mode, from the axiom
`Mathri.TMD.erfcxf_cell` and the checks of an instance (`CROK`): where `erfcx x < 2^128`, the
binary64 that is rounded lies in the cell of `erfcx x` (`Mathri.Special.Erfcx.cell_main`, `cell_near0`) and
rounds like it (`Mathri.CellPoly.isRound_of_cell`); below, `rnd(2^200)` overflows as `erfcx x`
does; `±0` give `1`, NaN NaN, `+∞` `+0`, `-∞` `+∞`.
-/
module

public import Mathri.Special.Erfcx.F32.CR.Cell
public import Mathri.Special.Erfcx.Spec
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.F32.Cmp
import Mathri.F32.CellInSigned
import Mathri.F64.ModeRound
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Special.Erfcx

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
open Mathri.IR (Mode ExHash)
open Mathri.F32 (inf32 ninf32 zero32 cpLook_some' cpLook_none')
open Mathri.Erfc (erfcZ)
open Mathri.Erfc.F32.Data (words)
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- The exceptions around the rounded kernel, as the rounding of one binary64. -/
theorem cpExc_eq_erfcZ (m : Mode) (X : List (ℕ × ℕ)) (ux : BitVec 32) (y : Binary64) :
    cpExc m X ux (rndM m y) = rndM m (erfcZ X ux y) := by
  unfold erfcZ
  induction X with
  | nil => rfl
  | cons p l ih =>
    simp only [cpExc, List.foldr_cons, cpLook]
    by_cases h : ux = BitVec.ofNat 32 p.1
    · simp only [h, ite_true]
    · simp only [h, ite_false]; exact ih

/-- `rnd(2^200)` overflows in the mode `m` as a `v ≥ 2^128` does. -/
theorem big_isRound (m : Mode) {v : ℝ} (hv : 2 ^ 128 ≤ v) :
    F32.IsRound m v (rndM m (f64w wBig64)) := by
  have hg : Model.roundAt F32.fmt ((2 : ℝ) ^ 128) m = 2 ^ 128 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨1, 128, by norm_num, by norm_num, by norm_num⟩) m
  have hr : (2 : ℝ) ^ 128 ≤ Model.roundAt F32.fmt v m := hg ▸ Model.roundAt_mono F32.fmt hv m
  have hmax : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0x7f7fffff) (q := 16777215 * 2 ^ 104) (by decide +kernel)
  have hM : F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) = F32.maxR := by
    rw [hMv, F32.maxR, F32.posMax_eq]; push_cast; norm_num
  unfold F32.IsRound
  rw [ite_eq_right (by rw [abs_of_pos (by linarith only [hr])]; linarith only [hr, hmax]),
    ite_eq_left (by linarith only [hr])]
  split_ifs with hm
  · have hD : rndM m (f64w wBig64) = ExecFloat.Binary.ofNatBits 0x7f7fffff := by
      rcases hm with rfl | rfl <;> float_decide [rndM, f64w, wBig64]
    rw [hD]; exact ⟨hMf, hM⟩
  · cases m <;> first | exact (hm (by decide)).elim | float_decide [rndM, f64w, wBig64, F32.pinf]

/-- The finite path of the model, as one rounding. -/
theorem crF_fin (m : Mode) (X : List (ℕ × ℕ)) {x : Binary32} (hx : F32.Fin32 x) :
    crF m Erf.F32.Data.words T512 words X x =
      rndM m (erfcZ X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (kval m x)) := by
  unfold crF
  dsimp only
  rw [F32.word_abs_toNat _ (F32.bits32_lt x),
    ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this), cpExc_eq_erfcZ]
  rfl

/-- `x ≤ -0x1.2c3cbep+3` from the word. -/
theorem over_word {x : Binary32} (hx : F32.Fin32 x)
    (hn : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x)
    (hb : 0x41161e5f ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : 2 ^ 128 ≤ erfcx (F32.val x) := by
  have h := Mathri.Erfc.le_abs_word hx (by norm_num) wa_over hb
  rw [abs_of_nonpos ((F32.val_word_sign x hx).2.1 hn)] at h
  exact erfcx_over (by linarith only [h])

/-- The signed zeros give `1`. -/
theorem crF_zero {X near : List (ℕ × ℕ)} (h : CROK X near) (m : Mode) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    crF m Erf.F32.Data.words T512 words X x = one32 := by
  have hz := F32.word_zero hx h0
  rw [crF_fin m X hx, erfcZ_none h.excOK (F32.bits32_lt x) (lookup_none h.nearOK (by omega)),
    (kval_const m x).1 hz]
  cases m <;> float_decide [rndM, f64w, Mathri.Erfc.wOne, one32]

/-- **Every finite input**: the program's result in the mode `m` is the rounding of `erfcx x`. -/
theorem crF_isRound {X near : List (ℕ × ℕ)} (h : CROK X near)
    (hax : Mathri.TMD.ErfcxfCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    F32.IsRound m (erfcx (F32.val x)) (crF m Erf.F32.Data.words T512 words X x) := by
  by_cases h0 : F32.val x = 0
  · rw [crF_zero h m hx h0, h0, erfcx_zero]
    exact Mathri.Erfc.isRound_one m
  · rw [crF_fin m X hx]
    by_cases hin : ExecFloat.Binary.toNatBits x < 2 ^ 31 ∨
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x41161e5f
    · have hc : InCellOf (erfcZ X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (kval m x))
          (erfcx (F32.val x)) := by
        by_cases hlo : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x32800000
        · exact cell_near0 h m hx h0 hlo
        · exact cell_main h hax m hx (by omega) hin
      obtain ⟨zf, n, z1, z2, z3, f1, f2⟩ := hc
      exact isRound_of_cell m zf z3 z1 z2 f1 f2
    · push Not at hin
      rw [erfcZ_none h.excOK (F32.bits32_lt x) (lookup_none h.nearOK (by omega)),
        (kval_const m x).2.2 hin.1 hin.2]
      exact big_isRound m (over_word hx hin.1 hin.2)

/-- The non-finite inputs: NaN to NaN, `+∞` to `+0`, `-∞` to `+∞`. -/
theorem crF_special (m : Mode) (WE : Erf.ErfWords) (TE : List (BitVec 64))
    (W : Mathri.Erfc.ErfcWords) (X : List (ℕ × ℕ)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (crF m WE TE W X x) = true) ∧
    crF m WE TE W X inf32 = zero32 ∧ crF m WE TE W X ninf32 = inf32 := by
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
    unfold crF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold crF inf32 zero32; simp +decide only [ite_true, ite_false]
  · unfold crF ninf32 inf32; simp +decide only [ite_true, ite_false]

/-- **`mathri_erfcxf_cr` in every mode**, from the checks and the axiom's statement. -/
theorem crFn_spec {X near : List (ℕ × ℕ)} (h : CROK X near) (hax : Mathri.TMD.ErfcxfCell near)
    {H : ExHash} (hH : cpHashOK H X = true) (name : String) (m : Mode) :
    ErfcxSpec32RM m ((crFn Erf.F32.Data.words T512 words X H name).runM m) := by
  rw [show (crFn Erf.F32.Data.words T512 words X H name).runM m =
      crF m Erf.F32.Data.words T512 words X from
    funext (crFn_runM m Erf.F32.Data.words T512 words hH name)]
  obtain ⟨s1, s2, s3⟩ := crF_special m Erf.F32.Data.words T512 words X
  exact ⟨fun x hx => crF_isRound h hax m hx, s1, s2, s3, fun x hx h0 => crF_zero h m hx h0⟩

/-- No binary32 has `erfcx x` between the largest binary32 and `2^128`. -/
theorem lt_max_of_lt {x : Binary32} (hx : F32.Fin32 x) (h : erfcx (F32.val x) < 2 ^ 128) :
    erfcx (F32.val x) ≤ F32.maxR := by
  have hin : ExecFloat.Binary.toNatBits x < 2 ^ 31 ∨
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x41161e5f := by
    by_contra hc
    push Not at hc
    exact absurd (over_word hx hc.1 hc.2) (not_le.2 h)
  have h1 := erfcx_under (range_word hx hin)
  have h2 := erfcx_pos (F32.val x)
  linarith only [h1, h2]

/-- **Round to nearest**: `ErfcxSpec32CR`. -/
theorem spec32CR_of_RM {f : Binary32 → Binary32} (h : ErfcxSpec32RM .nearest f) :
    ErfcxSpec32CR f := by
  obtain ⟨hr, he⟩ := h
  have hM : Model.roundAt F32.fmt F32.maxR .nearest = F32.maxR :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2
      ⟨16777215, 104, by rw [F32.maxR, F32.posMax_eq]; norm_cast, by norm_num, by norm_num⟩) _
  have hz : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have hg : Model.roundAt F32.fmt ((2 : ℝ) ^ 128) .nearest = 2 ^ 128 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨1, 128, by norm_num, by norm_num, by norm_num⟩) _
  refine ⟨fun x hx hl => ?_, fun x hx hl => ?_, he⟩
  · have r1 : Model.roundAt F32.fmt (erfcx (F32.val x)) .nearest ≤ F32.maxR :=
      hM ▸ Model.roundAt_mono F32.fmt (lt_max_of_lt hx hl) _
    have r2 : 0 ≤ Model.roundAt F32.fmt (erfcx (F32.val x)) .nearest :=
      hz ▸ Model.roundAt_mono F32.fmt (erfcx_pos _).le _
    have hr' := hr x hx
    unfold F32.IsRound at hr'
    rw [ite_eq_left (by rw [abs_of_nonneg r2]; exact r1)] at hr'
    exact ⟨hr'.1, hr'.2.1⟩
  · have r1 : 2 ^ 128 ≤ Model.roundAt F32.fmt (erfcx (F32.val x)) .nearest :=
      hg ▸ Model.roundAt_mono F32.fmt hl _
    have hmax : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
    have hr' := hr x hx
    unfold F32.IsRound at hr'
    rw [ite_eq_right (by rw [abs_of_pos (by linarith only [r1])]; linarith only [r1, hmax]),
      ite_eq_left (by linarith only [r1]), ite_eq_right (by decide)] at hr'
    exact hr'

end Mathri.Special.Erfcx
