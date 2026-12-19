/-
The CellPoly `acoshf` with FMA (`Mathri.Asinh.cpLogFM`) rounds `arcosh` in every mode (`cpAcoshFFn_spec`), under the axiom
`Mathri.TMD.acoshf_cell` and the checks of `CPOK`:

* `1 < x` finite (the words `0x3f800001 … 0x7f7fffff`, one unsigned comparison): the kernel path
  (`cp_main`, `cpKerAcF_spec`);
* `1`: `+0`; `+∞`: `+∞`; every other input: the quiet NaN.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.Spec
public import Mathri.Asinh.F32.CR.CellPoly.FmaKerSpec
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Decode
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32)

set_option exponentiation.threshold 2000

/-- The domain test of `acoshf`: the words `0x3f800001 … 0x7f7fffff`. -/
private theorem cp_acW (u : BitVec 32) :
    (u - 0x3f800001#32).toNat < (0x3fffffff#32).toNat ↔
      0x3f800001 ≤ u.toNat ∧ u.toNat < 0x7f800000 := by
  rw [BitVec.toNat_sub]
  have := u.isLt
  have e1 : (0x3f800001#32).toNat = 0x3f800001 := rfl
  have e2 : (0x3fffffff#32).toNat = 0x3fffffff := rfl
  rw [e1, e2]
  omega

private theorem w1 : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num

private theorem w1p : F32.wordAbs32 0x3f800001 = 1 + 1 / 2 ^ 23 := by
  unfold F32.wordAbs32; norm_num

/-- `+0` rounds `0` in every mode. -/
private theorem zero_isRound (m : Mode) :
    F32.IsRound m 0 (ExecFloat.Binary.ofNatBits 0) := by
  have g0 : Model.roundAt F32.fmt (0 : ℝ) m = 0 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num, by norm_num⟩) _
  obtain ⟨f, v⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  have hM : (0 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  unfold F32.IsRound
  rw [g0, abs_zero, ite_eq_left hM, v]
  refine ⟨f, by norm_num, fun _ => ?_⟩
  simp only [lt_self_iff_false, iff_false]
  decide

/-- A positive word below `0x7f800000` is finite and positive, and at least `1` from `0x3f800000`. -/
private theorem cp_posW {x : Binary32} (h1 : ExecFloat.Binary.toNatBits x < 0x7f800000) :
    F32.Fin32 x ∧ 0 ≤ F32.val x := by
  have hf : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  exact ⟨hf, (F32.val_word_sign x hf).1 (by omega)⟩

/-- **acosh**, every finite `x ≥ 1`. -/
theorem cpAcoshFF_isRound {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK cpKerAcF W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.AcoshfCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hx1 : 1 ≤ F32.val x) : F32.IsRound m (Real.arcosh (F32.val x)) (cpAcoshFF m W E x) := by
  have hw := F32.bits32_lt x
  have hwx := F32.wordOf_toNat x
  -- the word of `x`: positive, from `0x3f800000` up, finite
  have hpos : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra hc
    have := (F32.val_word_sign x hx).2.1 (by omega); linarith only [this, hx1]
  have hfin := F32.fin_ax hx
  rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hfin
  have hge : 0x3f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    by_contra hc
    have := (cp_cmpW hx (c := 0x3f800000) (by norm_num)).1 (by omega)
    rw [w1, abs_of_nonneg (by linarith only [hx1])] at this
    linarith only [this, hx1]
  have hmod : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt hpos
  rw [hmod] at hfin hge
  unfold cpAcoshFF
  dsimp only
  by_cases hd : 0x3f800001 ≤ ExecFloat.Binary.toNatBits x
  · have hc := (cp_acW (F32.wordOf x)).2 ⟨by rw [hwx]; exact hd, by rw [hwx]; exact hfin⟩
    rw [ite_eq_left hc]
    have hv1 : 1 + 1 / 2 ^ 23 ≤ F32.val x := by
      have := (cp_cmpW hx (c := 0x3f800001) (by norm_num)).2 (by omega)
      rwa [w1p, abs_of_nonneg (by linarith only [hx1])] at this
    have ex : (ExecFloat.Binary.ofNatBits (F32.wordOf x).toNat : Binary32) = x := by
      rw [hwx, ExecFloat.Binary.ofNatBits_toNatBits]
    have hT := hax x hx (by linarith only [hv1])
    rw [← hwx] at hT
    have hmax : F32.val x < 2 ^ 128 := by
      have h1 := F32.abs_val_le_max hx
      have h2 : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
      linarith only [(abs_le.1 h1).2, h2]
    have key := cp_main m h.excOK h.evalOK (h.run m) h.cover (F32.wordOf x) (F32.wordOf x)
      (cp_arcosh_le hx1 hmax) hT (fun _ => by
        have := cpKerAcF_spec m (cpWordsOK_spec h.words) h.poly (ax := F32.wordOf x)
          (by rw [ex]; exact hx) (by rw [ex]; exact hv1)
        rwa [ex] at this)
    simp only [lt_self_iff_false, ↓reduceIte] at key
    exact key
  · have hc : ¬ (F32.wordOf x - 0x3f800001#32).toNat < (0x3fffffff#32).toNat := by
      rw [cp_acW, hwx]; omega
    have he : F32.wordOf x = 0x3f800000#32 := by
      apply BitVec.eq_of_toNat_eq; rw [hwx]; show _ = 0x3f800000; omega
    rw [ite_eq_right hc, ite_eq_left he]
    have hx' : x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    have hv : F32.val x = 1 := by
      rw [hx']; exact (F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)).2.trans
        (by norm_num)
    rw [hv, Real.arcosh_zero]
    exact zero_isRound m

/-- The ends of `acoshf`. -/
theorem cpAcoshFF_ends (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) :
    AcoshEnds32 (cpAcoshFF m W E) := by
  refine ⟨?_, fun x hx hi => ?_⟩
  · unfold cpAcoshFF
    simp +decide only [F32.inf32, ite_false, ite_true]
  · have hw := F32.bits32_lt x
    have hwx := F32.wordOf_toNat x
    unfold cpAcoshFF
    dsimp only
    have hc : ¬ (F32.wordOf x - 0x3f800001#32).toNat < (0x3fffffff#32).toNat := by
      rw [cp_acW, hwx]
      rintro ⟨h1, h2⟩
      obtain ⟨hf, -⟩ := cp_posW h2
      have := (cp_cmpW hf (c := 0x3f800001) (by norm_num)).2 (by omega)
      rw [w1p] at this
      have hp : 0 ≤ F32.val x := (F32.val_word_sign x hf).1 (by omega)
      rw [abs_of_nonneg hp] at this
      exact hx ⟨hf, by linarith only [this]⟩
    have h1 : F32.wordOf x ≠ 0x3f800000#32 := by
      intro he
      have hx' : x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
        have := congrArg BitVec.toNat he
        rw [hwx] at this
        rw [← ExecFloat.Binary.ofNatBits_toNatBits x, this]; rfl
      obtain ⟨f, v⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      exact hx ⟨hx' ▸ f, by rw [hx', v]; norm_num⟩
    have h2 : F32.wordOf x ≠ 0x7f800000#32 := by
      intro he
      apply hi
      have := congrArg BitVec.toNat he
      rw [hwx] at this
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, this]; rfl
    rw [ite_eq_right hc, ite_eq_right h1, ite_eq_right h2]
    decide

/-- **`acoshf` in every mode.** -/
theorem cpAcoshFFn_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK cpKerAcF W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.AcoshfCell near) {H : ExHash} (hok : E ≠ [] → cpHashOK H E = true)
    (name : String) (m : Mode) : AcoshSpec32RM m ((cpAcoshFFn W E H name).runM m) := by
  rw [show (cpAcoshFFn W E H name).runM m = cpAcoshFF m W E from funext (cpAcoshFFn_runM m W hok name)]
  exact ⟨fun x hx hx1 => cpAcoshFF_isRound h hax m hx hx1, cpAcoshFF_ends m W E⟩

end Mathri.Asinh
