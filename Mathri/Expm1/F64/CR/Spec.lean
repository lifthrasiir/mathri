/-
**`cr` of the binary64 `expm1` is correctly rounded** (`em64CRFG_spec`, axiom
`Mathri.TMD.expm1_tmd`), around any kernel of `exp` that keeps `Mathri.Exp2.E64KerOK` on `x/log 2`,
any Horner scheme and product error of `p0` (`HorGood`, `LoGood`), and the accurate paths of
`Mathri.Expm1.F64.CR.LinAcc` on `exp`'s reduction and kernel data.

Below `2^-54` in magnitude `x` is `RN(e^x - 1)`; below `-0x1.2b708872320e2p+5` so is `-1`. Elsewhere
the fast path's Ziv test either rounds right or calls the accurate path of the range and sign
(`Mathri.Expm1.F64.CR.AccPath`).
-/
module

public import Mathri.Expm1.F64.P0.Spec
public import Mathri.Expm1.F64.CR.AccPath
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 Mathri.IR Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The sign of `x` from its word, for `|x| ≥ 1/16`. -/
private theorem em_word_sign {x : Binary64} (hx : Fin64 x) (ha : 1 / 16 ≤ |val x|) :
    ((wordOf x).toNat < (0x8000000000000000#64).toNat → 1 / 16 ≤ val x) ∧
      (¬ (wordOf x).toNat < (0x8000000000000000#64).toNat → val x ≤ -(1 / 16)) := by
  obtain ⟨hn, -⟩ := Mathri.Atan.arc_word hx (by linarith only [ha])
  have hv := sp64_val_sign hx hn
  have hp := wordAbs_pos (ExecFloat.Binary.toNatBits x % 2 ^ 63)
  have hw : (wordOf x).toNat = ExecFloat.Binary.toNatBits x :=
    Mathri.IR.Lin.ow_toNat (toNatBits_lt64 x)
  rw [hw, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  constructor
  · intro h
    rw [ite_eq_left h, one_mul] at hv
    rw [hv] at ha ⊢; rwa [abs_of_pos hp] at ha
  · intro h
    rw [ite_eq_right h, neg_one_mul] at hv
    rw [hv] at ha ⊢; rw [abs_neg, abs_of_pos hp] at ha; linarith only [ha]

/-- **`cr` is correctly rounded**, around any kernel of `exp`, Horner scheme and product error that
keep their promises. -/
theorem em64CRFG_spec {ker : Mathri.Exp2.Ker64} {hor : Binary64 → Binary64}
    {lo : Binary64 → Binary64 → Binary64 → Binary64} (hK : Mathri.Exp.EfKerGood ker)
    (hH : HorGood hor) (hL : LoGood lo) {I : ℕ} (hI : AE64Inst I) {D : A64Data}
    (hD : A64DataOK D = true) (hLn : A64LinOK D = true) :
    Expm1Spec64CR (em64CRF ker hor lo emAccSF (emAccPF I D) (emAccNF I D)) := by
  refine ⟨fun x hx hhi => ?_, em64G_ends _ _⟩
  have hL2 := Mathri.Real.log2_pos
  unfold em64CRF
  rcases em64G_fin (emPolyCRF hor lo emAccSF) (emExpCRF ker (emAccPF I D) (emAccNF I D)) hx hhi with
    ⟨ht, he⟩ | ⟨h0, h1, he⟩ | ⟨ha, hlo, hhi', he⟩ | ⟨hl, he⟩
  · rw [he]; exact ⟨hx, (roundAt_expm1_tiny hx ht).symm⟩
  · rw [he]
    rcases emPolyCRF_spec (acc := emAccSF) hH hL hx h0 h1 with e | r
    · rw [e]; exact emAccSPath_spec hx h0 h1
    · exact r
  · rw [he]
    have hlo' : -1075 * Real.log 2 < val x := by
      have : emLoT < 1075 * Real.log 2 := by
        have := Real.log_two_gt_d9; unfold emLoT; norm_num; linarith only [this]
      linarith only [this, hlo]
    rcases emExpCRF_spec (accP := emAccPF I D) (accN := emAccNF I D) hx (hK x hx hlo' hhi) ha hlo hhi'
      with e | r
    · rw [e]
      obtain ⟨sp, sn⟩ := em_word_sign hx ha
      split_ifs with h
      · exact emAccPPath_spec hI hD hLn hx (sp h) hhi'
      · exact emAccNPath_spec hI hD hLn hx (sn h) hlo
    · exact r
  · rw [he]
    obtain ⟨f1, v1⟩ := mlo64_spec
    exact ⟨f1, by rw [v1, roundAt_expm1_lo hl]⟩

/-- **`cr` as a program is correctly rounded**, with FMA, around a kernel program of `exp`. -/
theorem em64CRFn_spec {kerIR : Mathri.Exp2.Ker64IR} {ker : Mathri.Exp2.Ker64}
    (hk : Mathri.Exp2.Ker64IR.Eval kerIR ker) (hK : Mathri.Exp.EfKerGood ker) {I : ℕ} (hI : AE64Inst I)
    {D : A64Data} (hD : A64DataOK D = true) (hLn : A64LinOK D = true) (name : String) :
    Expm1Spec64CR (em64CRFn kerIR (fun {_} => emHorIR emCs) (fun {_} => fmaLoIR) emAccSCall
      (emAccPCall I D) (emAccNCall I D) name).run := by
  rw [show (em64CRFn kerIR (fun {_} => emHorIR emCs) (fun {_} => fmaLoIR) emAccSCall
      (emAccPCall I D) (emAccNCall I D) name).run =
      em64CRF ker (fun x => emHor x emCs) fmaLo emAccSF (emAccPF I D) (emAccNF I D) from
    funext (em64CRFn_run hk (fun x ρ => emHorIR_eval _ x ρ emCs)
      (fun x hx x2h ρ => fmaLoIR_eval x hx x2h ρ) emAccSCall_ir (emAccPCall_ir I D)
      (emAccNCall_ir I D) name)]
  exact em64CRFG_spec hK emHor_good fmaLo_good hI hD hLn

/-- **`cr` without FMA as a program is correctly rounded**, around a kernel program of `exp`. -/
theorem em64nCRFn_spec {kerIR : Mathri.Exp2.Ker64IR} {ker : Mathri.Exp2.Ker64}
    (hk : Mathri.Exp2.Ker64IR.Eval kerIR ker) (hK : Mathri.Exp.EfKerGood ker) {I : ℕ} (hI : AE64Inst I)
    {D : A64Data} (hD : A64DataOK D = true) (hLn : A64LinOK D = true) (name : String) :
    Expm1Spec64CR (em64CRFn kerIR (fun {_} => emHorNIR emCs) (fun {_} => dkLoIR) emAccSCall
      (emAccPCall I D) (emAccNCall I D) name).run := by
  rw [show (em64CRFn kerIR (fun {_} => emHorNIR emCs) (fun {_} => dkLoIR) emAccSCall
      (emAccPCall I D) (emAccNCall I D) name).run =
      em64CRF ker (fun x => emHorN x emCs) dkP emAccSF (emAccPF I D) (emAccNF I D) from
    funext (em64CRFn_run hk (fun x ρ => emHorNIR_eval _ x ρ emCs)
      (fun x hx x2h ρ => dkLoIR_eval x hx x2h ρ) emAccSCall_ir (emAccPCall_ir I D)
      (emAccNCall_ir I D) name)]
  exact em64CRFG_spec hK emHorN_good dkLo_good hI hD hLn

end Mathri.Expm1
