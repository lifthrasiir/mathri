/-
**`cr` of the binary64 `exp10m1` is correctly rounded** (`crFG_spec`, axiom
`Mathri.TMD.exp10m1_tmd`), around any kernel of the binary64 `exp10` that keeps
`Mathri.Exp2.E64KerOK` on `x·log2 10` (`Mathri.Exp10.E10KerGood`), any Horner scheme and product
error of `expm1`'s polynomial path (`HorGood`, `LoGood`), any exact error of `x·C1H` (`ZloGood`),
and the accurate path on `exp10`'s reduction and `exp2`'s kernel data (`Mathri.Exp10m1.accPath`).

Each fast path's Ziv test either rounds right or calls the accurate path, which is proved on its
whole range; `±0` give themselves, and from `x·log2 10 < -54` down, `-1` is `RN(10^x - 1)`.
With FMA (`crFn_spec`) and without (`crnFn_spec`), each proved on its own.
-/
module

public import Mathri.Exp10m1.F64.CR.Shell
public import Mathri.Exp10m1.F64.CR.ExpPath
public import Mathri.Exp10m1.F64.CR.TinyPath
public import Mathri.Exp10m1.F64.CR.PolyPath
public import Mathri.Exp10m1.F64.CR.AccPath
public import Mathri.Exp10m1.F64.CR.LinAcc
public import Mathri.Exp10.F64.Spec
public import Mathri.Expm1.F64.P0.Spec
import Mathri.Exp10m1.F64.Spec
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 Mathri.IR Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Expm1 (HorGood LoGood emHorIR emHorNIR emHor emHorN emCs fmaLo fmaLoIR dkLoIR
  emHor_good emHorN_good fmaLo_good dkLo_good)

/-- `zlo` by FMA, on `[zh, x, …]`. -/
def zloFmaIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 := .fma64 (v# 1) (.f64 wL10H) (.neg64 (v# 0))

/-- `zlo` by Dekker's product, on `[zh, x, …]`. -/
def zloDkIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 := dkPCall (v# 1) (.f64 wL10H) (v# 0)

set_option maxRecDepth 100000 in
/-- **`cr` is correctly rounded**, around any kernel, Horner scheme and product errors that keep
their promises. -/
theorem crFG_spec {ker : Ker64} {hor : Binary64 → Binary64}
    {lo : Binary64 → Binary64 → Binary64 → Binary64} {zlo : Binary64 → Binary64 → Binary64}
    (hK : Exp10.E10KerGood ker) (hH : HorGood hor) (hL : LoGood lo) (hZ : ZloGood zlo) {I : ℕ}
    (hI : Exp10.AE10Inst I) {D : A64Data} (hD : A64DataOK D = true) (hLn : A64LinOK D = true) :
    Exp10m1Spec64CR (crF ker hor lo zlo (accF I D)) := by
  refine ⟨fun x hx hhi => ?_, crG_ends _ _ _ _⟩
  have hacc := fun (h0 : val x ≠ 0) (hok : AccOK x) => accPath hI hD hLn hx h0 hok
  have hne : ∀ {c : ℝ}, 0 < c → c ≤ |val x| → val x ≠ 0 := fun hc h e => by
    rw [e, abs_zero] at h; linarith only [hc, h]
  unfold crF
  rcases crG_fin (crTinyF zlo (accF I D)) (crPolyF hor lo zlo (accF I D)) (crExpF ker (accF I D))
      (accF I D) hx hhi with
    ⟨hok, ⟨h0, he⟩ | ⟨h0, he⟩⟩ | ⟨hok, ha0, ha1, he⟩ | ⟨hok, ha0, ha1, he⟩ |
      ⟨hok, ha, hlo, hhi', he⟩ | ⟨hl, he⟩
  · rw [he]
    refine ⟨hx, ?_⟩
    have e : e10m1 (val x) = val x := by rw [h0]; unfold e10m1; simp
    rw [e, roundAt_of_onGrid (onGrid_val hx)]
  · rw [he]; exact hacc h0 hok
  · rw [he]
    rcases crTinyF_spec hZ hx ha0 ha1 with e | r
    · rw [e]; exact hacc (hne (by norm_num) ha0) hok
    · exact r
  · rw [he]
    rcases crPolyF_spec hH hL hZ hx ha0 ha1 with e | r
    · rw [e]; exact hacc (hne (by norm_num) ha0) hok
    · exact r
  · rw [he]
    have hK' := hK x hx (by linarith only [hlo]) (by linarith only [hhi'])
    rcases crExpF_spec (acc := accF I D) hx hK' ha hlo hhi' with e | r
    · rw [e]; exact hacc (hne (by norm_num) ha) hok
    · exact r
  · rw [he]
    obtain ⟨f1, v1⟩ := Mathri.Expm1.mlo64_spec
    exact ⟨f1, by rw [v1, roundAt_lo10 hl]⟩

/-- **`cr` as a program is correctly rounded**, with FMA. -/
theorem crFn_spec {kerIR : Ker64IR} {ker : Ker64} (hk : Ker64IR.Eval kerIR ker)
    (hK : Exp10.E10KerGood ker) {I : ℕ} (hI : Exp10.AE10Inst I) {D : A64Data}
    (hD : A64DataOK D = true) (hLn : A64LinOK D = true) (name : String) :
    Exp10m1Spec64CR (crFn kerIR (fun {_} => emHorIR emCs) (fun {_} => fmaLoIR) (fun {_} => zloFmaIR)
      (accCall I D) name).run := by
  rw [show (crFn kerIR (fun {_} => emHorIR emCs) (fun {_} => fmaLoIR) (fun {_} => zloFmaIR)
      (accCall I D) name).run =
      crF ker (fun x => emHor x emCs) fmaLo (fun x zh => ExecFloat.Binary.fma x (d64 wL10H) (-zh))
        (accF I D) from
    funext (crFn_run hk (fun x ρ => Mathri.Expm1.emHorIR_eval _ x ρ emCs)
      (fun x hx x2h ρ => Mathri.Expm1.fmaLoIR_eval x hx x2h ρ) (fun _ _ _ => rfl)
      (accCall_ir I D) name)]
  exact crFG_spec hK emHor_good fmaLo_good zlo_good_fma hI hD hLn

/-- **`cr` without FMA as a program is correctly rounded.** -/
theorem crnFn_spec {kerIR : Ker64IR} {ker : Ker64} (hk : Ker64IR.Eval kerIR ker)
    (hK : Exp10.E10KerGood ker) {I : ℕ} (hI : Exp10.AE10Inst I) {D : A64Data}
    (hD : A64DataOK D = true) (hLn : A64LinOK D = true) (name : String) :
    Exp10m1Spec64CR (crFn kerIR (fun {_} => emHorNIR emCs) (fun {_} => dkLoIR) (fun {_} => zloDkIR)
      (accCall I D) name).run := by
  rw [show (crFn kerIR (fun {_} => emHorNIR emCs) (fun {_} => dkLoIR) (fun {_} => zloDkIR)
      (accCall I D) name).run =
      crF ker (fun x => emHorN x emCs) dkP (fun x zh => dkP x (d64 wL10H) zh) (accF I D) from
    funext (crFn_run hk (fun x ρ => Mathri.Expm1.emHorNIR_eval _ x ρ emCs)
      (fun x hx x2h ρ => Mathri.Expm1.dkLoIR_eval x hx x2h ρ)
      (fun x zh ρ => dkPCall_eval _ _ _ _ _) (accCall_ir I D) name)]
  exact crFG_spec hK emHorN_good dkLo_good zlo_good_dk hI hD hLn

end Mathri.Exp10m1
