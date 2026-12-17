/-
**The binary64 `exp10m1_in` keeps its promise** (`inFG_spec`, axiom `Mathri.TMD.exp10m1_in_tmd`),
around any kernel of the binary64 `exp10` that keeps `Mathri.Exp10.E10KerGood`, any Horner scheme
and product error of `expm1`'s polynomial path (`HorGood`, `LoGood`), any exact error of `x·C1H`
(`ZloGood`), and the truncating accurate path (`Mathri.Exp10m1.accZ_trunc`).

The paths of `cr` give their pairs (`tinyP_ok`, `polyP_ok`, `expP_ok`); past the test the step
toward zero truncates `10^x - 1` (`smZS_trunc`, `e10ExpStep_trunc`), else the accurate path does,
but at the integers `1 … 15`, where `10^x - 1` is a binary64 and the ends are `[10^x - 1, 10^x - 1]`.
With FMA (`inFn_spec`) and without (`innFn_spec`), each proved on its own.
-/
module

public import Mathri.Exp10m1.F64.IN.Shell
public import Mathri.Exp10m1.F64.IN.AccPath
public import Mathri.Exp10m1.F64.CR.Spec
import Mathri.Exp10m1.F64.IN.Step
import Mathri.Exp10m1.F64.Spec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 Mathri.IR Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Expm1 (HorGood LoGood emHorIR emHorNIR emHor emHorN emCs fmaLo fmaLoIR dkLoIR
  emHor_good emHorN_good fmaLo_good dkLo_good wordOf emZS)

private theorem c_T55 : wT55.toNat = 0x3c80000000000000 := rfl

/-- `AccOK` below `27/1024`. -/
private theorem accOK_small {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3f9b000000000000) :
    AccOK x := by
  have hw := toNatBits_lt64 x
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · left; omega
  · right; omega

set_option maxRecDepth 100000 in
/-- **`exp10m1_in` keeps its promise**, around any kernel, Horner scheme and product errors that
keep theirs. -/
theorem inFG_spec {ker : Ker64} {hor : Binary64 → Binary64}
    {lo : Binary64 → Binary64 → Binary64 → Binary64} {zlo : Binary64 → Binary64 → Binary64}
    (hK : Exp10.E10KerGood ker) (hH : HorGood hor) (hL : LoGood lo) (hZ : ZloGood zlo) {I : ℕ}
    (hI : Exp10.AE10Inst I) {D : A64Data} (hD : A64DataOK D = true) (hLn : A64LinOK D = true) :
    Exp10m1Spec64In (inF ker hor lo zlo (accZF I D)) := by
  have hacc : ∀ x : Binary64, Fin64 x → val x ≠ 0 → AccOK x →
      Mathri.TMD.exp10m1Exact64.contains (ExecFloat.Binary.toNatBits x) = false →
      TruncOK (accZF I D (wordOf x)) (e10m1 (val x)) :=
    fun x hx h0 hok hex => accZ_trunc hI hD hLn hx h0 hok hex
  have hne : ∀ {x : Binary64} {c : ℝ}, 0 < c → c ≤ |val x| → val x ≠ 0 := fun hc h e => by
    rw [e, abs_zero] at h; linarith only [hc, h]
  refine inG_spec _ _ _ hacc (fun x hx ha0 ha1 => ?_) (fun x hx ha hok hlo hhi => ?_)
  · -- the small paths
    have h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3f9b000000000000 := by
      by_contra hc
      have := word_ge hx (c := 0x3f9b000000000000) (by norm_num) hc
      rw [wordAbs_XT'] at this; linarith only [this, ha1]
    have hA := hacc x hx (hne (by norm_num) ha0) (accOK_small h2) (not_exact_S (by omega))
    unfold smallZ
    apply zok_tag
    simp only [word64_abs_toNat, c_T55]
    split_ifs with ht
    · have h55 := (word_cmp hx (c := 0x3c80000000000000) (by norm_num)).1 ht
      rw [wordAbs_T55] at h55
      exact smZS_trunc (tinyP_ok hZ hx ha0 h55) hA
    · have h55 := word_ge hx (c := 0x3c80000000000000) (by norm_num) ht
      rw [wordAbs_T55] at h55
      exact smZS_trunc (polyP_ok hH hL hZ hx h55 ha1) hA
  · -- the exp path
    have hok10 := expP_ok hx (hK x hx (by linarith only [hlo]) (by linarith only [hhi])) ha hlo hhi
    unfold expZ
    simp only [word64_abs_toNat]
    split_ifs with ht
    · exact zok_tag (e10ExpStep_trunc hok10 ht)
    · rcases exM_cases e10m1Ex (wordOf x) (tagZ (accZF I D (wordOf x))) with ⟨e, hn⟩ | ⟨p, hp, hu, e⟩
      · rw [e]; exact zok_tag (hacc x hx (hne (by norm_num) ha) hok (not_exact_of hn))
      · rw [e]
        obtain ⟨f, v⟩ := exM_exact hp hu
        exact Or.inr ⟨rfl, f, v⟩

/-- **`exp10m1_in` as a program**, with FMA. -/
theorem inFn_spec {kerIR : Ker64IR} {ker : Ker64} (hk : Ker64IR.Eval kerIR ker)
    (hK : Exp10.E10KerGood ker) {I : ℕ} (hI : Exp10.AE10Inst I) {D : A64Data}
    (hD : A64DataOK D = true) (hLn : A64LinOK D = true) (name : String) :
    Exp10m1Spec64In (inFn kerIR (fun {_} => emHorIR emCs) (fun {_} => fmaLoIR) (fun {_} => zloFmaIR)
      (accZCall I D) name).run := by
  rw [show (inFn kerIR (fun {_} => emHorIR emCs) (fun {_} => fmaLoIR) (fun {_} => zloFmaIR)
      (accZCall I D) name).run =
      inF ker (fun x => emHor x emCs) fmaLo (fun x zh => ExecFloat.Binary.fma x (d64 wL10H) (-zh))
        (accZF I D) from
    funext (inFn_run hk (fun x ρ => Mathri.Expm1.emHorIR_eval _ x ρ emCs)
      (fun x hx x2h ρ => Mathri.Expm1.fmaLoIR_eval x hx x2h ρ) (fun _ _ _ => rfl)
      (accZCall_ir I D) name)]
  exact inFG_spec hK emHor_good fmaLo_good zlo_good_fma hI hD hLn

/-- **`exp10m1_in` without FMA as a program.** -/
theorem innFn_spec {kerIR : Ker64IR} {ker : Ker64} (hk : Ker64IR.Eval kerIR ker)
    (hK : Exp10.E10KerGood ker) {I : ℕ} (hI : Exp10.AE10Inst I) {D : A64Data}
    (hD : A64DataOK D = true) (hLn : A64LinOK D = true) (name : String) :
    Exp10m1Spec64In (inFn kerIR (fun {_} => emHorNIR emCs) (fun {_} => dkLoIR) (fun {_} => zloDkIR)
      (accZCall I D) name).run := by
  rw [show (inFn kerIR (fun {_} => emHorNIR emCs) (fun {_} => dkLoIR) (fun {_} => zloDkIR)
      (accZCall I D) name).run =
      inF ker (fun x => emHorN x emCs) dkP (fun x zh => dkP x (d64 wL10H) zh) (accZF I D) from
    funext (inFn_run hk (fun x ρ => Mathri.Expm1.emHorNIR_eval _ x ρ emCs)
      (fun x hx x2h ρ => Mathri.Expm1.dkLoIR_eval x hx x2h ρ)
      (fun x zh ρ => dkPCall_eval _ _ _ _ _) (accZCall_ir I D) name)]
  exact inFG_spec hK emHorN_good dkLo_good zlo_good_dk hI hD hLn

end Mathri.Exp10m1
