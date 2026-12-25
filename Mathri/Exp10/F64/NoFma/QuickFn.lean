/-
The binary64 `exp10_cr` and `exp10_in` without FMA in two stages: the kernel of the `pN` tiers
(`Mathri.Exp.pnEIR`, without FMA, with the table's tail) on `2^-56 ≤ |x| < 304` (`1.73·2^-55` for `in`), then the rounding test
or the neighbour test of `Mathri.Exp2.F64.Scaled`; `slow`, a whole function of the same promise,
is called cold where they fail (about 1.3% of the inputs) and `rest`, with a branch for a tiny `x`, runs
outside that range. The first stage needs
no axiom (`quick10NFn_spec`, `quick10NInFn_spec`).
-/
module

public import Mathri.Exp.F64.NoFma.QuickFn
public import Mathri.Exp10.F64.PnErr
public import Mathri.Exp10.F64.TinyRest
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (wSH52 pnSF pnZF pnETQ pnECRnFn pnECRnFn_run pnEInnFn pnEInnFn_run)

set_option exponentiation.threshold 2000

/-! ## The promises -/

private theorem wordAbs_quick : wordAbs wPnHi10.toNat = 304 := by
  change wordAbs 0x4073000000000000 = 304
  unfold wordAbs; norm_num

variable {W : QuickWords} {T : List (BitVec 64)} {B c2 c3 c4 : ℚ}

/-- **`cr` is correctly rounded**, given a correctly rounded slow path. -/
theorem quick10NFn_spec (hI : PnInst true W T ln10Lo ln10Hi ρpT B c1T c2 c3 c4)
    (h2' : |c2| ≤ 266 / 100) (h3' : |c3| ≤ 21 / 10) (h4' : |c4| ≤ 13 / 10)
    (hB : B ≤ 205 / 100 / 2 ^ 63) {C : ℕ} {c : ℚ} (hC : decodes C (1 + c) = true) (h1 : 1 / 2 ^ 8 ≤ c)
    (h2 : c ≤ 1) (hc : (46 / 10 + 2) / 2 ^ 63 * (1002 / 1000) * (1 + c) ≤ c * ((1 - 1 / 1000) / 2 ^ 54))
    {slow rest : Fn1D} (hS : Exp10Spec64CR slow.run) (hR : Exp10Spec64CR rest.run) (slowName name : String) :
    Exp10Spec64CR (pnECRnFn wQuickLo10 wPnHi10 false (pnTV false W) T C slow slowName rest name).run := by
  rw [show (pnECRnFn wQuickLo10 wPnHi10 false (pnTV false W) T C slow slowName rest name).run = _ from
    funext (pnECRnFn_run wQuickLo10 wPnHi10 false _ (quickTab_spec hI.tab).1 C slow slowName rest name)]
  have hcr := hS.1
  obtain ⟨hcr', hhi', hlo, hnan, hinf, hninf⟩ := hR
  obtain ⟨-, hA⟩ := log2_10_mem
  have hA0 : 0 < Real.log 10 / Real.log 2 := div_pos log10_pos Mathri.Real.log2_pos
  have hB' : (B : ℝ) ≤ 205 / 100 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this
  have hslow := fun (x : Binary64) (hx : Fin64 x → 304 ≤ |val x|) =>
    quickShell_slow (lo := wQuickLo10) (by decide) (by decide) (by decide) wordAbs_quick (fun x =>
      sclCR C (pnETQ false false true true (pnTV false W) T x).1 (pnETQ false false true true (pnTV false W) T x).2 (slow.run x))
      rest.run hx
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases quickShell_or (lo := wQuickLo10) (by decide) (by decide) (by decide) wordAbs_quick (fun x =>
      sclCR C (pnETQ false false true true (pnTV false W) T x).1 (pnETQ false false true true (pnTV false W) T x).2 (slow.run x))
      rest.run x with ⟨-, hxa, he⟩ | he
    · rw [he]
      obtain ⟨ft, fq, t1, t2, hq, hV⟩ := pnKer_scl (δ := 46 / 10)
        (pnTTQ_kerN true hI h2' h3' h4' (by linarith only [hB']) hx
          hxa) (by norm_num)
      exact sclCR_spec (δ := 46 / 10) hC h1 h2 (by norm_num) hc ft fq t1 t2 hq (by push_cast; exact hV) (hcr x hx h1024)
    · rw [he]; exact hcr' x hx h1024
  · rw [hslow x (fun _ => le_abs.2 (.inl (by
      have := le_mul_log10_iff.1 h
      by_contra hc
      nlinarith only [this, hc, hA, hA0])))]; exact hhi' x hx h
  · rw [hslow x (fun _ => le_abs.2 (.inr (by
      have := mul_log10_le_iff.1 h
      by_contra hc
      nlinarith only [this, hc, hA, hA0])))]; exact hlo x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf

/-- **`in` encloses strictly**, given a slow path that does. -/
theorem quick10NInFn_spec (hI : PnInst true W T ln10Lo ln10Hi ρpT B c1T c2 c3 c4)
    (h2' : |c2| ≤ 266 / 100) (h3' : |c3| ≤ 21 / 10) (h4' : |c4| ≤ 13 / 10)
    (hB : B ≤ 205 / 100 / 2 ^ 63) {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD : D ≤ 2 ^ 51)
    (hD1 : 16 * 2 ^ 43 ≤ D) {slow rest : Fn1DI} (hS : Exp10Spec64In slow.run) (hR : Exp10Spec64In rest.run) (slowName name : String) :
    Exp10Spec64In (pnEInnFn wTinyI10 wPnHi10 false (pnTV false W) T K slow slowName rest name).run := by
  rw [show (pnEInnFn wTinyI10 wPnHi10 false (pnTV false W) T K slow slowName rest name).run = _ from
    funext (pnEInnFn_run wTinyI10 wPnHi10 false _ (quickTab_spec hI.tab).1 K slow slowName rest name)]
  have hin := hS.1
  obtain ⟨hin', hnan, hinf, hninf⟩ := hR
  have hB' : (B : ℝ) ≤ 205 / 100 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this
  have hD1' : (16 * 2 ^ 43 : ℝ) ≤ D := by exact_mod_cast hD1
  have hslow := fun (x : Binary64) (hx : ¬ Fin64 x) =>
    quickShell_slow (lo := wTinyI10) (by decide) (by decide) (by decide) wordAbs_quick (fun x =>
      sclIn false K (pnETQ false false true true (pnTV false W) T x).1 (pnZF false (pnTV false W) x (pnSF false (pnTV false W) x - d64 wSH52)) (pnETQ false false true true (pnTV false W) T x).2 (slow.run x))
      rest.run (x := x) (fun h => absurd h hx)
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases quickShell_or (lo := wTinyI10) (by decide) (by decide) (by decide) wordAbs_quick (fun x =>
      sclIn false K (pnETQ false false true true (pnTV false W) T x).1 (pnZF false (pnTV false W) x (pnSF false (pnTV false W) x - d64 wSH52)) (pnETQ false false true true (pnTV false W) T x).2 (slow.run x))
      rest.run x with ⟨-, hxa, he⟩ | he
    · rw [he]
      obtain ⟨ft, fq, t1, t2, hq, hV⟩ := pnKer_scl (δ := 46 / 10)
        (pnTTQ_kerN true hI h2' h3' h4' (by linarith only [hB']) hx hxa) (by norm_num)
      refine sclIn_spec false hK (by omega) hD _ ft fq t1 t2 hq hV ?_ (hin x hx)
      refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right hD1' (by positivity))
      norm_num
    · rw [he]; exact hin' x hx
  · rw [hslow x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf

end Mathri.Exp10
