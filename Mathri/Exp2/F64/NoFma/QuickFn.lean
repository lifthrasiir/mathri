/-
The binary64 `exp2_cr` and `exp2_in` without FMA in two stages: the kernel of the `pN` tiers
(`Mathri.Exp2.pn2IR`, without FMA, with the table's tail) on `2^-54 ≤ |x| < 1012` (`1.44·2^-53` for `in`), then the rounding test
or the neighbour test of `Mathri.Exp2.F64.Scaled`; `slow`, a whole function of the same promise,
is called cold where they fail (about 1% of the inputs) and `rest`, with a branch for a tiny `x`, runs
outside that range. The first stage needs no
axiom (`quickNFn_spec`, `quickNInFn_spec`).
-/
module

public import Mathri.Exp2.F64.CR.QuickFn
public import Mathri.Exp2.F64.Scaled
public import Mathri.Exp2.F64.ScaledCR
public import Mathri.Exp2.F64.TinyRest
public import Mathri.Exp2.F64.PnErr
public import Mathri.Exp2.Spec
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Interval
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- `cr`: the factor `C` of the rounding test. -/
def quickNFn (W : QuickWords) (T : List (BitVec 64)) (C : Nat) (slow : Fn1D)
    (slowName : String) (rest : Fn1D) (name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLo wPnHi
    (pn2IR false true true W T
      (sclCRIR C (.succ (.succ (.succ (.succ .zero)))) .zero (slow.cold slowName (v# 13))))
    rest.body⟩

/-- `in`: the constant `K` of the neighbour test. -/
def quickNInFn (W : QuickWords) (T : List (BitVec 64)) (K : BitVec 64) (slow : Fn1DI)
    (slowName : String) (rest : Fn1DI) (name : String) : Fn1DI :=
  ⟨name, quickShellIR wTinyI2 wPnHi
    (pn2IR false true true W T
      (sclInIR false K (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) .zero (slow.cold slowName (v# 15))))
    rest.body⟩

theorem quickNFn_run (W : QuickWords) {T : List (BitVec 64)} (hT : T.length = 1024) (C : Nat) (slow : Fn1D)
    (slowName : String) (rest : Fn1D) (name : String) (x : Binary64) :
    (quickNFn W T C slow slowName rest name).run x = quickShellF wQuickLo wPnHi (fun x =>
      sclCR C (pn2TQ false true true W T x).1 (pn2TQ false true true W T x).2 (slow.run x))
        rest.run x := by
  unfold quickNFn quickShellIR pn2IR pnTailIR pnLinIR pnTrIR pnEndIR quickShellF Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [pn_idx hT]
  rw [pn_idx1 hT]
  split_ifs
  · rw [sclCRIR_eval' (z := slow.run x) C _ _ _ (fun a b c d => rfl)
      (t' := (pn2TQ false true true W T x).1) (q' := (pn2TQ false true true W T x).2) ?_ ?_] <;> rfl
  · rfl

theorem quickNInFn_run (W : QuickWords) {T : List (BitVec 64)} (hT : T.length = 1024) (K : BitVec 64) (slow : Fn1DI)
    (slowName : String) (rest : Fn1DI) (name : String) (x : Binary64) :
    (quickNInFn W T K slow slowName rest name).run x = quickShellF wTinyI2 wPnHi (fun x =>
      sclIn false K (pn2TQ false true true W T x).1 (x - (x + d64 wSH43 - d64 wSH43)) (pn2TQ false true true W T x).2 (slow.run x))
        rest.run x := by
  unfold quickNInFn quickShellIR pn2IR pnTailIR pnLinIR pnTrIR pnEndIR quickShellF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [pn_idx hT]
  rw [pn_idx1 hT]
  split_ifs
  · refine pair_run (sclInIR_eval' (z := slow.run x) false K _ _ _ _ (fun a b c d g h => rfl)
      (t' := (pn2TQ false true true W T x).1)
      (r' := x - (x + d64 wSH43 - d64 wSH43))
      (q' := (pn2TQ false true true W T x).2) ?_ ?_ ?_) <;> rfl
  · rfl

/-! ## The promises -/

private theorem wordAbs_quickN : wordAbs wPnHi.toNat = 1012 := by
  change wordAbs 0x408fa00000000000 = 1012
  unfold wordAbs; norm_num

variable {W : QuickWords} {T : List (BitVec 64)} {lo hi B c1 c2 c3 c4 : ℚ}

/-- **`cr` is correctly rounded**, given a correctly rounded slow path. -/
theorem quickNFn_spec (hI : PnInst true W T lo hi (1 / 1024) B c1 c2 c3 c4)
    (hL : Real.log 2 ∈ Set.Icc (lo : ℝ) hi) (hhi : hi ≤ 6931472 / 10000000) (hc1 : |c1| ≤ 7 / 10)
    (hB : B ≤ 2 / 2 ^ 63) {C : ℕ} {c : ℚ} (hC : decodes C (1 + c) = true) (h1 : 1 / 2 ^ 8 ≤ c)
    (h2 : c ≤ 1) (hc : (4 + 2) / 2 ^ 63 * (1002 / 1000) * (1 + c) ≤ c * ((1 - 1 / 1000) / 2 ^ 54))
    {slow rest : Fn1D} (hS : Exp2Spec64CR slow.run) (hR : Exp2Spec64CR rest.run) (slowName name : String) :
    Exp2Spec64CR (quickNFn W T C slow slowName rest name).run := by
  rw [show (quickNFn W T C slow slowName rest name).run = _ from
    funext (quickNFn_run W (quickTab_spec hI.tab).1 C slow slowName rest name)]
  have hcr := hS.1
  obtain ⟨hcr', hhi', hlo, hnan, hinf, hninf⟩ := hR
  have hB' : (B : ℝ) ≤ 2 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this
  have hslow := fun (x : Binary64) (hx : Fin64 x → 1012 ≤ |val x|) =>
    quickShell_slow (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quickN (fun x =>
      sclCR C (pn2TQ false true true W T x).1 (pn2TQ false true true W T x).2 (slow.run x))
      rest.run hx
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases quickShell_or (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quickN (fun x =>
      sclCR C (pn2TQ false true true W T x).1 (pn2TQ false true true W T x).2 (slow.run x))
      rest.run x with ⟨-, hxa, he⟩ | he
    · rw [he]
      obtain ⟨ft, fq, t1, t2, hq, hV⟩ := pnKer_scl (δ := 4)
        (pn2TQ_ker false true hI hL hhi hc1 (by linarith only [hB']) hx
          hxa) (by norm_num)
      exact sclCR_spec (δ := 4) hC h1 h2 (by norm_num) hc ft fq t1 t2 hq (by push_cast; exact hV) (hcr x hx h1024)
    · rw [he]; exact hcr' x hx h1024
  · rw [hslow x (fun _ => le_abs.2 (.inl (by linarith only [h])))]; exact hhi' x hx h
  · rw [hslow x (fun _ => le_abs.2 (.inr (by linarith only [h])))]; exact hlo x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf

/-- **`in` encloses strictly**, given a slow path that does. -/
theorem quickNInFn_spec (hI : PnInst true W T lo hi (1 / 1024) B c1 c2 c3 c4)
    (hL : Real.log 2 ∈ Set.Icc (lo : ℝ) hi) (hhi : hi ≤ 6931472 / 10000000) (hc1 : |c1| ≤ 7 / 10)
    (hB : B ≤ 2 / 2 ^ 63) {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD : D ≤ 2 ^ 51)
    (hD1 : 15 * 2 ^ 43 ≤ D) {slow rest : Fn1DI} (hS : Exp2Spec64In slow.run) (hR : Exp2Spec64In rest.run) (slowName name : String) :
    Exp2Spec64In (quickNInFn W T K slow slowName rest name).run := by
  rw [show (quickNInFn W T K slow slowName rest name).run = _ from
    funext (quickNInFn_run W (quickTab_spec hI.tab).1 K slow slowName rest name)]
  have hin := hS.1
  obtain ⟨hin', hnan, hinf, hninf⟩ := hR
  have hB' : (B : ℝ) ≤ 2 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this
  have hD1' : (15 * 2 ^ 43 : ℝ) ≤ D := by exact_mod_cast hD1
  have hslow := fun (x : Binary64) (hx : ¬ Fin64 x) =>
    quickShell_slow (lo := wTinyI2) (by decide) (by decide) (by decide) wordAbs_quickN (fun x =>
      sclIn false K (pn2TQ false true true W T x).1 (x - (x + d64 wSH43 - d64 wSH43)) (pn2TQ false true true W T x).2 (slow.run x))
      rest.run (x := x) (fun h => absurd h hx)
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases quickShell_or (lo := wTinyI2) (by decide) (by decide) (by decide) wordAbs_quickN (fun x =>
      sclIn false K (pn2TQ false true true W T x).1 (x - (x + d64 wSH43 - d64 wSH43)) (pn2TQ false true true W T x).2 (slow.run x))
      rest.run x with ⟨-, hxa, he⟩ | he
    · rw [he]
      obtain ⟨ft, fq, t1, t2, hq, hV⟩ := pnKer_scl (δ := 4)
        (pn2TQ_ker false true hI hL hhi hc1 (by linarith only [hB']) hx hxa) (by norm_num)
      refine sclIn_spec false hK (by omega) hD _ ft fq t1 t2 hq hV ?_ (hin x hx)
      refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right hD1' (by positivity))
      norm_num
    · rw [he]; exact hin' x hx
  · rw [hslow x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf

end Mathri.Exp2
