/-
The binary64 `exp2_cr` and `exp2_in` without FMA in two stages: the kernel of the `pN` tiers
(`Mathri.Exp2.pn2IR`, without FMA, with the table's tail) on `2^-54 ≤ |x| < 959`, then the rounding test
or the neighbour test of `Mathri.Exp2.F64.NoFma.QuickEnd`; `slow`, a whole function of the same promise,
is called cold where they fail (about 1% of the inputs) and outside that range. The first stage needs no
axiom (`quickNFn_spec`, `quickNInFn_spec`).
-/
module

public import Mathri.Exp2.F64.CR.QuickFn
public import Mathri.Exp2.F64.NoFma.QuickEnd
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
  ⟨name, quickShellIR wQuickLo wNbrHi
    (pn2IR false true true W T
      (quickEndNIR C (.succ (.succ (.succ (.succ .zero)))) .zero (slow.cold slowName (v# 12))))
    rest.body⟩

/-- `in`: the constant `K` of the neighbour test. -/
def quickNInFn (W : QuickWords) (T : List (BitVec 64)) (K : BitVec 64) (slow : Fn1DI)
    (slowName : String) (rest : Fn1DI) (name : String) : Fn1DI :=
  ⟨name, quickShellIR wQuickLo wNbrHi
    (pn2IR false true true W T
      (nbrNIR K (.succ (.succ (.succ (.succ .zero)))) .zero (slow.cold slowName (v# 13))))
    rest.body⟩

theorem quickNFn_run (W : QuickWords) (T : List (BitVec 64)) (C : Nat) (slow : Fn1D)
    (slowName : String) (rest : Fn1D) (name : String) (x : Binary64) :
    (quickNFn W T C slow slowName rest name).run x = quickShellF wQuickLo wNbrHi (fun x =>
      quickEndNF C (pn2TQ false true true W T x).1 (pn2TQ false true true W T x).2 (slow.run x))
        rest.run x := by
  unfold quickNFn quickShellIR pn2IR pnTailIR pnLinIR pnTrIR pnEndIR quickShellF Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · rw [quickEndNIR_eval (z := slow.run x) C _ _ _ (fun a b c => rfl)]
    rfl
  · rfl

theorem quickNInFn_run (W : QuickWords) (T : List (BitVec 64)) (K : BitVec 64) (slow : Fn1DI)
    (slowName : String) (rest : Fn1DI) (name : String) (x : Binary64) :
    (quickNInFn W T K slow slowName rest name).run x = quickShellF wQuickLo wNbrHi (fun x =>
      nbrSelS (nbrNF K (pn2TQ false true true W T x).1 (pn2TQ false true true W T x).2) (slow.run x))
        rest.run x := by
  unfold quickNInFn quickShellIR pn2IR pnTailIR pnLinIR pnTrIR pnEndIR quickShellF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · rw [nbrNIR_eval (z := slow.run x) K _ _ _ (fun a b c d => rfl)]
    rfl
  · rfl

/-! ## The promises -/

private theorem wordAbs_quickN : wordAbs wNbrHi.toNat = 959 := by
  change wordAbs 0x408df80000000000 = 959
  unfold wordAbs; norm_num

private theorem exp2_low {X : ℝ} (h : |X| < 959) : (2 : ℝ) ^ (-959 : ℤ) ≤ (2 : ℝ) ^ X := by
  rw [← Mathri.Real.two_rpow_int]
  exact Mathri.Real.two_rpow_le (by push_cast; linarith only [(abs_lt.1 h).1])

variable {W : QuickWords} {T : List (BitVec 64)} {lo hi B c1 c2 c3 c4 : ℚ}

/-- **`cr` is correctly rounded**, given a correctly rounded slow path. -/
theorem quickNFn_spec (hI : PnInst true W T lo hi (1 / 1024) B c1 c2 c3 c4)
    (hL : Real.log 2 ∈ Set.Icc (lo : ℝ) hi) (hhi : hi ≤ 6931472 / 10000000) (hc1 : |c1| ≤ 7 / 10)
    (hB : B ≤ 2 / 2 ^ 63) {C : ℕ} {c : ℚ} (hC : decodes C (1 + c) = true) (h1 : 1 / 2 ^ 8 ≤ c)
    (h2 : c ≤ 1) (hc : (4 + 2) / 2 ^ 63 * (1002 / 1000) * (1 + c) ≤ c * ((1 - 1 / 1000) / 2 ^ 54))
    {slow rest : Fn1D} (hS : Exp2Spec64CR slow.run) (hR : Exp2Spec64CR rest.run) (slowName name : String) :
    Exp2Spec64CR (quickNFn W T C slow slowName rest name).run := by
  rw [show (quickNFn W T C slow slowName rest name).run = _ from
    funext (quickNFn_run W T C slow slowName rest name)]
  have hcr := hS.1
  obtain ⟨hcr', hhi', hlo, hnan, hinf, hninf⟩ := hR
  have hB' : (B : ℝ) ≤ 2 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this
  have hslow := fun (x : Binary64) (hx : Fin64 x → 959 ≤ |val x|) =>
    quickShell_slow (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quickN (fun x =>
      quickEndNF C (pn2TQ false true true W T x).1 (pn2TQ false true true W T x).2 (slow.run x))
      rest.run hx
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases quickShell_or (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quickN (fun x =>
      quickEndNF C (pn2TQ false true true W T x).1 (pn2TQ false true true W T x).2 (slow.run x))
      rest.run x with ⟨-, hxa, he⟩ | he
    · rw [he]
      refine quickEndN_spec (δ := 4) hC h1 h2 (by norm_num) (by norm_num) hc
        (pn2TQ_ker false true hI hL hhi hc1 (by push_cast; linarith only [hB']) hx
          (hxa.trans (by norm_num))) (exp2_low hxa) (hcr x hx h1024)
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
    funext (quickNInFn_run W T K slow slowName rest name)]
  have hin := hS.1
  obtain ⟨hin', hnan, hinf, hninf⟩ := hR
  have hB' : (B : ℝ) ≤ 2 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this
  have hD1' : (15 * 2 ^ 43 : ℝ) ≤ D := by exact_mod_cast hD1
  have hslow := fun (x : Binary64) (hx : ¬ Fin64 x) =>
    quickShell_slow (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quickN (fun x =>
      nbrSelS (nbrNF K (pn2TQ false true true W T x).1 (pn2TQ false true true W T x).2) (slow.run x))
      rest.run (x := x) (fun h => absurd h hx)
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases quickShell_or (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quickN (fun x =>
      nbrSelS (nbrNF K (pn2TQ false true true W T x).1 (pn2TQ false true true W T x).2) (slow.run x))
      rest.run x with ⟨-, hxa, he⟩ | he
    · rw [he]
      refine nbrSelS_enclX (nbrN_spec (δ := 4) hK (by omega) hD
        (pn2TQ_ker false true hI hL hhi hc1 (by linarith only [hB']) hx (hxa.trans (by norm_num)))
        (by norm_num) (exp2_low hxa) ?_) (hin x hx)
      refine le_trans ?_ (div_le_div_of_nonneg_right hD1' (by positivity))
      norm_num
    · rw [he]; exact hin' x hx
  · rw [hslow x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf

end Mathri.Exp2
