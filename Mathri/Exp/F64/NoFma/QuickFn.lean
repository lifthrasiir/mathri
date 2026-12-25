/-
The binary64 `exp_cr` and `exp_in` without FMA in two stages: the kernel of the `pN` tiers
(`Mathri.Exp.pnEIR`, without FMA, with the table's tail) on `2^-54 ≤ |x| < 664`, then the rounding test
or the neighbour test of `Mathri.Exp2.F64.NoFma.QuickEnd`; `slow`, a whole function of the same promise,
is called cold where they fail (about 1% of the inputs) and outside that range. The first stage needs
no axiom (`quickENFn_spec`, `quickENInFn_spec`).
-/
module

public import Mathri.Exp.F64.PnErr
public import Mathri.Exp2.F64.NoFma.QuickEnd
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- `cr`: the factor `C` of the rounding test. -/
def pnECRnFn (lo hi : BitVec 64) (e : Bool) (V : PnWords) (T : List (BitVec 64)) (C : Nat) (slow : Fn1D)
    (slowName : String) (rest : Fn1D) (name : String) : Fn1D :=
  ⟨name, quickShellIR lo hi
    (pnEIR false e true true V T
      (quickEndNIR C (.succ (.succ (.succ (.succ .zero)))) .zero (slow.cold slowName (v# 13))))
    rest.body⟩

/-- `in`: the constant `K` of the neighbour test. -/
def pnEInnFn (lo hi : BitVec 64) (e : Bool) (V : PnWords) (T : List (BitVec 64)) (K : BitVec 64) (slow : Fn1DI)
    (slowName : String) (rest : Fn1DI) (name : String) : Fn1DI :=
  ⟨name, quickShellIR lo hi
    (pnEIR false e true true V T
      (nbrNIR K (.succ (.succ (.succ (.succ .zero)))) .zero (slow.cold slowName (v# 14))))
    rest.body⟩

theorem pnECRnFn_run (lo hi : BitVec 64) (e : Bool) (V : PnWords) (T : List (BitVec 64)) (C : Nat) (slow : Fn1D)
    (slowName : String) (rest : Fn1D) (name : String) (x : Binary64) :
    (pnECRnFn lo hi e V T C slow slowName rest name).run x = quickShellF lo hi (fun x =>
      quickEndNF C (pnETQ false e true true V T x).1 (pnETQ false e true true V T x).2 (slow.run x))
        rest.run x := by
  cases e <;>
  · unfold pnECRnFn quickShellIR pnEIR pnTailIR pnLIR pnTrIR pnEndIR quickShellF Fn1D.run Exp.eval
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    split_ifs
    · rw [quickEndNIR_eval (z := slow.run x) C _ _ _ (fun a b c => rfl)]
      rfl
    · rfl

theorem pnEInnFn_run (lo hi : BitVec 64) (e : Bool) (V : PnWords) (T : List (BitVec 64)) (K : BitVec 64) (slow : Fn1DI)
    (slowName : String) (rest : Fn1DI) (name : String) (x : Binary64) :
    (pnEInnFn lo hi e V T K slow slowName rest name).run x = quickShellF lo hi (fun x =>
      nbrSelS (nbrNF K (pnETQ false e true true V T x).1 (pnETQ false e true true V T x).2) (slow.run x))
        rest.run x := by
  cases e <;>
  · unfold pnEInnFn quickShellIR pnEIR pnTailIR pnLIR pnTrIR pnEndIR quickShellF Fn1DI.run Exp.eval
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    split_ifs
    · rw [nbrNIR_eval (z := slow.run x) K _ _ _ (fun a b c d => rfl)]
      rfl
    · rfl

/-! ## The promises -/

private theorem wordAbs_quick : wordAbs wNbrHiE.toNat = 664 := by
  change wordAbs 0x4084c00000000000 = 664
  unfold wordAbs; norm_num

private theorem exp_low {X : ℝ} (h : |X| < 664) : (2 : ℝ) ^ (-959 : ℤ) ≤ Real.exp X := by
  have hL := Real.log_two_gt_d9
  rw [← Mathri.Real.two_rpow_int, Mathri.Real.two_rpow_eq, Real.exp_le_exp]
  push_cast; linarith only [(abs_lt.1 h).1, hL]

variable {W : QuickWords} {T : List (BitVec 64)} {B c2 c3 c4 : ℚ}

/-- **`cr` is correctly rounded**, given a correctly rounded slow path. -/
theorem quickENFn_spec (hI : PnInst true W T 1 1 ρpE B 1 c2 c3 c4)
    (h2' : |c2| ≤ 51 / 100) (h3' : |c3| ≤ 1 / 5) (h4' : |c4| ≤ 1 / 5)
    (hB : B ≤ 2 / 2 ^ 63) {C : ℕ} {c : ℚ} (hC : decodes C (1 + c) = true) (h1 : 1 / 2 ^ 8 ≤ c)
    (h2 : c ≤ 1) (hc : (4 + 2) / 2 ^ 63 * (1002 / 1000) * (1 + c) ≤ c * ((1 - 1 / 1000) / 2 ^ 54))
    {slow rest : Fn1D} (hS : ExpSpec64CR slow.run) (hR : ExpSpec64CR rest.run) (slowName name : String) :
    ExpSpec64CR (pnECRnFn wQuickLo wNbrHiE true (pnEV false W) T C slow slowName rest name).run := by
  rw [show (pnECRnFn wQuickLo wNbrHiE true (pnEV false W) T C slow slowName rest name).run = _ from
    funext (pnECRnFn_run wQuickLo wNbrHiE true _ T C slow slowName rest name)]
  have hcr := hS.1
  obtain ⟨hcr', hhi', hlo, hnan, hinf, hninf⟩ := hR
  have hL : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have hB' : (B : ℝ) ≤ 2 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this
  have hslow := fun (x : Binary64) (hx : Fin64 x → 664 ≤ |val x|) =>
    quickShell_slow (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quick (fun x =>
      quickEndNF C (pnETQ false true true true (pnEV false W) T x).1 (pnETQ false true true true (pnEV false W) T x).2 (slow.run x))
      rest.run hx
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases quickShell_or (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quick (fun x =>
      quickEndNF C (pnETQ false true true true (pnEV false W) T x).1 (pnETQ false true true true (pnEV false W) T x).2 (slow.run x))
      rest.run x with ⟨-, hxa, he⟩ | he
    · rw [he]
      refine quickEndN_spec (δ := 4) hC h1 h2 (by norm_num) (by norm_num) hc
        (pnETQ_kerN true hI h2' h3' h4' (by push_cast; linarith only [hB']) hx
          (hxa.trans (by norm_num))) (exp_low hxa) (hcr x hx h1024)
    · rw [he]; exact hcr' x hx h1024
  · rw [hslow x (fun _ => le_abs.2 (.inl (by linarith only [h, hL])))]; exact hhi' x hx h
  · rw [hslow x (fun _ => le_abs.2 (.inr (by linarith only [h, hL])))]; exact hlo x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf

/-- **`in` encloses strictly**, given a slow path that does. -/
theorem quickENInFn_spec (hI : PnInst true W T 1 1 ρpE B 1 c2 c3 c4)
    (h2' : |c2| ≤ 51 / 100) (h3' : |c3| ≤ 1 / 5) (h4' : |c4| ≤ 1 / 5)
    (hB : B ≤ 2 / 2 ^ 63) {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD : D ≤ 2 ^ 51)
    (hD1 : 15 * 2 ^ 43 ≤ D) {slow rest : Fn1DI} (hS : ExpSpec64In slow.run) (hR : ExpSpec64In rest.run) (slowName name : String) :
    ExpSpec64In (pnEInnFn wQuickLo wNbrHiE true (pnEV false W) T K slow slowName rest name).run := by
  rw [show (pnEInnFn wQuickLo wNbrHiE true (pnEV false W) T K slow slowName rest name).run = _ from
    funext (pnEInnFn_run wQuickLo wNbrHiE true _ T K slow slowName rest name)]
  have hin := hS.1
  obtain ⟨hin', hnan, hinf, hninf⟩ := hR
  have hB' : (B : ℝ) ≤ 2 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this
  have hD1' : (15 * 2 ^ 43 : ℝ) ≤ D := by exact_mod_cast hD1
  have hslow := fun (x : Binary64) (hx : ¬ Fin64 x) =>
    quickShell_slow (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quick (fun x =>
      nbrSelS (nbrNF K (pnETQ false true true true (pnEV false W) T x).1 (pnETQ false true true true (pnEV false W) T x).2) (slow.run x))
      rest.run (x := x) (fun h => absurd h hx)
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases quickShell_or (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quick (fun x =>
      nbrSelS (nbrNF K (pnETQ false true true true (pnEV false W) T x).1 (pnETQ false true true true (pnEV false W) T x).2) (slow.run x))
      rest.run x with ⟨-, hxa, he⟩ | he
    · rw [he]
      refine nbrSelS_enclX (nbrN_spec (δ := 4) hK (by omega) hD
        (pnETQ_kerN true hI h2' h3' h4' (by linarith only [hB']) hx (hxa.trans (by norm_num)))
        (by norm_num) (exp_low hxa) ?_) (hin x hx)
      refine le_trans ?_ (div_le_div_of_nonneg_right hD1' (by positivity))
      norm_num
    · rw [he]; exact hin' x hx
  · rw [hslow x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf

end Mathri.Exp
