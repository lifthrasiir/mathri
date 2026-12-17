/-
**The binary64 `exp2m1_in` keeps its promise** (`inF_spec`, axiom `Mathri.TMD.exp2m1_in_tmd`), around
any kernel of `exp2` that keeps `Mathri.Exp2.E64KerGood`, any Horner scheme and product error of
`expm1`'s `p0` (`HorGood`, `LoGood`), and the truncating accurate paths of
`Mathri.Exp2m1.F64.IN.LinIR` on `exp2`'s data.

On a finite `x`:
* `±0`: `[x, x]`;
* `0 < |x| < 2^-53`: the tiny path's ends (`tinyZ_encl`);
* `2^-53 ≤ |x| < 23/256`: the small path's truncation (`smZ_trunc`);
* the integers `1 … 1023` and `-53 … -1`: `intPair` (`intPair_encl`);
* the rest of `(-54, 1024)`: the exp path's truncation (`e2ExpZ_trunc`), on no integer;
* from `1024` up the largest finite binary64, from `-54` down `-1 + 2^-53`.
-/
module

public import Mathri.Exp2m1.F64.IN.Fn
public import Mathri.Exp2m1.Spec
public import Mathri.Expm1.F64.P0.Spec
public import Mathri.Exp2.F64.Spec
import Mathri.Exp2m1.F64.IN.Int
import Mathri.Exp2m1.F64.IN.Out
import Mathri.Exp2m1.F64.IN.AccTiny
import Mathri.Exp2m1.F64.IN.AccPath
import Mathri.Exp2m1.F64.IN.Step
import Mathri.F64.EndsX
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 Mathri.IR Mathri.Exp2 Mathri.Expm1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (inf64 ninf64)

set_option exponentiation.threshold 2000

private theorem c53 : wT53.toNat = 970 * 2 ^ 52 := rfl
private theorem cSm : wSm.toNat = 0x3fb7000000000000 := rfl
private theorem cN54 : wN54.toNat = 2 ^ 63 + 0x404b000000000000 := rfl
private theorem c1 : (1#64).toNat = 1 := rfl
private theorem cI : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
private theorem a53 : wordAbs (970 * 2 ^ 52) = 1 / 2 ^ 53 := by unfold wordAbs; norm_num
private theorem aSm : wordAbs 0x3fb7000000000000 = 23 / 256 := by unfold wordAbs; norm_num
private theorem a54' : wordAbs 0x404b000000000000 = 54 := by unfold wordAbs; norm_num

/-- What the paths must keep. -/
structure PathsOK (tiny small ex : Binary64 → Binary64) : Prop where
  tiny : ∀ x : Binary64, Fin64 x → ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 →
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52 →
    EnclX (endsSF (tiny x) (wordOf x)).1 (endsSF (tiny x) (wordOf x)).2 ((2 : ℝ) ^ val x - 1)
  small : ∀ x : Binary64, Fin64 x → 1 / 2 ^ 53 ≤ |val x| → |val x| < 23 / 256 →
    TruncOK (small x) ((2 : ℝ) ^ val x - 1)
  ex : ∀ x : Binary64, Fin64 x → 23 / 256 ≤ |val x| → -54 < val x → val x ≤ 1024 - 1 / 2 ^ 45 →
    (∀ n : ℤ, val x ≠ n) → TruncOK (ex x) ((2 : ℝ) ^ val x - 1)

/-- The integers or the exp path. -/
private theorem exIIn_encl {ex : Binary64 → Binary64} {x : Binary64} (hx : Fin64 x)
    (hex : (∀ n : ℤ, val x ≠ n) → TruncOK (ex x) ((2 : ℝ) ^ val x - 1))
    (hr : ∀ n : ℤ, val x = n → (1 ≤ n ∧ n ≤ 1023) ∨ (-53 ≤ n ∧ n ≤ -1)) :
    EnclX (endsSF (exIIn ex x).1 (exIIn ex x).2).1 (endsSF (exIIn ex x).1 (exIIn ex x).2).2
      ((2 : ℝ) ^ val x - 1) := by
  unfold exIIn
  cases hi : intOKIn (wordOf x)
  · simp only [Bool.false_eq_true, ite_false, tagZ]
    refine enclX_trunc (hex fun n hn => ?_)
    have := intOKIn_of_int hx hn (hr n hn)
    rw [hi] at this; exact Bool.false_ne_true this
  · simp only [ite_true]
    exact intPair_encl hx hi

/-- `2^X > 1` from `X > 0`. -/
private theorem two_rpow_gt {X : ℝ} (h : 0 < X) : 1 < (2 : ℝ) ^ X :=
  Real.one_lt_rpow (by norm_num) h

set_option maxRecDepth 100000 in
/-- **The shell on finite inputs.** -/
theorem inZ_encl {tiny small ex : Binary64 → Binary64} (hP : PathsOK tiny small ex) {x : Binary64}
    (hx : Fin64 x) :
    EnclX (endsSF (inZ tiny small ex x).1 (inZ tiny small ex x).2).1
      (endsSF (inZ tiny small ex x).1 (inZ tiny small ex x).2).2 ((2 : ℝ) ^ val x - 1) := by
  have hf := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  obtain ⟨-, -, sNZ, sZ⟩ := val_word_sign x hx
  unfold inZ
  simp only [wordOf, word64_toNat, word64_abs_toNat, c53, cSm, c_hi, c_sign, cN54, c1]
  by_cases h53 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52
  · simp only [h53, ite_true]
    by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1
    · simp only [h0, ite_true]
      have hv : val x = 0 := sZ (by omega)
      rw [endsSF_zero, hv, Real.rpow_zero, sub_self, ← hv]
      exact enclX_self hx
    · simp only [h0, ite_false]
      exact hP.tiny x hx (by omega) h53
  have hge := word_ge hx (c := 970 * 2 ^ 52) (by norm_num) h53
  rw [a53] at hge
  simp only [h53, ite_false]
  by_cases hS : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb7000000000000
  · have hlt := (word_cmp hx (c := 0x3fb7000000000000) (by norm_num)).1 hS
    rw [aSm] at hlt
    simp only [hS, ite_true, tagZ]
    exact enclX_trunc (hP.small x hx hge hlt)
  have ha := word_ge hx (c := 0x3fb7000000000000) (by norm_num) hS
  rw [aSm] at ha
  have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  simp only [hS, ite_false]
  by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have xpos := (sign_word hx h0).1 hp
    rw [abs_of_pos xpos] at ha
    by_cases hhiw : ExecFloat.Binary.toNatBits x < 1033 * 2 ^ 52
    · simp only [hhiw, ite_true]
      have hhi : val x < 1024 := by
        have := (word_cmp hx (c := 1033 * 2 ^ 52) (by norm_num)).1 (by omega)
        rw [wordAbs_hi, abs_of_pos xpos] at this; exact this
      refine exIIn_encl hx (hP.ex x hx (by rw [abs_of_pos xpos]; exact ha)
        (by linarith only [xpos]) (f64_lt_1024 hx hhi)) (fun n hn => Or.inl ?_)
      have h1 : (0 : ℝ) < n := by rw [← hn]; exact xpos
      have h2 : (n : ℝ) < 1024 := by rw [← hn]; exact hhi
      have h1' : 0 < n := by exact_mod_cast h1
      have h2' : n < 1024 := by exact_mod_cast h2
      omega
    · simp only [hhiw, hp, ite_true, ite_false, tagZ]
      have hb := word_ge hx (c := 1033 * 2 ^ 52) (by norm_num) (by omega)
      rw [wordAbs_hi, abs_of_pos xpos] at hb
      have h2 : (2 : ℝ) ^ (1024 : ℝ) ≤ 2 ^ val x := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb
      rw [show (2 : ℝ) ^ (1024 : ℝ) = 2 ^ 1024 by norm_num] at h2
      exact enclX_trunc (maxZ_truncOK (by linarith only [h2]))
  · have xneg := (sign_word hx h0).2 (by omega)
    rw [abs_of_neg xneg] at ha
    have hn1 : ¬ ExecFloat.Binary.toNatBits x < 1033 * 2 ^ 52 := by omega
    simp only [hn1, hp, ite_false]
    by_cases h54 : ExecFloat.Binary.toNatBits x < 2 ^ 63 + 0x404b000000000000
    · have hlo := (word_cmp hx (c := 0x404b000000000000) (by norm_num)).1 (by omega)
      rw [a54', abs_of_neg xneg] at hlo
      simp only [h54, ite_true]
      refine exIIn_encl hx (hP.ex x hx (by rw [abs_of_neg xneg]; linarith only [ha])
        (by linarith only [hlo]) (by linarith only [xneg])) (fun n hn => Or.inr ?_)
      have h1 : (n : ℝ) < 0 := by rw [← hn]; exact xneg
      have h2 : (-54 : ℝ) < n := by rw [← hn]; linarith only [hlo]
      have h1' : n < 0 := by exact_mod_cast h1
      have h2' : -54 < n := by exact_mod_cast h2
      omega
    · simp only [h54, ite_false, tagZ]
      have hb := word_ge hx (c := 0x404b000000000000) (by norm_num) (by omega)
      rw [a54', abs_of_neg xneg] at hb
      have h0' : 0 < (2 : ℝ) ^ val x := Real.rpow_pos_of_pos (by norm_num) _
      have h2 : (2 : ℝ) ^ val x ≤ 2 ^ (-54 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hb])
      rw [show (2 : ℝ) ^ (-54 : ℝ) = 1 / 2 ^ 54 by rw [Real.rpow_neg (by norm_num)]; norm_num] at h2
      exact enclX_trunc (m1Z_truncOK (by linarith only [h0']) (by linarith only [h2]))

set_option maxRecDepth 100000 in
/-- **The shell**: the enclosure on finite inputs, and the special inputs. -/
theorem inG_spec {tiny small ex : Binary64 → Binary64} (hP : PathsOK tiny small ex) :
    Exp2m1Spec64In (inG tiny small ex) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · have hf := sp64_fin_lt hx
    unfold inG
    have c0 : ((wordOf x) &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat := by
      rw [wordOf, word64_abs_toNat, cI]; exact hf
    simp only [c0, ite_true]
    exact inZ_encl hP hx
  · have hn := sp64_nan_word hx
    unfold inG
    have c0 : ¬ ((wordOf x) &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat := by
      rw [wordOf, word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
      omega
    have c2 : ¬ wordOf x = 0xfff0000000000000#64 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [wordOf, word64_toNat, show (0xfff0000000000000#64).toNat = 2 ^ 63 + 0x7ff0000000000000 from rfl]
        at this
      omega
    simp only [c0, c2, ite_false]
    exact ⟨hx, hx⟩
  · unfold inG inf64; simp +decide only [ite_false]
  · unfold inG ninf64 none64 mone64; simp +decide only [ite_true, ite_false]

/-- **The paths of `exp2m1_in`** keep their promises. -/
theorem paths_ok {ker : Ker64} (hK : E64KerGood ker) {hor : Binary64 → Binary64}
    {lo : Binary64 → Binary64 → Binary64 → Binary64} (hH : HorGood hor) (hL : LoGood lo)
    {D : A64Data} (hD : A64DataOK D = true) (hLn : A64LinOK D = true) :
    PathsOK (fun x => accTZF (wordOf x)) (smZ hor lo accSZF) (emExpZ ker (accPZF D) (accNZF D)) :=
  ⟨fun _ hx h0 h1 => tinyZ_encl hx h0 h1, fun _ hx h0 h1 => smZ_trunc hH hL hx h0 h1,
    fun _ hx ha hlo hhi hint => e2ExpZ_trunc hK hD hLn hx ha hlo hhi hint⟩

/-- **`exp2m1_in` keeps its promise**, around any kernel, Horner scheme and product error that keep
theirs. -/
theorem inF_spec {ker : Ker64} (hK : E64KerGood ker) {hor : Binary64 → Binary64}
    {lo : Binary64 → Binary64 → Binary64 → Binary64} (hH : HorGood hor) (hL : LoGood lo)
    {D : A64Data} (hD : A64DataOK D = true) (hLn : A64LinOK D = true) :
    Exp2m1Spec64In (inF ker hor lo accTZF accSZF (accPZF D) (accNZF D)) :=
  inG_spec (paths_ok hK hH hL hD hLn)

/-- **`exp2m1_in` as a program**, with FMA, around a kernel program of `exp2`. -/
theorem inFn_spec {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) (hK : E64KerGood ker)
    {D : A64Data} (hD : A64DataOK D = true) (hLn : A64LinOK D = true) (name : String) :
    Exp2m1Spec64In (inFn kerIR (fun {_} => emHorIR emCs) (fun {_} => fmaLoIR) accTZCall accSZCall
      (accPZCall D) (accNZCall D) name).run := by
  rw [show (inFn kerIR (fun {_} => emHorIR emCs) (fun {_} => fmaLoIR) accTZCall accSZCall
      (accPZCall D) (accNZCall D) name).run =
      inF ker (fun x => emHor x emCs) fmaLo accTZF accSZF (accPZF D) (accNZF D) from
    funext (inFn_run hk (fun x ρ => emHorIR_eval _ x ρ emCs) (fun x hx x2h ρ => fmaLoIR_eval x hx x2h ρ)
      accTZCall_ir accSZCall_ir (accPZCall_ir D) (accNZCall_ir D) name)]
  exact inF_spec hK emHor_good fmaLo_good hD hLn

/-- **`exp2m1_in` without FMA as a program**, around a kernel program of `exp2`. -/
theorem innFn_spec {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) (hK : E64KerGood ker)
    {D : A64Data} (hD : A64DataOK D = true) (hLn : A64LinOK D = true) (name : String) :
    Exp2m1Spec64In (inFn kerIR (fun {_} => emHorNIR emCs) (fun {_} => dkLoIR) accTZCall accSZCall
      (accPZCall D) (accNZCall D) name).run := by
  rw [show (inFn kerIR (fun {_} => emHorNIR emCs) (fun {_} => dkLoIR) accTZCall accSZCall
      (accPZCall D) (accNZCall D) name).run =
      inF ker (fun x => emHorN x emCs) dkP accTZF accSZF (accPZF D) (accNZF D) from
    funext (inFn_run hk (fun x ρ => emHorNIR_eval _ x ρ emCs) (fun x hx x2h ρ => dkLoIR_eval x hx x2h ρ)
      accTZCall_ir accSZCall_ir (accPZCall_ir D) (accNZCall_ir D) name)]
  exact inF_spec hK emHorN_good dkLo_good hD hLn

end Mathri.Exp2m1
