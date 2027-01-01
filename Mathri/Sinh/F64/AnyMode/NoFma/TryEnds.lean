/-
What the fast paths of `mathri_sinh_in`, `mathri_cosh_in` and `mathri_tanh_in` without FMA share in their
proofs: the end of a path (`zEnds`, `zEnds_rule`) and the overflow.
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.TryIn
public import Mathri.Sinh.F64.AnyMode.NoFma.CrSpec
import Mathri.Sinh.F64.AnyMode.NoFma.CrEnd
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.ModeZiv
import Mathri.F64.Sign
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Class
import Mathri.F64.Mode
import Mathri.F64.Word
import Mathri.Real.Exp
import Mathri.Real.Sinh

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats
open Mathri.Exp (acKerNf acKerNfIR acKerNfIR_evalM)
open Mathri.Expm1 (powW armK wNfInf endsW Scales nanB constP constPIR_evalM nanPIR_evalM endsWIR_evalM
  endsW_encl scales_pow scales_comp endsSF_zero encl_maxInf encl_maxNeg)

set_option exponentiation.threshold 2000

/-! ## The end of every path -/

/-- The model of `nfZEndsIR`. -/
noncomputable def zEnds (m : Mode) (E h l two : Binary64) : Binary64 × Binary64 :=
  let s := ExecFloat.Binary.add h l m
  let t := ExecFloat.Binary.sub l (ExecFloat.Binary.sub s h m) m
  endsW m (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.mul s E m)) &&& wAbsMask).toNat) s t
    (fun lb => ExecFloat.Binary.mul (ExecFloat.Binary.mul lb two m) (d64 wHalfC) m)

theorem nfZEndsIR_evalM (m : Mode) {Γ : List Ty} (two E l h : Binary64) (ρ : Env Γ) :
    nfZEndsIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons two (.cons E (.cons l (.cons h ρ)))) =
      ((zEnds m E h l two).1, (zEnds m E h l two).2, ()) := by
  unfold nfZEndsIR zEnds
  simp only [Exp.evalM, Env.get]
  exact endsWIR_evalM m _ _ _ _ _
    (fun lb => ExecFloat.Binary.mul (ExecFloat.Binary.mul lb two m) (d64 wHalfC) m)
    (fun _ _ _ => rfl)

theorem nfSgnEndsIR_evalM (m : Mode) {Γ : List Ty}
    (pos : Exp (.f64 :: .f64 :: Γ) .bool)
    (E : Exp (.f64 :: .f64 :: .bool :: .f64 :: .f64 :: Γ) .f64)
    (two : Exp (.f64 :: .f64 :: .f64 :: .bool :: .f64 :: .f64 :: Γ) .f64)
    (l h : Binary64) (ρ : Env Γ) :
    (nfSgnEndsIR pos E two).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons l (.cons h ρ)) =
      let p := pos.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons l (.cons h ρ))
      let hs := if p then h else -h
      let ls := if p then l else -l
      let e := E.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ls (.cons hs (.cons p (.cons l (.cons h ρ)))))
      let t := two.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons e (.cons ls (.cons hs (.cons p (.cons l (.cons h ρ))))))
      ((zEnds m e hs ls t).1, (zEnds m e hs ls t).2, ()) := by
  unfold nfSgnEndsIR
  simp only [Exp.evalM, Env.get, nfZEndsIR_evalM]

/-- What the ends of a path must be. -/
def Right (p : Binary64 × Binary64) (v : ℝ) : Prop :=
  ¬ ExecFloat.Binary.isNaN p.1 = true → EnclX p.1 p.2 v

theorem zEnds_rule (m : Mode) : EndRule (zEnds m) Right := by
  intro E h l two v e B ie fh fl fE hE he1 hB0 hBe hh hl err h0 h8 ft vt i0 i1 hn
  have hB54 : B ≤ 1 / 2 ^ 54 := by
    have : (0 : ℝ) ≤ 36 / 2 ^ 69 := by positivity
    linarith only [hBe, he1, this]
  obtain ⟨fs, ft', verr, tv⟩ := nfRenorm m fh fl hB54 hh hl err h0
  unfold zEnds at hn ⊢
  dsimp only at hn ⊢
  set s := ExecFloat.Binary.add h l m
  set t := ExecFloat.Binary.sub l (ExecFloat.Binary.sub s h m) m
  have av : 0 < |v| := lt_of_lt_of_le (by positivity) h0
  have e0 : 0 ≤ e := by
    have : (0 : ℝ) ≤ 36 / 2 ^ 69 := by positivity
    linarith only [hBe, hB0, this]
  have Bv : B * |v| ≤ 1 / 2 ^ 54 * |v| := mul_le_mul_of_nonneg_right hB54 av.le
  have slo : |v| * (999 / 1000) ≤ |val s| := by
    have a := abs_sub_abs_le_abs_sub v (val s + val t)
    rw [abs_sub_comm] at a
    have b := abs_add_le (val s) (val t)
    linarith only [a, b, verr, tv, Bv, av]
  have shi : |val s| ≤ |v| * (1001 / 1000) := by
    have a := abs_sub_abs_le_abs_sub (val s + val t) v
    have b := abs_sub_abs_le_abs_sub (val s) (-val t)
    rw [sub_neg_eq_add, abs_neg] at b
    linarith only [a, b, verr, tv, Bv, av]
  have s16 : |val s| ≤ 16 := by linarith only [shi, h8, av]
  have tl : |val t| ≤ |val s| / 4 := by linarith only [tv, slo, av]
  have sE : |val s * val E| = |val s| * e := by rw [abs_mul, hE, abs_of_nonneg e0]
  have e1 : e ≤ 1 := he1.trans (by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  have se : |val s| * e ≤ 16 := by
    have := mul_le_mul s16 e1 e0 (by norm_num : (0 : ℝ) ≤ 16)
    linarith only [this]
  have big : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans (show (100 : ℝ) ≤ 2 ^ (7 : ℤ) by norm_num) ?_
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fp, ep⟩ := mulM_err m fs fE (by
    rw [sE]; exact se.trans ((by norm_num : (16 : ℝ) ≤ 100).trans big))
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 199 := by unfold η; norm_num
  rw [sE, hu] at ep
  set p := ExecFloat.Binary.mul s E m
  have ew : (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p) &&&
      wAbsMask).toNat : Binary64) = ExecFloat.Binary.abs p := by
    rw [abs_eq_word p, show wAbsMask = 0x7fffffffffffffff#64 from rfl, word64_abs_toNat]
  rw [ew] at hn ⊢
  have fw := abs_fin fp
  have vw := val_abs fp
  set w := ExecFloat.Binary.abs p
  have elo : 36 / 2 ^ 69 ≤ e := by linarith only [hBe, hB0, e0]
  have vlo : |v| * e * (9989 / 10000) ≤ val w := by
    have a := abs_sub_abs_le_abs_sub (val s * val E) (val p)
    rw [abs_sub_comm, sE] at a
    have b := mul_le_mul_of_nonneg_right slo e0
    have c : (1 : ℝ) / 2 ^ 199 ≤ |v| * e * (1 / 100000) := by
      have d := mul_le_mul h0 elo (by positivity) av.le
      have f : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 30 * (36 / 2 ^ 69) * (1 / 100000) := by norm_num
      linarith only [d, f]
    have d : 0 ≤ |v| * e := mul_nonneg av.le e0
    rw [vw]
    linarith only [a, b, c, d, ep, hη]
  have vhi : val w ≤ |v| * e * (1002 / 1000) := by
    have a := abs_le_of_sub ep
    have b := mul_le_mul_of_nonneg_right shi e0
    have c : (1 : ℝ) / 2 ^ 199 ≤ |v| * e * (1 / 100000) := by
      have d := mul_le_mul h0 elo (by positivity) av.le
      have f : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 30 * (36 / 2 ^ 69) * (1 / 100000) := by norm_num
      linarith only [d, f]
    have d : 0 ≤ |v| * e := mul_nonneg av.le e0
    rw [vw, sE] at *
    linarith only [a, b, c, d, hη]
  have w0 : 0 ≤ val w := by rw [vw]; exact abs_nonneg _
  have ve : |v| * e ≤ 8 := by
    have := mul_le_mul h8 e1 e0 (by norm_num : (0 : ℝ) ≤ 8)
    linarith only [this]
  have s900 : 1 / 2 ^ 900 ≤ |val s| := by
    have a : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 30 * (999 / 1000) := by norm_num
    linarith only [a, h0, slo]
  have hw6 : |val w| ≤ 2 ^ 600 := by
    rw [abs_of_nonneg w0]
    have a : (16 : ℝ) ≤ 2 ^ 600 := by
      exact le_trans (by norm_num : (16 : ℝ) ≤ 2 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [vhi, ve, a]
  have δs : B * |v| ≤ |val s| / 8 := by linarith only [Bv, slo, av]
  have hδ : B * |v| + (|val t| + val w) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ val w := by
    have a := mul_le_mul_of_nonneg_right hBe av.le
    have c : (1 : ℝ) / 2 ^ 1000 ≤ |v| * e * (1 / 100000) := by
      have d := mul_le_mul h0 elo (by positivity) av.le
      have f : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 30 * (36 / 2 ^ 69) * (1 / 100000) := by norm_num
      linarith only [d, f]
    have d : 0 ≤ |v| * e := mul_nonneg av.le e0
    linarith only [a, c, d, tv, vhi, vlo, av]
  have kv : v * 2 ^ (ie - 1) = v * (2 ^ ie * 2 ^ (-1 : ℤ)) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; rfl
  have kpos : (0 : ℝ) < 2 ^ ie * 2 ^ (-1 : ℤ) := mul_pos (two_zpow_pos _) (two_zpow_pos _)
  refine endsW_encl m (V := v) (v := v * 2 ^ (ie - 1)) (K := 2 ^ ie * 2 ^ (-1 : ℤ))
    (δ := B * |v|)
    (k := fun lb => ExecFloat.Binary.mul (ExecFloat.Binary.mul lb two m) (d64 wHalfC) m) fs ft' fw s900 (s16.trans (le_trans (by norm_num : (16 : ℝ) ≤ 2 ^ 4)
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))) tl hw6 verr δs hδ kpos kv ?_ hn
  obtain ⟨fc, vc⟩ : Fin64 (d64 wHalfC) ∧ val (d64 wHalfC) = 2 ^ (-1 : ℤ) := by
    obtain ⟨f, w⟩ := of_decodes (w := wHalfC) (q := 2 ^ (-1 : ℤ)) (by decide +kernel)
    exact ⟨f, by rw [w]; norm_num⟩
  have vlow : (2 : ℝ) ^ (-30 : ℤ) ≤ |v| := by
    rw [show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num]; exact h0
  have scaled : ∀ k : ℤ, -3 ≤ k → k ≤ 1012 →
      (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ k| ∧ |v * 2 ^ k| ≤ 2 ^ (1022 : ℤ) := by
    intro k k0 k1
    rw [abs_mul, abs_of_pos (two_zpow_pos k)]
    constructor
    · refine le_trans ?_ (mul_le_mul vlow (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) k0)
        (two_zpow_pos _).le av.le)
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · refine (mul_le_mul (show |v| ≤ 2 ^ (3 : ℤ) by rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]; exact h8)
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) k1) (two_zpow_pos _).le
        (two_zpow_pos _).le).trans ?_
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have v1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) vlow
  have a := scaled ie (by omega) i1
  have b := scaled (ie + -1) (by omega) (by omega)
  rw [zpow_add₀ (by norm_num), ← mul_assoc] at b
  have s1 : Scales m v (2 ^ ie) (fun y => ExecFloat.Binary.mul y two m) :=
    scales_pow m ft vt v1022 a.1 a.2
  have s2 : Scales m (v * 2 ^ ie) (2 ^ (-1 : ℤ))
      (fun y => ExecFloat.Binary.mul y (d64 wHalfC) m) := scales_pow m fc vc a.1 b.1 b.2
  exact scales_comp (k := fun y => ExecFloat.Binary.mul y two m)
    (k' := fun y => ExecFloat.Binary.mul y (d64 wHalfC) m) s1 s2

end Mathri.Sinh
