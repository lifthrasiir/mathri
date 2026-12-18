/-
`p0` of the binary64 `expm1` is faithful (`em64FG_spec`), around any kernel of `exp` that keeps
`Mathri.Exp2.E64KerOK` on `x/log 2`, a Horner scheme within `3·2^-55` of the series (`HorGood`) and
an exact product error (`LoGood`): with FMA (`emHor`, `fmaLo`) or without (`emHorN`, `dkP`).
-/
module

public import Mathri.Expm1.F64.PolyOut
public import Mathri.Expm1.F64.ExpRes
public import Mathri.Expm1.F64.Tiny
public import Mathri.Exp.F64.Spec
public import Mathri.Exp.F64.NoFma
public import Mathri.F64.TwoProd
import Mathri.Expm1.F64.PolyReal
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The Horner scheme with FMA meets `HorGood`. -/
theorem emHor_good : HorGood (fun x => emHor x emCs) := fun _ hx h1 =>
  emHor_err hx h1 emCs emTs (by simp [emCs]) emCs_ok

/-- The Horner scheme without FMA meets `HorGood`. -/
theorem emHorN_good : HorGood (fun x => emHorN x emCs) := fun _ hx h1 =>
  emHorN_err hx h1 emCs emTs (by simp [emCs]) emCs_ok

/-- Estrin's scheme with FMA meets `HorGood`. -/
theorem emEst_good : HorGood emEst := fun _ hx h1 =>
  emEst_err hx h1 emCs_ok (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Estrin's scheme without FMA meets `HorGood`. -/
theorem emEstN_good : HorGood emEstN := fun _ hx h1 =>
  emEstN_err hx h1 emCs_ok (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pw56 {v : ℝ} (h : 1 / 2 ^ 56 ≤ |v|) : (2 : ℝ) ^ (-56 : ℤ) ≤ |v| := by
  rw [show (2 : ℝ) ^ (-56 : ℤ) = 1 / 2 ^ 56 by norm_num]; exact h

/-- The product error by FMA meets `LoGood`. -/
theorem fmaLo_good : LoGood fmaLo := by
  intro a b fa fb ha0 ha1 hb0 hb1
  have hab : |val a * val b| ≤ 1 := by
    rw [abs_mul]; nlinarith only [ha1, hb1, abs_nonneg (val a), abs_nonneg (val b)]
  have fp := mul_fin fa fb (le1023 hab)
  have vp := mul_val fp
  have hr := rn_abs (val a * val b)
  rw [← vp] at hr
  have fn := neg_fin fp
  have vn := val_neg fp
  have g := mul_err_onGrid (onGrid_val fa) (onGrid_val fb) (pw56 ha0) (pw56 hb0) (by norm_num)
  rw [← vp] at g
  have g' : OnGrid (val a * val b + val (-(a * b))) := by
    rw [vn, show val a * val b + -val (a * b) = -(val (a * b) - val a * val b) by ring]
    exact onGrid_neg g
  have ff : Fin64 (ExecFloat.Binary.fma a b (-(a * b))) := fma_fin fa fb fn (by
    rw [vn]
    have h2 : (2 : ℝ) ^ (2 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (show (2 : ℤ) ≤ 1023 by norm_num)
    have := abs_add_le (val a * val b) (-val (a * b))
    rw [abs_neg] at this
    generalize (2 : ℝ) ^ (1023 : ℤ) = K at h2 ⊢
    norm_num at h2
    linarith only [this, hab, hr, h2])
  refine ⟨ff, ?_⟩
  unfold fmaLo
  rw [fma_exact ff g', vn]; ring

/-- Dekker's product error meets `LoGood`. -/
theorem dkLo_good : LoGood dkP := by
  intro a b fa fb ha0 ha1 hb0 hb1
  have p484 : ∀ {v : ℝ}, 1 / 2 ^ 56 ≤ |v| → (2 : ℝ) ^ (-484 : ℤ) ≤ |v| := fun h =>
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (pw56 h)
  have p500 : ∀ {v : ℝ}, |v| ≤ 1 → |v| ≤ 2 ^ (500 : ℤ) := fun h =>
    h.trans (one_le_zpow₀ (by norm_num) (by norm_num))
  have hab : |val a * val b| ≤ 1 := by
    rw [abs_mul]; nlinarith only [ha1, hb1, abs_nonneg (val a), abs_nonneg (val b)]
  obtain ⟨-, f, v⟩ := dkP_spec fa fb (p484 ha0) (p500 ha1) (p484 hb0) (p500 hb1)
    (hab.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  exact ⟨f, v⟩

set_option maxRecDepth 100000 in
/-- **`p0` is faithful**, around any kernel of `exp`, Horner scheme and product error that keep
their promises. -/
theorem em64FG_spec {ker : Mathri.Exp2.Ker64} {hor : Binary64 → Binary64}
    {lo : Binary64 → Binary64 → Binary64 → Binary64} (hK : Mathri.Exp.EfKerGood ker)
    (hH : HorGood hor) (hL : LoGood lo) : Expm1Spec64 (em64F ker hor lo) 0 := by
  refine ⟨fun x hx hhi => ?_, em64G_ends _ _⟩
  rw [zpow_zero, one_mul]
  have hL2 := Mathri.Real.log2_pos
  unfold em64F
  rcases em64G_fin (emPolyF hor lo) (emExpF ker) hx hhi with
    ⟨ht, he⟩ | ⟨h0, h1, he⟩ | ⟨ha, hlo, hhi', he⟩ | ⟨hl, he⟩
  · rw [he]
    refine ⟨hx, ?_⟩
    have := faithful (z := Real.exp (val x) - 1) (s := Real.exp (val x) - 1)
      (by rw [sub_self, abs_zero]; have := ulp64_ge_min (Real.exp (val x) - 1)
          have := two_zpow_pos (-1074 : ℤ); linarith)
    rwa [roundAt_expm1_tiny hx ht] at this
  · rw [he]; exact emPolyF_spec hH hL hx h0 h1
  · rw [he]
    have hlo' : -1075 * Real.log 2 < val x := by
      have : emLoT < 1075 * Real.log 2 := by
        have := Real.log_two_gt_d9; unfold emLoT; norm_num; linarith only [this]
      linarith only [this, hlo]
    exact emExpF_spec hx (hK x hx hlo' hhi) ha hlo hhi'
  · rw [he]
    obtain ⟨f1, v1⟩ := mlo64_spec
    refine ⟨f1, ?_⟩
    have := faithful (z := Real.exp (val x) - 1) (s := Real.exp (val x) - 1)
      (by rw [sub_self, abs_zero]; have := ulp64_ge_min (Real.exp (val x) - 1)
          have := two_zpow_pos (-1074 : ℤ); linarith)
    rwa [roundAt_expm1_lo hl, ← v1] at this

/-- Dekker's product error on `[x2h, hx, x, …]`. -/
def dkLoIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  dkPCall (v# 2) (v# 1) (v# 0)

theorem dkLoIR_eval {Γ : List Ty} (x hx x2h : Binary64) (ρ : Env Γ) :
    (dkLoIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x2h (.cons hx (.cons x ρ))) =
      dkP x hx x2h := by
  rw [dkLoIR, dkPCall_eval]; rfl

/-- **`p0` as a program is faithful**, with FMA, around a kernel program of `exp`. -/
theorem em64Fn_spec {kerIR : Mathri.Exp2.Ker64IR} {ker : Mathri.Exp2.Ker64}
    (hk : Mathri.Exp2.Ker64IR.Eval kerIR ker) (hK : Mathri.Exp.EfKerGood ker) (name : String) :
    Expm1Spec64 (em64Fn kerIR (fun {_} => emEstIR) (fun {_} => fmaLoIR) name).run 0 := by
  rw [show (em64Fn kerIR (fun {_} => emEstIR) (fun {_} => fmaLoIR) name).run =
      em64F ker emEst fmaLo from
    funext (em64Fn_run hk (fun x ρ => emEstIR_eval _ x ρ)
      (fun x hx x2h ρ => fmaLoIR_eval x hx x2h ρ) name)]
  exact em64FG_spec hK emEst_good fmaLo_good

/-- **`p0` without FMA as a program is faithful**, around a kernel program of `exp`. -/
theorem em64nFn_spec {kerIR : Mathri.Exp2.Ker64IR} {ker : Mathri.Exp2.Ker64}
    (hk : Mathri.Exp2.Ker64IR.Eval kerIR ker) (hK : Mathri.Exp.EfKerGood ker) (name : String) :
    Expm1Spec64 (em64Fn kerIR (fun {_} => emEstNIR) (fun {_} => dkLoIR) name).run 0 := by
  rw [show (em64Fn kerIR (fun {_} => emEstNIR) (fun {_} => dkLoIR) name).run =
      em64F ker emEstN dkP from
    funext (em64Fn_run hk (fun x ρ => emEstNIR_eval _ x ρ)
      (fun x hx x2h ρ => dkLoIR_eval x hx x2h ρ) name)]
  exact em64FG_spec hK emEstN_good dkLo_good

end Mathri.Expm1
