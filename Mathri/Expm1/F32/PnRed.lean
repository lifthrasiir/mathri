/-
The reductions of the binary32 `expm1f` tiers, those of `expf` (`Mathri.Exp.epRed_spec`,
`epRedL_spec`, `epRedN_spec`): `t = 1.5·2^23 + n`, `n = t - 1.5·2^23`, and

    r = fma(n, LN2L, fma(n, -LN2H, x))     two terms of log 2, with FMA (`em1R2`)
    r = fma(n, -LN2H, x)                   one term, with FMA (`em1R1`)
    r = (x - n·L2H) - n·L2L                without FMA (`em1RN`, `t` from `x·IL2E + 1.5·2^23`)

`Em1Red T R Δ`: on `|x| < 87`, `|n| ≤ 126`, `r` within `Δ` of `x - n·log 2`, `|r| ≤ 0.3466`, and
`r = x` at `n = 0`, which keeps the relative accuracy of `e^x - 1` near `0`.
-/
module

public import Mathri.Exp.F32.P1.Red
public import Mathri.Exp.F32.PnRed
public import Mathri.Exp.F32.NoFma.PnRed
public import Mathri.IR

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F32 Mathri.Exp FloatLib.Floats

/-- What the fast path needs of a reduction: `t = T x`, `r = R (t - 1.5·2^23) x`. -/
def Em1Red (T : Binary32 → Binary32) (R : Binary32 → Binary32 → Binary32) (Δ : ℝ) : Prop :=
  ∀ x : Binary32, Fin32 x → |val x| < 87 → ∃ n : ℤ, |n| ≤ 126 ∧
    Fin32 (T x) ∧ val (T x) = 12582912 + n ∧
    Fin32 (R (T x - Mathri.Pi.c15) x) ∧
    |val (R (T x - Mathri.Pi.c15) x) - (val x - n * Real.log 2)| ≤ Δ ∧
    |val (R (T x - Mathri.Pi.c15) x)| ≤ 1733 / 5000 ∧
    (n = 0 → val (R (T x - Mathri.Pi.c15) x) = val x)

/-! ## The reductions -/

/-- `t` with FMA. -/
def em1TF (x : Binary32) : Binary32 := ExecFloat.Binary.fma x cIL2E Mathri.Pi.c15
/-- `t` without FMA. -/
def em1TN (x : Binary32) : Binary32 := x * cIL2E + Mathri.Pi.c15
/-- `r` with FMA and two terms of `log 2`. -/
def em1R2 (n x : Binary32) : Binary32 := ExecFloat.Binary.fma n cLN2L (ExecFloat.Binary.fma n cMLN2H x)
/-- `r` with FMA and one term. -/
def em1R1 (n x : Binary32) : Binary32 := ExecFloat.Binary.fma n cMLN2H x
/-- `r` without FMA. -/
def em1RN (n x : Binary32) : Binary32 := (x - n * cL2HN) - n * cL2LN

/-- `n = t - 1.5·2^23` is `n`, exactly. -/
private theorem nn_spec {t : Binary32} (ht : Fin32 t) {n : ℤ} (hn : |n| ≤ 126)
    (hv : val t = 12582912 + n) : Fin32 (t - Mathri.Pi.c15) ∧ val (t - Mathri.Pi.c15) = n := by
  obtain ⟨c15f, c15v⟩ := Mathri.Pi.c15_dec
  push_cast at c15v
  have hn' : |(n : ℝ)| ≤ 126 := by exact_mod_cast hn
  have hf : Fin32 (t - Mathri.Pi.c15) := sub_fin ht c15f (by
    rw [hv, c15v, show (12582912 : ℝ) + n - 12582912 = n by ring]
    exact hn'.trans (by norm_num))
  refine ⟨hf, ?_⟩
  have hg := onGrid_of_int n 0 (lt_of_le_of_lt hn (by norm_num)) (by norm_num)
  rw [zpow_zero, mul_one] at hg
  rw [sub_exact hf (by rw [hv, c15v, show (12582912 : ℝ) + n - 12582912 = n by ring]; exact hg),
    hv, c15v]
  ring

/-- `fma(0, c, x) = x`. -/
private theorem fma_zero_left {m c x : Binary32} (hm : Fin32 m) (hm0 : val m = 0) (hc : Fin32 c)
    (hx : Fin32 x) (h87 : |val x| < 87) :
    Fin32 (ExecFloat.Binary.fma m c x) ∧ val (ExecFloat.Binary.fma m c x) = val x := by
  have hf : Fin32 (ExecFloat.Binary.fma m c x) := fma_fin hm hc hx (by
    rw [hm0, zero_mul, zero_add]; exact h87.le.trans (by norm_num))
  refine ⟨hf, ?_⟩
  rw [fma_val hf, hm0, zero_mul, zero_add, roundAt_of_onGrid (onGrid_val hx)]

/-- `x - 0·c = x`. -/
private theorem sub_zero_mul {m c x : Binary32} (hm : Fin32 m) (hm0 : val m = 0) (hc : Fin32 c)
    (hx : Fin32 x) (h87 : |val x| < 87) :
    Fin32 (x - m * c) ∧ val (x - m * c) = val x := by
  have hpf : Fin32 (m * c) := mul_fin hm hc (by rw [hm0, zero_mul, abs_zero]; positivity)
  have hpv : val (m * c) = 0 := by
    rw [mul_val hpf, hm0, zero_mul]; exact roundAt_of_onGrid onGrid_zero
  have hf : Fin32 (x - m * c) := sub_fin hx hpf (by
    rw [hpv, sub_zero]; exact h87.le.trans (by norm_num))
  refine ⟨hf, ?_⟩
  rw [sub_val hf, hpv, sub_zero, roundAt_of_onGrid (onGrid_val hx)]

private theorem cMLN2H_fin : Fin32 cMLN2H := by
  have h := Mathri.F32.of_decodes (w := 0xbf317218) (q := -1453635 / 2097152) (by decide +kernel)
  exact h.1

private theorem cLN2L_fin : Fin32 cLN2L := by
  have h := Mathri.F32.of_decodes (w := 0x3102e308) (q := 1072225 / 562949953421312)
    (by decide +kernel)
  exact h.1

private theorem cL2HN_fin : Fin32 cL2HN := by
  have h := Mathri.F32.of_decodes (w := 0x3f317200) (q := 22713 / 32768) (by decide +kernel)
  exact h.1

private theorem cL2LN_fin : Fin32 cL2LN := by
  have h := Mathri.F32.of_decodes (w := 0x35bfbe8e) (q := 6283079 / 4398046511104)
    (by decide +kernel)
  exact h.1

/-- Two terms of `log 2` with FMA: within `0.3466·2^-24`. -/
theorem em1Red2 : Em1Red em1TF em1R2 (1733 / 5000 / 2 ^ 24) := by
  intro x hx h
  obtain ⟨n, hn, htf, htv, hrf, hrd, hrb, -⟩ := epRed_spec hx h
  refine ⟨n, hn, htf, htv, hrf, hrd, hrb, fun h0 => ?_⟩
  obtain ⟨hnf, hnv⟩ := nn_spec htf hn htv
  rw [h0, Int.cast_zero] at hnv
  obtain ⟨h1f, h1v⟩ := fma_zero_left (c := cMLN2H) hnf hnv cMLN2H_fin hx h
  exact (fma_zero_left hnf hnv cLN2L_fin h1f (by rw [h1v]; exact h)).2.trans h1v

/-- One term of `log 2` with FMA: within `1/4100000`. -/
theorem em1Red1 : Em1Red em1TF em1R1 (1 / 4100000) := by
  intro x hx h
  obtain ⟨n, hn, htf, htv, hrf, hrd, hrb, -⟩ := epRedL_spec hx h
  refine ⟨n, hn, htf, htv, hrf, hrd, hrb, fun h0 => ?_⟩
  obtain ⟨hnf, hnv⟩ := nn_spec htf hn htv
  rw [h0, Int.cast_zero] at hnv
  exact (fma_zero_left hnf hnv cMLN2H_fin hx h).2

/-- Without FMA: within `2^-25`. -/
theorem em1RedN : Em1Red em1TN em1RN (1 / 2 ^ 25) := by
  intro x hx h
  obtain ⟨n, hn, htf, htv, hrf, hrd, hrb, -⟩ := epRedN_spec hx h
  refine ⟨n, hn, htf, htv, hrf, hrd, hrb, fun h0 => ?_⟩
  obtain ⟨hnf, hnv⟩ := nn_spec htf hn htv
  rw [h0, Int.cast_zero] at hnv
  obtain ⟨h1f, h1v⟩ := sub_zero_mul (c := cL2HN) hnf hnv cL2HN_fin hx h
  exact (sub_zero_mul hnf hnv cL2LN_fin h1f (by rw [h1v]; exact h)).2.trans h1v

/-! ## As MathriIR -/

/-- `t` on `x`, with FMA. -/
def em1TFIR : Exp [.f32] .f32 := .fma (v# 0) (.f32 0x3fb8aa3b) (.f32 0x4b400000)
/-- `t` on `x`, without FMA. -/
def em1TNIR : Exp [.f32] .f32 := .add (.mul (v# 0) (.f32 0x3fb8aa3b)) (.f32 0x4b400000)
/-- `r` in the context `[n, t, x]`, two terms. -/
def em1R2IR : Exp [.f32, .f32, .f32] .f32 :=
  .fma (v# 0) (.f32 0x3102e308) (.fma (v# 0) (.f32 0xbf317218) (v# 2))
/-- `r` in the context `[n, t, x]`, one term. -/
def em1R1IR : Exp [.f32, .f32, .f32] .f32 := .fma (v# 0) (.f32 0xbf317218) (v# 2)
/-- `r` in the context `[n, t, x]`, without FMA. -/
def em1RNIR : Exp [.f32, .f32, .f32] .f32 :=
  .sub (.sub (v# 2) (.mul (v# 0) (.f32 0x3f317200))) (.mul (v# 0) (.f32 0x35bfbe8e))

theorem em1TFIR_eval (x : Binary32) :
    em1TFIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = em1TF x := rfl
theorem em1TNIR_eval (x : Binary32) :
    em1TNIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = em1TN x := rfl
theorem em1R2IR_eval (n t x : Binary32) :
    em1R2IR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons t (.cons x .nil))) =
      em1R2 n x := rfl
theorem em1R1IR_eval (n t x : Binary32) :
    em1R1IR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons t (.cons x .nil))) =
      em1R1 n x := rfl
theorem em1RNIR_eval (n t x : Binary32) :
    em1RNIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons t (.cons x .nil))) =
      em1RN n x := rfl

end Mathri.Expm1
