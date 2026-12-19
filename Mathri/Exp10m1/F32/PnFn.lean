/-
The binary32 `exp10m1f` tiers in binary32 arithmetic (`p4`, `p14`) as MathriIR programs, and their
promise: the fast path of the `expm1f` tiers (`Mathri.Expm1.em1pFastIR`) with a reduction of base
`10` (`Mathri.Exp10m1.E10m1Red`) and the kernel `Mathri.Exp2m1.e2m1K` on `log 10`
(`Mathri.Exp10m1.e10m1K_rel`). With `ax = bits(x) & 0x7fffffff`:

    if ax - 1 < 0x4215ffff (unsigned)       -- 0 < |x| < 37.5: not ±0, NaN or ±∞
      t = T(x)                              -- 1.5·2^23 + n, n = round(x·log2 10), |n| ≤ 125
      n = t - 1.5·2^23
      r = R(n, x)                           -- x - n·log10 2, exactly x at n = 0
      q = K(r)                              -- ≈ 10^r - 1
      s = ofBits((bits(t) + 127 - 0x4b400000) << 23)     -- 2^n
      fma(q, s, s - 1)                      -- with FMA; q·s + (s - 1) without
    else
      the program `slow` (`mathri_exp10m1f_p0`) on the same `x`

`10^x - 1 = 2^n·e^ρ - 1` with `ρ = (x - n·log10 2)·log 10`, `|ρ| ≤ 0.347`, so the finish of
`expm1f` (`Mathri.Expm1.em1FinF`, `em1FinN`) applies; the reduction's error `Δ` moves `ρ` by
`2.31·Δ`. `e10m1pF_spec`: within `2^N` ulp for a kernel within `εq·|10^r - 1| + 9η` of `10^r - 1`
when `εq·2^24 + 9/2 ≤ 2^N` (at `n = 0`, where the result is `q`) and
`Kfin εq ((1 + εq)·(D + D²) + 13η) + 2^-100 ≤ 2^(N-24)`, `D = 2.31·Δ` (at `n ≠ 0`, where
`|10^x - 1| ≥ 0.29`).
-/
module

public import Mathri.Expm1.F32.PnFn
public import Mathri.Exp10m1.F32.PnKer
public import Mathri.Exp10m1.F32.PnRed
public import Mathri.Exp10m1.Spec
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.Exp10m1.Real
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F32 Mathri.Expm1 Mathri.Exp2m1 Mathri.Exp10 FloatLib.Floats

/-! ## The Lean model -/

/-- The test: `0 < |x| < 37.5`, on the word. -/
def e10m1pCond (x : Binary32) : Prop :=
  ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 1#32).toNat <
    (0x4215ffff#32).toNat

instance (x : Binary32) : Decidable (e10m1pCond x) := by unfold e10m1pCond; infer_instance

/-- The whole function. -/
def e10m1pF (fma : Bool) (T : Binary32 → Binary32) (R : Binary32 → Binary32 → Binary32)
    (K : Binary32 → Binary32) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if e10m1pCond x then em1pFast fma T R K x else slow x

/-! ## The program -/

/-- The whole program, with the program `slow` outside `0 < |x| < 37.5`. -/
def e10m1pIR (fma : Bool) (tIR : Exp [.f32] .f32) (rIR : Exp [.f32, .f32, .f32] .f32)
    (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (slow : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 1#32))
      (.word 0x4215ffff#32))
    (em1pFastIR fma tIR rIR ker) slow

/-- The function an instance names. -/
def e10m1pFn (fma : Bool) (tIR : Exp [.f32] .f32) (rIR : Exp [.f32, .f32, .f32] .f32)
    (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, e10m1pIR fma tIR rIR ker slow⟩

theorem e10m1pFn_run {fma : Bool} {tIR : Exp [.f32] .f32} {rIR : Exp [.f32, .f32, .f32] .f32}
    {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {slow : Exp [.f32] .f32}
    {T : Binary32 → Binary32} {R : Binary32 → Binary32 → Binary32} {K : Binary32 → Binary32}
    (hT : ∀ x, tIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = T x)
    (hR : ∀ n t x, rIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons n (.cons t (.cons x .nil))) = R n x)
    (hker : ∀ {Δ : List Ty} (r : Binary32) (ρ : Env Δ),
      (ker (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = K r)
    (name : String) (x : Binary32) :
    (e10m1pFn fma tIR rIR ker slow name).run x =
      e10m1pF fma T R K (fun x => slow.eval (.cons x .nil)) x := by
  unfold e10m1pFn Fn1.run Exp.eval e10m1pIR e10m1pF em1pFastIR em1pFast e10m1pCond
  cases fma <;> simp only [Exp.evalP, Env.get, hT, hR, hker, decide_eq_true_eq] <;> rfl

/-- `fma(r·r, P(r), r·C1)` on the words. -/
def e10m1KIR (c1 c : Nat) (cs : List Nat) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  .fma (.mul (v# 0) (v# 0)) (Mathri.Exp2.hornerKIR cs (.f32 c)) (.mul (v# 0) (.f32 c1))

/-- `r·r·P(r) + r·C1` on the words, without FMA. -/
def e10m1KNIR (c1 c : Nat) (cs : List Nat) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  .add (.mul (.mul (v# 0) (v# 0)) (Mathri.Exp2.hornerNKIR cs (.f32 c))) (.mul (v# 0) (.f32 c1))

theorem e10m1KIR_eval (c1 c : Nat) (cs : List Nat) {Γ : List Ty} (r : Binary32) (ρ : Env Γ) :
    (e10m1KIR c1 c cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) =
      e2m1K (ExecFloat.Binary.ofNatBits c1) (ExecFloat.Binary.ofNatBits c)
        (cs.map fun w => ExecFloat.Binary.ofNatBits w) r := by
  simp only [e10m1KIR, Exp.evalP, Env.get, Mathri.Exp2.hornerKIR_eval, e2m1K]

theorem e10m1KNIR_eval (c1 c : Nat) (cs : List Nat) {Γ : List Ty} (r : Binary32) (ρ : Env Γ) :
    (e10m1KNIR c1 c cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) =
      e2m1KN (ExecFloat.Binary.ofNatBits c1) (ExecFloat.Binary.ofNatBits c)
        (cs.map fun w => ExecFloat.Binary.ofNatBits w) r := by
  simp only [e10m1KNIR, Exp.evalP, Env.get, Mathri.Exp2.hornerNKIR_eval, e2m1KN]

/-! ## The test on the word -/

private theorem mask_and (b : ℕ) :
    (BitVec.ofNat 32 b &&& 0x7fffffff#32).toNat = b % 2 ^ 31 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  show b % 2 ^ 32 &&& 2147483647 = b % 2 ^ 31
  rw [show (2147483647 : ℕ) = 2 ^ 31 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod_of_dvd b (by norm_num)

/-- The test holds exactly on `0 < ax < 0x42160000`. -/
theorem e10m1pCond_iff (x : Binary32) :
    e10m1pCond x ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42160000 := by
  unfold e10m1pCond
  have h := mask_and (ExecFloat.Binary.toNatBits x)
  generalize BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = a at h
  have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  rw [BitVec.toNat_sub, h]
  simp only [BitVec.toNat_ofNat]
  constructor
  · intro hc
    rcases Nat.eq_zero_or_pos (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h0 | h0
    · rw [h0] at hc; norm_num at hc
    · refine ⟨by omega, ?_⟩
      have : (2 ^ 32 - 1 % 2 ^ 32 + ExecFloat.Binary.toNatBits x % 2 ^ 31) % 2 ^ 32 =
          ExecFloat.Binary.toNatBits x % 2 ^ 31 - 1 := by omega
      rw [this] at hc; norm_num at hc; omega
  · rintro ⟨h0, h1⟩
    have : (2 ^ 32 - 1 % 2 ^ 32 + ExecFloat.Binary.toNatBits x % 2 ^ 31) % 2 ^ 32 =
        ExecFloat.Binary.toNatBits x % 2 ^ 31 - 1 := by omega
    rw [this]; norm_num; omega

/-- Under the test, `x` is finite, nonzero, and below `37.5` in magnitude. -/
theorem e10m1p_cond {x : Binary32} (h : e10m1pCond x) :
    Fin32 x ∧ |val x| < 75 / 2 ∧ val x ≠ 0 := by
  obtain ⟨h0, h1⟩ := (e10m1pCond_iff x).1 h
  have hw := bits32_lt x
  have hfin : Fin32 x := (fin_iff_word x).2 (by omega)
  refine ⟨hfin, ((word_cmp32 hfin (by norm_num)).1 h1).trans_eq ?_,
    val_ne_zero_of_word hfin h0⟩
  norm_num [wordAbs32]

/-! ## The promise -/

private theorem ulp_ge_min (v : ℝ) : 2 * η ≤ ulp v := by
  obtain ⟨c, hc, he, -⟩ := ulp_spec v
  have : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
  rw [he, η_eq]; norm_num at this ⊢; linarith only [this]

/-- `10^x - 1 < 2^128` on `|x| < 37.5`. -/
private theorem e10m1_lt {X : ℝ} (h : |X| < 75 / 2) : e10m1 X < 2 ^ 128 := by
  unfold e10m1
  have h1 : (10 : ℝ) ^ X < (10 : ℝ) ^ (38 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [(abs_lt.1 h).2])
  have h2 : (10 : ℝ) ^ (38 : ℝ) = 10 ^ (38 : ℕ) := by exact_mod_cast Real.rpow_natCast 10 38
  rw [h2] at h1
  have : (10 : ℝ) ^ (38 : ℕ) < 2 ^ 128 := by norm_num
  linarith only [h1, this]

/-- `|ρ| ≤ 0.347` for `ρ = R·log 10` with `|R| ≤ 0.15052 + 2^-16`. -/
private theorem rho_le {R : ℝ} (h : |R| ≤ 3763 / 25000 + 1 / 2 ^ 16) :
    |R * Real.log 10| ≤ 347 / 1000 := by
  have hL0 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hL1 : Real.log 10 < 2302586 / 1000000 := ln10_lt
  rw [abs_mul, abs_of_pos hL0]
  calc |R| * Real.log 10 ≤ (3763 / 25000 + 1 / 2 ^ 16) * (2302586 / 1000000) :=
        mul_le_mul h hL1.le hL0.le (by norm_num)
    _ ≤ 347 / 1000 := by norm_num

/-- **The fast path** on `0 < |x| < 37.5`: within `2^N` ulp. -/
private theorem e10m1p_fast {fma : Bool} {T : Binary32 → Binary32}
    {R : Binary32 → Binary32 → Binary32} {K : Binary32 → Binary32} {Δ εq : ℝ} {N : ℤ}
    (hred : E10m1Red T R Δ)
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 3763 / 25000 →
      Fin32 (K r) ∧ |val (K r) - ((10 : ℝ) ^ val r - 1)| ≤ εq * |(10 : ℝ) ^ val r - 1| + 9 * η)
    (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 2 ^ 16) (hεq : 0 ≤ εq) (hεq1 : εq ≤ 1 / 32)
    (hN0 : εq * 2 ^ 24 + 9 / 2 ≤ (2 : ℝ) ^ N)
    (hN1 : Kfin εq ((1 + εq) * (231 / 100 * Δ + (231 / 100 * Δ) ^ 2) + 13 * η) + 1 / 2 ^ 100 ≤
      (2 : ℝ) ^ N * 2 ^ (-24 : ℤ))
    {x : Binary32} (hx : Fin32 x) (h : |val x| < 75 / 2) :
    Fin32 (em1pFast fma T R K x) ∧
      |val (em1pFast fma T R K x) - e10m1 (val x)| ≤ 2 ^ N * ulp (e10m1 (val x)) := by
  unfold e10m1
  obtain ⟨n, hn, htf, htv, hrf, hrd, hrb, hn0⟩ := hred x hx h
  have hn126 : |n| ≤ 126 := hn.trans (by norm_num)
  obtain ⟨hsf, hsv⟩ := Mathri.Exp2.e2pScale_spec htf htv hn126
  set r := R (T x - Mathri.Pi.c15) x with hrdef
  obtain ⟨hqf, hq⟩ := hK r hrf hrb
  set q := K r with hqdef
  have hη : (0 : ℝ) ≤ η := by positivity
  have hL0 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hL1 : Real.log 10 < 2302586 / 1000000 := ln10_lt
  have hfast : em1pFast fma T R K x = if fma then
      ExecFloat.Binary.fma q (Mathri.Exp2.e2pScale (T x)) (Mathri.Exp2.e2pScale (T x) - one32)
      else q * Mathri.Exp2.e2pScale (T x) + (Mathri.Exp2.e2pScale (T x) - one32) := rfl
  rw [hfast]
  set s := Mathri.Exp2.e2pScale (T x)
  rw [rpow10_eq] at hq
  have hsr : |val r * Real.log 10| ≤ 347 / 1000 :=
    rho_le (hrb.trans (by norm_num))
  by_cases h0 : n = 0
  · -- `n = 0`: the result is `q`, `r = x`
    have hrx := hn0 h0
    rw [h0, zpow_zero] at hsv
    obtain ⟨hE1, hE2⟩ := exp_rng hsr
    have hq1 : |val q| ≤ 1 := by
      have h1 : |Real.exp (val r * Real.log 10) - 1| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith only [hE1, hE2]
      have := abs_sub_abs_le_abs_sub (val q) (Real.exp (val r * Real.log 10) - 1)
      have h2 := mul_le_mul hεq1 h1 (abs_nonneg _) (by norm_num)
      have : η ≤ 1 / 1000 := by rw [η_eq]; norm_num
      lin
    have hy : Fin32 (if fma then ExecFloat.Binary.fma q s (s - one32) else q * s + (s - one32)) ∧
        val (if fma then ExecFloat.Binary.fma q s (s - one32) else q * s + (s - one32)) =
          val q := by
      cases fma
      · exact em1Fin0N hsf hsv hqf hq1
      · exact em1Fin0F hsf hsv hqf hq1
    refine ⟨hy.1, ?_⟩
    rw [hy.2, ← hrx, rpow10_eq]
    have hu1 := ulp_ge (Real.exp (val r * Real.log 10) - 1)
    have hu2 := ulp_ge_min (Real.exp (val r * Real.log 10) - 1)
    generalize ulp (Real.exp (val r * Real.log 10) - 1) = U at hu1 hu2 ⊢
    generalize |Real.exp (val r * Real.log 10) - 1| = A at hq hu1
    have e1 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
    rw [e1] at hu1
    have h3 : εq * A ≤ εq * 2 ^ 24 * U := by
      have := mul_le_mul_of_nonneg_left hu1 hεq
      have e3 : εq * (1 / 2 ^ 24 * A) = εq * A / 2 ^ 24 := by ring
      rw [e3, div_le_iff₀ (by norm_num)] at this; linarith only [this]
    have hU0 : 0 ≤ U := le_trans (by positivity) hu2
    have h4 : 9 * η ≤ 9 / 2 * U := by lin
    have h5 : (εq * 2 ^ 24 + 9 / 2) * U ≤ 2 ^ N * U := mul_le_mul_of_nonneg_right hN0 hU0
    lin
  · -- `n ≠ 0`
    set L := Real.log 2 / Real.log 10 with hLd
    set ρ := (val x - n * L) * Real.log 10 with hρd
    set D := 231 / 100 * Δ with hDd
    have hD0 : 0 ≤ D := by positivity
    have hD1 : D ≤ 1 / 2 ^ 14 := by
      rw [hDd]; have := mul_le_mul_of_nonneg_left hΔ1 (by norm_num : (0 : ℝ) ≤ 231 / 100)
      linarith only [this]
    have hρr : |val r * Real.log 10 - ρ| ≤ D := by
      rw [hρd, ← sub_mul, abs_mul, abs_of_pos hL0]
      calc |val r - (val x - n * L)| * Real.log 10 ≤ Δ * (231 / 100) :=
            mul_le_mul hrd (by linarith only [hL1]) hL0.le hΔ
        _ = D := by rw [hDd]; ring
    have hρ : |ρ| ≤ 347 / 1000 := by
      rw [hρd]
      refine rho_le ?_
      have := abs_sub_abs_le_abs_sub (val x - n * L) (val r)
      rw [abs_sub_comm] at hrd
      linarith only [this, hrd, hrb, hΔ1]
    obtain ⟨hE1, hE2⟩ := exp_rng hρ
    -- `q` against `e^ρ - 1`
    have hd : |Real.exp (val r * Real.log 10) - Real.exp ρ| ≤ Real.exp ρ * (D + D ^ 2) := by
      have h1 : Real.exp (val r * Real.log 10) - Real.exp ρ =
          Real.exp ρ * (Real.exp (val r * Real.log 10 - ρ) - 1) := by
        rw [mul_sub, ← Real.exp_add]; ring_nf
      rw [h1, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      set d := val r * Real.log 10 - ρ
      have hd1 : |d| ≤ 1 := hρr.trans (hD1.trans (by norm_num))
      have h2 := Real.abs_exp_sub_one_sub_id_le hd1
      have h3 : d ^ 2 ≤ D ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρr 2
      have h4 := abs_sub_abs_le_abs_sub (Real.exp d - 1) d
      linarith only [h2, h3, h4, hρr]
    set εa := (1 + εq) * (D + D ^ 2) + 13 * η with hεad
    have hqρ : |val q - (Real.exp ρ - 1)| ≤ εq * |Real.exp ρ - 1| + εa * Real.exp ρ := by
      have h1 : |Real.exp (val r * Real.log 10) - 1| ≤ |Real.exp ρ - 1| + Real.exp ρ * (D + D ^ 2) := by
        have := abs_sub_le (Real.exp (val r * Real.log 10) - 1) (Real.exp ρ - 1) 0
        rw [show Real.exp (val r * Real.log 10) - 1 - (Real.exp ρ - 1) =
          Real.exp (val r * Real.log 10) - Real.exp ρ by ring, sub_zero, sub_zero] at this
        linarith only [this, hd]
      have h2 : |val q - (Real.exp ρ - 1)| ≤
          |val q - (Real.exp (val r * Real.log 10) - 1)| +
            |Real.exp (val r * Real.log 10) - Real.exp ρ| := by
        have := abs_sub_le (val q) (Real.exp (val r * Real.log 10) - 1) (Real.exp ρ - 1)
        rwa [show Real.exp (val r * Real.log 10) - 1 - (Real.exp ρ - 1) =
          Real.exp (val r * Real.log 10) - Real.exp ρ by ring] at this
      have h3 := mul_le_mul_of_nonneg_left h1 hεq
      have h4 : 9 * η ≤ 13 * η * Real.exp ρ := by nlinarith only [hη, hE1]
      rw [hεad]
      have e : ((1 + εq) * (D + D ^ 2) + 13 * η) * Real.exp ρ =
          εq * (Real.exp ρ * (D + D ^ 2)) + Real.exp ρ * (D + D ^ 2) + 13 * η * Real.exp ρ := by
        ring
      rw [e]; linarith only [h2, h3, h4, hq, hd]
    have hεa : 0 ≤ εa := by positivity
    have hεa1 : εa ≤ 1 / 16 := by
      have : η ≤ 1 / 10 ^ 40 := by rw [η_eq]; norm_num
      have h1 : (1 + εq) * (D + D ^ 2) ≤ (1 + 1 / 32) * (1 / 2 ^ 14 + (1 / 2 ^ 14) ^ 2) :=
        mul_le_mul (by linarith only [hεq1])
          (add_le_add hD1 (pow_le_pow_left₀ hD0 hD1 2)) (by positivity) (by norm_num)
      rw [hεad]; norm_num at h1 ⊢; linarith only [h1, this]
    have hy : Fin32 (if fma then ExecFloat.Binary.fma q s (s - one32) else q * s + (s - one32)) ∧
        |val (if fma then ExecFloat.Binary.fma q s (s - one32) else q * s + (s - one32)) -
          (2 ^ n * Real.exp ρ - 1)| ≤ Kfin εq εa * |2 ^ n * Real.exp ρ - 1| + 5 * η := by
      cases fma
      · exact em1FinN h0 hn126 hsf hsv hqf hρ hεq (hεq1.trans (by norm_num)) hεa hεa1 hqρ
      · exact em1FinF h0 hn126 hsf hsv hqf hρ hεq (hεq1.trans (by norm_num)) hεa hεa1 hqρ
    refine ⟨hy.1, ?_⟩
    have hx2 : (10 : ℝ) ^ val x = 2 ^ n * Real.exp ρ := by
      rw [exp10_shift (val x) n, rpow10_eq]
    rw [hx2]
    obtain ⟨-, -, -, he29⟩ := em1_growth h0 hρ
    have hul := ulp_ge (2 ^ n * Real.exp ρ - 1)
    generalize |(2 : ℝ) ^ n * Real.exp ρ - 1| = A at he29 hul hy
    generalize ulp ((2 : ℝ) ^ n * Real.exp ρ - 1) = U at hul ⊢
    have h5 : 5 * η ≤ 1 / 2 ^ 100 * A := by
      have : 5 * η ≤ 1 / 2 ^ 100 * (29 / 100) := by rw [η_eq]; norm_num
      have h' : 1 / 2 ^ 100 * (29 / 100) ≤ 1 / 2 ^ 100 * A :=
        mul_le_mul_of_nonneg_left he29 (by norm_num)
      linarith only [this, h']
    have h6 : (Kfin εq εa + 1 / 2 ^ 100) * A ≤ 2 ^ N * 2 ^ (-24 : ℤ) * A :=
      mul_le_mul_of_nonneg_right hN1 (by linarith only [he29])
    have h7 : 2 ^ N * 2 ^ (-24 : ℤ) * A ≤ 2 ^ N * U := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hul (by positivity)
    have hK' : (Kfin εq εa + 1 / 2 ^ 100) * A = Kfin εq εa * A + 1 / 2 ^ 100 * A := by ring
    refine hy.2.trans ?_
    generalize (2 : ℝ) ^ N * 2 ^ (-24 : ℤ) * A = P at h6 h7
    generalize Kfin εq εa = Kf at h6 hK' ⊢
    generalize (2 : ℝ) ^ N * U = W at h7 ⊢
    generalize 1 / (2 : ℝ) ^ 100 * A = B at h5 hK'
    linarith only [h5, h6, h7, hK']

/-- **Within `2^N` ulp**, with no axiom. -/
theorem e10m1pF_spec {fma : Bool} {T : Binary32 → Binary32} {R : Binary32 → Binary32 → Binary32}
    {K : Binary32 → Binary32} {slow : Binary32 → Binary32} {Δ εq : ℝ} {N : ℤ}
    (hslow : Exp10m1Spec32 slow 0) (hred : E10m1Red T R Δ)
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 3763 / 25000 →
      Fin32 (K r) ∧ |val (K r) - ((10 : ℝ) ^ val r - 1)| ≤ εq * |(10 : ℝ) ^ val r - 1| + 9 * η)
    (hN : 0 ≤ N) (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 2 ^ 16) (hεq : 0 ≤ εq) (hεq1 : εq ≤ 1 / 32)
    (hN0 : εq * 2 ^ 24 + 9 / 2 ≤ 2 ^ N)
    (hN1 : Kfin εq ((1 + εq) * (231 / 100 * Δ + (231 / 100 * Δ) ^ 2) + 13 * η) + 1 / 2 ^ 100 ≤
      2 ^ N * 2 ^ (-24 : ℤ)) :
    Exp10m1Spec32 (e10m1pF fma T R K slow) N := by
  obtain ⟨hp0, hhi, hnan, hinf, hninf, hz⟩ := hslow
  have hslowE : ∀ x : Binary32, ¬ e10m1pCond x → e10m1pF fma T R K slow x = slow x := by
    intro x hx; unfold e10m1pF; simp only [hx, ite_false]
  have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_zpow₀ (by norm_num) hN
  refine ⟨fun x hx hmax => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · by_cases hc : e10m1pCond x
    · obtain ⟨hxf, h37, -⟩ := e10m1p_cond hc
      have hE : e10m1pF fma T R K slow x = em1pFast fma T R K x := by
        unfold e10m1pF; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]
      rw [hE]
      exact e10m1p_fast hred hK hΔ hΔ1 hεq hεq1 hN0 hN1 hxf h37
    · rw [hslowE x hc]
      obtain ⟨hf, hb⟩ := hp0 x hx hmax
      refine ⟨hf, hb.trans ?_⟩
      rw [zpow_zero, one_mul]
      exact le_mul_of_one_le_left (le_trans (by positivity) (ulp_ge_min _)) h2N
  · rw [hslowE x (fun hc => by
      have := e10m1_lt (e10m1p_cond hc).2.1
      linarith)]
    exact hhi x hx h
  · rw [hslowE x (fun hc => nan_not_fin hx (e10m1p_cond hc).1)]
    exact hnan x hx
  · rw [hslowE inf32 (fun hc => absurd (e10m1p_cond hc).1 (by decide))]; exact hinf
  · rw [hslowE ninf32 (fun hc => absurd (e10m1p_cond hc).1 (by decide))]; exact hninf
  · rw [hslowE x (fun hc => (e10m1p_cond hc).2.2 h0)]; exact hz x hx h0

/-- **The promise of an instance**: `e10m1pF_spec` on the program. -/
theorem e10m1pFn_spec {fma : Bool} {tIR : Exp [.f32] .f32} {rIR : Exp [.f32, .f32, .f32] .f32}
    {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {slow : Exp [.f32] .f32}
    {T : Binary32 → Binary32} {R : Binary32 → Binary32 → Binary32} {K : Binary32 → Binary32}
    (hT : ∀ x, tIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = T x)
    (hR : ∀ n t x, rIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons n (.cons t (.cons x .nil))) = R n x)
    (hker : ∀ {Δ : List Ty} (r : Binary32) (ρ : Env Δ),
      (ker (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = K r)
    (name : String) {Δ εq : ℝ} {N : ℤ}
    (hslow : Exp10m1Spec32 (fun x => slow.eval (.cons x .nil)) 0) (hred : E10m1Red T R Δ)
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 3763 / 25000 →
      Fin32 (K r) ∧ |val (K r) - ((10 : ℝ) ^ val r - 1)| ≤ εq * |(10 : ℝ) ^ val r - 1| + 9 * η)
    (hN : 0 ≤ N) (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 2 ^ 16) (hεq : 0 ≤ εq) (hεq1 : εq ≤ 1 / 32)
    (hN0 : εq * 2 ^ 24 + 9 / 2 ≤ 2 ^ N)
    (hN1 : Kfin εq ((1 + εq) * (231 / 100 * Δ + (231 / 100 * Δ) ^ 2) + 13 * η) + 1 / 2 ^ 100 ≤
      2 ^ N * 2 ^ (-24 : ℤ)) :
    Exp10m1Spec32 (e10m1pFn fma tIR rIR ker slow name).run N := by
  rw [show (e10m1pFn fma tIR rIR ker slow name).run = _ from
    funext (e10m1pFn_run hT hR hker name)]
  exact e10m1pF_spec hslow hred hK hN hΔ hΔ1 hεq hεq1 hN0 hN1

end Mathri.Exp10m1
