/-
The binary32 `expm1f` tiers in binary32 arithmetic (`p3`, `p14`) as MathriIR programs, and their
promise. With `ax = bits(x) & 0x7fffffff`:

    if ax - 1 < 0x42adffff (unsigned)       -- 0 < |x| < 87: not ±0, NaN or ±∞
      t = T(x)                              -- 1.5·2^23 + n
      n = t - 1.5·2^23
      r = R(n, x)                           -- x - n·log 2, exactly x at n = 0
      q = K(r)                              -- ≈ e^r - 1
      s = ofBits((bits(t) + 127 - 0x4b400000) << 23)     -- 2^n
      fma(q, s, s - 1)                      -- with FMA; q·s + (s - 1) without
    else
      the program `slow` (`mathri_expm1f_p0`) on the same `x`

The reduction (`Mathri.Expm1.Em1Red`), the kernel (`Mathri.Expm1.em1K`, `em1KN`) and the finish
(`Mathri.Expm1.em1FinF`, `em1FinN`) are parameters; `em1pFn_spec`: within `2^N` ulp for a kernel
within `εq·|e^r - 1| + 8η` of `e^r - 1` and a reduction within `Δ`, when
`εq·2^24 + 4 ≤ 2^N` (at `n = 0`, where the result is `q`) and
`Kfin εq ((1 + εq)·(Δ + Δ²) + 12η) + 2^-100 ≤ 2^(N-24)` (at `n ≠ 0`, where `|e^x - 1| ≥ 0.29`).
-/
module

public import Mathri.Expm1.F32.PnFin
public import Mathri.Expm1.F32.PnKer
public import Mathri.Expm1.F32.PnRed
public import Mathri.Exp2.F32.PnFn
public import Mathri.Expm1.Spec
public import Mathri.Exp2.F32.P1.Red
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F32.EFT
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F32 FloatLib.Floats

/-! ## The Lean model -/

/-- The test: `0 < |x| < 87`, on the word. -/
def em1pCond (x : Binary32) : Prop :=
  ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 1#32).toNat <
    (0x42adffff#32).toNat

instance (x : Binary32) : Decidable (em1pCond x) := by unfold em1pCond; infer_instance

/-- The fast path: the reduction `T`, `R`, the kernel `K`, the finish with FMA or without. -/
def em1pFast (fma : Bool) (T : Binary32 → Binary32) (R : Binary32 → Binary32 → Binary32)
    (K : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  let t := T x
  let q := K (R (t - Mathri.Pi.c15) x)
  let s := Mathri.Exp2.e2pScale t
  if fma then ExecFloat.Binary.fma q s (s - one32) else q * s + (s - one32)

/-- The whole function. -/
def em1pF (fma : Bool) (T : Binary32 → Binary32) (R : Binary32 → Binary32 → Binary32)
    (K : Binary32 → Binary32) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if em1pCond x then em1pFast fma T R K x else slow x

/-! ## The program -/

/-- The fast path on `x`: `tIR` on `[x]`, `rIR` on `[n, t, x]`, the kernel on `[r, …]`. -/
def em1pFastIR (fma : Bool) (tIR : Exp [.f32] .f32) (rIR : Exp [.f32, .f32, .f32] .f32)
    (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) : Exp [.f32] .f32 :=
  -- t: [t, x]
  .note (.rem "e^x - 1 = 2^n * e^r - 1 for 0 < |x| < 87. t = 1.5*2^23 + n") <|
  .let_ "t" tIR
  -- n: [n, t, x]
  (.let_ "n" (.sub (v# 0) (.f32 0x4b400000))
  -- r: [r, n, t, x]
  (.note (.rem "r ~ x - n*log 2 (exactly x for n = 0)") <|
    .let_ "r" rIR
  -- q: [q, r, n, t, x]
  (.note (.rem "q ~ e^r - 1") <|
    .let_ "q" ker
  -- s: [s, q, r, n, t, x]
  (.note (.rem "s = 2^n, from the bits of t; the result is q*s + (s - 1)") <|
    .let_ "s" (.ofBits (.shl (.iadd (.bits (v# 3)) (.word Mathri.Exp2.wK)) 23))
    (if fma then .fma (v# 1) (v# 0) (.sub (v# 0) (.f32 0x3f800000))
     else .add (.mul (v# 1) (v# 0)) (.sub (v# 0) (.f32 0x3f800000)))))))

/-- The whole program, with the program `slow` outside `0 < |x| < 87`. -/
def em1pIR (fma : Bool) (tIR : Exp [.f32] .f32) (rIR : Exp [.f32, .f32, .f32] .f32)
    (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (slow : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "0 < |x| < 87 (one unsigned test); 0, NaN, infinity and large x take the slow") <|
  .note (.rem "program") <|
  .ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 1#32))
      (.word 0x42adffff#32))
    (em1pFastIR fma tIR rIR ker) slow

/-- The function an instance names. -/
def em1pFn (fma : Bool) (tIR : Exp [.f32] .f32) (rIR : Exp [.f32, .f32, .f32] .f32)
    (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, em1pIR fma tIR rIR ker slow⟩

theorem em1pFn_run {fma : Bool} {tIR : Exp [.f32] .f32} {rIR : Exp [.f32, .f32, .f32] .f32}
    {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {slow : Exp [.f32] .f32}
    {T : Binary32 → Binary32} {R : Binary32 → Binary32 → Binary32} {K : Binary32 → Binary32}
    (hT : ∀ x, tIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = T x)
    (hR : ∀ n t x, rIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons n (.cons t (.cons x .nil))) = R n x)
    (hker : ∀ {Δ : List Ty} (r : Binary32) (ρ : Env Δ),
      (ker (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = K r)
    (name : String) (x : Binary32) :
    (em1pFn fma tIR rIR ker slow name).run x =
      em1pF fma T R K (fun x => slow.eval (.cons x .nil)) x := by
  unfold em1pFn Fn1.run Exp.eval em1pIR em1pF em1pFastIR em1pFast em1pCond
  cases fma <;> simp only [Exp.evalP, Env.get, hT, hR, hker, decide_eq_true_eq] <;> rfl

/-! ## The kernels as MathriIR -/

/-- `fma(r·r, P(r), r)`, `P` by Horner's scheme with FMA on the words `c :: cs`. -/
def em1KIR (c : Nat) (cs : List Nat) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  .note (.rem "e^r - 1 ~ r^2*P(r) + r, P by Horner with FMA") <|
  .fma (.mul (v# 0) (v# 0)) (Mathri.Exp2.hornerKIR cs (.f32 c)) (v# 0)

/-- `r·r·P(r) + r`, `P` by Horner's scheme without FMA. -/
def em1KNIR (c : Nat) (cs : List Nat) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  .note (.rem "e^r - 1 ~ r^2*P(r) + r, P by Horner") <|
  .add (.mul (.mul (v# 0) (v# 0)) (Mathri.Exp2.hornerNKIR cs (.f32 c))) (v# 0)

theorem em1KIR_eval (c : Nat) (cs : List Nat) {Γ : List Ty} (r : Binary32) (ρ : Env Γ) :
    (em1KIR c cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) =
      em1K (ExecFloat.Binary.ofNatBits c) (cs.map fun w => ExecFloat.Binary.ofNatBits w) r := by
  simp only [em1KIR, Exp.evalP, Env.get, Mathri.Exp2.hornerKIR_eval, em1K]

theorem em1KNIR_eval (c : Nat) (cs : List Nat) {Γ : List Ty} (r : Binary32) (ρ : Env Γ) :
    (em1KNIR c cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) =
      em1KN (ExecFloat.Binary.ofNatBits c) (cs.map fun w => ExecFloat.Binary.ofNatBits w) r := by
  simp only [em1KNIR, Exp.evalP, Env.get, Mathri.Exp2.hornerNKIR_eval, em1KN]

/-! ## The test on the word -/

private theorem mask_and (b : ℕ) :
    (BitVec.ofNat 32 b &&& 0x7fffffff#32).toNat = b % 2 ^ 31 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  show b % 2 ^ 32 &&& 2147483647 = b % 2 ^ 31
  rw [show (2147483647 : ℕ) = 2 ^ 31 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod_of_dvd b (by norm_num)

/-- The test holds exactly on `0 < ax < 0x42ae0000`. -/
theorem em1pCond_iff (x : Binary32) :
    em1pCond x ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42ae0000 := by
  unfold em1pCond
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

/-- Under the test, `x` is finite, nonzero, and below `87` in magnitude. -/
theorem em1p_cond {x : Binary32} (h : em1pCond x) : Fin32 x ∧ |val x| < 87 ∧ val x ≠ 0 := by
  obtain ⟨h0, h1⟩ := (em1pCond_iff x).1 h
  obtain ⟨hf, hv⟩ := Mathri.Exp2.abs_lt_of_word (x := x) (M := 11403264) (by norm_num)
    (by norm_num) (by rw [mask_and]; exact h1.trans_eq (by norm_num))
  exact ⟨hf, hv.trans_eq (by norm_num), val_ne_zero_of_word hf h0⟩

/-! ## The promise -/

private theorem ulp_ge_min (v : ℝ) : 2 * η ≤ ulp v := by
  obtain ⟨c, hc, he, -⟩ := ulp_spec v
  have : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
  rw [he, η_eq]; norm_num at this ⊢; linarith only [this]

/-- **Within `2^N` ulp**, with no axiom. -/
theorem em1pF_spec {fma : Bool} {T : Binary32 → Binary32} {R : Binary32 → Binary32 → Binary32}
    {K : Binary32 → Binary32} {slow : Binary32 → Binary32} {Δ εq : ℝ} {N : ℤ}
    (hslow : Expm1Spec32 slow 0) (hred : Em1Red T R Δ)
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 1733 / 5000 →
      Fin32 (K r) ∧ |val (K r) - (Real.exp (val r) - 1)| ≤ εq * |Real.exp (val r) - 1| + 8 * η)
    (hN : 0 ≤ N) (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 2 ^ 20) (hεq : 0 ≤ εq) (hεq1 : εq ≤ 1 / 32)
    (hN0 : εq * 2 ^ 24 + 4 ≤ 2 ^ N)
    (hN1 : Kfin εq ((1 + εq) * (Δ + Δ ^ 2) + 12 * η) + 1 / 2 ^ 100 ≤ 2 ^ N * 2 ^ (-24 : ℤ)) :
    Expm1Spec32 (em1pF fma T R K slow) N := by
  obtain ⟨hp0, hhi, hnan, hinf, hninf, hzero⟩ := hslow
  have hslowE : ∀ x : Binary32, ¬ em1pCond x → em1pF fma T R K slow x = slow x := by
    intro x hx; unfold em1pF; simp only [hx, ite_false]
  have hL : (69 / 100 : ℝ) ≤ Real.log 2 := by
    obtain ⟨h1, -⟩ := Mathri.Real.ln2_mem
    have : (69 / 100 : ℝ) ≤ (Mathri.Real.ln2Lo : ℝ) := by unfold Mathri.Real.ln2Lo; norm_num
    linarith only [this, h1]
  have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_zpow₀ (by norm_num) hN
  refine ⟨fun x hx hmax => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · by_cases hc : em1pCond x
    · exact em1p_fast (fma := fma) (N := N) hred hK hΔ hΔ1 hεq hεq1 hN0 hN1 hc
    · rw [hslowE x hc]
      obtain ⟨hf, hb⟩ := hp0 x hx hmax
      refine ⟨hf, hb.trans ?_⟩
      rw [zpow_zero, one_mul]
      exact le_mul_of_one_le_left (le_trans (by positivity) (ulp_ge_min _)) h2N
  · rw [hslowE x (fun hc => by
      have := (abs_lt.1 (em1p_cond hc).2.1).2
      have : (87 : ℝ) < 128 * Real.log 2 := by linarith only [hL]
      linarith)]
    exact hhi x hx h
  · rw [hslowE x (fun hc => by
      exact nan_not_fin hx (em1p_cond hc).1)]
    exact hnan x hx
  · rw [hslowE inf32 (fun hc => absurd (em1p_cond hc).1 (by decide))]; exact hinf
  · rw [hslowE ninf32 (fun hc => absurd (em1p_cond hc).1 (by decide))]; exact hninf
  · rw [hslowE x (fun hc => (em1p_cond hc).2.2 h0)]; exact hzero x hx h0
where
  em1p_fast {fma : Bool} {T : Binary32 → Binary32} {R : Binary32 → Binary32 → Binary32}
      {K : Binary32 → Binary32} {Δ εq : ℝ} {N : ℤ} (hred : Em1Red T R Δ)
      (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 1733 / 5000 →
        Fin32 (K r) ∧ |val (K r) - (Real.exp (val r) - 1)| ≤ εq * |Real.exp (val r) - 1| + 8 * η)
      (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 2 ^ 20) (hεq : 0 ≤ εq) (hεq1 : εq ≤ 1 / 32)
      (hN0 : εq * 2 ^ 24 + 4 ≤ (2 : ℝ) ^ N)
      (hN1 : Kfin εq ((1 + εq) * (Δ + Δ ^ 2) + 12 * η) + 1 / 2 ^ 100 ≤ (2 : ℝ) ^ N * 2 ^ (-24 : ℤ))
      {slow : Binary32 → Binary32} {x : Binary32} (hc : em1pCond x) :
      Fin32 (em1pF fma T R K slow x) ∧
        |val (em1pF fma T R K slow x) - (Real.exp (val x) - 1)| ≤
          2 ^ N * ulp (Real.exp (val x) - 1) := by
    obtain ⟨hx, h87, -⟩ := em1p_cond hc
    have hE : em1pF fma T R K slow x = em1pFast fma T R K x := by unfold em1pF; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]
    rw [hE]
    obtain ⟨n, hn, htf, htv, hrf, hrd, hrb, hn0⟩ := hred x hx h87
    obtain ⟨hsf, hsv⟩ := Mathri.Exp2.e2pScale_spec htf htv hn
    set r := R (T x - Mathri.Pi.c15) x with hrdef
    obtain ⟨hqf, hq⟩ := hK r hrf hrb
    set q := K r with hqdef
    have hu : (0 : ℝ) ≤ u := by positivity
    have hη : (0 : ℝ) ≤ η := by positivity
    have hfast : em1pFast fma T R K x = if fma then
        ExecFloat.Binary.fma q (Mathri.Exp2.e2pScale (T x)) (Mathri.Exp2.e2pScale (T x) - one32)
        else q * Mathri.Exp2.e2pScale (T x) + (Mathri.Exp2.e2pScale (T x) - one32) := rfl
    rw [hfast]
    set s := Mathri.Exp2.e2pScale (T x)
    by_cases h0 : n = 0
    · -- `n = 0`: the result is `q`, `r = x`
      have hrx := hn0 h0
      rw [h0, zpow_zero] at hsv
      have hq1 : |val q| ≤ 1 := by
        have hrb' := abs_le.1 hrb
        have h1 : |Real.exp (val r) - 1| ≤ 1 / 2 := by
          obtain ⟨he1, he2⟩ := exp_rng (ρ := val r) (hrb.trans (by norm_num))
          rw [abs_le]; constructor <;> linarith
        have := abs_sub_abs_le_abs_sub (val q) (Real.exp (val r) - 1)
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
      rw [hy.2, ← hrx]
      have hu1 := ulp_ge (Real.exp (val r) - 1)
      have hu2 := ulp_ge_min (Real.exp (val r) - 1)
      generalize ulp (Real.exp (val r) - 1) = U at hu1 hu2 ⊢
      generalize |Real.exp (val r) - 1| = A at hq hu1
      have e1 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
      rw [e1] at hu1
      have h3 : εq * A ≤ εq * 2 ^ 24 * U := by
        have := mul_le_mul_of_nonneg_left hu1 hεq
        have e3 : εq * (1 / 2 ^ 24 * A) = εq * A / 2 ^ 24 := by ring
        rw [e3, div_le_iff₀ (by norm_num)] at this; linarith
      have hU0 : 0 ≤ U := le_trans (by positivity) hu2
      have h4 : 8 * η ≤ 4 * U := by linarith only [hu2]
      have h5 : (εq * 2 ^ 24 + 4) * U ≤ 2 ^ N * U := mul_le_mul_of_nonneg_right hN0 hU0
      linarith only [hq, h3, h4, h5]
    · -- `n ≠ 0`
      set ρ := val x - n * Real.log 2 with hρd
      have hρ : |ρ| ≤ 347 / 1000 := by
        have h1 := abs_sub_abs_le_abs_sub ρ (val r)
        have h2 : |ρ - val r| ≤ Δ := by rw [abs_sub_comm]; exact hrd
        have h3 : Δ ≤ 1 / 10000 := hΔ1.trans (by norm_num)
        linarith only [h1, h2, h3, hrb]
      obtain ⟨hE1, hE2⟩ := exp_rng hρ
      -- `q` against `e^ρ - 1`
      have hd : |Real.exp (val r) - Real.exp ρ| ≤ Real.exp ρ * (Δ + Δ ^ 2) := by
        have h1 : Real.exp (val r) - Real.exp ρ = Real.exp ρ * (Real.exp (val r - ρ) - 1) := by
          rw [mul_sub, ← Real.exp_add]; ring_nf
        rw [h1, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        set d := val r - ρ
        have hd1 : |d| ≤ 1 := hrd.trans (hΔ1.trans (by norm_num))
        have h2 := Real.abs_exp_sub_one_sub_id_le hd1
        have h3 : d ^ 2 ≤ Δ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrd 2
        have h4 := abs_sub_abs_le_abs_sub (Real.exp d - 1) d
        have h5 := abs_le.1 hrd
        have h6 : |d| ≤ Δ := hrd
        linarith only [h2, h3, h4, h6]
      set εa := (1 + εq) * (Δ + Δ ^ 2) + 12 * η with hεad
      have hqρ : |val q - (Real.exp ρ - 1)| ≤ εq * |Real.exp ρ - 1| + εa * Real.exp ρ := by
        have h1 : |Real.exp (val r) - 1| ≤ |Real.exp ρ - 1| + Real.exp ρ * (Δ + Δ ^ 2) := by
          have := abs_sub_le (Real.exp (val r) - 1) (Real.exp ρ - 1) 0
          rw [show Real.exp (val r) - 1 - (Real.exp ρ - 1) = Real.exp (val r) - Real.exp ρ by ring,
            sub_zero, sub_zero] at this
          linarith
        have h2 : |val q - (Real.exp ρ - 1)| ≤
            |val q - (Real.exp (val r) - 1)| + |Real.exp (val r) - Real.exp ρ| := by
          have := abs_sub_le (val q) (Real.exp (val r) - 1) (Real.exp ρ - 1)
          rwa [show Real.exp (val r) - 1 - (Real.exp ρ - 1) = Real.exp (val r) - Real.exp ρ by
            ring] at this
        have h3 := mul_le_mul_of_nonneg_left h1 hεq
        have h4 : 8 * η ≤ 12 * η * Real.exp ρ := by nlinarith
        rw [hεad]
        have e : ((1 + εq) * (Δ + Δ ^ 2) + 12 * η) * Real.exp ρ =
            εq * (Real.exp ρ * (Δ + Δ ^ 2)) + Real.exp ρ * (Δ + Δ ^ 2) + 12 * η * Real.exp ρ := by ring
        rw [e]; linarith
      have hεa : 0 ≤ εa := by positivity
      have hεa1 : εa ≤ 1 / 16 := by
        have : η ≤ 1 / 10 ^ 40 := by rw [η_eq]; norm_num
        have h1 : (1 + εq) * (Δ + Δ ^ 2) ≤ (1 + 1 / 32) * (1 / 2 ^ 20 + (1 / 2 ^ 20) ^ 2) :=
          mul_le_mul (by linarith only [hεq1])
            (add_le_add hΔ1 (pow_le_pow_left₀ hΔ hΔ1 2)) (by positivity) (by norm_num)
        rw [hεad]; norm_num at h1 ⊢; linarith
      have hy : Fin32 (if fma then ExecFloat.Binary.fma q s (s - one32) else q * s + (s - one32)) ∧
          |val (if fma then ExecFloat.Binary.fma q s (s - one32) else q * s + (s - one32)) -
            (2 ^ n * Real.exp ρ - 1)| ≤ Kfin εq εa * |2 ^ n * Real.exp ρ - 1| + 5 * η := by
        cases fma
        · exact em1FinN h0 hn hsf hsv hqf hρ hεq (hεq1.trans (by norm_num)) hεa hεa1 hqρ
        · exact em1FinF h0 hn hsf hsv hqf hρ hεq (hεq1.trans (by norm_num)) hεa hεa1 hqρ
      refine ⟨hy.1, ?_⟩
      have hx2 : Real.exp (val x) = 2 ^ n * Real.exp ρ := by
        rw [← Mathri.Real.two_rpow_int, Mathri.Real.two_rpow_eq, ← Real.exp_add, hρd]; ring_nf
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
        mul_le_mul_of_nonneg_right hN1 (by linarith)
      have h7 : 2 ^ N * 2 ^ (-24 : ℤ) * A ≤ 2 ^ N * U := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hul (by positivity)
      have hK : (Kfin εq εa + 1 / 2 ^ 100) * A = Kfin εq εa * A + 1 / 2 ^ 100 * A := by ring
      refine hy.2.trans ?_
      generalize (2 : ℝ) ^ N * 2 ^ (-24 : ℤ) * A = P at h6 h7
      generalize Kfin εq εa = Kf at h6 hK ⊢
      generalize (2 : ℝ) ^ N * U = W at h7 ⊢
      generalize 1 / (2 : ℝ) ^ 100 * A = B at h5 hK
      linarith only [h5, h6, h7, hK]

/-- **The promise of an instance**: `em1pF_spec` on the program. -/
theorem em1pFn_spec {fma : Bool} {tIR : Exp [.f32] .f32} {rIR : Exp [.f32, .f32, .f32] .f32}
    {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32} {slow : Exp [.f32] .f32}
    {T : Binary32 → Binary32} {R : Binary32 → Binary32 → Binary32} {K : Binary32 → Binary32}
    (hT : ∀ x, tIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = T x)
    (hR : ∀ n t x, rIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons n (.cons t (.cons x .nil))) = R n x)
    (hker : ∀ {Δ : List Ty} (r : Binary32) (ρ : Env Δ),
      (ker (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = K r)
    (name : String) {Δ εq : ℝ} {N : ℤ}
    (hslow : Expm1Spec32 (fun x => slow.eval (.cons x .nil)) 0) (hred : Em1Red T R Δ)
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 1733 / 5000 →
      Fin32 (K r) ∧ |val (K r) - (Real.exp (val r) - 1)| ≤ εq * |Real.exp (val r) - 1| + 8 * η)
    (hN : 0 ≤ N) (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 2 ^ 20) (hεq : 0 ≤ εq) (hεq1 : εq ≤ 1 / 32)
    (hN0 : εq * 2 ^ 24 + 4 ≤ 2 ^ N)
    (hN1 : Kfin εq ((1 + εq) * (Δ + Δ ^ 2) + 12 * η) + 1 / 2 ^ 100 ≤ 2 ^ N * 2 ^ (-24 : ℤ)) :
    Expm1Spec32 (em1pFn fma tIR rIR ker slow name).run N := by
  rw [show (em1pFn fma tIR rIR ker slow name).run = _ from funext (em1pFn_run hT hR hker name)]
  exact em1pF_spec hslow hred hK hN hΔ hΔ1 hεq hεq1 hN0 hN1

end Mathri.Expm1
