/-
The fast path of the binary32 `sinhf_p2` and `coshf_p2` off the polynomial, as a Lean model
(`shKerF`), within `4` ulp of `sinh x` (on `1.25 ≤ |x| < 87`) and `cosh x` (on `|x| < 87`):
`shKer_spec`. The steps are in `Mathri.Sinh.F32.P2.Fast`.
-/
module

public import Mathri.Sinh.F32.P2.Fast
import Mathri.F32.Word
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 Mathri.Exp FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The model -/

/-- The coefficient words `c2 … c6` of `mathri_expf_p1`'s polynomial. -/
def wE2 : Nat := 0x3efffffc
def wE3 : Nat := 0x3e2aaa46
def wE4 : Nat := 0x3d2aadb2
def wE5 : Nat := 0x3c091e60
def wE6 : Nat := 0x3ab43c57

/-- A binary32 constant from its word. -/
abbrev k32 (w : Nat) : Binary32 := ExecFloat.Binary.ofNatBits w

/-- The kernel path, `sinh` (`σ`) or `cosh`. -/
def shKerF (σ : Bool) (x : Binary32) : Binary32 :=
  let a := ExecFloat.Binary.abs x
  let t := ExecFloat.Binary.fma a cIL2E Mathri.Pi.c15
  let sg : BitVec 32 :=
    if σ then BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32 else 0#32
  let m := shM t
  let w := if σ then -(m * m) else m * m
  ExecFloat.Binary.fma (shT (k32 wE2) (k32 wE3) (k32 wE4) (k32 wE5) (k32 wE6) (shR a t) w)
    (shHi t sg) (shHi t sg)

/-! ## The constants -/

theorem dE2 : Fin32 (k32 wE2) ∧ val (k32 wE2) = qE2 := by
  have h := Mathri.F32.of_decodes (w := wE2) (q := 4194303 / 8388608) (by decide +kernel)
  push_cast at h; exact h
theorem dE3 : Fin32 (k32 wE3) ∧ val (k32 wE3) = qE3 := by
  have h := Mathri.F32.of_decodes (w := wE3) (q := 5592355 / 33554432) (by decide +kernel)
  push_cast at h; exact h
theorem dE4 : Fin32 (k32 wE4) ∧ val (k32 wE4) = qE4 := by
  have h := Mathri.F32.of_decodes (w := wE4) (q := 5592793 / 134217728) (by decide +kernel)
  push_cast at h; exact h
theorem dE5 : Fin32 (k32 wE5) ∧ val (k32 wE5) = qE5 := by
  have h := Mathri.F32.of_decodes (w := wE5) (q := 280819 / 33554432) (by decide +kernel)
  push_cast at h; exact h
theorem dE6 : Fin32 (k32 wE6) ∧ val (k32 wE6) = qE6 := by
  have h := Mathri.F32.of_decodes (w := wE6) (q := 11811927 / 8589934592) (by decide +kernel)
  push_cast at h; exact h

/-! ## Real facts -/

/-- `cosh a` and `sinh a` from `ρ = a - n·log 2`. -/
theorem hyp_split (A : ℝ) (n : ℤ) :
    Real.cosh A = 2 ^ (n - 1) * (Real.exp (A - n * Real.log 2) +
        2 ^ (-(2 * n)) * Real.exp (-(A - n * Real.log 2))) ∧
      Real.sinh A = 2 ^ (n - 1) * (Real.exp (A - n * Real.log 2) +
        -2 ^ (-(2 * n)) * Real.exp (-(A - n * Real.log 2))) := by
  have h2n : Real.exp (n * Real.log 2) = (2 : ℝ) ^ n := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_intCast]
  have eA : Real.exp A = 2 ^ n * Real.exp (A - n * Real.log 2) := by
    rw [← h2n, ← Real.exp_add]; congr 1; ring
  have eA' : Real.exp (-A) = 2 ^ (-n) * Real.exp (-(A - n * Real.log 2)) := by
    rw [zpow_neg, ← h2n, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have p1 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← zpow_one_add₀ (by norm_num)]; congr 1; ring
  have p2 : (2 : ℝ) ^ (-n) = 2 * (2 ^ (n - 1) * 2 ^ (-(2 * n))) := by
    rw [← zpow_add₀ (by norm_num), ← zpow_one_add₀ (by norm_num)]; congr 1; ring
  rw [Real.cosh_eq, Real.sinh_eq, eA, eA', p1, p2]
  constructor <;> ring

/-- `e^x ≤ 71/50` on `x ≤ 0.35`. -/
theorem exp_le_035 {x : ℝ} (h : x ≤ 7 / 20) : Real.exp x ≤ 71 / 50 := by
  have h1 : Real.exp x ≤ Real.exp (7 / 20) := Real.exp_le_exp.2 h
  have h2 := Real.exp_bound' (x := 7 / 20) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
  norm_num at h2
  linarith only [h1, h2]

/-- `e^x ≥ 1/2` on `x ≥ -1/2`. -/
theorem exp_ge_half {x : ℝ} (h : -1 / 2 ≤ x) : 1 / 2 ≤ Real.exp x := by
  have := Real.add_one_le_exp x; linarith only [this, h]

/-! ## `m·m` -/

/-- `m·m` from `m = 2^-n`: `2^-2n`, exact up to `n = 74`, within `2^-149` past. -/
theorem mm_spec {m : Binary32} {n : ℤ} (hm : Fin32 m) (hv : val m = 2 ^ (-n)) (h0 : 0 ≤ n)
    (h1 : n ≤ 126) :
    Fin32 (m * m) ∧ |val (m * m) - 2 ^ (-(2 * n))| ≤ 1 / 2 ^ 149 ∧
      (n ≤ 74 → val (m * m) = 2 ^ (-(2 * n))) := by
  have e : val m * val m = (2 : ℝ) ^ (-(2 * n)) := by
    rw [hv, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hz0 : (0 : ℝ) < 2 ^ (-(2 * n)) := by positivity
  have hz1 : (2 : ℝ) ^ (-(2 * n)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hf : Fin32 (m * m) := mul_fin hm hm (by
    rw [e, abs_of_pos hz0]; exact hz1.trans (by norm_num))
  have hex : n ≤ 74 → val (m * m) = 2 ^ (-(2 * n)) := by
    intro h74
    rw [mul_val hf, e]
    have hg := onGrid_of_int 1 (-(2 * n)) (by norm_num) (by omega)
    push_cast at hg; rw [one_mul] at hg
    exact roundAt_of_onGrid hg
  refine ⟨hf, ?_, hex⟩
  by_cases h74 : n ≤ 74
  · rw [hex h74, sub_self, abs_zero]; norm_num
  · have herr := mul_err hf
    rw [e, abs_of_pos hz0] at herr
    have hz : (2 : ℝ) ^ (-(2 * n)) ≤ 2 ^ (-150 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e150 : (2 : ℝ) ^ (-150 : ℤ) = 1 / 2 ^ 150 := by norm_num
    rw [e150] at hz
    have hu : u = 1 / 2 ^ 24 := by rw [u_eq]; norm_num
    have hη : η = 1 / 2 ^ 150 := by rw [η_eq]; norm_num
    rw [hu, hη] at herr
    have : (1 : ℝ) / 2 ^ 24 * (1 / 2 ^ 150) + 1 / 2 ^ 150 ≤ 1 / 2 ^ 149 := by norm_num
    nlinarith only [herr, hz, this, hz0]

/-! ## `w`'s range -/

theorem wt_mid {n : ℤ} (h2 : 2 ≤ n) (h11 : n ≤ 11) :
    1 / 2 ^ 22 ≤ (2 : ℝ) ^ (-(2 * n)) ∧ (2 : ℝ) ^ (-(2 * n)) ≤ 1 / 16 := by
  have a := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show (-22 : ℤ) ≤ -(2 * n) by omega)
  have b := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show -(2 * n) ≤ (-4 : ℤ) by omega)
  norm_num at a b
  exact ⟨by norm_num; exact a, by norm_num; exact b⟩

theorem wt_mid' {n : ℤ} (h2 : 3 ≤ n) (h11 : n ≤ 11) :
    1 / 2 ^ 22 ≤ (2 : ℝ) ^ (-(2 * n)) ∧ (2 : ℝ) ^ (-(2 * n)) ≤ 1 / 64 := by
  have a := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show (-22 : ℤ) ≤ -(2 * n) by omega)
  have b := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show -(2 * n) ≤ (-6 : ℤ) by omega)
  norm_num at a b
  exact ⟨by norm_num; exact a, by norm_num; exact b⟩

theorem wt_small {n : ℤ} (h : 12 ≤ n) :
    0 < (2 : ℝ) ^ (-(2 * n)) ∧ (2 : ℝ) ^ (-(2 * n)) ≤ 1 / 2 ^ 24 := by
  have b := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show -(2 * n) ≤ (-24 : ℤ) by omega)
  norm_num at b
  exact ⟨by positivity, by norm_num; exact b⟩

/-! ## `1 ± w` -/

theorem cPM_spec {w : Binary32} (hw : Fin32 w) (hW : |val w| ≤ 1) :
    (Fin32 (one32 + w) ∧ |val (one32 + w) - (1 + val w)| ≤ u * |1 + val w| + η) ∧
      (Fin32 (one32 - w) ∧ |val (one32 - w) - (1 - val w)| ≤ u * |1 - val w| + η) := by
  obtain ⟨f1, v1⟩ := one32_dec
  have hW' := abs_le.1 hW
  constructor
  · have h := add_step f1 hw (exact_le v1) (exact_le rfl) (by
      have : |1 + val w| ≤ 2 := abs_le.2 ⟨by linarith only [hW'.1], by linarith only [hW'.2]⟩
      simpa [fx] using this.trans (by norm_num : (2 : ℝ) ≤ 2 ^ (127 : ℤ)))
    refine ⟨h.1, h.2.trans_eq ?_⟩
    simp only [fe, fx, abs_one, add_zero, mul_zero, mul_one]
  · have h := sub_step hw f1 (exact_le rfl) (exact_le v1) (by
      simp only [fx, abs_neg, abs_one, add_zero, mul_zero, mul_one]
      have : |val w * -1 + 1| ≤ 2 := abs_le.2 ⟨by linarith only [hW'.2], by linarith only [hW'.1]⟩
      exact this.trans (by norm_num))
    refine ⟨h.1, h.2.trans_eq ?_⟩
    simp only [fe, fx, abs_neg, abs_one, add_zero, mul_zero, mul_one]
    rw [show val w * -1 + 1 = 1 - val w by ring]

/-! ## The kernel path -/

/-- **The kernel path** on `a = |x|`, `w = ν·m·m`, `hi = σ·2^(n-1)`, given the certificates on the
ranges the reduction gives. -/
theorem shKer_core (ν s : Bool) {a : Binary32} {A : ℝ} (ha : Fin32 a) (hav : val a = A)
    (hA0 : 0 ≤ A) (hA : A < 87) (hν : ν = true → 5 / 4 ≤ A)
    (hcert : ∀ (n : ℤ) (R W : ℝ), 0 ≤ n → n ≤ 126 → |A * (12102203 / 8388608) - n| ≤ 1 / 2 →
      |R - (A - n * Real.log 2)| ≤ 1 / 2 ^ 26 + 126 / 2 ^ 53 → |R| ≤ 1733 / 5000 →
      |W - (if ν then -1 else 1) * 2 ^ (-(2 * n))| ≤ 1 / 2 ^ 149 →
      (n ≤ 74 → W = (if ν then -1 else 1) * 2 ^ (-(2 * n))) → ShCert R W) :
    let t := ExecFloat.Binary.fma a cIL2E Mathri.Pi.c15
    let m := shM t
    let w := if ν then -(m * m) else m * m
    let hi := shHi t (if s then 0x80000000#32 else 0#32)
    let F := (if s then -1 else 1) * (if ν then Real.sinh A else Real.cosh A)
    Fin32 (ExecFloat.Binary.fma (shT (k32 wE2) (k32 wE3) (k32 wE4) (k32 wE5) (k32 wE6)
        (shR a t) w) hi hi) ∧
      |val (ExecFloat.Binary.fma (shT (k32 wE2) (k32 wE3) (k32 wE4) (k32 wE5) (k32 wE6)
        (shR a t) w) hi hi) - F| ≤ 2 ^ (2 : ℤ) * ulp F := by
  intro t m w hi F
  obtain ⟨c15f, c15v⟩ := Mathri.Pi.c15_dec
  push_cast at c15v
  obtain ⟨cIf, cIv⟩ := cIL2E_dec'
  have hA' : |A| < 87 := by rw [abs_of_nonneg hA0]; exact hA
  -- `t`
  have hte : val a * val cIL2E + val Mathri.Pi.c15 = A * (12102203 / 8388608) + 12582912 := by
    rw [hav, cIv, c15v]
  have htf : Fin32 t := fma_fin ha cIf c15f (by
    rw [hte]
    have : A * (12102203 / 8388608) ≤ 87 * (12102203 / 8388608) :=
      mul_le_mul_of_nonneg_right hA.le (by norm_num)
    have h0 : 0 ≤ A * (12102203 / 8388608) := by positivity
    rw [abs_of_nonneg (by linarith only [h0])]
    linarith only [this, show (87 : ℝ) * (12102203 / 8388608) + 12582912 ≤ 2 ^ (127 : ℤ) by
      norm_num])
  have htv : val t = Model.roundAt fmt (val a * (12102203 / 8388608) + 12582912) := by
    rw [fma_val htf, hte, hav]
  obtain ⟨n, hn, hnX, htn, hrf, hrerr, hrb, -⟩ := shRed ha (by rw [hav]; exact hA') htf htv
  rw [hav] at hnX hrerr
  have hnX' := abs_le.1 hnX
  have hn0 : 0 ≤ n := by
    have h0 : 0 ≤ A * (12102203 / 8388608) := by positivity
    have : (-1 : ℝ) < n := by linarith only [hnX'.2, h0]
    have : (-1 : ℤ) < n := by exact_mod_cast this
    omega
  have hn126 : n ≤ 126 := (abs_le.1 hn).2
  set R := val (shR a t) with hRd
  set ρ := A - n * Real.log 2 with hρd
  -- `hi`, `m`, `w`
  obtain ⟨hif, hiv⟩ := shHi_spec htf htn hn0 hn126 s
  obtain ⟨hmf, hmv⟩ := shM_spec htf htn hn0 hn126
  obtain ⟨hmmf, hmme, hmmx⟩ := mm_spec hmf hmv hn0 hn126
  set wt : ℝ := (if ν then -1 else 1) * 2 ^ (-(2 * n)) with hwtd
  have hwf : Fin32 w := by
    show Fin32 (if ν then -(m * m) else m * m)
    cases ν
    · exact hmmf
    · exact neg_fin hmmf
  have hwv : val w = (if ν then -1 else 1) * val (m * m) := by
    show val (if ν then -(m * m) else m * m) = _
    cases ν
    · simp
    · show val (-(m * m)) = (if true = true then -1 else 1) * val (m * m)
      rw [val_neg hmmf, ite_eq_left rfl, neg_one_mul]
  have hwe : |val w - wt| ≤ 1 / 2 ^ 149 := by
    rw [hwv, hwtd]
    cases ν
    · simpa using hmme
    · simp only [ite_true, neg_one_mul, neg_sub_neg]
      rw [abs_sub_comm]; exact hmme
  have hwx : n ≤ 74 → val w = wt := fun h => by rw [hwv, hmmx h]
  have hz1 : (2 : ℝ) ^ (-(2 * n)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hz0 : (0 : ℝ) < 2 ^ (-(2 * n)) := by positivity
  have hwtb : |wt| ≤ 1 := by
    rw [hwtd]; cases ν <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul, abs_neg,
        abs_of_pos hz0] <;> exact hz1
  have hW1 : |val w| ≤ 1 := by
    by_cases h74 : n ≤ 74
    · rw [hwx h74]; exact hwtb
    · have hz : (2 : ℝ) ^ (-(2 * n)) ≤ 1 / 2 := by
        have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num)
          (show -(2 * n) ≤ (-1 : ℤ) by omega)
        norm_num at this ⊢; exact this
      have : |wt| ≤ 1 / 2 := by
        rw [hwtd]; cases ν <;>
          simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul, abs_neg,
            abs_of_pos hz0] <;> exact hz
      have k := abs_sub_abs_le_abs_sub (val w) wt
      linarith only [k, hwe, this]
  -- `1 ± w`, `T`
  obtain ⟨hcP, hcM⟩ := cPM_spec hwf hW1
  have hu : u = 1 / 2 ^ 24 := by rw [u_eq]; norm_num
  have hη : η ≤ 1 / 2 ^ 100 := by rw [η_eq]; norm_num
  have hW1' := abs_le.1 hW1
  have hcPb : u * |1 + val w| + η ≤ 1 / 2 ^ 20 := by
    have : |1 + val w| ≤ 2 := abs_le.2 ⟨by linarith only [hW1'.1], by linarith only [hW1'.2]⟩
    rw [hu]; nlinarith only [this, hη]
  have hcMb : u * |1 - val w| + η ≤ 1 / 2 ^ 20 := by
    have : |1 - val w| ≤ 2 := abs_le.2 ⟨by linarith only [hW1'.2], by linarith only [hW1'.1]⟩
    rw [hu]; nlinarith only [this, hη]
  have hRb : |R| ≤ 1733 / 5000 := hrb
  have hT := shT_spec dE2 dE3 dE4 dE5 dE6 (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [abs_le]) hrf
    (hRb.trans (by norm_num)) hwf hW1 hcP hcM hcPb hcMb (by positivity) (by positivity)
  -- the certificate
  have hc := hcert n R (val w) hn0 hn126 hnX hrerr hRb hwe hwx
  have hρb : |ρ| ≤ 7 / 20 := by
    have := abs_sub_abs_le_abs_sub ρ R
    rw [abs_sub_comm] at this
    have : (1733 / 5000 : ℝ) + (1 / 2 ^ 26 + 126 / 2 ^ 53) ≤ 7 / 20 := by norm_num
    linarith only [this, hRb, hrerr, abs_sub_abs_le_abs_sub ρ R, abs_sub_comm ρ R]
  have hcore := sh_core hc hT.2 hRb hrerr hwe (hρb.trans (by norm_num))
  -- the last rounding
  set G := Real.exp ρ + wt * Real.exp (-ρ) with hGd
  have hρ' := abs_le.1 hρb
  have he1 := exp_le_035 hρ'.2
  have he2 := exp_le_035 (x := -ρ) (by linarith only [hρ'.1])
  have he3 := exp_ge_half (x := ρ) (by linarith only [hρ'.1])
  have he4 := Real.exp_pos (-ρ)
  have hn2 : ν = true → 2 ≤ n := by
    intro hν'
    have h1 := hν hν'
    obtain ⟨l1, -, -, -⟩ := log2_facts'
    have : (1 : ℝ) < n := by
      have : (5 / 4 : ℝ) * (12102203 / 8388608) ≤ A * (12102203 / 8388608) :=
        mul_le_mul_of_nonneg_right h1 (by norm_num)
      linarith only [this, hnX'.2]
    have : (1 : ℤ) < n := by exact_mod_cast this
    omega
  have hG0 : 1 / 4 ≤ G := by
    rw [hGd, hwtd]
    cases hνc : ν
    · simp only [Bool.false_eq_true, ite_false, one_mul]
      have := mul_pos hz0 he4; linarith only [this, he3]
    · simp only [ite_true, neg_mul]
      have hz : (2 : ℝ) ^ (-(2 * n)) ≤ 1 / 16 := by
        have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num)
          (show -(2 * n) ≤ (-4 : ℤ) by have := hn2 hνc; omega)
        norm_num at this ⊢; exact this
      have := mul_le_mul hz he2 he4.le (by norm_num)
      linarith only [this, he3]
  have hP0 : (1 / 2 : ℝ) ≤ 2 ^ (n - 1) := by
    have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show (-1 : ℤ) ≤ n - 1 by omega)
    norm_num at this ⊢; exact this
  have hPG : 2 ^ (n - 1) * G ≤ 2 ^ (126 : ℤ) := by
    by_cases hn1 : n = 0
    · subst hn1
      have hGb : G ≤ 3 := by
        rw [hGd]
        have := mul_le_mul_of_nonneg_right (le_abs_self wt |>.trans hwtb) he4.le
        linarith only [this, he1, he2]
      have : (2 : ℝ) ^ ((0 : ℤ) - 1) = 1 / 2 := by norm_num
      rw [this]
      have : (3 : ℝ) / 2 ≤ 2 ^ (126 : ℤ) := by norm_num
      linarith only [this, hGb]
    · have hz : |wt| ≤ 1 / 4 := by
        have h1 : (2 : ℝ) ^ (-(2 * n)) ≤ 1 / 4 := by
          have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num)
            (show -(2 * n) ≤ (-2 : ℤ) by omega)
          norm_num at this ⊢; exact this
        rw [hwtd]; cases ν <;>
          simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul, abs_neg,
            abs_of_pos hz0] <;> exact h1
      have hGb : G ≤ 2 := by
        rw [hGd]
        have := mul_le_mul_of_nonneg_right (le_abs_self wt |>.trans hz) he4.le
        linarith only [this, he1, he2]
      have hP : (2 : ℝ) ^ (n - 1) ≤ 2 ^ (125 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have := mul_le_mul hP hGb (by linarith only [hG0]) (by positivity)
      have e : (2 : ℝ) ^ (125 : ℤ) * 2 = 2 ^ (126 : ℤ) := by norm_num
      linarith only [this, e]
  have hσ : ((if s then -1 else 1) : ℝ) = 1 ∨ ((if s then -1 else 1) : ℝ) = -1 := by
    cases s <;> simp
  have hfinal := sh_final hT.1 hif hσ (by rw [hiv]) hP0 hG0 hPG hcore
  have hF : F = (if s then -1 else 1) * 2 ^ (n - 1) * G := by
    obtain ⟨hc', hs'⟩ := hyp_split A n
    show (if s then -1 else 1) * (if ν then Real.sinh A else Real.cosh A) = _
    rw [hGd, hwtd, mul_assoc]
    congr 1
    cases ν
    · simp only [Bool.false_eq_true, ite_false, one_mul]; exact hc'
    · simp only [ite_true, neg_one_mul]; exact hs'
  rw [hF]
  exact hfinal

/-! ## The ranges of the certificates -/

/-- The certificates of `cosh`. -/
theorem coshCerts : ∀ (n : ℤ) (R W : ℝ), 0 ≤ n → n ≤ 126 →
    |R| ≤ 1733 / 5000 → |W - (if false = true then -1 else 1) * 2 ^ (-(2 * n))| ≤ 1 / 2 ^ 149 →
    (n ≤ 74 → W = (if false = true then -1 else 1) * 2 ^ (-(2 * n))) → ShCert R W := by
  intro n R W h0 _ hR hw hx
  simp only [Bool.false_eq_true, ite_false, one_mul] at hw hx
  have hR' : R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000) := by
    have := abs_le.1 hR; exact ⟨by linarith only [this.1], this.2⟩
  rcases (show n = 0 ∨ n = 1 ∨ (2 ≤ n ∧ n ≤ 11) ∨ 12 ≤ n by omega) with h | h | h | h
  · subst h; rw [hx (by norm_num)]; norm_num; exact certC0 R hR'
  · subst h; rw [hx (by norm_num)]; norm_num; exact certC1 R hR'
  · obtain ⟨l, r⟩ := wt_mid h.1 h.2
    rw [hx (by omega)]; exact certC2 R hR' _ ⟨l, r⟩
  · obtain ⟨l, r⟩ := wt_small h
    have := abs_le.1 hw
    exact certC3 R hR' W ⟨by linarith only [this.1, l], by
      have : (1 : ℝ) / 2 ^ 24 + 1 / 2 ^ 149 ≤ 1 / 2 ^ 23 := by norm_num
      linarith only [this, ‹_ ∧ _›.2, r]⟩

/-- The certificates of `sinh`, from `|x| ≥ 1.25`. -/
theorem sinhCerts {A : ℝ} (hA : 5 / 4 ≤ A) : ∀ (n : ℤ) (R W : ℝ), 0 ≤ n → n ≤ 126 →
    |A * (12102203 / 8388608) - n| ≤ 1 / 2 →
    |R - (A - n * Real.log 2)| ≤ 1 / 2 ^ 26 + 126 / 2 ^ 53 → |R| ≤ 1733 / 5000 →
    |W - (if true = true then -1 else 1) * 2 ^ (-(2 * n))| ≤ 1 / 2 ^ 149 →
    (n ≤ 74 → W = (if true = true then -1 else 1) * 2 ^ (-(2 * n))) → ShCert R W := by
  intro n R W _ _ hnX hρ hR hw hx
  simp only [ite_true, neg_one_mul] at hw hx
  have hR' : R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000) := by
    have := abs_le.1 hR; exact ⟨by linarith only [this.1], this.2⟩
  obtain ⟨-, -, l1, l2⟩ := log2_facts'
  have hnX' := abs_le.1 hnX
  have hn2 : 2 ≤ n := by
    have : (5 / 4 : ℝ) * (12102203 / 8388608) ≤ A * (12102203 / 8388608) :=
      mul_le_mul_of_nonneg_right hA (by norm_num)
    have : (1 : ℝ) < n := by linarith only [this, hnX'.2]
    have : (1 : ℤ) < n := by exact_mod_cast this
    omega
  rcases (show n = 2 ∨ (3 ≤ n ∧ n ≤ 11) ∨ 12 ≤ n by omega) with h | h | h
  · subst h
    rw [hx (by norm_num), show -(2 : ℝ) ^ (-(2 * (2 : ℤ))) = -1 / 16 by norm_num]
    refine certS2 R ⟨?_, hR'.2⟩
    have := (abs_le.1 hρ).1
    push_cast at this
    have : (5 / 4 : ℝ) - 2 * (693148 / 1000000) - (1 / 2 ^ 26 + 126 / 2 ^ 53) ≥ -1364 / 10000 := by
      norm_num
    linarith only [this, ‹-(1 / 2 ^ 26 + 126 / 2 ^ 53) ≤ R - (A - 2 * Real.log 2)›, hA, l2]
  · obtain ⟨l, r⟩ := wt_mid' h.1 h.2
    rw [hx (by omega)]; exact certS3 R hR' _ ⟨by linarith only [r], by linarith only [l]⟩
  · obtain ⟨l, r⟩ := wt_small h
    have := abs_le.1 hw
    exact certS4 R hR' W ⟨by
      have : (1 : ℝ) / 2 ^ 24 + 1 / 2 ^ 149 ≤ 1 / 2 ^ 23 := by norm_num
      linarith only [this, ‹_ ∧ _›.1, r], by linarith only [this.2, l]⟩

/-! ## On `x` -/

/-- A finite binary32 is its sign times its magnitude. -/
theorem val_sign {x : Binary32} (hx : Fin32 x) :
    val x = (if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x then -1 else 1) * |val x| := by
  have hw := bits32_lt x
  have hs : (ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1) ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
    omega
  have key : ∃ M : ℝ, 0 ≤ M ∧
      val x = (if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then -1 else 1) * M := by
    by_cases he : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
    · exact ⟨((ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) * (2 : ℝ) ^ (-149 : ℤ),
        by positivity, (val_of_word_sub x he).trans (by ring)⟩
    · exact ⟨((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) *
        (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150),
        by positivity, (val_of_word x hx he).trans (by ring)⟩
  obtain ⟨M, hM, hv⟩ := key
  have habs : |val x| = M := by
    rw [hv, abs_mul, abs_of_nonneg hM]; split_ifs <;> simp
  rw [habs, hv]
  by_cases h : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
  · rw [ite_eq_left (hs.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hs.1 h')), ite_eq_right h]

/-- **`cosh`**: the kernel path within `4` ulp on `|x| < 87`. -/
theorem coshKerP2_spec {x : Binary32} (hx : Fin32 x) (h : |val x| < 87) :
    Fin32 (shKerF false x) ∧
      |val (shKerF false x) - Real.cosh (val x)| ≤ 2 ^ (2 : ℤ) * ulp (Real.cosh (val x)) := by
  have hc := shKer_core false false (abs_fin hx) (val_abs hx) (abs_nonneg _) h
    (fun h => absurd h (by decide)) (fun n R W h0 h1 _ _ hR hw hx' => coshCerts n R W h0 h1 hR hw hx')
  simp only [Bool.false_eq_true, ite_false, one_mul, Real.cosh_abs] at hc
  exact hc

/-- **`sinh`**: the kernel path within `4` ulp on `1.25 ≤ |x| < 87`. -/
theorem sinhKerP2_spec {x : Binary32} (hx : Fin32 x) (h0 : 5 / 4 ≤ |val x|) (h : |val x| < 87) :
    Fin32 (shKerF true x) ∧
      |val (shKerF true x) - Real.sinh (val x)| ≤ 2 ^ (2 : ℤ) * ulp (Real.sinh (val x)) := by
  have hc := shKer_core true (decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x)) (abs_fin hx)
    (val_abs hx) (abs_nonneg _) h (fun _ => h0)
    (fun n R W h0' h1 hnX hρ hR hw hx' => sinhCerts h0 n R W h0' h1 hnX hρ hR hw hx')
  have hsg : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32) =
      (if decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) then 0x80000000#32 else 0#32) := by
    rw [sign_mask32 _ (bits32_lt x)]
    by_cases hb : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
    · rw [ite_eq_right (by omega), decide_eq_true hb, ite_eq_left rfl]
    · rw [ite_eq_left (by omega), decide_eq_false hb]; rfl
  have hv : Real.sinh (val x) =
      (if decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) then -1 else 1) * Real.sinh |val x| := by
    conv_lhs => rw [val_sign hx]
    by_cases hb : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
    · rw [ite_eq_left hb, decide_eq_true hb, ite_eq_left rfl, neg_one_mul, neg_one_mul, Real.sinh_neg]
    · rw [ite_eq_right hb, decide_eq_false hb, one_mul]; simp
  simp only [ite_true] at hc
  rw [hv]
  unfold shKerF
  simp only [ite_true]
  rw [hsg]
  exact hc

end Mathri.Sinh
