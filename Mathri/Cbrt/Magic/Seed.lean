/-
The magic-constant seed of the cube root: for a positive normal binary64 word `ib`, the word
`magic - ⌊ib/3⌋` is a binary64 `r` with `x·r³ ∈ [0.6663, 0.7903]` (`x` the value of `ib`): the
exponent field is divided by three together with the fraction, so `x·r³` is a quartic
`(1 + f)(1 + g)³·2^(s-1)` in the fractions `f` of `x` and `g` of `r`, where `f + 3g + s = κ` is
linear (`s ∈ {0, -1, -2, -3}`); its extreme values are `2/3` and `64/81`.
-/
module

public import Mathri.F64.Bits
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Cbrt.Magic

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The magic constant: `(1363 + 7/9)·2^52`, so that `x·r³ ≈ 2/3 … 64/81`. -/
def magic : ℕ := 0x553c71c71c71c71c

/-! ## The quartic, on each of the four classes -/

private theorem u_s0 (x γ : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3 + 1 / 2 ^ 50)
    (hγ0 : -(1 / 2 ^ 50) ≤ γ)
    (hγ1 : γ ≤ 1 / 2 ^ 51) :
    6663 / 10000 ≤ (1 + x) * (1 + (1 / 3 + γ - x) / 3) ^ 3 / 2 ∧
      (1 + x) * (1 + (1 / 3 + γ - x) / 3) ^ 3 / 2 ≤ 7903 / 10000 := by
  constructor <;> interval (precision := 128) (depth := 30)

private theorem u_s1 (x γ : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hγ0 : -(1 / 2 ^ 50) ≤ γ)
    (hγ1 : γ ≤ 1 / 2 ^ 51) :
    6663 / 10000 ≤ (1 + x) * (1 + (4 / 3 + γ - x) / 3) ^ 3 / 4 ∧
      (1 + x) * (1 + (4 / 3 + γ - x) / 3) ^ 3 / 4 ≤ 7903 / 10000 := by
  constructor <;> interval (precision := 128) (depth := 30)

private theorem u_s2 (x γ : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hγ0 : -(1 / 2 ^ 50) ≤ γ)
    (hγ1 : γ ≤ 1 / 2 ^ 51) :
    6663 / 10000 ≤ (1 + x) * (1 + (7 / 3 + γ - x) / 3) ^ 3 / 8 ∧
      (1 + x) * (1 + (7 / 3 + γ - x) / 3) ^ 3 / 8 ≤ 7903 / 10000 := by
  constructor <;> interval (precision := 128) (depth := 30)

private theorem u_s3 (x γ : ℝ) (hx0 : 1 / 3 - 1 / 2 ^ 50 ≤ x) (hx1 : x ≤ 1)
    (hγ0 : -(1 / 2 ^ 50) ≤ γ)
    (hγ1 : γ ≤ 1 / 2 ^ 51) :
    6663 / 10000 ≤ (1 + x) * (1 + (10 / 3 + γ - x) / 3) ^ 3 / 16 ∧
      (1 + x) * (1 + (10 / 3 + γ - x) / 3) ^ 3 / 16 ≤ 7903 / 10000 := by
  constructor <;> interval (precision := 128) (depth := 30)

/-! ## The seed -/

/-- The quartic in terms of the words: with `x = 2^52 + F`, `r = 2^52 + Fr` and the class `s`
(`F + 3·Fr + s·2^52 = A + j`), `x·r³·2^(s-209)` lies in `[0.6663, 0.7903]`. -/
private theorem seed_real (F Fr j : ℕ) (s : ℤ) (hF : F < 2 ^ 52) (hFr : Fr < 2 ^ 52) (hj : j ≤ 2)
    (hrel : (F : ℤ) + 3 * Fr + s * 2 ^ 52 = 1501199875790164 + j)
    (hs : s = 0 ∨ s = -1 ∨ s = -2 ∨ s = -3) :
    6663 / 10000 ≤ ((2 ^ 52 + F : ℕ) : ℝ) * ((2 ^ 52 + Fr : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (s - 209) ∧
      ((2 ^ 52 + F : ℕ) : ℝ) * ((2 ^ 52 + Fr : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^
          (s - 209) ≤ 7903 / 10000 := by
  have hrel' : (F : ℝ) + 3 * Fr + s * 2 ^ 52 = 1501199875790164 + j := by exact_mod_cast hrel
  have hF' : (F : ℝ) < 2 ^ 52 := by exact_mod_cast hF
  have hFr' : (Fr : ℝ) < 2 ^ 52 := by exact_mod_cast hFr
  have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set x : ℝ := F / 2 ^ 52 with hx
  set y : ℝ := Fr / 2 ^ 52 with hy
  set γ : ℝ := (j - 4 / 3) / 2 ^ 52 with hγ
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; exact hF'.le
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by rw [hy, div_le_one (by positivity)]; exact hFr'.le
  have hγ0 : -(1 / 2 ^ 50) ≤ γ := by
    rw [hγ, le_div_iff₀ (by positivity)]
    norm_num
    linarith only [hj0]
  have hγ1 : γ ≤ 1 / 2 ^ 51 := by
    rw [hγ, show (1 : ℝ) / 2 ^ 51 = 2 / 2 ^ 52 by norm_num]
    exact div_le_div_of_nonneg_right (by linarith only [hj']) (by positivity)
  have hsy : 3 * y = 1 / 3 - s + γ - x + 1 / 3 - 1 / 3 := by
    rw [hx, hy, hγ]; field_simp; linarith only [hrel']
  have hy' : y = ((1 / 3 : ℝ) - s + γ - x) / 3 := by linarith only [hsy]
  have hpow : (((2 ^ 52 + F : ℕ) : ℝ)) * ((2 ^ 52 + Fr : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (s - 209) =
      (1 + x) * (1 + y) ^ 3 * 2 ^ (s - 1) := by
    have e1 : ((2 ^ 52 + F : ℕ) : ℝ) = 2 ^ 52 * (1 + x) := by
      rw [hx]; push_cast; field_simp; norm_num
    have e2 : ((2 ^ 52 + Fr : ℕ) : ℝ) = 2 ^ 52 * (1 + y) := by
      rw [hy]; push_cast; field_simp; norm_num
    rw [e1, e2, show (s - 209 : ℤ) = (s - 1) - 208 by ring, zpow_sub₀ (by norm_num)]
    field_simp
  rw [hpow, hy']
  rcases hs with rfl | rfl | rfl | rfl
  · have h := u_s0 x γ hx0 (by linarith only [hy0, hγ1, hy', hx0]) hγ0 hγ1
    norm_num at h ⊢
    constructor <;> linarith only [h.1, h.2]
  · have h := u_s1 x γ hx0 hx1 hγ0 hγ1
    norm_num at h ⊢
    constructor <;> linarith only [h.1, h.2]
  · have h := u_s2 x γ hx0 hx1 hγ0 hγ1
    norm_num at h ⊢
    constructor <;> linarith only [h.1, h.2]
  · have h := u_s3 x γ (by linarith only [hy1, hy', hγ0]) hx1 hγ0 hγ1
    norm_num at h ⊢
    constructor <;> linarith only [h.1, h.2]


/-- **The seed**: for a positive normal binary64 word `ib`, the word `magic - ⌊ib/3⌋` is a normal
binary64 `r`, and `x·r³ ∈ [0.6663, 0.7903]`. -/
theorem seed (ib : ℕ) (h1 : 2 ^ 52 ≤ ib) (h2 : ib < 2047 * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits ib : Binary64) ∧
      Fin64 (ExecFloat.Binary.ofNatBits (magic - ib / 3) : Binary64) ∧
      0 < val (ExecFloat.Binary.ofNatBits (magic - ib / 3) : Binary64) ∧
      6663 / 10000 ≤ val (ExecFloat.Binary.ofNatBits ib : Binary64) *
        val (ExecFloat.Binary.ofNatBits (magic - ib / 3) : Binary64) ^ 3 ∧
      val (ExecFloat.Binary.ofNatBits ib : Binary64) *
        val (ExecFloat.Binary.ofNatBits (magic - ib / 3) : Binary64) ^ 3 ≤ 7903 / 10000 := by
  have hm : magic = 0x553c71c71c71c71c := rfl
  obtain ⟨E, hE⟩ : ∃ E, E = ib / 2 ^ 52 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = ib % 2 ^ 52 := ⟨_, rfl⟩
  obtain ⟨Er, hEr⟩ : ∃ Er, Er = (magic - ib / 3) / 2 ^ 52 := ⟨_, rfl⟩
  obtain ⟨Fr, hFr⟩ : ∃ Fr, Fr = (magic - ib / 3) % 2 ^ 52 := ⟨_, rfl⟩
  have hib : ib = 0 + E * 2 ^ 52 + F := by omega
  have hwr : magic - ib / 3 = 0 + Er * 2 ^ 52 + Fr := by omega
  have hE0 : 0 < E := by omega
  have hE1 : E < 2047 := by omega
  have hF1 : F < 2 ^ 52 := by omega
  have hEr0 : 0 < Er := by omega
  have hEr1 : Er < 2047 := by omega
  have hFr1 : Fr < 2 ^ 52 := by omega
  obtain ⟨fa, va⟩ := val_ofNatBits_normal false E F hE0 hE1 hF1
  obtain ⟨fr, vr⟩ := val_ofNatBits_normal false Er Fr hEr0 hEr1 hFr1
  simp only [Bool.false_eq_true, ite_false, one_mul] at va vr
  have e1 := congrArg (fun w => (ExecFloat.Binary.ofNatBits w : Binary64)) hib
  have e2 := congrArg (fun w => (ExecFloat.Binary.ofNatBits w : Binary64)) hwr
  simp only at e1 e2
  rw [e1, e2]
  refine ⟨fa, fr, ?_, ?_⟩
  · rw [vr]; positivity
  have hrel : ((F : ℤ)) + 3 * Fr + ((E : ℤ) + 3 * Er - 4091) * 2 ^ 52 =
      1501199875790164 + ((ib % 3 : ℕ) : ℤ) := by omega
  have hs : ((E : ℤ) + 3 * Er - 4091) = 0 ∨ ((E : ℤ) + 3 * Er - 4091) = -1 ∨
      ((E : ℤ) + 3 * Er - 4091) = -2 ∨ ((E : ℤ) + 3 * Er - 4091) = -3 := by
    unfold magic at hwr; omega
  have hj : ib % 3 ≤ 2 := by omega
  have key := seed_real F Fr (ib % 3) ((E : ℤ) + 3 * Er - 4091) hF1 hFr1 hj hrel hs
  have hexp : (2 : ℝ) ^ ((E : ℤ) - 1075) * ((2 : ℝ) ^ ((Er : ℤ) - 1075)) ^ 3 =
      (2 : ℝ) ^ (((E : ℤ) + 3 * Er - 4091) - 209) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring
  have hfac : val (ExecFloat.Binary.ofNatBits (0 + E * 2 ^ 52 + F) : Binary64) *
      val (ExecFloat.Binary.ofNatBits (0 + Er * 2 ^ 52 + Fr) : Binary64) ^ 3 =
      ((2 ^ 52 + F : ℕ) : ℝ) * ((2 ^ 52 + Fr : ℕ) : ℝ) ^ 3 *
        (2 : ℝ) ^ (((E : ℤ) + 3 * Er - 4091) - 209) := by
    rw [va, vr, mul_pow, ← hexp]; ring
  rw [hfac]
  exact key

end Mathri.Cbrt.Magic
