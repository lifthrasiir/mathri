/-
The reduction of the binary32 `sinpi`, `cospi` and `tanpi`, for `0 ≤ a < 2^24`, in binary64:

    y  = (double)a · 128     (exact)
    kf = y + C               (C = 1.5·2^52: kf holds the integer K nearest to y)
    t  = y - (kf - C)        (exact: 128·a - K)

so `t` is exactly the argument `x·128/π - K` that the kernel of `sinf_cr` takes at `x = π·a`: the
reduction has no error. The low eight bits of the word of `kf` are `K mod 256`.

Also here: a finite binary64 word of value zero is `±0`, and the lower bounds of `|sin(π·a)|`,
`|cos(π·a)|` and `|sin(π·a)·cos(π·a)|` at binary32 points.
-/
module

public import Mathri.Sin.F32.CR.Fast
import Mathri.Sin.F32.CR.Fn
public import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `128.0`. -/
def w128 : Nat := 0x4060000000000000

/-- The reduction of `a`: `t` and `kf`, whose word holds the index. -/
def pfRed (a : Binary32) : Binary64 × Binary64 :=
  let y := extF a * (ExecFloat.Binary.ofNatBits w128 : Binary64)
  let kf := y + ExecFloat.Binary.ofNatBits wC
  (y - (kf - ExecFloat.Binary.ofNatBits wC), kf)

/-- The table index in the word of `kf`. -/
def pfIdx (kf : Binary64) : BitVec 32 := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits kf)).setWidth 32

set_option maxHeartbeats 1000000 in
/-- **The reduction is exact**: `t = 128·a - K` with `|128·a - K| ≤ 1/2`, and the index is
`K mod 256`. -/
theorem pfRed_spec {a : Binary32} (ha : F32.Fin32 a) (h0 : 0 ≤ F32.val a)
    (h24 : F32.val a < 2 ^ 24) :
    ∃ K : ℤ, 0 ≤ K ∧ (pfIdx (pfRed a).2).toNat % 256 = (K % 256).toNat ∧ Fin64 (pfRed a).1 ∧
      val (pfRed a).1 = 128 * F32.val a - K ∧ |128 * F32.val a - K| ≤ 1 / 2 := by
  obtain ⟨⟨-, -⟩, ⟨-, -⟩, ⟨-, -⟩, ⟨hCf, hCv⟩⟩ := crRed_consts
  obtain ⟨h128f, h128v⟩ := of_decodes (w := w128) (q := 128) (by decide +kernel)
  push_cast at hCv h128v
  obtain ⟨hadf, hadv⟩ := ext_spec ha
  set A := F32.val a with hA
  set ad := extF a
  set c128 : Binary64 := ExecFloat.Binary.ofNatBits w128
  set C : Binary64 := ExecFloat.Binary.ofNatBits wC
  have hgA := F32.onGrid_val ha
  -- y = 128·a exactly
  have hyg : OnGrid (A * 128) := by
    obtain ⟨n, e, hne, hn, he⟩ := hgA
    refine ⟨n, e + 7, ?_, by omega, by omega⟩
    rw [hA, hne, zpow_add₀ (by norm_num)]; norm_num; ring
  have hyb : |A * 128| ≤ 2 ^ 31 := by
    rw [abs_of_nonneg (by positivity)]; linarith
  have hyf : Fin64 (ad * c128) := mul_fin hadf h128f (by
    rw [hadv, h128v]; exact fin_le (by linarith only [hyb]))
  have hyv : val (ad * c128) = A * 128 := by
    rw [mul_val hyf, hadv, h128v]; exact roundAt_of_onGrid hyg
  set y := ad * c128 with hy
  -- kf = y + C, an integer N of [2^52, 2^53)
  have hkff : Fin64 (y + C) := add_fin hyf hCf (by
    rw [hyv, hCv]; refine fin_le ?_
    rw [abs_of_nonneg (by positivity)]
    have : A * 128 ≤ 2 ^ 31 := by linarith
    linarith)
  have hkfv : val (y + C) = Model.roundAt fmt (A * 128 + 6755399441055744) := by
    rw [add_val hkff, hyv, hCv]
  set kf := y + C with hkf
  have hkfn : |val kf - (A * 128 + 6755399441055744)| ≤ 1 / 2 := by
    rw [hkfv]
    set z := A * 128 + 6755399441055744 with hz
    have hz0 : (0 : ℝ) ≤ z := by positivity
    have hzb : z ≤ 6755399441055744 + 2 ^ 31 := by rw [hz]; linarith
    obtain ⟨n0, hn0⟩ : ∃ n0 : ℤ, |(n0 : ℝ) - z| ≤ 1 / 2 ∧ |n0| < 2 ^ 53 := by
      refine ⟨round z, by rw [abs_sub_comm]; exact abs_sub_round z, ?_⟩
      have h1 := abs_sub_round z
      have : |(round z : ℝ)| < 2 ^ 53 := by
        rw [abs_le] at h1; rw [abs_lt]
        constructor <;> linarith only [h1.1, h1.2, hz0, hzb]
      exact_mod_cast this
    exact (round_nearest (onGrid_int n0 hn0.2) z).trans hn0.1
  have hkfr : 4503599627370496 ≤ val kf ∧ val kf < 9007199254740992 := by
    rw [abs_le] at hkfn
    have : 0 ≤ A * 128 := by positivity
    constructor <;> linarith only [hkfn.1, hkfn.2, this, hA, h24]
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val kf = N := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hkff) 52 (by
      rw [abs_of_pos (by linarith only [hkfr.1])]; norm_num; linarith only [hkfr.1])
    exact ⟨n, by rw [hn]; norm_num⟩
  have hNr : 4503599627370496 ≤ N := by rw [hN] at hkfr; exact_mod_cast hkfr.1
  have hNr' : N < 9007199254740992 := by rw [hN] at hkfr; exact_mod_cast hkfr.2
  set K : ℤ := N - 6755399441055744 with hK
  have hKy : |A * 128 - K| ≤ 1 / 2 := by
    rw [hK]; push_cast; rw [← hN]
    rw [show A * 128 - (val kf - 6755399441055744) = -(val kf - (A * 128 + 6755399441055744)) by ring,
      abs_neg]
    exact hkfn
  have hK0 : 0 ≤ K := by
    have : (-1 : ℝ) < K := by
      rw [abs_le] at hKy; have : 0 ≤ A * 128 := by positivity
      linarith only [hKy.2, this]
    have : (-1 : ℤ) < K := by exact_mod_cast this
    omega
  have hKb : (K : ℝ) ≤ 2 ^ 31 + 1 := by
    rw [abs_le] at hKy; linarith only [hKy.1, hyb, abs_le.1 hyb]
  have hKz : |K| < 2 ^ 53 := by
    rw [abs_of_nonneg hK0]
    have : (K : ℝ) < 2 ^ 53 := by linarith only [hKb]
    exact_mod_cast this
  refine ⟨K, hK0, ?_, ?_⟩
  · -- the index
    have hw := toNatBits_int kf hkff N hN hNr hNr'
    unfold pfIdx
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h1 : ExecFloat.Binary.toNatBits kf % 2 ^ 64 % 2 ^ 32 % 256 =
        ExecFloat.Binary.toNatBits kf % 256 := by omega
    change ExecFloat.Binary.toNatBits kf % 2 ^ 64 % 2 ^ 32 % 256 = (K % 256).toNat
    rw [h1]
    omega
  -- k = kf - C = K exactly
  have hkf' : Fin64 (kf - C) := sub_fin hkff hCf (by
    rw [hCv, hN]; refine fin_le ?_
    have : (N : ℝ) - 6755399441055744 = K := by rw [hK]; push_cast; ring
    rw [this, abs_of_nonneg (by exact_mod_cast hK0)]; linarith only [hKb])
  have hkv : val (kf - C) = K := by
    rw [sub_val hkf', hCv, hN]
    have : (N : ℝ) - 6755399441055744 = K := by rw [hK]; push_cast; ring
    rw [this]; exact roundAt_of_onGrid (onGrid_int K hKz)
  -- t = y - k exactly
  have htg : OnGrid (A * 128 - K) := by
    by_cases hK0' : K = 0
    · rw [hK0']; simp only [Int.cast_zero, sub_zero]; exact hyg
    have hK1 : (1 : ℝ) ≤ K := by
      have : (1 : ℤ) ≤ K := by omega
      exact_mod_cast this
    have hA8 : (2 : ℝ) ^ (-8 : ℤ) ≤ |A| := by
      rw [abs_le] at hKy
      rw [abs_of_nonneg h0, show (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 by norm_num]
      linarith only [hKy.1, hK1]
    obtain ⟨n, hn⟩ := F32.exists_int_of_le hgA (-8) hA8
    refine ⟨n - K * 2 ^ 24, -24, ?_, ?_, by norm_num⟩
    · rw [hA, hn]; push_cast
      rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num,
        show (2 : ℝ) ^ (-31 : ℤ) = 1 / 2 ^ 31 by norm_num]
      field_simp; ring
    · have e : (A * 128 - K) * 2 ^ 24 = ((n - K * 2 ^ 24 : ℤ) : ℝ) := by
        rw [hA, hn]; push_cast
        rw [show (2 : ℝ) ^ (-31 : ℤ) = 1 / 2 ^ 31 by norm_num]
        field_simp; ring
      have : |((n - K * 2 ^ 24 : ℤ) : ℝ)| < 2 ^ 53 := by
        rw [← e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 24)]
        have := mul_le_mul_of_nonneg_right hKy (by norm_num : (0 : ℝ) ≤ 2 ^ 24)
        linarith only [this]
      exact_mod_cast this
  have htf : Fin64 (y - (kf - C)) := sub_fin hyf hkf' (by
    rw [hyv, hkv]; exact fin_le (by linarith only [hKy]))
  have htv : val (y - (kf - C)) = A * 128 - K := by
    rw [sub_val htf, hyv, hkv]; exact roundAt_of_onGrid htg
  refine ⟨htf, ?_, ?_⟩
  · change val (y - (kf - C)) = 128 * A - K
    rw [htv]; ring
  · rw [show 128 * A - K = A * 128 - K by ring]; exact hKy

/-! ## Zeros -/

open FloatLib.Floats.Formats.Flocq FloatLib.Numerics in
set_option linter.deprecated false in
/-- A word with a zero exponent field is `±fraction·2^-1074`. -/
private theorem model_abs_toReal_sub64 (x : Model fmt) (he : x.expField = 0) :
    |x.toReal| = x.fracField * 2 ^ (-1074 : ℤ) := by
  have h2047 : fmt.expAllOnesNat = 2047 := by decide
  have hms : FloatFormat.ieeeMinSubnormalExponent fmt = -1074 := by decide
  rw [Model.toReal_eq, Model.toDyadic?, if_pos fmt_ieee, Model.ieeeToDyadic?]
  have hc : (Model.IEEE.isNaN x || Model.IEEE.isInfinite x) = false := by
    simp only [Model.IEEE.isNaN, Model.IEEE.isInfinite, h2047, he]; simp
  rw [hc]
  simp only [Bool.false_eq_true, ite_false, he, hms, beq_self_eq_true, ite_true]
  have hsig : |(if x.signBit = true then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  cases hz : (x.fracField == 0)
  · simp only [Bool.false_eq_true, ite_false]
    rw [Model.Dyadic.toReal_mk]
    simp only [bpow, binaryRadix, Radix.toReal]
    rw [abs_mul, abs_mul, hsig, one_mul, Nat.abs_cast,
      abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ)) _)]
    norm_num
  · simp only [ite_true]
    rw [Model.Dyadic.toReal_mk]
    have : x.fracField = 0 := by simpa using hz
    simp [this]

/-- A finite binary64 word of value zero is `+0` or `-0`. -/
theorem eq_zero_word {t : Binary64} (ht : Fin64 t) (h0 : val t = 0) :
    t = ExecFloat.Binary.ofNatBits 0 ∨ t = ExecFloat.Binary.ofNatBits (2 ^ 63) := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel t = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits t = m.bits.toNat := by rw [← hm]; rfl
  have hv : val t = m.toReal := by rw [← hm]; rfl
  have hlt : m.bits.toNat < 2 ^ 64 := m.bits.isLt
  obtain ⟨-, hE, hF⟩ := fields_of_word m
  have hw : ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0 := by
    by_cases he : ExecFloat.Binary.toNatBits t / 2 ^ 52 % 2048 = 0
    · rw [hb] at he
      have h1 := model_abs_toReal_sub64 m (by rw [hE]; exact he)
      rw [← hv, h0, abs_zero, hF] at h1
      have h2 : ((m.bits.toNat % 2 ^ 52 : ℕ) : ℝ) = 0 := by
        have : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
        rcases mul_eq_zero.1 h1.symm with h | h
        · exact h
        · exact absurd h this.ne'
      have h3 : m.bits.toNat % 2 ^ 52 = 0 := by exact_mod_cast h2
      rw [hb]; omega
    · have := val_of_word t ht he
      rw [h0] at this
      have hp : (0 : ℝ) < ((2 ^ 52 + ExecFloat.Binary.toNatBits t % 2 ^ 52 : ℕ) : ℝ) := by positivity
      have hq : (0 : ℝ) < (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits t / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) :=
        by positivity
      exfalso
      split_ifs at this <;> nlinarith [mul_pos hp hq]
  have hw64 : ExecFloat.Binary.toNatBits t < 2 ^ 64 := by rw [hb]; exact hlt
  have : ExecFloat.Binary.toNatBits t = 0 ∨ ExecFloat.Binary.toNatBits t = 2 ^ 63 := by omega
  rcases this with h | h
  · left; rw [← h, ExecFloat.Binary.ofNatBits_toNatBits]
  · right; rw [← h, ExecFloat.Binary.ofNatBits_toNatBits]

/-! ## Lower bounds at binary32 points -/

/-- Jordan's inequality in half-turns. -/
theorem sin_pi_ge {r : ℝ} (h : |r| ≤ 1 / 2) : 2 * |r| ≤ |Real.sin (Real.pi * r)| := by
  have hp := Real.pi_pos
  have key : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 → 2 * s ≤ Real.sin (Real.pi * s) := by
    intro s hs0 hs1
    have := Real.mul_le_sin (x := Real.pi * s) (by positivity) (by nlinarith)
    rw [show 2 / Real.pi * (Real.pi * s) = 2 * s by field_simp] at this
    exact this
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr] at h ⊢
    exact (key r hr h).trans (le_abs_self _)
  · rw [abs_of_neg hr] at h ⊢
    have := key (-r) (by linarith) h
    rw [show Real.pi * -r = -(Real.pi * r) by ring, Real.sin_neg] at this
    exact this.trans (neg_le_abs _)

/-- A binary32 point is an integer multiple of `2^-149`. -/
private theorem grid149 {A : ℝ} (h : F32.OnGrid A) : ∃ z : ℤ, A = z * 2 ^ (-149 : ℤ) := by
  obtain ⟨n, e, rfl, -, he⟩ := h
  refine ⟨n * 2 ^ (e + 149).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2; omega

/-- A nonzero integer multiple of `2^e` is at least `2^e`. -/
theorem ge_of_mul_pow {r : ℝ} {z : ℤ} {e : ℤ} (hr : r = z * 2 ^ e) (h0 : r ≠ 0) :
    (2 : ℝ) ^ e ≤ |r| := by
  have hz : z ≠ 0 := by rintro rfl; simp at hr; exact h0 hr
  have : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rw [hr, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
  nlinarith [show (0 : ℝ) < 2 ^ e by positivity]

/-- `|sin(πa)·cos(πa)| ≥ 2^-148` at a binary32 point `a` that is not a multiple of `1/2`. -/
theorem sincos_pi_lower {A : ℝ} (hg : F32.OnGrid A) (hA : ∀ n : ℤ, 2 * A ≠ n) :
    1 / 2 ^ 148 ≤ |Real.sin (Real.pi * A)| * |Real.cos (Real.pi * A)| := by
  obtain ⟨z, hz⟩ := grid149 hg
  set n := round (2 * A)
  set r := 2 * A - n with hr
  have hr2 : |r| ≤ 1 / 2 := abs_sub_round _
  have hr0 : r ≠ 0 := by intro h; exact hA n (by linarith)
  have hrg : r = (z - n * 2 ^ 148 : ℤ) * 2 ^ (-148 : ℤ) := by
    rw [hr, hz]; push_cast
    rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num,
      show (2 : ℝ) ^ (-148 : ℤ) = 1 / 2 ^ 148 by norm_num]
    field_simp; ring
  have h1 := ge_of_mul_pow hrg hr0
  have h2 := sin_pi_ge hr2
  have e : Real.sin (Real.pi * A) * Real.cos (Real.pi * A) =
      Real.sin (Real.pi * r + n * Real.pi) / 2 := by
    have : Real.pi * r + n * Real.pi = 2 * (Real.pi * A) := by rw [hr]; ring
    rw [this, Real.sin_two_mul]; ring
  have hpm : |((-1 : ℝ)) ^ n| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
  rw [← abs_mul, e, Real.sin_add_int_mul_pi, abs_div, abs_mul, hpm, one_mul, abs_two]
  rw [show (2 : ℝ) ^ (-148 : ℤ) = 1 / 2 ^ 148 by norm_num] at h1
  linarith

/-- `|cos(πa)| ≥ 2^-24` at a binary32 point `0 ≤ a` that is not a multiple of `1/2`. -/
theorem cos_pi_lower {A : ℝ} (hg : F32.OnGrid A) (h0 : 0 ≤ A) (hA : ∀ n : ℤ, 2 * A ≠ n) :
    1 / 2 ^ 24 ≤ |Real.cos (Real.pi * A)| := by
  rcases lt_or_ge A (1 / 4) with hs | hs
  · have := sin_pi_ge (r := 1 / 2 - A) (by rw [abs_le]; constructor <;> linarith)
    rw [show Real.pi * (1 / 2 - A) = Real.pi / 2 - Real.pi * A by ring, Real.sin_pi_div_two_sub,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - A)] at this
    linarith
  · obtain ⟨z, hz⟩ := F32.exists_int_of_le hg (-2) (by
      rw [abs_of_nonneg h0]; norm_num; linarith)
    set m := round (A - 1 / 2)
    set r := A - 1 / 2 - m with hr
    have hr2 : |r| ≤ 1 / 2 := abs_sub_round _
    have hr0 : r ≠ 0 := by intro h; exact hA (2 * m + 1) (by push_cast; linarith)
    have hrg : r = (z - (2 * m + 1) * 2 ^ 24 : ℤ) * 2 ^ (-25 : ℤ) := by
      rw [hr, hz]; push_cast
      rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
      field_simp; ring
    have h1 := ge_of_mul_pow hrg hr0
    have h2 := sin_pi_ge hr2
    have e : Real.cos (Real.pi * A) = Real.cos (Real.pi * r + Real.pi / 2 + m * Real.pi) := by
      congr 1; rw [hr]; ring
    have hpm : |((-1 : ℝ)) ^ m| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
    rw [e, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two, abs_mul, hpm, one_mul, abs_neg]
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at h1
    linarith

end Mathri.Pi
