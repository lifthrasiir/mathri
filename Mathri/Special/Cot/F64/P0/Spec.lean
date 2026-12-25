/-
The faithful binary64 `cot`, `csc` and `sec` keep their promises (`ndFn_pole`, `ndFn_sec`), with no
axiom: from `2^-27` on the kernel is within one ulp after either reduction (`ndKer_ok`); below, `1/x`
is within `2^-54` relatively of `cot x` and `csc x`, half an ulp, so `RN(1/x)` is within one, and `1`
is within `2^-54` of `sec x`; for `|x| ≤ 2^-1024` the values of `cot` and `csc` lie beyond the largest
finite binary64.
-/
module

public import Mathri.Special.Cot.F64.P0.Fn
public import Mathri.Special.Cot.Spec
public import Mathri.Special.Sec.Spec
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
import Mathri.Real.SinTaylor
import Mathri.Sin.F64.Core
import Mathri.Cos.F64.Lower
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Cot

set_option exponentiation.threshold 2000

open Mathri.Sin Mathri.Cos Mathri.NoFma Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## Below `2^-27` -/

/-- `|F x - 1/x| ≤ 2^-54·|1/x|·(1 - 2^-10)` for `cot` and `csc`, `0 < |x| ≤ 2^-27`. -/
private theorem near_inv {k : Kind} (hk : k.odd = true) {x : ℝ} (h0 : x ≠ 0)
    (h1 : |x| ≤ 1 / 2 ^ 27) : |1 / x - k.F x| ≤ 1 / 2 ^ 55 * |1 / x| := by
  have hp : 0 < |x| := abs_pos.2 h0
  have h2 : |x| ^ 2 ≤ 1 / 2 ^ 54 := by
    have := pow_le_pow_left₀ hp.le h1 2
    rwa [show ((1 : ℝ) / 2 ^ 27) ^ 2 = 1 / 2 ^ 54 by norm_num] at this
  have hs := Mathri.Real.abs_sin_sub_self_le x
  have h3 : |x| ^ 3 = |x| * |x| ^ 2 := by ring
  have hs' : |Real.sin x - x| ≤ |x| * (|x| ^ 2 / 6) := by rw [h3] at hs; linarith only [hs]
  have hq : |x| * (|x| ^ 2 / 6) ≤ |x| * (1 / 2 ^ 54) :=
    mul_le_mul_of_nonneg_left (by linarith only [h2]) hp.le
  -- `|sin x| ≥ |x|·(1 - 2^-54)`
  have hS : |x| * (1 - 1 / 2 ^ 54) ≤ |Real.sin x| := by
    have := abs_sub_abs_le_abs_sub x (Real.sin x)
    rw [abs_sub_comm] at this
    linarith only [this, hs', hq]
  have hS0 : 0 < |Real.sin x| := lt_of_lt_of_le (mul_pos hp (by norm_num)) hS
  have hSne : Real.sin x ≠ 0 := abs_pos.1 hS0
  -- the numerator of `1/x - N/sin x = (sin x - x·N)/(x·sin x)`
  have hnum : |Real.sin x - x * k.N x| ≤ 101 / 300 * (|x| * |x| ^ 2) := by
    cases k
    · have c1 := Real.one_sub_sq_div_two_le_cos (x := x)
      have c2 := Real.cos_bound (x := x) (h1.trans (by norm_num))
      have e : Real.sin x - x * Real.cos x =
          (Real.sin x - (x - x ^ 3 / 6)) + x * x ^ 2 / 3 - x * (Real.cos x - (1 - x ^ 2 / 2)) := by
        ring
      have t := Mathri.Real.abs_sin_sub_taylor_le x 4
      have e4 : ∑ i ∈ Finset.range (4 + 1), iteratedDeriv i Real.sin 0 * x ^ i / (i.factorial : ℝ) =
          x - x ^ 3 / 6 := by
        simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
        simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient, Nat.factorial]
        ring
      have f5 : (((4 + 1).factorial : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
      rw [e4, f5] at t
      have a4 : |x| ^ 4 ≤ 1 / 2 ^ 54 * |x| ^ 2 := by
        have := mul_le_mul_of_nonneg_right h2 (sq_nonneg |x|)
        calc |x| ^ 4 = |x| ^ 2 * |x| ^ 2 := by ring
          _ ≤ _ := this
      have a5 : |x| ^ (4 + 1) ≤ 1 / 2 ^ 54 * (|x| * |x| ^ 2) := by
        have := mul_le_mul_of_nonneg_left a4 hp.le
        calc |x| ^ (4 + 1) = |x| * |x| ^ 4 := by ring
          _ ≤ |x| * (1 / 2 ^ 54 * |x| ^ 2) := this
          _ = _ := by ring
      have b1 : |x * (Real.cos x - (1 - x ^ 2 / 2))| ≤ 1 / 2 ^ 54 * (|x| * |x| ^ 2) := by
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_left (c2.trans (show |x| ^ 4 * (5 / 96) ≤ 1 / 2 ^ 54 * |x| ^ 2 by
          linarith only [a4, sq_nonneg |x|])) hp.le
        linarith only [this]
      have b2 : |x * x ^ 2 / 3| = |x| * |x| ^ 2 / 3 := by
        rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      show |Real.sin x - x * Real.cos x| ≤ _
      rw [e]
      have t1 := abs_sub (Real.sin x - (x - x ^ 3 / 6) + x * x ^ 2 / 3)
        (x * (Real.cos x - (1 - x ^ 2 / 2)))
      have t2 := abs_add_le (Real.sin x - (x - x ^ 3 / 6)) (x * x ^ 2 / 3)
      have p3 : 0 ≤ |x| * |x| ^ 2 := by positivity
      rw [b2] at t2
      linarith only [t1, t2, t, a5, b1, p3]
    · show |Real.sin x - x * 1| ≤ _
      rw [mul_one]
      have p3 : 0 ≤ |x| * |x| ^ 2 := by positivity
      linarith only [hs', p3]
    · exact absurd hk (by decide)
  have eF : 1 / x - k.F x = (Real.sin x - x * k.N x) / (x * Real.sin x) := by
    have : k.F x = k.N x / Real.sin x := by
      cases k
      · rfl
      · rfl
      · exact absurd hk (by decide)
    rw [this]; field_simp
  rw [eF, abs_div, abs_mul, abs_div, abs_one, div_le_iff₀ (mul_pos hp hS0)]
  have e2 : 1 / 2 ^ 55 * (1 / |x|) * (|x| * |Real.sin x|) = 1 / 2 ^ 55 * |Real.sin x| := by
    field_simp
  rw [e2]
  have h5 : 101 / 300 * (|x| * |x| ^ 2) ≤ 101 / 300 * (|x| * (1 / 2 ^ 54)) := by
    have := mul_le_mul_of_nonneg_left h2 hp.le
    linarith only [this]
  linarith only [hnum, h5, hS, hp]

/-- `1` is within one ulp of `sec x`, `|x| < 2^-27`. -/
private theorem sec_tiny {x : ℝ} (h1 : |x| < 1 / 2 ^ 27) :
    |1 - Mathri.Special.Sec.secR x| ≤ ulp (Mathri.Special.Sec.secR x) := by
  have c1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have c2 := Real.cos_le_one x
  have h2 : x ^ 2 ≤ 1 / 2 ^ 54 := by
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg x) h1.le 2
    rwa [show ((1 : ℝ) / 2 ^ 27) ^ 2 = 1 / 2 ^ 54 by norm_num] at this
  have hc : 1 - 1 / 2 ^ 55 ≤ Real.cos x := by linarith only [c1, h2]
  have hc0 : 0 < Real.cos x := by linarith only [hc, show (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 by norm_num]
  have l : 1 ≤ Mathri.Special.Sec.secR x := by unfold Mathri.Special.Sec.secR; rw [le_div_iff₀ hc0]; linarith only [c2]
  have u' : Mathri.Special.Sec.secR x ≤ 1 + 1 / 2 ^ 54 := by
    unfold Mathri.Special.Sec.secR; rw [div_le_iff₀ hc0]
    have := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 54)
    linarith only [this, show (1 : ℝ) ≤ (1 + 1 / 2 ^ 54) * (1 - 1 / 2 ^ 55) by norm_num]
  have hu := ulp_ge (Mathri.Special.Sec.secR x)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_nonneg (by linarith only [l])] at hu
  rw [abs_sub_comm, abs_of_nonneg (by linarith only [l])]
  linarith only [hu, u', l]

/-- A quotient up to the largest finite value is finite. -/
private theorem div_fin_max {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hb0 : val b ≠ 0)
    (hr : |val a / val b| ≤ (Model.posMaxFinite fmt).toReal) : Fin64 (a / b) := by
  unfold Fin64 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hDiv]
  refine Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ fmt_ieee ha hb ?_ hr
  cases hz : (ExecFloat.Binary.toModel b).isZero
  · rfl
  · exact absurd (Model.toReal_eq_zero_of_isZero _ hz) hb0

/-- The magnitude of a subnormal from its word. -/
private theorem abs_sub64 {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52) :
    |val x| = ((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ) := by
  have he : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 0 := by omega
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 52 = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by
    split_ifs <;> simp
  rw [val_of_word_sub x he, abs_mul, abs_mul, hs, one_mul, hm, abs_of_nonneg (by positivity),
    abs_of_pos (by positivity)]

/-! ## The dispatch -/

private theorem ax_nat (x : Binary64) : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
    0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]

private theorem c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
private theorem c2 : (0x3e40000000000000#64).toNat = 996 * 2 ^ 52 := rfl
private theorem c3 : (0x4050000000000000#64).toNat = 1029 * 2 ^ 52 := rfl
private theorem c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl

private theorem sign_nat (k : Kind) (x : Binary64) :
    (signWord k x).toNat < 2 ^ 63 ↔ (k.odd = true → ExecFloat.Binary.toNatBits x < 2 ^ 63) := by
  unfold signWord
  split_ifs with h
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]; simp [h]
  · rw [ax_nat]; simp only [h, Bool.false_eq_true, false_implies, iff_true]; omega

/-- `|sin x| ≥ 2^-61` from `2^-27` on. -/
private theorem sin_low {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    1 / 2 ^ 61 ≤ |Real.sin (val x)| := by
  by_cases h : 1 / 2 ^ 26 ≤ |val x|
  · exact d1_sin_lower (onGrid_val hx) h (abs_val_lt_1024 hx)
  · have h26 := (not_le.1 h).le
    have hs := Mathri.Real.abs_sin_sub_self_le (val x)
    have h3 : |val x| ^ 3 ≤ (1 / 2 ^ 26) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h26 3
    have h4 := abs_sub_abs_le_abs_sub (val x) (Real.sin (val x))
    rw [abs_sub_comm] at h4
    linarith only [hs, h3, h4, hlo, show (1 : ℝ) / 2 ^ 61 ≤ 1 / 2 ^ 27 - (1 / 2 ^ 26) ^ 3 / 6 by norm_num]

set_option maxRecDepth 10000 in
/-- **From `2^-27` on** the model is finite and within one ulp. -/
private theorem ndG_main (k : Kind) {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    (hk : NdKerOK k.F ker) {x : Binary64} (hx : Fin64 x)
    (ht : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52) :
    Fin64 (ndG k nfCWF ker x) ∧ |val (ndG k nfCWF ker x) - k.F (val x)| ≤ ulp (k.F (val x)) := by
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  have e27 : (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 := by norm_num
  have e7 : (2 : ℝ) ^ ((1029 : ℕ) - 1023 : ℤ) = 64 := by norm_num
  have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
  have hlo := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
  rw [e27] at hlo
  have hS := sin_low hx hlo
  have hC := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  unfold ndG
  dsimp only
  rw [ax_nat, c1, c2, c3, c4]
  simp only [hf1, ht, ↓reduceIte]
  by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1029 * 2 ^ 52
  · -- Cody–Waite
    simp only [hc, ↓reduceIte]
    have hhi := abs_lt_of_word hx (T := 1029) (by norm_num) (by omega)
    rw [e7] at hhi
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfCW_oks hx hlo hhi
    exact hk (cw_idx hidx) frh frl hh hl hrh0 hr hred hS hC
  -- Payne–Hanek
  simp only [hc, ↓reduceIte]
  obtain ⟨hlo7, hpos, hneg⟩ := le_abs_of_word hx (T := 1029) (by norm_num) (by omega)
  rw [e7] at hlo7
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ :=
    nfPH_spec hx (le_trans (by norm_num) hlo7)
  have hS' : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := (Kind.abs_D_abs .cot (val x)).symm ▸ hS
  have hC' : 1 / 2 ^ 61 ≤ |Real.cos (|val x|)| := by rwa [Real.cos_abs]
  obtain ⟨hf, he⟩ := hk hidx frh frl hh hl hrh0 (x := |val x|) hr hred hS' hC'
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left ((sign_nat k x).2 fun _ => hs)]
    rw [abs_of_nonneg (hpos hs)] at he
    exact ⟨hf, he⟩
  · have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
    rw [hn, k.F_neg] at he
    by_cases ho : k.odd = true
    · rw [ite_eq_right (fun h => hs ((sign_nat k x).1 h ho))]
      rw [ite_eq_left ho, ulp_neg] at he
      refine ⟨neg_fin hf, ?_⟩
      rw [val_neg hf, show -val (ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2) - k.F (val x) =
        -(val (ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2) - -k.F (val x)) by ring, abs_neg]
      exact he
    · rw [ite_eq_left ((sign_nat k x).2 fun h => absurd h ho)]
      rw [ite_eq_right ho] at he
      exact ⟨hf, he⟩

private theorem ndG_nan (k : Kind) (cw : Binary64 → Binary64 × Binary64 × Binary64)
    (ker : BitVec 32 → Binary64 → Binary64 → Binary64) {x : Binary64} (hx : ¬ Fin64 x) :
    ExecFloat.Binary.isNaN (ndG k cw ker x) = true := by
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
    by_contra h; exact hx ((fin_iff_word64 x).2 h)
  have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
    have := toNatBits_lt64 x; omega
  unfold ndG
  dsimp only
  rw [ax_nat, c1]
  simp only [hf1, ↓reduceIte]
  decide

set_option maxRecDepth 10000 in
/-- **Below `2^-27`**, `cot` and `csc`. -/
private theorem ndG_tiny {k : Kind} (ho : k.odd = true)
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {x : Binary64} (hx : Fin64 x)
    (h0 : val x ≠ 0) (ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52) :
    Close64 (ndG k nfCWF ker x) (k.F (val x)) 0 := by
  have e27 : (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 := by norm_num
  have hw := toNatBits_lt64 x
  have hhi := abs_lt_of_word hx (T := 996) (by norm_num) (by omega)
  rw [e27] at hhi
  have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
  have hn := near_inv ho h0 hhi.le
  have hp : 0 < |val x| := abs_pos.2 h0
  obtain ⟨sp, sn, -, -⟩ := val_word_sign x hx
  have hsgn : val x < 0 ↔ ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 :=
    ⟨fun h h' => absurd (sp h') (not_le.2 h), fun h => lt_of_le_of_ne (sn (not_lt.1 h)) h0⟩
  have hsw : (signWord k x).toNat < 2 ^ 63 ↔ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    rw [sign_nat]; simp [ho]
  have c5 : (0x0004000000000001#64).toNat = 2 ^ 50 + 1 := rfl
  unfold ndG tiny64
  dsimp only
  rw [ax_nat, c1, c2, c4, c5]
  simp only [hf1, ht, ho, ↓reduceIte]
  by_cases hv : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 50 + 1
  · -- the overflow
    simp only [hv, ↓reduceIte]
    have hle : |val x| ≤ 1 / 2 ^ 1024 := by
      rw [abs_sub64 (by omega)]
      have h1 : ((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) ≤ 2 ^ 50 := by
        exact_mod_cast (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 2 ^ 50)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ))
      refine h2.trans (le_of_eq ?_)
      rw [show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
        show (2 : ℝ) ^ 1074 = 2 ^ 50 * 2 ^ 1024 by rw [← pow_add]]
      field_simp
    have hbig : 2 ^ 1024 ≤ |1 / val x| := by
      rw [abs_div, abs_one, le_div_iff₀ hp]
      have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 ^ 1024)
      rwa [mul_one_div_cancel (by positivity)] at this
    -- `F` has the sign of `x`, and is almost as large as `1/x`
    have hF := abs_le.1 hn
    have hFa : (1 - 1 / 2 ^ 55) * 2 ^ 1024 ≤ |k.F (val x)| := by
      have := abs_sub_abs_le_abs_sub (1 / val x) (k.F (val x))
      have h3 := mul_le_mul_of_nonneg_left hbig (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 55)
      linarith only [this, hn, h3]
    have hFs : k.F (val x) < 0 ↔ val x < 0 := by
      constructor
      · intro h; by_contra h'
        have hx0 : 0 < val x := lt_of_le_of_ne (not_lt.1 h') (Ne.symm h0)
        have : 0 < 1 / val x := by positivity
        rw [abs_of_pos this] at hF
        linarith only [hF.2, h, this]
      · intro h
        have : 1 / val x < 0 := one_div_neg.2 h
        rw [abs_of_neg this] at hF
        linarith only [hF.1, this]
    refine Or.inr ⟨?_, ?_⟩
    · unfold infOf64
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · rw [ite_eq_right (fun h => hsgn.1 (hFs.1 h) hs)]
        simp only [hsw.2 hs, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rfl
      · rw [ite_eq_left (hFs.2 (hsgn.2 hs))]
        have hs' : ¬ (signWord k x).toNat < 2 ^ 63 := fun h => hs (hsw.1 h)
        simp only [hs', decide_false, Bool.not_false, ↓reduceIte]
        rfl
    · rw [zpow_zero, one_mul, max64_def]
      have hu := ulp_ge (k.F (val x))
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
      have e : (2 : ℝ) ^ 971 = 1 / 2 ^ 53 * 2 ^ 1024 := by
        rw [show (2 : ℝ) ^ 1024 = 2 ^ 53 * 2 ^ 971 by rw [← pow_add]]; field_simp
      rw [e]
      have hT : (0 : ℝ) < 2 ^ 1024 := by positivity
      generalize (2 : ℝ) ^ 1024 = T at *
      linarith only [hu, hFa, hT]
  · -- `1/x`
    simp only [hv, ↓reduceIte]
    refine Or.inl ?_
    obtain ⟨f1, v1⟩ := of_decodes (w := w1) (q := 1) (by decide +kernel)
    push_cast at v1
    have hlo : (1 + 1 / 2 ^ 50) * (1 / 2 ^ 1024) ≤ |val x| := by
      by_cases hsub : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
      · rw [abs_sub64 hsub]
        have h1 : (2 : ℝ) ^ 50 + 1 ≤ ((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) := by
          exact_mod_cast not_lt.1 hv
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ))
        refine le_trans (le_of_eq ?_) h2
        rw [show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
          show (2 : ℝ) ^ 1074 = 2 ^ 50 * 2 ^ 1024 by rw [← pow_add]]
        field_simp
      · have := (le_abs_of_word hx (T := 1) le_rfl (by omega)).1
        refine le_trans ?_ this
        rw [show ((1 : ℕ) : ℤ) - 1023 = -((1022 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
          show (2 : ℝ) ^ 1024 = 4 * 2 ^ 1022 by rw [show (1024 : ℕ) = 2 + 1022 by norm_num, pow_add]; norm_num,
          show (1 : ℝ) / (4 * 2 ^ 1022) = 1 / 4 * (2 ^ 1022)⁻¹ by rw [one_div, mul_inv, one_div]]
        have : (0 : ℝ) < (2 ^ 1022)⁻¹ := by positivity
        linarith only [this]
    have hinv : |1 / val x| ≤ (Model.posMaxFinite fmt).toReal := by
      rw [posMax_eq, abs_div, abs_one, div_le_iff₀ hp]
      have h2 := mul_le_mul_of_nonneg_left hlo
        (by positivity : (0 : ℝ) ≤ 9007199254740991 * 2 ^ (971 : ℤ))
      refine le_trans ?_ h2
      rw [show (971 : ℤ) = ((971 : ℕ) : ℤ) by norm_num, zpow_natCast,
        show (2 : ℝ) ^ 1024 = 2 ^ 53 * 2 ^ 971 by rw [← pow_add]]
      have hT : (0 : ℝ) < 2 ^ 971 := by positivity
      generalize (2 : ℝ) ^ 971 = T at *
      have e : 9007199254740991 * T * ((1 + 1 / 2 ^ 50) * (1 / (2 ^ 53 * T))) =
          9007199254740991 * (1 + 1 / 2 ^ 50) / 2 ^ 53 := by field_simp
      rw [e]; norm_num
    have fq := div_fin_max f1 hx h0 (by rw [v1]; exact hinv)
    refine ⟨fq, ?_⟩
    rw [div_val hx fq, v1, zpow_zero, one_mul]
    refine faithful (hn.trans ?_)
    have hu := ulp_ge (k.F (val x))
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
    have := abs_sub_abs_le_abs_sub (1 / val x) (k.F (val x))
    linarith only [hu, this, hn, abs_nonneg (1 / val x)]

private theorem w0 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0 : Binary64) = 0 := by
  decide
private theorem wn0 : ExecFloat.Binary.toNatBits
    (ExecFloat.Binary.ofNatBits 0x8000000000000000 : Binary64) = 0x8000000000000000 := by decide

/-! ## The programs -/

open Mathri.Sin.F64.TableData in
/-- The program of the kind `k`, on the table of the binary64 `sin` family; its kernel is printed once,
as the C function `tname`. -/
def fn64 (k : Kind) (tname name : String) : Fn1D :=
  ndFn k (nfCWIR (kerCall tname (ndKerIR k T.ws))) (kerCall tname (ndKerIR k T.ws)) name

open Mathri.Sin.F64.TableData in
private theorem fn64_run (k : Kind) (tname name : String) :
    (fn64 k tname name).run = ndG k nfCWF (ndKer k (nfCRKP T.ws)) := by
  have hki : D1KerIR (kerCall tname (ndKerIR k T.ws)) (ndKer k (nfCRKP T.ws)) :=
    kerCall_eval _ (ndKerIR_eval k _)
  exact funext (ndFn_run k (nfCWIR_eval hki) hki name)

/-- **`cot` and `csc` within one ulp.** -/
theorem fn64_pole {k : Kind} (ho : k.odd = true) (tname name : String) :
    PoleSpec64 k.F (fn64 k tname name).run 0 := by
  rw [fn64_run]
  refine ⟨fun x hx h0 => ?_, ?_, ?_, fun x hx => ndG_nan k _ _ hx⟩
  · by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52
    · exact ndG_tiny ho hx h0 ht
    · obtain ⟨f, e⟩ := ndG_main k (ndKer_ok k (nfCRKP_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok)) hx ht
      exact Or.inl ⟨f, by rw [zpow_zero, one_mul]; exact e⟩
  · unfold ndG tiny64 signWord
    simp only [ho, w0]
    rfl
  · unfold ndG tiny64 signWord
    simp only [ho, wn0]
    rfl

/-- **`sec` within one ulp.** -/
theorem fn64_sec (tname name : String) :
    Mathri.Special.Sec.SecSpec64 (fn64 .sec tname name).run 0 := by
  rw [fn64_run]
  refine ⟨fun x hx => ?_, fun x hx => ndG_nan .sec _ _ hx⟩
  rw [zpow_zero, one_mul]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 996 * 2 ^ 52
  · have hhi := abs_lt_of_word hx (T := 996) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 by norm_num] at hhi
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    obtain ⟨f1, v1⟩ := of_decodes (w := w1) (q := 1) (by decide +kernel)
    push_cast at v1
    have e : ndG .sec nfCWF (ndKer .sec (nfCRKP Mathri.Sin.F64.TableData.T.ws)) x =
        ExecFloat.Binary.ofNatBits w1 := by
      unfold ndG tiny64
      dsimp only
      rw [ax_nat, c1, c2]
      simp only [hf1, ht, ↓reduceIte, Kind.odd, Bool.false_eq_true]
    rw [e, v1]
    exact ⟨f1, sec_tiny hhi⟩
  · exact ndG_main .sec (ndKer_ok .sec (nfCRKP_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok)) hx ht

end Mathri.Special.Cot
