/-
**`rgamma` within 4 ulp** (`Mathri.Special.Rgamma.F64.rgdFn_spec`): the program of `Mathri.Special.Rgamma.F64.Fn` on each of
its paths.
-/
module

public import Mathri.Special.Rgamma.F64.Fn
import Mathri.Special.Rgamma.F64.Real
import Mathri.Special.Rgamma.F64.Err
import Mathri.Tgamma.F64.Red
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Bits
import Mathri.F64.Special
import Mathri.F64.EFT
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Rgamma.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem absW_nat (x : Binary64) : (absW x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
  word64_abs_toNat x

private theorem k64 {w : ℕ} {q : ℚ} (h : Fin64 (f64w w) ∧ val (f64w w) = (q : ℝ)) :
    Fin64 (d64 w) ∧ val (d64 w) = (q : ℝ) := h

private theorem one_spec : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  obtain ⟨f, e⟩ : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = ((1 : ℚ) : ℝ) :=
    of_decodes (by decide +kernel)
  exact ⟨f, by rw [e]; norm_num⟩

/-- `x < -c` on the word, `c` that of a normal number. -/
theorem neg_word {x : Binary64} (fx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 ≤ c) (hc' : c < 2 ^ 63) :
    2 ^ 63 + c < ExecFloat.Binary.toNatBits x ↔ val x < -wordAbs c := by
  have h64 := toNatBits_lt64 x
  obtain ⟨hs1, hs2, -, -⟩ := val_word_sign x fx
  obtain ⟨c1, c2, c3⟩ := word_cmp fx hc
  have hp := wordAbs_pos c
  constructor
  · intro h
    have h1 := c3 (by omega)
    rw [abs_of_nonpos (hs2 (by omega))] at h1
    linarith only [h1]
  · intro h
    by_contra hn
    by_cases h0 : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have := hs1 h0; linarith only [this, h, hp]
    · have h1 : |val x| ≤ wordAbs c := by
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 63) c with h' | h'
        · exact (c1 h').le
        · exact (c2 (by omega)).le
      linarith only [(abs_le.1 h1).1, h]

/-- The sign of an overflow. -/
theorem sInf_eq {x : Binary64} (fx : Fin64 x) (h : val x < -128) (hni : ∀ j : ℤ, val x ≠ j) :
    sInf x = infOf64 (rgammaR (val x)) := by
  have hM : |val x| ≤ 2 ^ 52 := by
    by_contra hc
    rw [not_le] at hc
    obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val fx) 52 (le_trans (by norm_num) hc.le)
    exact hni k (by rw [hk]; norm_num)
  have hp := parD_spec fx (by linarith only [h]) hM hni
  unfold sInf infOf64 rgammaR
  by_cases hs : Real.Gamma (val x) < 0
  · rw [ite_eq_left (hp.2 hs), ite_eq_left (inv_lt_zero.2 hs)]; rfl
  · rw [ite_eq_right (fun h' => hs (hp.1 h')), ite_eq_right (fun h' => hs (inv_lt_zero.1 h'))]; rfl

theorem ulp_pos (v : ℝ) : 0 < ulp v := lt_of_lt_of_le (two_zpow_pos _) (ulp64_ge_min v)

/-- An overflow, from `2^1024` on. -/
theorem sInf_close {x : Binary64} (fx : Fin64 x) (h : val x < -128) (hni : ∀ j : ℤ, val x ≠ j)
    (hb : 2 ^ 1024 ≤ |rgammaR (val x)| + 2 ^ (2 : ℤ) * ulp (rgammaR (val x))) :
    Close64 (sInf x) (rgammaR (val x)) 2 := by
  refine Or.inr ⟨sInf_eq fx h hni, ?_⟩
  rw [max64]
  have : (0 : ℝ) < 2 ^ 971 := by positivity
  generalize (2 : ℝ) ^ 971 = Q at *
  linarith only [hb, this]

/-- The integers are multiples of `2^-s` for the numbers of magnitude `2^E` and more. -/
theorem grid_int {x : Binary64} (fx : Fin64 x) {E : ℤ} {s : ℕ} (hE : E - 52 = -(s : ℤ))
    (h : (2 : ℝ) ^ E ≤ |val x|) : ∃ k : ℤ, val x = k / 2 ^ s := by
  obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val fx) E h
  exact ⟨k, by rw [hk, hE, zpow_neg, zpow_natCast, div_eq_mul_inv]⟩

/-- Left of `-256`. -/
theorem far_close {x : Binary64} (fx : Fin64 x) (h : val x < -256) (hni : ∀ j : ℤ, val x ≠ j) :
    Close64 (sInf x) (rgammaR (val x)) 2 := by
  refine sInf_close fx (by linarith only [h]) hni ?_
  obtain ⟨k, hk⟩ := grid_int fx (E := 8) (s := 44) (by norm_num) (by
    rw [abs_of_neg (by linarith only [h])]; norm_num; linarith only [h])
  have hG := gamma_far64 hk h.le hni
  have g0 : Real.Gamma (val x) ≠ 0 := Real.Gamma_ne_zero fun m hm => hni (-(m : ℤ)) (by
    rw [hm]; push_cast; ring)
  have h2 : (2 : ℝ) ^ 1100 ≤ |rgammaR (val x)| := by
    rw [rgammaR, abs_inv, le_inv_comm₀ (by positivity) (abs_pos.2 g0)]
    rwa [one_div] at hG
  have h3 : (2 : ℝ) ^ 1024 ≤ 2 ^ 1100 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h4 : 0 ≤ (2 : ℝ) ^ (2 : ℤ) * ulp (rgammaR (val x)) :=
    mul_nonneg (by positivity) (ulp_pos _).le
  linarith only [h2, h3, h4]

/-- `x + 1`, exact. -/
theorem add_one {x : Binary64} (fx : Fin64 x) (h1 : -256 ≤ val x) (h2 : val x < -128) :
    Fin64 (x + d64 0x3ff0000000000000) ∧ val (x + d64 0x3ff0000000000000) = val x + 1 := by
  obtain ⟨f1, v1⟩ := one_spec
  have ha : |val x| = -val x := abs_of_neg (by linarith only [h2])
  have g := Tgamma.sub_int_grid (onGrid_val fx) (M := -1) (E := 7) (by norm_num) (by norm_num)
    (fun _ => by rw [ha]; norm_num; linarith only [h2])
    (by norm_num; rw [abs_le]; constructor <;> linarith only [h1, h2])
  push_cast at g
  rw [sub_neg_eq_add] at g
  have f : Fin64 (x + d64 0x3ff0000000000000) := add_fin fx f1 (by
    rw [v1]
    refine le_trans ?_ (big_le (m := 9) (by norm_num))
    rw [abs_le]; norm_num; constructor <;> linarith only [h1, h2])
  exact ⟨f, by rw [add_exact f (by rw [v1]; exact g), v1]⟩

theorem close_fin_or {y : Binary64} {g : ℝ} (hy : Close64 y g 0) (hg : |g| ≤ 2 ^ 1020) :
    Fin64 y ∧ |val y - g| ≤ ulp g := by
  rcases hy with ⟨f, h⟩ | ⟨-, h⟩
  · rw [zpow_zero, one_mul] at h; exact ⟨f, h⟩
  · exfalso
    have h1 := ulp64_le g
    rw [max64, zpow_zero, one_mul] at h
    have b1 : (1 : ℝ) / 2 ^ 1074 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have e1 : (2 : ℝ) ^ 1024 = 16 * 2 ^ 1020 := by
      rw [show 1024 = 4 + 1020 by norm_num, pow_add]; norm_num
    have e2 : (2 : ℝ) ^ 971 ≤ 2 ^ 1020 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have e3 : (1 : ℝ) ≤ 2 ^ 1020 := one_le_pow₀ (by norm_num)
    rw [e1] at h
    generalize (2 : ℝ) ^ 1020 = P at *
    generalize (2 : ℝ) ^ 971 = Q at *
    generalize (1 : ℝ) / 2 ^ 1074 = R at *
    norm_num at h1
    linarith only [h, h1, b1, e2, e3, hg]

/-- **From `-256` to `-128`.** -/
theorem left_close {x y : Binary64} (fx : Fin64 x) (h1 : -256 ≤ val x) (h2 : val x < -128)
    (hni : ∀ j : ℤ, val x ≠ j) (hy : Close64 y (Real.Gamma (val x + 1)) 0) :
    Close64 (leftF y x) (rgammaR (val x)) 2 := by
  obtain ⟨fz, vz⟩ := add_one fx h1 h2
  have hni' : ∀ j : ℤ, val x + 1 ≠ j := fun j hj => hni (j - 1) (by push_cast; linarith only [hj])
  obtain ⟨k, hk⟩ := grid_int fz (E := 6) (s := 46) (by norm_num) (by
    rw [vz, abs_of_neg (by linarith only [h2])]; norm_num; linarith only [h2])
  rw [vz] at hk
  have hg1 := gamma_le_one64 hk (by linarith only [h2]) hni'
  have g0 : Real.Gamma (val x + 1) ≠ 0 := Real.Gamma_ne_zero fun m hm => hni' (-(m : ℤ)) (by
    rw [hm]; push_cast; ring)
  have hx0 : val x ≠ 0 := by intro h; rw [h] at h2; norm_num at h2
  have hv : rgammaR (val x) = val x / Real.Gamma (val x + 1) := by
    rw [rgammaR, Real.Gamma_add_one hx0]
    rw [Real.Gamma_add_one hx0] at g0
    have := right_ne_zero_of_mul g0
    field_simp
  obtain ⟨fy, ey⟩ := close_fin_or hy (hg1.trans (one_le_pow₀ (by norm_num)))
  set g := Real.Gamma (val x + 1) with hgd
  have ga : 0 < |g| := abs_pos.2 g0
  have hxa : |val x| = -val x := abs_of_neg (by linarith only [h2])
  have hx1 : 128 ≤ |val x| := by rw [hxa]; linarith only [h2]
  have hx2 : |val x| ≤ 256 := by rw [hxa]; linarith only [h1]
  have hva : |rgammaR (val x)| * |g| = |val x| := by
    rw [hv, abs_div]; field_simp
  have hu := ulp_pos (rgammaR (val x))
  have hun := ulp_ge (rgammaR (val x))
  have p1018 : (0 : ℝ) < 1 / 2 ^ 1018 := by positivity
  have e74 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 4 * (1 / 2 ^ 1018) := by
    rw [show (1 : ℝ) / 4 = 1 / 2 ^ 2 by norm_num, one_div_mul_one_div, ← pow_add]
    apply one_div_le_one_div_of_le (by positivity); exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have w1 : wordAbs 0x0050000000000000 = 1 / 2 ^ 1018 := by
    unfold wordAbs
    norm_num
  have hul := ulp64_le g
  unfold leftF
  rw [absW_nat, show (0x0050000000000000#64).toNat = 0x0050000000000000 from rfl]
  split_ifs with c1 c2
  · -- the overflow by `y`
    refine sInf_close fx h2 hni ?_
    have h3 := (word_cmp fy (c := 0x0050000000000000) (by norm_num)).1 c1
    rw [w1] at h3
    have h4 := abs_sub_abs_le_abs_sub g (val y)
    rw [abs_sub_comm] at h4
    have h5 : |g| ≤ 3 / 2 * (1 / 2 ^ 1018) := by
      generalize (1 : ℝ) / 2 ^ 1018 = β at *
      generalize (1 : ℝ) / 2 ^ 1074 = γ at *
      norm_num at hul
      linarith only [h3, h4, ey, hul, e74, p1018]
    have h6 : 128 ≤ |rgammaR (val x)| * (3 / 2 * (1 / 2 ^ 1018)) := by
      calc (128 : ℝ) ≤ |val x| := hx1
        _ = |rgammaR (val x)| * |g| := hva.symm
        _ ≤ _ := by gcongr
    have h7 : (2 : ℝ) ^ 1018 * 128 ≤ |rgammaR (val x)| * (3 / 2) := by
      have p : (0 : ℝ) < 2 ^ 1018 := by positivity
      rw [show |rgammaR (val x)| * (3 / 2 * (1 / 2 ^ 1018)) = |rgammaR (val x)| * (3 / 2) / 2 ^ 1018 by ring,
        le_div_iff₀ p] at h6
      linarith only [h6]
    have e : (2 : ℝ) ^ 1024 = 64 * 2 ^ 1018 := by
      rw [show 1024 = 6 + 1018 by norm_num, pow_add]; norm_num
    rw [e]
    have : 0 ≤ (2 : ℝ) ^ (2 : ℤ) * ulp (rgammaR (val x)) := mul_nonneg (by positivity) hu.le
    have p : (0 : ℝ) < 2 ^ 1018 := by positivity
    generalize (2 : ℝ) ^ 1018 = P at *
    linarith only [h7, this, abs_nonneg (rgammaR (val x)), p]
  all_goals
    have h3 : 1 / 2 ^ 1018 ≤ |val y| := by
      rw [← w1]
      obtain ⟨-, d2, d3⟩ := word_cmp fy (c := 0x0050000000000000) (by norm_num)
      rcases Nat.lt_or_eq_of_le (not_lt.1 c1) with h' | h'
      · exact (d3 h').le
      · exact (d2 h'.symm).ge
    have h4 := abs_sub_abs_le_abs_sub (val y) g
    have hgl : 1 / 2 ^ 1019 ≤ |g| := by
      have e1 : (1 : ℝ) / 2 ^ 1018 = 2 * (1 / 2 ^ 1019) := by rw [pow_succ 2 1018]; field_simp
      have e2 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 4 * (1 / 2 ^ 1019) := by
        rw [show (1 : ℝ) / 4 = 1 / 2 ^ 2 by norm_num, one_div_mul_one_div, ← pow_add]
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      have p : (0 : ℝ) < 1 / 2 ^ 1019 := by positivity
      rw [e1] at h3
      generalize (1 : ℝ) / 2 ^ 1019 = β at *
      generalize (1 : ℝ) / 2 ^ 1074 = γ at *
      norm_num at hul
      linarith only [h3, h4, ey, hul, e2, p]
    have hr := relT hgl ey
    obtain ⟨f16, v16⟩ : Fin64 (d64 0x3fb0000000000000) ∧ val (d64 0x3fb0000000000000) = ((1 / 16 : ℚ) : ℝ) :=
      of_decodes (by decide +kernel)
    push_cast at v16
    have hgr : OnGrid (val x * val (d64 0x3fb0000000000000)) := by
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) 7 (by norm_num; exact hx1)
      have hn2 : |n| < 2 ^ 54 := by
        have : |(n : ℝ)| * 2 ^ ((7 : ℤ) - 52) ≤ 256 := by
          rw [← abs_of_pos (two_zpow_pos ((7 : ℤ) - 52)), ← abs_mul, ← hn]; exact hx2
        have : |(n : ℝ)| ≤ 2 ^ 53 := by norm_num at this ⊢; linarith only [this]
        have : |n| ≤ 2 ^ 53 := by exact_mod_cast this
        omega
      have hn3 : |n| ≤ 2 ^ 53 := by
        have : |(n : ℝ)| * 2 ^ ((7 : ℤ) - 52) ≤ 256 := by
          rw [← abs_of_pos (two_zpow_pos ((7 : ℤ) - 52)), ← abs_mul, ← hn]; exact hx2
        have : |(n : ℝ)| ≤ 2 ^ 53 := by norm_num at this ⊢; linarith only [this]
        exact_mod_cast this
      have := onGrid_of_int_le n (7 - 52 - 4) hn3 (by norm_num)
      rw [hn, v16]
      convert this using 1
      norm_num; ring
    have fa : Fin64 (x * d64 0x3fb0000000000000) := mul_fin fx f16 (by
      rw [v16, abs_mul]
      refine le_trans ?_ (big_le (m := 10) (by norm_num))
      norm_num; linarith only [hx2])
    have va : val (x * d64 0x3fb0000000000000) = val x / 16 := by rw [mul_exact fa hgr, v16]; ring
    obtain ⟨y0, hq⟩ := quotR (A := val x / 16) (a := val x / 16) (B := val y) (b := g) (e := 0)
      (f := 9 / 2 ^ 55) le_rfl (by positivity) (by positivity) (by norm_num) g0 (by simp) hr
    have hq2 : val x / 16 / g = rgammaR (val x) / 16 := by rw [hv]; ring
    rw [hq2] at hq
    have hv0 := abs_nonneg (rgammaR (val x))
    have hv1 : 128 ≤ |rgammaR (val x)| := by
      calc (128 : ℝ) ≤ |val x| := hx1
        _ = |rgammaR (val x)| * |g| := hva.symm
        _ ≤ |rgammaR (val x)| * 1 := by gcongr
        _ = _ := mul_one _
    have fq : Fin64 (x * d64 0x3fb0000000000000 / y) := div_fin fa fy y0 (by
      rw [va, abs_div, div_le_iff₀ (abs_pos.2 y0)]
      have e1 : (2 : ℝ) ^ 1023 * (1 / 2 ^ 1018) = 32 := by
        rw [show 1023 = 5 + 1018 by norm_num, pow_add]; field_simp; norm_num
      have e2 : (2 : ℝ) ^ 1023 * (1 / 2 ^ 1018) ≤ 2 ^ (1023 : ℤ) * |val y| := by
        rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_cast]; gcongr
      rw [e1] at e2
      refine le_trans ?_ e2
      rw [abs_div]; norm_num; linarith only [hx2])
    have h5 : |16 * val (x * d64 0x3fb0000000000000 / y) - rgammaR (val x)| ≤
        15 / 2 ^ 55 * |rgammaR (val x)| := by
      rw [div_val fy fq, va]
      have k1 := rn64 (val x / 16 / val y)
      have k2 := abs_sub_abs_le_abs_sub (val x / 16 / val y) (rgammaR (val x) / 16)
      have k3 := abs_sub_le (Model.roundAt fmt (val x / 16 / val y)) (val x / 16 / val y)
        (rgammaR (val x) / 16)
      have e1 : |rgammaR (val x) / 16| = |rgammaR (val x)| / 16 := by
        rw [abs_div]; norm_num
      have e2 : 16 * Model.roundAt fmt (val x / 16 / val y) - rgammaR (val x) =
          16 * (Model.roundAt fmt (val x / 16 / val y) - rgammaR (val x) / 16) := by ring
      rw [e2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      rw [e1] at hq k2
      have b1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90 := by
        apply one_div_le_one_div_of_le (by positivity); exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      generalize (1 : ℝ) / 2 ^ 1000 = β at *
      norm_num at hq k1 b1 ⊢
      linarith only [hq, k1, k2, k3, b1, hv1]
  · -- the regular case
    have h6 : |val (x * d64 0x3fb0000000000000 / y)| < 2 ^ (1020 : ℤ) := by
      rw [absW_nat, show (0x7fb0000000000000#64).toNat = 0x7fb0000000000000 from rfl] at c2
      have := (word_cmp fq (c := 0x7fb0000000000000) (by norm_num)).1 c2
      rwa [show wordAbs 0x7fb0000000000000 = 2 ^ (1020 : ℤ) by
        unfold wordAbs
        rw [show (2 : ℝ) ^ (1020 : ℤ) = 2 ^ (52 : ℤ) * 2 ^ (968 : ℤ) by
          rw [← zpow_add₀ (by norm_num)]; norm_num]
        norm_num] at this
    obtain ⟨fm, vm⟩ := mul16 fq h6
    refine Or.inl ⟨fm, ?_⟩
    rw [vm]
    norm_num at h5 hun ⊢
    linarith only [h5, hun, hv0, hu]
  · -- the overflow of the quotient
    refine sInf_close fx h2 hni ?_
    have h6 : 2 ^ 1020 ≤ |val (x * d64 0x3fb0000000000000 / y)| := by
      rw [absW_nat, show (0x7fb0000000000000#64).toNat = 0x7fb0000000000000 from rfl] at c2
      obtain ⟨-, d2, d3⟩ := word_cmp fq (c := 0x7fb0000000000000) (by norm_num)
      rw [show wordAbs 0x7fb0000000000000 = 2 ^ 1020 by
        unfold wordAbs
        rw [show (2 : ℝ) ^ 1020 = 2 ^ 52 * 2 ^ 968 by rw [← pow_add]]
        norm_num] at d2 d3
      rcases Nat.lt_or_eq_of_le (not_lt.1 c2) with h' | h'
      · exact (d3 h').le
      · exact (d2 h'.symm).ge
    have h7 := abs_sub_abs_le_abs_sub (16 * val (x * d64 0x3fb0000000000000 / y)) (rgammaR (val x))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at h7
    have e : (2 : ℝ) ^ 1024 = 16 * 2 ^ 1020 := by
      rw [show 1024 = 4 + 1020 by norm_num, pow_add]; norm_num
    rw [e]
    generalize (2 : ℝ) ^ 1020 = P at *
    norm_num at h5 hun ⊢
    linarith only [h5, h6, h7, hun, hv0, hu]

/-- `x - k`, exact, `171 < x < 179`. -/
private theorem sub_k {x : Binary64} (fx : Fin64 x) (h1 : 171 < val x) (h2 : val x < 179) {w k : ℕ}
    (hw : Fin64 (d64 w) ∧ val (d64 w) = ((k : ℚ) : ℝ)) (hk : k ≤ 8) :
    Fin64 (x - d64 w) ∧ val (x - d64 w) = val x - k := by
  obtain ⟨f1, v1⟩ := hw
  rw [Rat.cast_natCast] at v1
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have k8 : (k : ℝ) ≤ 8 := by exact_mod_cast hk
  have ha : |val x| = val x := abs_of_pos (by linarith only [h1])
  have g := Tgamma.sub_int_grid (onGrid_val fx) (M := k) (E := 7) (by norm_num) (by norm_num)
    (fun _ => by rw [ha]; norm_num; linarith only [h1])
    (by norm_num; rw [abs_le]; constructor <;> linarith only [h1, h2, k0, k8])
  push_cast at g
  have f : Fin64 (x - d64 w) := sub_fin fx f1 (by
    rw [v1]
    refine le_trans ?_ (big_le (m := 9) (by norm_num))
    rw [abs_le]; norm_num; constructor <;> linarith only [h1, h2, k0, k8])
  exact ⟨f, by rw [sub_exact f (by rw [v1]; exact g), v1]⟩

/-- The product of the eight factors. -/
theorem prod8_spec {x : Binary64} (fx : Fin64 x) (h1 : 171 < val x) (h2 : val x < 179) :
    let P := ((val x - 1) * (val x - 2)) * ((val x - 3) * (val x - 4)) *
      (((val x - 5) * (val x - 6)) * ((val x - 7) * (val x - 8)))
    Fin64 (prod8 x) ∧ 1 ≤ |P| ∧ |P| ≤ 2 ^ 64 ∧ |val (prod8 x) - P| ≤ 9 / 2 ^ 53 * |P| := by
  obtain ⟨f1, e1⟩ := sub_k fx h1 h2 (w := 0x3ff0000000000000) (k := 1) (of_decodes (by decide +kernel)) (by norm_num)
  obtain ⟨f2, e2⟩ := sub_k fx h1 h2 (w := 0x4000000000000000) (k := 2) (of_decodes (by decide +kernel)) (by norm_num)
  obtain ⟨f3, e3⟩ := sub_k fx h1 h2 (w := 0x4008000000000000) (k := 3) (of_decodes (by decide +kernel)) (by norm_num)
  obtain ⟨f4, e4⟩ := sub_k fx h1 h2 (w := 0x4010000000000000) (k := 4) (of_decodes (by decide +kernel)) (by norm_num)
  obtain ⟨f5, e5⟩ := sub_k fx h1 h2 (w := 0x4014000000000000) (k := 5) (of_decodes (by decide +kernel)) (by norm_num)
  obtain ⟨f6, e6⟩ := sub_k fx h1 h2 (w := 0x4018000000000000) (k := 6) (of_decodes (by decide +kernel)) (by norm_num)
  obtain ⟨f7, e7⟩ := sub_k fx h1 h2 (w := 0x401c000000000000) (k := 7) (of_decodes (by decide +kernel)) (by norm_num)
  obtain ⟨f8, e8⟩ := sub_k fx h1 h2 (w := 0x4020000000000000) (k := 8) (of_decodes (by decide +kernel)) (by norm_num)
  push_cast at e1 e2 e3 e4 e5 e6 e7 e8
  have b : ∀ k : ℝ, 0 ≤ k → k ≤ 8 → 1 ≤ |val x - k| ∧ |val x - k| ≤ 2 ^ 8 := fun k h h' => by
    rw [abs_of_pos (by linarith only [h1, h'])]
    norm_num
    constructor <;> linarith only [h1, h2, h, h']
  have m : ∀ {a b B C : ℝ}, 1 ≤ |a| ∧ |a| ≤ B → 1 ≤ |b| ∧ |b| ≤ C → 1 ≤ |a * b| ∧ |a * b| ≤ B * C :=
    fun {a b B C} h h' => by
      rw [abs_mul]
      exact ⟨one_le_mul_of_one_le_of_one_le h.1 h'.1,
        mul_le_mul h.2 h'.2 (abs_nonneg _) ((abs_nonneg _).trans h.2)⟩
  have z : ∀ {A a : ℝ}, A = a → |A - a| ≤ 0 * |a| := fun h => by rw [h]; simp
  have m12 := m (b 1 (by norm_num) (by norm_num)) (b 2 (by norm_num) (by norm_num))
  have m34 := m (b 3 (by norm_num) (by norm_num)) (b 4 (by norm_num) (by norm_num))
  have m56 := m (b 5 (by norm_num) (by norm_num)) (b 6 (by norm_num) (by norm_num))
  have m78 := m (b 7 (by norm_num) (by norm_num)) (b 8 (by norm_num) (by norm_num))
  have ma := m m12 m34
  have mb := m m56 m78
  have mm := m ma mb
  have p1 := mulR f1 f2 le_rfl le_rfl (by positivity) (by positivity) (b 1 (by norm_num) (by norm_num)).1
    (b 2 (by norm_num) (by norm_num)).1 (m12.2.trans (by norm_num)) (z e1) (z e2)
  have p2 := mulR f3 f4 le_rfl le_rfl (by positivity) (by positivity) (b 3 (by norm_num) (by norm_num)).1
    (b 4 (by norm_num) (by norm_num)).1 (m34.2.trans (by norm_num)) (z e3) (z e4)
  have p3 := mulR f5 f6 le_rfl le_rfl (by positivity) (by positivity) (b 5 (by norm_num) (by norm_num)).1
    (b 6 (by norm_num) (by norm_num)).1 (m56.2.trans (by norm_num)) (z e5) (z e6)
  have p4 := mulR f7 f8 le_rfl le_rfl (by positivity) (by positivity) (b 7 (by norm_num) (by norm_num)).1
    (b 8 (by norm_num) (by norm_num)).1 (m78.2.trans (by norm_num)) (z e7) (z e8)
  have q1 := mulR p1.1 p2.1 (by positivity) (by positivity) (by norm_num) (by norm_num) m12.1 m34.1
    (ma.2.trans (by norm_num)) p1.2 p2.2
  have q2 := mulR p3.1 p4.1 (by positivity) (by positivity) (by norm_num) (by norm_num) m56.1 m78.1
    (mb.2.trans (by norm_num)) p3.2 p4.2
  have r := mulR q1.1 q2.1 (by positivity) (by positivity) (by norm_num) (by norm_num) ma.1 mb.1
    (mm.2.trans (by norm_num)) q1.2 q2.2
  refine ⟨r.1, mm.1, mm.2.trans (by norm_num), r.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

/-- `1/y` before its rounding, `y ≈ g`. -/
private theorem inv_err {y g : ℝ} (hg : 1 / 2 ^ 1019 ≤ |g|) (h : |y - g| ≤ ulp g) :
    y ≠ 0 ∧ |1 / y - g⁻¹| ≤ 37 / 2 ^ 57 * |g⁻¹| := by
  have g0 : g ≠ 0 := by
    intro h; rw [h, abs_zero] at hg
    exact absurd hg (not_le.2 (by positivity))
  obtain ⟨y0, hq⟩ := quotR (A := 1) (a := 1) (B := y) (b := g) (e := 0) (f := 9 / 2 ^ 55) le_rfl
    (by positivity) (by positivity) (by norm_num) g0 (by simp) (relT hg h)
  rw [one_div g] at hq
  exact ⟨y0, hq.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩

/-- **From `-128` on.** -/
theorem right_close {s : Binary64 → Binary64} (hs : Tgamma.TgammaSpec64 s 0) {x y : Binary64}
    (fx : Fin64 x) (h1 : -128 ≤ val x) (hr : ∀ n : ℕ, val x ≠ -(n : ℝ))
    (hy : Close64 y (Real.Gamma (val x)) 0) : Close64 (rightF s y x) (rgammaR (val x)) 2 := by
  obtain ⟨fo, vo⟩ := one_spec
  have hx0 : val x ≠ 0 := fun h => hr 0 (by rw [h]; simp)
  have hl := gamma_lb64 h1 hr
  have g0 : Real.Gamma (val x) ≠ 0 := Real.Gamma_ne_zero hr
  unfold rightF
  rcases hy with ⟨fy, ey⟩ | ⟨rfl, hb⟩
  · -- the regular case
    rw [ite_eq_right (fun h => by
      have := congrArg BitVec.toNat h
      rw [absW_nat, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this
      have := sp64_fin_lt fy
      omega)]
    rw [zpow_zero, one_mul] at ey
    obtain ⟨y0, hq⟩ := inv_err (hl.trans' (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))) ey
    have hv : |(Real.Gamma (val x))⁻¹| ≤ 2 ^ 720 := by
      rw [abs_inv]; exact (inv_le_comm₀ (abs_pos.2 g0) (by positivity)).2 (by rwa [one_div] at hl)
    have fq : Fin64 (d64 0x3ff0000000000000 / y) := div_fin fo fy y0 (by
      rw [vo]
      have k2 := abs_sub_abs_le_abs_sub (1 / val y) (Real.Gamma (val x))⁻¹
      have e : (2 : ℝ) ^ 721 = 2 * 2 ^ 720 := by rw [pow_succ]; ring
      refine le_trans ?_ (big_le (m := 721) (by norm_num))
      rw [e]
      have v0 := abs_nonneg (Real.Gamma (val x))⁻¹
      generalize (2 : ℝ) ^ 720 = P at *
      generalize 1 / val y = Y at *
      generalize (Real.Gamma (val x))⁻¹ = G at *
      norm_num at hq
      linarith only [hq, k2, hv, v0])
    refine Or.inl ⟨fq, ?_⟩
    rw [div_val fy fq, vo]
    exact last4 (hq.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
  · -- `Γ(x)` beyond the largest finite value
    rw [ite_eq_left (by unfold infOf64; split_ifs <;> decide)]
    have hG : (2 : ℝ) ^ 1024 * (8 / 9) ≤ |Real.Gamma (val x)| := by
      have h1 := ulp64_le (Real.Gamma (val x))
      rw [max64, zpow_zero, one_mul] at hb
      have b1 : (1 : ℝ) / 2 ^ 1074 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have e1 : (2 : ℝ) ^ 1024 = 2 ^ 53 * 2 ^ 971 := by rw [← pow_add]
      have e3 : (1 : ℝ) ≤ 2 ^ 971 := one_le_pow₀ (by norm_num)
      rw [e1] at hb ⊢
      generalize (2 : ℝ) ^ 971 = Q at *
      generalize (1 : ℝ) / 2 ^ 1074 = R at *
      norm_num at h1 hb ⊢
      linarith only [hb, h1, b1, e3]
    have hv : |rgammaR (val x)| ≤ 9 / 8 * (1 / 2 ^ 1024) := by
      rw [rgammaR, abs_inv, inv_le_comm₀ (abs_pos.2 g0) (by positivity)]
      refine le_trans (le_of_eq ?_) hG
      field_simp
    have b1020 : (2 : ℝ) ^ 1020 < |Real.Gamma (val x)| := by
      refine lt_of_lt_of_le ?_ hG
      rw [show (2 : ℝ) ^ 1024 = 16 * 2 ^ 1020 by rw [show 1024 = 4 + 1020 by norm_num, pow_add]; norm_num]
      have : (0 : ℝ) < 2 ^ 1020 := by positivity
      linarith only [this]
    have hu := ulp_pos (rgammaR (val x))
    have hun := ulp_ge (rgammaR (val x))
    have hv0 := abs_nonneg (rgammaR (val x))
    rw [absW_nat, show (0x3fd0000000000000#64).toNat = 0x3fd0000000000000 from rfl,
      show (0x4066600000000000#64).toNat = 0x4066600000000000 from rfl]
    have w1 : wordAbs 0x3fd0000000000000 = 1 / 4 := by unfold wordAbs; norm_num
    have w2 : wordAbs 0x4066600000000000 = 179 := by unfold wordAbs; norm_num
    split_ifs with c1 c2
    · -- near `0`
      have h4 := (word_cmp fx (c := 0x3fd0000000000000) (by norm_num)).1 c1
      rw [w1] at h4
      have h5 := gamma_near0 hx0 h4.le ((pow_le_pow_right₀ (by norm_num) (by norm_num)).trans b1020.le)
      refine Or.inl ⟨fx, h5.trans ?_⟩
      have b1 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 53 := by
        apply one_div_le_one_div_of_le (by positivity); exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      have h6 : 1 / 2 ^ 900 * |rgammaR (val x)| ≤ 1 / 2 ^ 53 * |rgammaR (val x)| := by gcongr
      refine h6.trans ?_
      norm_num at hun ⊢
      linarith only [hun, hu]
    all_goals
      have h4 : 1 / 4 ≤ |val x| := by
        rw [← w1]
        obtain ⟨-, d2, d3⟩ := word_cmp fx (c := 0x3fd0000000000000) (by norm_num)
        rcases Nat.lt_or_eq_of_le (not_lt.1 c1) with h' | h'
        · exact (d3 h').le
        · exact (d2 h'.symm).ge
      obtain ⟨k, hk⟩ := grid_int fx (E := -2) (s := 54) (by norm_num) (by norm_num at h4 ⊢; exact h4)
      have h171 := gamma_huge hk h4 (fun j hj h => hr j.natAbs (by
        rw [h, Nat.cast_natAbs, Int.cast_abs, abs_of_nonpos (by exact_mod_cast hj), neg_neg])) b1020
      have hxa : |val x| = val x := abs_of_pos (by linarith only [h171])
    · -- eight steps down
      have h179 := (word_cmp fx (c := 0x4066600000000000) (by norm_num)).1 c2
      rw [w2, hxa] at h179
      obtain ⟨fz, ez⟩ := sub_k fx h171 h179 (w := 0x4020000000000000) (k := 8)
        (of_decodes (by decide +kernel)) (by norm_num)
      push_cast at ez
      obtain ⟨fP, hP1, hP2, hP⟩ := prod8_spec fx h171 h179
      have hD := gamma_down8 h171
      set P := ((val x - 1) * (val x - 2)) * ((val x - 3) * (val x - 4)) *
        (((val x - 5) * (val x - 6)) * ((val x - 7) * (val x - 8)))
      have hc := hs.1 _ fz (fun n hn => by
        rw [ez] at hn
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith only [hn, this, h171])
      rw [ez] at hc
      set g := Real.Gamma (val x - 8)
      have hg1 : (1 : ℝ) ≤ g := by
        refine le_trans ?_ (gamma_mono (a := 2) le_rfl (by linarith only [h171]))
        rw [Real.Gamma_two]
      have hg2 : g ≤ 2 ^ 1020 := by
        refine (gamma_mono (b := 171) (by linarith only [h171]) (by linarith only [h179])).trans ?_
        rw [gamma_succ 170 (by norm_num)]
        have : Nat.factorial 170 ≤ 2 ^ 1020 := by decide +kernel
        exact_mod_cast this
      have ga : |g| = g := abs_of_pos (by linarith only [hg1])
      obtain ⟨fy, ey⟩ := close_fin_or hc (by rw [ga]; exact hg2)
      obtain ⟨y0, hq⟩ := inv_err (by
        rw [ga]; refine le_trans ?_ hg1
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) ey
      have gi : |g⁻¹| ≤ 1 := by
        rw [abs_inv, ga]; exact inv_le_one_of_one_le₀ hg1
      have gi2 : 1 / 2 ^ 1020 ≤ |g⁻¹| := by
        rw [abs_inv, ga, one_div]; exact inv_anti₀ (by linarith only [hg1]) hg2
      have gi0 := abs_nonneg g⁻¹
      have fq : Fin64 (d64 0x3ff0000000000000 / s (x - d64 0x4020000000000000)) := div_fin fo fy y0 (by
        rw [vo]
        refine le_trans ?_ (big_le (m := 1) (by norm_num))
        have k2 := abs_sub_abs_le_abs_sub (1 / val (s (x - d64 0x4020000000000000))) g⁻¹
        norm_num at hq ⊢
        norm_num at k2 gi gi0
        linarith only [hq, k2, gi, gi0])
      have hq2 : |val (d64 0x3ff0000000000000 / s (x - d64 0x4020000000000000)) - g⁻¹| ≤
          1 / 2 ^ 51 * |g⁻¹| := by
        rw [div_val fy fq, vo]
        have k1 := roundAt_err (1 / val (s (x - d64 0x4020000000000000)))
        have k2 := abs_sub_abs_le_abs_sub (1 / val (s (x - d64 0x4020000000000000))) g⁻¹
        have k3 := abs_sub_le (Model.roundAt fmt (1 / val (s (x - d64 0x4020000000000000))))
          (1 / val (s (x - d64 0x4020000000000000))) g⁻¹
        have e1 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
        have e2 : (2 : ℝ) ^ (-1075 : ℤ) = 1 / 2 ^ 55 * (1 / 2 ^ 1020) := by
          rw [one_div_mul_one_div, ← pow_add, zpow_neg, one_div]; norm_cast
        unfold u η at k1
        rw [e1, e2] at k1
        generalize (1 : ℝ) / 2 ^ 1020 = β at *
        generalize g⁻¹ = G at *
        generalize 1 / val (s (x - d64 0x4020000000000000)) = Y at *
        norm_num at hq k1 ⊢
        linarith only [hq, k1, k2, k3, gi2, gi0]
      obtain ⟨p0, hz⟩ := quotR (by positivity) (by positivity) (by norm_num) (by norm_num)
        (abs_pos.1 (lt_of_lt_of_le one_pos hP1)) hq2 hP
      have hvd : g⁻¹ / P = rgammaR (val x) := by
        rw [rgammaR, hD, mul_inv, div_eq_mul_inv]
      rw [hvd] at hz
      have hz2 : |val (d64 0x3ff0000000000000 / s (x - d64 0x4020000000000000)) / val (prod8 x) -
          rgammaR (val x)| ≤ 1 / 2 ^ 49 * |rgammaR (val x)| :=
        hz.trans (mul_le_mul_of_nonneg_right (by norm_num) hv0)
      have fr : Fin64 (d64 0x3ff0000000000000 / s (x - d64 0x4020000000000000) / prod8 x) :=
        div_fin fq fP p0 (by
          refine le_trans ?_ (big_le (m := 2) (by norm_num))
          have k2 := abs_sub_abs_le_abs_sub
            (val (d64 0x3ff0000000000000 / s (x - d64 0x4020000000000000)) / val (prod8 x)) (rgammaR (val x))
          have b1 : (1 : ℝ) / 2 ^ 1024 ≤ 1 := by
            rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
          generalize (1 : ℝ) / 2 ^ 1024 = β at *
          norm_num at hz2 ⊢
          norm_num at k2 hv
          linarith only [hz2, k2, hv, b1, hv0])
      refine Or.inl ⟨fr, ?_⟩
      rw [div_val fP fr]
      exact last4s hv hz2
    · -- far right
      have h179 : 179 ≤ val x := by
        obtain ⟨-, d2, d3⟩ := word_cmp fx (c := 0x4066600000000000) (by norm_num)
        rw [w2, hxa] at d2 d3
        rcases Nat.lt_or_eq_of_le (not_lt.1 c2) with h' | h'
        · exact (d3 h').le
        · exact (d2 h'.symm).ge
      have h5 := gamma_ge179 h179
      refine Or.inl ⟨zero64_spec.1, ?_⟩
      rw [zero64_spec.2, zero_sub, abs_neg]
      have h6 : |rgammaR (val x)| ≤ 2 ^ (-1074 : ℤ) := by
        rw [rgammaR, abs_inv, abs_of_pos (lt_of_lt_of_le (by positivity) h5), zpow_neg]
        refine inv_anti₀ (by positivity) (le_trans ?_ h5)
        rw [show (2 : ℝ) ^ (1074 : ℤ) = 2 ^ 1074 by norm_cast]
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      have h7 := ulp64_ge_min (rgammaR (val x))
      norm_num
      norm_num at h6 h7
      linarith only [h6, h7, hu]

private theorem nan_absW {y : Binary64} (h : ExecFloat.Binary.isNaN y = true) :
    (0x7ff0000000000000#64).toNat < (absW y).toNat := by
  rw [absW_nat, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
  have := sp64_nan_word h
  omega

private theorem close_absW {y : Binary64} {g : ℝ} (hy : Close64 y g 0) :
    ¬ (0x7ff0000000000000#64).toNat < (absW y).toNat := by
  rcases hy with ⟨fy, -⟩ | ⟨rfl, -⟩
  · rw [absW_nat]
    exact not_lt.2 (sp64_fin_lt fy).le
  · unfold infOf64
    split_ifs <;> decide +kernel

private theorem fin_absW {x : Binary64} (fx : Fin64 x) :
    (absW x).toNat < (0x7ff0000000000000#64).toNat := by
  rw [absW_nat]; exact sp64_fin_lt fx

private theorem w128 {x : Binary64} (fx : Fin64 x) :
    (0xc060000000000000#64).toNat < (bits64 x).toNat ↔ val x < -128 := by
  rw [sp64_bits, show (0xc060000000000000#64).toNat = 2 ^ 63 + 0x4060000000000000 from rfl,
    neg_word fx (by norm_num) (by norm_num),
    show wordAbs 0x4060000000000000 = 128 by unfold wordAbs; norm_num]

private theorem w256 {x : Binary64} (fx : Fin64 x) :
    (0xc070000000000000#64).toNat < (bits64 x).toNat ↔ val x < -256 := by
  rw [sp64_bits, show (0xc070000000000000#64).toNat = 2 ^ 63 + 0x4070000000000000 from rfl,
    neg_word fx (by norm_num) (by norm_num),
    show wordAbs 0x4070000000000000 = 256 by unfold wordAbs; norm_num]

/-- **`rgamma` within 4 ulp** on every finite input. -/
theorem rgdFn_spec {s : Fn1D} (hs : Tgamma.TgammaSpec64 s.run 0) (name cn : String) :
    RgammaSpec64 (rgdFn name cn s).run 2 := by
  rw [rgdFn_run]
  have hs' := hs
  obtain ⟨hv, hn, hz, hnz, hi, hni, hp⟩ := hs'
  have pole : ∀ x : Binary64, Fin64 x → ∀ n : ℕ, 0 < n → val x = -(n : ℝ) →
      rgdF s.run x = zero64 := fun x fx n h0 hx => by
    unfold rgdF finF
    rw [ite_eq_left (fin_absW fx), ite_eq_left (nan_absW ?_)]
    unfold argF
    split_ifs with c1 c2
    · exact hp x fx n h0 hx
    · have h1 := (w128 fx).1 c1
      have h2 := not_lt.1 (fun h => c2 ((w256 fx).2 h))
      obtain ⟨fz, vz⟩ := add_one fx h2 h1
      have h3 : (128 : ℝ) < n := by linarith only [h1, hx]
      have h4 : 128 < n := by exact_mod_cast h3
      refine hp _ fz (n - 1) (by omega) ?_
      rw [vz, hx, Nat.cast_sub (by omega)]; push_cast; ring
    · exact hp x fx n h0 hx
  have z1 : rgdF s.run zero64 = zero64 := by
    have e : argF zero64 = ExecFloat.Binary.ofNatBits 0 := by decide +kernel
    unfold rgdF finF rightF
    rw [e, hz]; simp +decide only [ite_true, ite_false]
  have z2 : rgdF s.run nzero64 = nzero64 := by
    have e : argF nzero64 = ExecFloat.Binary.ofNatBits 0x8000000000000000 := by decide +kernel
    unfold rgdF finF rightF
    rw [e, hnz]; simp +decide only [ite_true, ite_false]
  refine ⟨fun x fx => ?_, z1, z2, ?_, ?_, pole, fun x hx => ?_⟩
  · by_cases h0 : val x = 0
    · have hw : Fin64 (rgdF s.run x) ∧ val (rgdF s.run x) = 0 := by
        have h1 := sp64_zero fx h0
        have h2 := toNatBits_lt64 x
        have e := ExecFloat.Binary.ofNatBits_toNatBits x
        have h3 : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x8000000000000000 := by
          omega
        rcases h3 with h3 | h3 <;> rw [h3] at e <;> rw [← e]
        · change Fin64 (rgdF s.run zero64) ∧ val (rgdF s.run zero64) = 0
          rw [z1]; exact zero64_spec
        · change Fin64 (rgdF s.run nzero64) ∧ val (rgdF s.run nzero64) = 0
          rw [z2]; exact zero_of_magword (by decide)
      refine Or.inl ⟨hw.1, ?_⟩
      have hr := rgammaR_pole 0
      rw [Nat.cast_zero, neg_zero] at hr
      rw [hw.2, h0, hr, sub_zero, abs_zero]
      exact mul_nonneg (by positivity) (ulp_pos 0).le
    by_cases hr : ∀ n : ℕ, val x ≠ -(n : ℝ)
    · have hint : val x < -128 → ∀ j : ℤ, val x ≠ j := fun h j hj => hr j.natAbs (by
        have hj0 : j ≤ 0 := by
          have : (j : ℝ) < 0 := by rw [← hj]; linarith only [h]
          have : j < 0 := by exact_mod_cast this
          omega
        rw [hj, Nat.cast_natAbs, Int.cast_abs, abs_of_nonpos (by exact_mod_cast hj0), neg_neg])
      unfold rgdF finF
      rw [ite_eq_left (fin_absW fx)]
      by_cases c1 : val x < -128
      · by_cases c2 : val x < -256
        · have ea : argF x = x := by
            unfold argF; rw [ite_eq_left ((w128 fx).2 c1), ite_eq_left ((w256 fx).2 c2)]
          rw [ea, ite_eq_right (close_absW (hv x fx hr)), ite_eq_left ((w128 fx).2 c1),
            ite_eq_left ((w256 fx).2 c2)]
          exact far_close fx c2 (hint c1)
        · have ea : argF x = x + d64 0x3ff0000000000000 := by
            unfold argF
            rw [ite_eq_left ((w128 fx).2 c1), ite_eq_right (fun h => c2 ((w256 fx).1 h))]
          obtain ⟨fz, vz⟩ := add_one fx (not_lt.1 c2) c1
          have hc := hv _ fz (fun n hn => hint c1 (-(n : ℤ) - 1) (by
            rw [vz] at hn; push_cast; linarith only [hn]))
          rw [ea, ite_eq_right (close_absW hc), ite_eq_left ((w128 fx).2 c1),
            ite_eq_right (fun h => c2 ((w256 fx).1 h))]
          rw [vz] at hc
          exact left_close fx (not_lt.1 c2) c1 (hint c1) hc
      · have ea : argF x = x := by unfold argF; rw [ite_eq_right (fun h => c1 ((w128 fx).1 h))]
        rw [ea, ite_eq_right (close_absW (hv x fx hr)), ite_eq_right (fun h => c1 ((w128 fx).1 h))]
        exact right_close hs fx (not_lt.1 c1) hr (hv x fx hr)
    · push Not at hr
      obtain ⟨n, hn'⟩ := hr
      have hn0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact absurd (by rw [hn', h]; simp) h0
        · exact h
      refine Or.inl ?_
      rw [pole x fx n hn0 hn', hn', rgammaR_pole]
      refine ⟨zero64_spec.1, ?_⟩
      rw [zero64_spec.2, sub_zero, abs_zero]
      exact mul_nonneg (by positivity) (ulp_pos 0).le
  · unfold rgdF; rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  · unfold rgdF; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; decide
  · have h := nan_absW hx
    unfold rgdF
    rw [ite_eq_right (by omega), ite_eq_right]
    · decide
    · intro h'
      unfold absW at h
      rw [h'] at h
      exact absurd h (by decide)

end Mathri.Special.Rgamma.F64
