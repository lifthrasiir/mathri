/-
`rgammaf` from a binary64 `tgamma` within an ulp, whose body the program calls (`rgfFn`), with `X = x` in
binary64 and `y = tgamma(X)`:

    y NaN      +0, a negative integer
    x < -64    ±∞, of the sign of 1/Γ(x) (`Mathri.Special.Rgamma.parD`)
    otherwise  rnd(1/y)

`y` is within `2^-43` relatively or `±∞`, where `1/Γ(x)` is far below the least binary32; the quotient is
within `2^-40`, and the one binary32 rounding makes the result faithful, subnormal or `±∞` included
(`Mathri.F64.rnd_close`). It has an FMA only where `tgamma` has.
-/
module

public import Mathri.Special.Rgamma.Spec
public import Mathri.Special.Rgamma.Parity
public import Mathri.Tgamma.Spec
public import Mathri.Special.F64.CallD
import Mathri.Special.F32.RndClose
import Mathri.Special.Real.RelErr
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.Cmp
public import Mathri.F32.Word
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Bits
import Mathri.F64.Special
import Mathri.F32.Decode

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Rgamma.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The finite inputs, in the context `[y, X, x]`. -/
def rgfK : Exp [.f64, .f64, .f32] .f32 :=
  .ite (.ult (.word (0x7ff0000000000000#64)) (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64))))
    (.f32 0)
    (.ite (.ult (.word (0xc2800000#32)) (.bits (v# 2)))
      (.ite (.lt64 (parIR (.succ .zero)) (.f64 0)) (.ofBits (.word (0xff800000#32))) (.ofBits (.word (0x7f800000#32))))
      (.rnd (.div64 (.f64 0x3ff0000000000000) (v# 0))))

/-- The program, `tgamma` the program `s` as the C function `cn`. -/
def rgfFn (name cn : String) (s : Fn1D) : Fn1 :=
  ⟨name, .ite (.ult (.and (.bits (v# 0)) (.word (0x7fffffff#32))) (.word (0x7f800000#32)))
    (.let_ "" (.ext (v# 0)) (.let_ "" (callD cn s (v# 0)) rgfK))
    (.ite (.eq (.bits (v# 0)) (.word (0x7f800000#32))) (.f32 0) (.ofBits (.word (0x7fc00000#32))))⟩

/-- The model of `rgfK`. -/
def rgfKF (y X : Binary64) (x : Binary32) : Binary32 :=
  if (0x7ff0000000000000#64).toNat < (bits64 y &&& 0x7fffffffffffffff#64).toNat then F32.zero32
  else if (0xc2800000#32).toNat < (F32.wordOf x).toNat then
    (if parD X < d64 0 then F32.ninf32 else F32.inf32)
  else rndF (d64 0x3ff0000000000000 / y)

/-- The model of `rgfFn`. -/
def rgfF (s : Binary64 → Binary64) (x : Binary32) : Binary32 :=
  if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then rgfKF (s (extF x)) (extF x) x
  else if F32.wordOf x = 0x7f800000#32 then F32.zero32 else ExecFloat.Binary.ofNatBits 0x7fc00000

theorem rgfK_eval (y X : Binary64) (x : Binary32) :
    rgfK.eval (.cons y (.cons X (.cons x .nil))) = rgfKF y X x := by
  have e := parIR_eval (Γ := [.f64, .f64, .f32]) (.succ .zero) (.cons y (.cons X (.cons x .nil)))
  simp only [Exp.eval, Env.get] at e
  unfold rgfK rgfKF F32.wordOf bits64
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq, e]
  split_ifs <;> rfl

theorem rgfFn_run (name cn : String) (s : Fn1D) : (rgfFn name cn s).run = rgfF s.run := by
  funext x
  have e := rgfK_eval (s.run (extF x)) (extF x) x
  unfold Fn1.run rgfFn rgfF F32.wordOf
  rw [← e]
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

/-- `1/y` rounded, `y` close to a `g` from `2^-300` on. -/
theorem rgf_core {y : Binary64} {g : ℝ} (hg : 1 / 2 ^ 300 ≤ |g|) (hy : Close64 y g 0) :
    Pow.Close32 (rndF (d64 0x3ff0000000000000 / y)) g⁻¹ 0 := by
  have g0 : g ≠ 0 := by intro h; rw [h, abs_zero] at hg; norm_num at hg
  have ga : 0 < |g| := abs_pos.2 g0
  rcases hy with ⟨fy, hy⟩ | ⟨rfl, hy⟩
  · have h1 := rel_of_ulp (by norm_num) hy
    have b1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 43 * (1 / 2 ^ 300) := by
      rw [one_div_mul_one_div, ← pow_add]
      apply one_div_le_one_div_of_le (by positivity); exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have b2 : (1 : ℝ) / 2 ^ 43 * (1 / 2 ^ 300) ≤ 1 / 2 ^ 43 * |g| := by gcongr
    have h2 : |val y - g| ≤ 1 / 2 ^ 42 * |g| := by linarith only [h1, b1, b2]
    obtain ⟨f1, v1⟩ : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = ((1 : ℚ) : ℝ) :=
      of_decodes (by decide +kernel)
    rw [Rat.cast_one] at v1
    obtain ⟨y0, h3⟩ := Mathri.Real.quot_err (N := 1) (n := 1) (α := 1 / 2 ^ 42) (β := 0) (δ := 1 / 2 ^ 300)
      (by positivity) (by norm_num) le_rfl (by positivity) hg (by norm_num) h2
    rw [one_div g, mul_zero, zero_div, add_zero] at h3
    have hv : |g⁻¹| ≤ 2 ^ 300 := by
      rw [abs_inv]; exact (inv_le_comm₀ ga (by positivity)).2 (by rwa [one_div] at hg)
    have v0 := abs_nonneg g⁻¹
    have hq : |1 / val y| ≤ 2 * |g⁻¹| := by
      have := abs_sub_abs_le_abs_sub (1 / val y) g⁻¹
      linarith only [this, h3, v0]
    have fq : Fin64 (d64 0x3ff0000000000000 / y) := div_fin f1 fy y0 (by
      rw [v1]
      have : (2 : ℝ) * 2 ^ 300 ≤ 2 ^ (1023 : ℤ) := by
        rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast, ← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith only [this, hq, hv])
    refine rnd_close fq ?_
    rw [div_val fy fq, v1]
    have h4 := rn64 (1 / val y)
    have h5 := abs_sub_le (Model.roundAt fmt (1 / val y)) (1 / val y) g⁻¹
    have b3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by
      apply one_div_le_one_div_of_le (by positivity); exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [h3, h4, h5, hq, v0, b3]
  · left
    have hz : F32.Fin32 (rndF (d64 0x3ff0000000000000 / infOf64 g)) ∧
        F32.val (rndF (d64 0x3ff0000000000000 / infOf64 g)) = 0 := by
      refine F32.zero_of_magword ?_
      unfold infOf64
      split_ifs <;> decide +kernel
    refine ⟨hz.1, ?_⟩
    rw [hz.2, zero_sub, abs_neg, zpow_zero, one_mul, abs_inv]
    have hG : (2 : ℝ) ^ 200 ≤ |g| := by
      have h1 := ulp64_le g
      rw [max64, zpow_zero, one_mul] at hy
      have b1 : (1 : ℝ) / 2 ^ 1074 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have b2 : (2 : ℝ) ^ 1024 - 2 ^ 971 ≥ 2 ^ 202 := by
        have e1 : (2 : ℝ) ^ 1024 = 2 ^ 53 * 2 ^ 971 := by rw [← pow_add]
        have e2 : (2 : ℝ) ^ 202 ≤ 2 ^ 971 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        have e3 : (0 : ℝ) < 2 ^ 971 := by positivity
        rw [e1]
        generalize (2 : ℝ) ^ 971 = P at *
        generalize (2 : ℝ) ^ 202 = Q at *
        norm_num
        linarith only [e2, e3]
      generalize (2 : ℝ) ^ 1024 - 2 ^ 971 = P at *
      generalize (1 : ℝ) / 2 ^ 1074 = Q at *
      norm_num at b2 h1 ⊢
      linarith only [hy, h1, b1, b2]
    have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp g⁻¹ := by
      obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec g⁻¹
      rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc
    refine le_trans ?_ h2
    calc |g|⁻¹ ≤ ((2 : ℝ) ^ 200)⁻¹ := by gcongr
      _ ≤ _ := by norm_num

/-- A finite binary64 is no NaN word, nor is `±∞`. -/
theorem close_word {y : Binary64} {g : ℝ} (hy : Close64 y g 0) :
    ¬ (0x7ff0000000000000#64).toNat < (bits64 y &&& 0x7fffffffffffffff#64).toNat := by
  rcases hy with ⟨fy, -⟩ | ⟨rfl, -⟩
  · rw [word64_abs_toNat]
    exact not_lt.2 (sp64_fin_lt fy).le
  · unfold infOf64
    split_ifs <;> decide +kernel

/-- Below `-64` by its word. -/
theorem word_neg64 {x : Binary32} (hx : F32.Fin32 x) :
    (0xc2800000 < ExecFloat.Binary.toNatBits x → F32.val x ≤ -64) ∧
      (¬ 0xc2800000 < ExecFloat.Binary.toNatBits x → -64 ≤ F32.val x) := by
  have h31 := F32.bits32_lt x
  obtain ⟨hs1, hs2, -, -⟩ := F32.val_word_sign x hx
  obtain ⟨c1, c2, c3⟩ := F32.word_cmp32 hx (c := 0x42800000) (by norm_num)
  have e : F32.wordAbs32 0x42800000 = 64 := by rw [F32.wordAbs32]; norm_num
  rw [e] at c1 c2 c3
  constructor
  · intro h
    have h1 := c3 (by omega)
    have h2 : F32.val x ≤ 0 := hs2 (by omega)
    rw [abs_of_nonpos h2] at h1
    linarith only [h1]
  · intro h
    by_cases h0 : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · have : 0 ≤ F32.val x := hs1 h0
      linarith only [this]
    · have h1 : |F32.val x| ≤ 64 := by
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x42800000 with h' | h'
        · exact (c1 h').le
        · exact (c2 (by omega)).le
      linarith only [(abs_le.1 h1).1]

/-- Far left, off the integers: `±∞`. -/
theorem rgf_far {x : Binary32} (hx : F32.Fin32 x) (h : F32.val x ≤ -64) (hni : ∀ j : ℤ, F32.val x ≠ j) :
    Pow.Close32 (if parD (extF x) < d64 0 then F32.ninf32 else F32.inf32) (rgammaR (F32.val x)) 0 := by
  obtain ⟨fX, eX⟩ := ext_spec hx
  have ha : |F32.val x| = -F32.val x := abs_of_neg (by linarith only [h])
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 6 (by rw [ha]; norm_num; linarith only [h])
  have hM : |F32.val x| ≤ 2 ^ 52 := by
    by_contra hc
    rw [not_le] at hc
    obtain ⟨k, hk⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 23 (le_trans (by norm_num) hc.le)
    exact hni k (by rw [hk]; norm_num)
  have hG := gamma_small (k := n) (by rw [hn, div_eq_mul_inv]; norm_num) h hni
  have hp := parD_spec fX (by rw [eX]; exact h) (by rw [eX]; exact hM) (by rw [eX]; exact hni)
  rw [eX] at hp
  have g0 : Real.Gamma (F32.val x) ≠ 0 := Real.Gamma_ne_zero fun m hm => hni (-(m : ℤ)) (by
    rw [hm]; push_cast; ring)
  right
  constructor
  · unfold Pow.infOf32 rgammaR
    by_cases hs : Real.Gamma (F32.val x) < 0
    · rw [ite_eq_left (hp.2 hs), ite_eq_left (inv_lt_zero.2 hs)]; rfl
    · rw [ite_eq_right (fun h' => hs (hp.1 h')), ite_eq_right (fun h' => hs (inv_lt_zero.1 h'))]; rfl
  · have h1 := F32.ulp_ge (rgammaR (F32.val x))
    have h2 : (2 : ℝ) ^ 200 ≤ |rgammaR (F32.val x)| := by
      rw [rgammaR, abs_inv, le_inv_comm₀ (by positivity) (abs_pos.2 g0)]
      rwa [one_div] at hG
    have h3 : 0 ≤ (2 : ℝ) ^ (0 : ℤ) * F32.ulp (rgammaR (F32.val x)) := by
      rw [zpow_zero, one_mul]; exact le_trans (by positivity) h1
    rw [Pow.max32]
    norm_num at h2 h3 ⊢
    linarith only [h2, h3]

private theorem nan_word {y : Binary64} (h : ExecFloat.Binary.isNaN y = true) :
    (0x7ff0000000000000#64).toNat < (bits64 y &&& 0x7fffffffffffffff#64).toNat := by
  rw [word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
  have := sp64_nan_word h
  omega

/-- **`rgammaf` within an ulp** on every finite input. -/
theorem rgfFn_spec {s : Fn1D} (hs : Tgamma.TgammaSpec64 s.run 0) (name cn : String) :
    RgammaSpec32 (rgfFn name cn s).run 0 := by
  rw [rgfFn_run]
  obtain ⟨hv, hn, hz, hnz, hi, hni, hp⟩ := hs
  have pole : ∀ x : Binary32, F32.Fin32 x → ∀ n : ℕ, 0 < n → F32.val x = -(n : ℝ) →
      rgfF s.run x = F32.zero32 := fun x hx n h0 hv' => by
    obtain ⟨fX, eX⟩ := ext_spec hx
    unfold rgfF rgfKF
    rw [ite_eq_left (F32.fin_ax hx), ite_eq_left (nan_word (hp _ fX n h0 (by rw [eX, hv'])))]
  have ez : extF F32.zero32 = ExecFloat.Binary.ofNatBits 0 := by decide +kernel
  have en : extF nzero32 = ExecFloat.Binary.ofNatBits 0x8000000000000000 := by decide +kernel
  have z1 : rgfF s.run F32.zero32 = F32.zero32 := by
    unfold rgfF rgfKF
    rw [ez, hz]; decide +kernel
  have z2 : rgfF s.run nzero32 = nzero32 := by
    unfold rgfF rgfKF
    rw [en, hnz]; decide +kernel
  refine ⟨fun x hx => ?_, z1, z2, by unfold rgfF; rw [ite_eq_right (by decide), ite_eq_left (by decide)], ?_, pole,
    fun x hx => ?_⟩
  · by_cases h0 : F32.val x = 0
    · have hw : F32.Fin32 (rgfF s.run x) ∧ F32.val (rgfF s.run x) = 0 := by
        have h1 := F32.word_zero hx h0
        have h2 := F32.bits32_lt x
        have e := ExecFloat.Binary.ofNatBits_toNatBits x
        have h3 : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000 := by omega
        rcases h3 with h3 | h3 <;> rw [h3] at e <;> rw [← e]
        · change F32.Fin32 (rgfF s.run F32.zero32) ∧ F32.val (rgfF s.run F32.zero32) = 0
          rw [z1]; exact F32.zero_of_magword (by decide)
        · change F32.Fin32 (rgfF s.run nzero32) ∧ F32.val (rgfF s.run nzero32) = 0
          rw [z2]; exact F32.zero_of_magword (by decide)
      left
      refine ⟨hw.1, ?_⟩
      have hr := rgammaR_pole 0
      rw [Nat.cast_zero, neg_zero] at hr
      rw [hw.2, h0, hr, sub_zero, abs_zero, zpow_zero, one_mul]
      exact le_trans (by positivity) (F32.ulp_ge 0)
    by_cases hr : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)
    · obtain ⟨fX, eX⟩ := ext_spec hx
      have hc := hv _ fX (by rw [eX]; exact hr)
      rw [eX] at hc
      unfold rgfF rgfKF
      rw [ite_eq_left (F32.fin_ax hx), ite_eq_right (close_word hc)]
      obtain ⟨w1, w2⟩ := word_neg64 hx
      rw [F32.wordOf_toNat, show (0xc2800000#32).toNat = 0xc2800000 from rfl]
      split_ifs with hw
      · have h := w1 hw
        have := rgf_far hx h (fun j hj => hr (-j).toNat (by
          have hj0 : j < 0 := by
            have : (j : ℝ) < 0 := by rw [← hj]; linarith only [h]
            exact_mod_cast this
          have : (((-j).toNat : ℕ) : ℝ) = -j := by
            have : ((-j).toNat : ℤ) = -j := Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          rw [this, neg_neg, hj]))
        rwa [ite_eq_left ‹_›] at this
      · have h := w1 hw
        have := rgf_far hx h (fun j hj => hr (-j).toNat (by
          have hj0 : j < 0 := by
            have : (j : ℝ) < 0 := by rw [← hj]; linarith only [h]
            exact_mod_cast this
          have : (((-j).toNat : ℕ) : ℝ) = -j := by
            have : ((-j).toNat : ℤ) = -j := Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          rw [this, neg_neg, hj]))
        rwa [ite_eq_right ‹_›] at this
      · exact rgf_core (gamma_lb (w2 hw) hr) hc
    · push Not at hr
      obtain ⟨n, hn'⟩ := hr
      have hn0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact absurd (by rw [hn', h]; simp) h0
        · exact h
      obtain ⟨f0, e0⟩ := F32.zero_of_magword (x := F32.zero32) (by decide)
      left
      rw [pole x hx n hn0 hn', hn', rgammaR_pole]
      refine ⟨f0, ?_⟩
      rw [e0, sub_zero, abs_zero, zpow_zero, one_mul]
      exact le_trans (by positivity) (F32.ulp_ge 0)
  · unfold rgfF
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]; decide
  · have h := F32.nan_ax hx
    have e : (0x7f800001#32).toNat = 0x7f800001 := rfl
    have e0 : (0x7f800000#32).toNat = 0x7f800000 := rfl
    rw [e] at h
    unfold rgfF
    rw [ite_eq_right (by rw [e0]; omega), ite_eq_right]
    · decide
    · intro h'
      rw [F32.ax_toNat, ← F32.wordOf_toNat, h'] at h
      norm_num at h

end Mathri.Special.Rgamma.F32
