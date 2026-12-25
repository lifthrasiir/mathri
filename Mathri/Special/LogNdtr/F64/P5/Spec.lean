/-
The program of the binary64 `log_ndtr` (`Mathri.Special.LogNdtr.ln64Fn`) is within 32 ulp of `log Φ(x)`, on
any `erfcx` within `2^-50` (`Mathri.Special.Erfcx.RelX`), `exp` and `log1p` within an ulp and `log` within 2,
and overflows where `log Φ(x) ≤ -2^1024`.
-/
module

public import Mathri.Special.LogNdtr.Spec
public import Mathri.Special.LogNdtr.F64.Fn
public import Mathri.Special.Erfcx.F64.Nonneg
public import Mathri.Exp.Spec
public import Mathri.Log.Spec
public import Mathri.Log1p.Spec
import Mathri.Special.LogNdtr.F64.Pos
import Mathri.Special.LogNdtr.F64.Neg
import Mathri.Special.LogNdtr.F64.Half
import Mathri.Special.LogNdtr.F64.Real
import Mathri.Special.LogNdtr.F32.P0.Const
import Mathri.Special.LogNdtr.F32.P0.Near
import Mathri.Special.Erfcx.F64.Rel
import Mathri.Special.Erfcx.F64.Asym
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.Real.Exp2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.LogNdtr

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Numerics

set_option exponentiation.threshold 2000

private theorem wa {w : ℕ} {q : ℝ} (h : wordAbs w = q) (hw : 2 ^ 52 ≤ w) {x : Binary64}
    (hx : Fin64 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < w → |val x| < q) ∧
      (¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < w → q ≤ |val x|) :=
  ⟨fun hl => h ▸ (word_cmp hx hw).1 hl, fun hg => h ▸ word_ge hx hw hg⟩

private theorem word_le_pred {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 < c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < c) : |val x| ≤ wordAbs (c - 1) := by
  obtain ⟨h1, h2, -⟩ := word_cmp hx (c := c - 1) (by omega)
  rcases lt_or_eq_of_le (show ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ c - 1 by omega) with h' | h'
  · exact (h1 h').le
  · exact (h2 h').le

/-! ## The constants -/

/-- **Next to `0`**: `-log 2`. -/
private theorem near0 {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 60) : Fin64 (f64w wNLn2) ∧
    |val (f64w wNLn2) - logNdtrR x| ≤ 2 ^ (5 : ℤ) * F64.ulp (logNdtrR x) := by
  obtain ⟨f, v⟩ := of_decodes (w := wNLn2) (q := -(6243314768165359 / 2 ^ 53)) (by decide +kernel)
  have v' : val (f64w wNLn2) = -(6243314768165359 / 2 ^ 53) := by unfold f64w; rw [v]; push_cast; ring
  refine ⟨f, ?_⟩
  have hl : |val (f64w wNLn2) + Real.log 2| ≤ 1 / 2 ^ 53 := by
    have h1 := (Rat.cast_le (K := ℝ)).2
      (show 6243314768165359 / 2 ^ 53 - 1 / 2 ^ 53 ≤ Mathri.Real.ln2Lo by
        unfold Mathri.Real.ln2Lo; norm_num)
    have h2 := (Rat.cast_le (K := ℝ)).2
      (show Mathri.Real.ln2Hi ≤ 6243314768165359 / 2 ^ 53 + 1 / 2 ^ 53 by
        unfold Mathri.Real.ln2Hi; norm_num)
    push_cast at h1 h2
    obtain ⟨h3, h4⟩ := Mathri.Real.ln2_mem
    rw [v', abs_le]; norm_num at h1 h2 h3 h4 ⊢; constructor <;> linarith only [h1, h2, h3, h4]
  obtain ⟨s0, s1, s2⟩ := sqrt2_bounds
  have hT : |-x / √2| ≤ 1 / 2 ^ 60 := by
    rw [abs_div, abs_neg, abs_of_pos s0, div_eq_mul_one_div]
    exact (mul_le_mul hx s2 (by positivity) (by positivity)).trans (by norm_num)
  have he := abs_erf_sub_erf_le (-x / √2) 0
  rw [erf_zero, sub_zero, sub_zero] at he
  have hpi : 2 / √Real.pi ≤ 2 := by
    have : 1 ≤ √Real.pi := by rw [Real.one_le_sqrt]; linarith only [Real.pi_gt_three]
    rw [div_le_iff₀ (by linarith only [this])]; linarith only [this]
  have he2 : |erf (-x / √2)| ≤ 1 / 2 ^ 59 :=
    he.trans ((mul_le_mul hpi hT (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have hF : |logNdtrR x + Real.log 2| ≤ 1 / 2 ^ 55 := by
    unfold logNdtrR
    rw [ndtrR_eq]
    have h := (log_near (a := erfc (-x / √2) / 2) (b := 1 / 2) (c := 1 / 2 ^ 58) (by norm_num)
      (by norm_num) (by
        unfold erfc
        rw [show (1 - erf (-x / √2)) / 2 - 1 / 2 = -(erf (-x / √2) / 2) by ring, abs_neg, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num at he2 ⊢; linarith only [he2])).2
    rw [one_div, Real.log_inv, sub_neg_eq_add] at h
    exact h.trans (by norm_num)
  set F := logNdtrR x
  have hU := ulp_ge F
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hU
  have hF2 : 1 / 2 ≤ |F| := by
    have h1 := (abs_le.1 hF).2
    have h2 := neg_le_abs F
    have h3 := Real.log_two_gt_d9
    norm_num at h1 h3; linarith only [h1, h2, h3]
  rw [show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num]
  have h1 := abs_sub_le (val (f64w wNLn2)) (-Real.log 2) F
  rw [sub_neg_eq_add, show -Real.log 2 - F = -(F + Real.log 2) by ring, abs_neg] at h1
  have h4 := mul_le_mul_of_nonneg_left hF2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
  norm_num at hl hF hU h4 ⊢
  linarith only [h1, hl, hF, hU, h4]

/-- **From `39` on**: `-0`. -/
private theorem far0 {x : ℝ} (hx : 39 ≤ x) : Fin64 (f64w wNZero) ∧
    |val (f64w wNZero) - logNdtrR x| ≤ 2 ^ (5 : ℤ) * F64.ulp (logNdtrR x) := by
  obtain ⟨f, v⟩ := of_decodes (w := wNZero) (q := 0) (by decide +kernel)
  have v' : val (f64w wNZero) = 0 := by unfold f64w; rw [v]; norm_num
  refine ⟨f, ?_⟩
  obtain ⟨s0, s1, s2⟩ := sqrt2_bounds
  have hT0 : 0 ≤ x / √2 := div_nonneg (by linarith only [hx]) s0.le
  rw [v', zero_sub, abs_neg, logNdtrR_pos, half_erfc]
  have hX := erfcx_le_one hT0
  have hX0 := erfcx_pos (x / √2)
  have hE : Real.exp (-(x ^ 2 / 2)) ≤ 1 / 2 ^ 1090 := by
    have h1 : -(x ^ 2 / 2) ≤ -(Real.log 2 * (1090 : ℕ)) := by
      have := Real.log_two_lt_d9
      have h2 : 39 ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
      push_cast; norm_num at this h2; linarith only [this, h2]
    refine (Real.exp_le_exp.2 h1).trans (le_of_eq ?_)
    rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
  have hp := Real.exp_pos (-(x ^ 2 / 2))
  set w := Real.exp (-(x ^ 2 / 2)) * (erfcx (x / √2) / 2) with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 / 2 ^ 1090 := by
    have := mul_le_mul hE (show erfcx (x / √2) / 2 ≤ 1 by linarith only [hX]) (by positivity)
      (by positivity)
    rwa [mul_one] at this
  have hlog : |Real.log (1 - w)| ≤ 1 / 2 ^ 1074 := by
    have h2 : w ≤ 1 / 2 := hw1.trans (by norm_num)
    have h1 : 0 < 1 - w := by linarith only [h2]
    have h3 := Real.log_nonpos h1.le (by linarith only [hw0])
    have h4 := Real.one_sub_inv_le_log_of_pos h1
    have h5 : (1 - w)⁻¹ ≤ 1 + 2 * w := by
      rw [inv_le_iff_one_le_mul₀ h1]; nlinarith only [hw0, h2]
    have h6 : 2 * w ≤ 1 / 2 ^ 1074 := by
      have : 2 * (1 / 2 ^ 1090 : ℝ) ≤ 1 / 2 ^ 1074 := by norm_num
      linarith only [hw1, this]
    rw [abs_of_nonpos h3]; linarith only [h4, h5, h6]
  have hU := ulp64_ge_min (Real.log (1 - w))
  rw [zpow_neg, show (2 : ℝ) ^ (1074 : ℤ) = 2 ^ 1074 by norm_cast, ← one_div] at hU
  rw [show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num]
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ 1074 := by positivity
  linarith only [hlog, hU, h0]

/-- `log Φ(-a)` for a huge `a`: `-a²/2` to within 517. -/
private theorem huge {a : ℝ} (h1 : 1 ≤ a) (h2 : a ≤ 2 ^ 513) :
    -(a ^ 2 / 2) - 517 ≤ logNdtrR (-a) := by
  obtain ⟨s0, s1, s2⟩ := sqrt2_bounds
  have ha0 : 0 < a := by linarith only [h1]
  have hT0 : 0 < a / √2 := by positivity
  have hT2 : a / √2 ≤ 2 ^ 513 := by
    rw [div_eq_mul_one_div]
    have := mul_le_mul h2 s2 (by positivity) (by positivity); linarith only [this]
  have hG : 1 / 2 ^ 517 ≤ erfcx (a / √2) / 2 := by
    rcases le_total (a / √2) 1 with h | h
    · have := erfcx_one_ge.trans
        (erfcx_antitone (Set.mem_Ici.2 hT0.le) (Set.mem_Ici.2 zero_le_one) h)
      have h3 : (1 : ℝ) / 2 ^ 517 ≤ 427 / 1000 / 2 := by norm_num
      linarith only [this, h3]
    · have h3 := Erfcx.erfcx_ge_inv8 h
      have h4 : (1 : ℝ) / 2 ^ 516 ≤ 1 / 8 / (a / √2) := by
        calc (1 : ℝ) / 2 ^ 516 = 1 / 8 / 2 ^ 513 := by norm_num
          _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hT0 hT2
      have h5 : (1 : ℝ) / 2 ^ 517 = 1 / 2 ^ 516 / 2 := by norm_num
      rw [h5]; linarith only [h3, h4]
  have := (log_half_bounds hG (by linarith only [erfcx_le_one hT0.le])).2
  rw [logNdtrR_neg64]; linarith only [this]

/-- `log Φ(-a) ≤ -a²/2`. -/
private theorem le_sq {a : ℝ} (h1 : 0 ≤ a) : logNdtrR (-a) ≤ -(a ^ 2 / 2) := by
  obtain ⟨s0, -, -⟩ := sqrt2_bounds
  have hT0 : 0 ≤ a / √2 := by positivity
  have h2 := Real.log_nonpos (x := erfcx (a / √2) / 2) (by have := erfcx_pos (a / √2); positivity)
    (by linarith only [erfcx_le_one hT0])
  rw [logNdtrR_neg64]; linarith only [h2]

/-- **The last input in range.** -/
private theorem last_spec : Fin64 (f64w wNLast) ∧
    -2 ^ 1024 < logNdtrR (-(6369051672525772 * 2 ^ 460)) ∧
    |val (f64w wNLast) - logNdtrR (-(6369051672525772 * 2 ^ 460))| ≤
      2 ^ (5 : ℤ) * F64.ulp (logNdtrR (-(6369051672525772 * 2 ^ 460))) := by
  obtain ⟨f, v⟩ := of_decodes (w := wNLast) (q := -(2 ^ 1024 - 2 ^ 972)) (by decide +kernel)
  have v' : val (f64w wNLast) = -(2 ^ 1024 - 2 ^ 972) := by unfold f64w; rw [v]; push_cast; ring
  have h1 := huge (a := 6369051672525772 * 2 ^ 460) (by norm_num) (by norm_num)
  have h2 := le_sq (a := 6369051672525772 * 2 ^ 460) (by positivity)
  set F := logNdtrR (-(6369051672525772 * 2 ^ 460))
  refine ⟨f, lt_of_lt_of_le (by norm_num) h1, ?_⟩
  have hU := ulp_ge F
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hU
  have h3 := neg_le_abs F
  rw [v', show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num, abs_le]
  norm_num at h1 h2 hU ⊢
  constructor <;> linarith only [h1, h2, h3, hU]

/-! ## Every finite input -/

theorem ln64F_fin {X E L1 L : Binary64 → Binary64} (hX : Erfcx.RelX X) (hE : Exp.ExpSpec64 E 0)
    (hL1 : Mathri.Log1p.Log1pSpec64 L1 0) (hL : Mathri.Log.LogSpec64 L 1)
    {x : Binary64} (hx : Fin64 x) :
    (-2 ^ 1024 < logNdtrR (val x) → Fin64 (ln64F X E L1 L x) ∧
      |val (ln64F X E L1 L x) - logNdtrR (val x)| ≤ 2 ^ (5 : ℤ) * F64.ulp (logNdtrR (val x))) ∧
    (logNdtrR (val x) ≤ -2 ^ 1024 → ln64F X E L1 L x = ninf64) := by
  have hlt := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  set A := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hA
  have hAn : (bits64 x &&& 0x7fffffffffffffff#64).toNat = A := word64_abs_toNat x
  have hsg := val_word_sign x hx
  have fin : ∀ {y : Binary64}, Fin64 y ∧
      |val y - logNdtrR (val x)| ≤ 2 ^ (5 : ℤ) * F64.ulp (logNdtrR (val x)) →
      -2 ^ 1024 < logNdtrR (val x) →
      (-2 ^ 1024 < logNdtrR (val x) → Fin64 y ∧
        |val y - logNdtrR (val x)| ≤ 2 ^ (5 : ℤ) * F64.ulp (logNdtrR (val x))) ∧
      (logNdtrR (val x) ≤ -2 ^ 1024 → y = ninf64) :=
    fun h hl => ⟨fun _ => h, fun hg => absurd hl (not_lt.2 hg)⟩
  -- the results above `-2^1024`
  have big : ∀ {a : ℝ}, 1 ≤ a → a ≤ 6369051672525772 * 2 ^ 460 → -2 ^ 1024 < logNdtrR (-a) := by
    intro a h1 h2
    have h3 := huge h1 (h2.trans (by norm_num))
    have h4 : a ^ 2 / 2 ≤ (6369051672525772 * 2 ^ 460) ^ 2 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith only [h1]) h2 2) (by norm_num)
    have h5 : (6369051672525772 * 2 ^ 460 : ℝ) ^ 2 / 2 + 517 < 2 ^ 1024 := by norm_num
    linarith only [h3, h4, h5]
  have rng : -1 ≤ val x → -2 ^ 1024 < logNdtrR (val x) := by
    intro h
    refine lt_of_lt_of_le (big le_rfl (by norm_num)) ?_
    unfold logNdtrR
    rw [ndtrR_eq, ndtrR_eq]
    refine Real.log_le_log (by have := erfc_pos (- -1 / √2); positivity) ?_
    have h2 : -val x / √2 ≤ - -1 / √2 :=
      div_le_div_of_nonneg_right (by linarith only [h]) sqrt2_bounds.1.le
    have := strictMono_erf.monotone h2
    unfold erfc; linarith only [this]
  unfold ln64F
  dsimp only
  rw [hAn, sp64_bits, ite_eq_left (by omega : A < 0x7ff0000000000000)]
  obtain ⟨a1, a1'⟩ := wa (w := w60) (q := 1 / 2 ^ 60) (by unfold wordAbs w60; norm_num)
    (by unfold w60; norm_num) hx
  obtain ⟨a2, a2'⟩ := wa (w := w78) (q := 7 / 8) (by unfold wordAbs w78; norm_num)
    (by unfold w78; norm_num) hx
  obtain ⟨a3, a3'⟩ := wa (w := w39) (q := 39) (by unfold wordAbs w39; norm_num)
    (by unfold w39; norm_num) hx
  have a4 := word_cmp hx (c := wEnd64) (by unfold wEnd64; norm_num)
  have eW : wordAbs wEnd64 = 6369051672525772 * 2 ^ 460 := by unfold wordAbs wEnd64; norm_num
  rw [eW] at a4
  by_cases h1 : A < w60
  · rw [ite_eq_left h1]
    have hb := (a1 h1).le
    refine fin (near0 hb) (rng ?_)
    have := (abs_le.1 hb).1; norm_num at this; linarith only [this]
  rw [ite_eq_right h1]
  have h60 := a1' h1
  by_cases hs : ExecFloat.Binary.toNatBits x < 0x8000000000000000
  · rw [ite_eq_left hs]
    have hx0 : 0 ≤ val x := hsg.1 hs
    have hr := rng (by linarith only [hx0])
    rw [abs_of_nonneg hx0] at a2 a2' a3 a3' h60
    have hx1 : 0 < val x := lt_of_lt_of_le (by positivity) h60
    have hT0 : 0 < val x / √2 := div_pos hx1 sqrt2_bounds.1
    have hw0 : 0 < erfc (val x / √2) / 2 := by have := erfc_pos (val x / √2); positivity
    have hE0 := Real.exp_pos (-(val x ^ 2 / 2))
    have hX1 := erfcx_le_one hT0.le
    have hX0 := erfcx_pos (val x / √2)
    have he1 : Real.exp (-(val x ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := sq_nonneg (val x); linarith only [this])
    by_cases h2 : A < w78
    · rw [ite_eq_left h2]
      obtain ⟨f, e⟩ := phiSM_spec hX hE hx h60 (a2 h2).le
      have hw2 : erfc (val x / √2) / 2 ≤ 1 / 2 := by
        rw [half_erfc]
        have := mul_le_mul he1 (show erfcx (val x / √2) / 2 ≤ 1 / 2 by linarith only [hX1])
          (by positivity) zero_le_one
        linarith only [this]
      refine fin ?_ hr
      rw [logNdtrR_pos]
      exact log1p_step (c := 87 / 10 / 2 ^ 52) (K := 3 / 2) hL1 f hw0 hw2
        (by linarith only [hw2]) (by positivity) (by norm_num) (by norm_num)
        (e.trans (le_add_of_nonneg_right (by positivity)))
    rw [ite_eq_right h2]
    have h78 := a2' h2
    by_cases h3 : A < w39
    · rw [ite_eq_left h3]
      obtain ⟨f, e⟩ := phiBM_spec hX hE hx h78 (a3 h3).le
      have hw2 : erfc (val x / √2) / 2 ≤ 37 / 100 := by
        rw [half_erfc]
        have h5 : 7 / 8 * (7 / 8) ≤ val x ^ 2 := by rw [pow_two]; exact mul_le_mul h78 h78 (by norm_num) hx0
        have h6 : Real.exp (-(val x ^ 2 / 2)) ≤ 74 / 100 := by
          have h7 := Real.add_one_le_exp (val x ^ 2 / 2)
          have h8 : Real.exp (val x ^ 2 / 2) * Real.exp (-(val x ^ 2 / 2)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          norm_num at h5
          nlinarith only [h7, h8, h5, hE0]
        have := mul_le_mul h6 (show erfcx (val x / √2) / 2 ≤ 1 / 2 by linarith only [hX1])
          (by positivity) (by norm_num)
        norm_num at this ⊢; linarith only [this]
      refine fin ?_ hr
      rw [logNdtrR_pos]
      exact log1p_step (c := 97 / 10 / 2 ^ 52) (K := 13 / 10) hL1 f hw0
        (by linarith only [hw2]) (by linarith only [hw2]) (by positivity) (by norm_num)
        (by norm_num) e
    · rw [ite_eq_right h3]
      exact fin (far0 (a3' h3)) hr
  · rw [ite_eq_right hs]
    have hx0 : val x ≤ 0 := hsg.2.1 (by omega)
    rw [abs_of_nonpos hx0] at a4 h60
    have nf := neg_fin hx
    have nv := val_neg hx
    have ex : val x = -(-val x) := (neg_neg _).symm
    by_cases h5 : A < wEnd64
    · rw [ite_eq_left h5]
      have hb := word_le_pred hx (c := wEnd64) (by unfold wEnd64; norm_num) h5
      rw [show wordAbs (wEnd64 - 1) = 6369051672525771 * 2 ^ 460 by unfold wordAbs wEnd64; norm_num,
        abs_of_nonpos hx0] at hb
      have hn := negM_spec hX hL nf (by rw [nv]; exact h60) (by rw [nv]; exact hb)
      rw [nv, neg_neg] at hn
      refine fin hn ?_
      rcases le_total (-1) (val x) with h | h
      · exact rng h
      · have := big (a := -val x) (by linarith only [h]) (hb.trans (by norm_num))
        rwa [neg_neg] at this
    rw [ite_eq_right h5]
    by_cases h6 : A = wEnd64
    · rw [ite_eq_left h6]
      have hv : val x = -(6369051672525772 * 2 ^ 460) := by
        have := a4.2.1 h6; linarith only [this]
      rw [hv] at fin ⊢
      exact fin ⟨last_spec.1, last_spec.2.2⟩ last_spec.2.1
    · rw [ite_eq_right h6]
      have h7 : 6369051672525773 * 2 ^ 460 ≤ -val x := by
        have := word_ge hx (c := wEnd64 + 1) (by unfold wEnd64; norm_num)
          (show ¬ A < wEnd64 + 1 by omega)
        rwa [show wordAbs (wEnd64 + 1) = 6369051672525773 * 2 ^ 460 by
          unfold wordAbs wEnd64; norm_num, abs_of_nonpos hx0] at this
      have h8 := le_sq (a := -val x) (by linarith only [hx0])
      rw [neg_neg] at h8
      have h9 : (6369051672525773 * 2 ^ 460) ^ 2 / 2 ≤ (-val x) ^ 2 / 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h7 2) (by norm_num)
      have h10 : (2 : ℝ) ^ 1024 ≤ (6369051672525773 * 2 ^ 460) ^ 2 / 2 := by norm_num
      exact ⟨fun hl => absurd hl (not_lt.2 (by linarith only [h8, h9, h10])), fun _ => rfl⟩

/-! ## The ends -/

/-- **The program keeps its promise.** -/
theorem ln64Fn_spec {X E L1 L : Fn1D} (hX : Erfcx.RelX X.run) (hE : Exp.ExpSpec64 E.run 0)
    (hL1 : Mathri.Log1p.Log1pSpec64 L1.run 0) (hL : Mathri.Log.LogSpec64 L.run 1) (name : String) :
    LogNdtrSpec64 (ln64Fn X E L1 L name).run 5 := by
  have e : (ln64Fn X E L1 L name).run = ln64F X.run E.run L1.run L.run :=
    funext fun x => ln64Fn_run X E L1 L name x
  rw [e]
  refine ⟨fun x hx => (ln64F_fin hX hE hL1 hL hx).1, fun x hx => (ln64F_fin hX hE hL1 hL hx).2,
    fun x hx => ?_, ?_, ?_⟩
  · have h := sp64_nan_word hx
    unfold ln64F
    dsimp only
    rw [word64_abs_toNat,
      ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000),
      ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000)]
    decide
  · unfold ln64F inf64
    dsimp only
    rw [word64_abs_toNat, sp64_bits, sp64_inf_val]
    rfl
  · unfold ln64F ninf64
    dsimp only
    rw [word64_abs_toNat, sp64_bits, sp64_ninf_val]
    rfl

end Mathri.Special.LogNdtr
