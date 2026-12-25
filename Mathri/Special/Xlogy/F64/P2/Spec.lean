/-
**The binary64 `xlogy` is within 4 ulp** (`xlogy_spec`): `x·L` with `L = log(y)` within one ulp, and exactly
0 at `y = 1` (`lnIR`), where one ulp of 0 times a large `x` would be too much.
-/
module

public import Mathri.Special.Xlogy.Spec
public import Mathri.Special.F64.XLogSpec
public import Mathri.Log.Spec
import Mathri.Special.F64.UlpRel
import Mathri.F64.Exact
import Mathri.Special.F64.Pair
import Mathri.F64.Scale
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.Xlogy.F64

open Mathri.IR Mathri.F64 Mathri.F64.XLog FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `2^-1000 ≤ |v|` from `2^-60 ≤ |v|`. -/
private theorem norm_of {v : ℝ} (h : 1 / 2 ^ 60 ≤ |v|) : (2 : ℝ) ^ (-1000 : ℤ) ≤ |v| := by
  refine le_trans ?_ h
  rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `log(y)` on `[y]`, `+0` at 1, around the body `l` of a binary64 `log`; `nm` is its C name. -/
def lnIR (nm : String) (l : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .ite (.eq (.bits64 (v# 0)) (.word 0x3ff0000000000000#64)) (.f64 0)
    (.call (ps := [.f64]) nm .hot l (.tcons (v# 0) .tnil))

private theorem lnIR_eval (nm : String) (l : Fn1D) (y : Binary64) :
    (lnIR nm l.body).eval (.cons y .nil) =
      if decide (Pair.wd y = 0x3ff0000000000000#64) then d64 0 else l.run y := rfl

/-- `|log y| ≥ 2^-60` at a binary64 `y ≠ 1`. -/
private theorem log_ge {y : Binary64} (fy : Fin64 y) (hy : 0 < val y) (h1 : val y ≠ 1) :
    1 / 2 ^ 60 ≤ |Real.log (val y)| := by
  -- `y` is at least `2^-53` from 1
  have far : 1 / 2 ^ 53 ≤ |val y - 1| := by
    rcases le_or_gt (1 / 2) (val y) with h | h
    · obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fy) (-1)
        (by rw [abs_of_pos hy]; norm_num; linarith only [h])
      rw [show (-1 : ℤ) - 52 = -53 by norm_num, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hn
      have e : val y - 1 = ((n - 2 ^ 53 : ℤ) : ℝ) * (1 / 2 ^ 53) := by
        rw [hn, Int.cast_sub, show (((2 : ℤ) ^ 53 : ℤ) : ℝ) = 2 ^ 53 by norm_num]; field_simp
      have h0 : n - 2 ^ 53 ≠ 0 := fun k => h1 (by
        rw [k] at e; simp only [Int.cast_zero, zero_mul] at e; linarith only [e])
      have h2 : (1 : ℝ) ≤ |((n - 2 ^ 53 : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs h0
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 53)]
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
      linarith only [this]
    · rw [abs_of_neg (by linarith only [h])]
      have : (1 : ℝ) / 2 ^ 53 ≤ 1 / 2 := by norm_num
      exact this.trans (by linarith only [h])
  rcases lt_or_gt_of_ne h1 with h | h
  · have := Real.log_le_sub_one_of_pos hy
    rw [abs_of_neg (by linarith only [h])] at far
    rw [abs_of_neg (by linarith only [this, h])]
    linarith only [this, far]
  · rw [abs_of_pos (by linarith only [h])] at far
    have h2 : 0 < Real.log (val y) := Real.log_pos h
    rw [abs_of_pos h2]
    rcases le_or_gt (val y) 2 with h3 | h3
    · have k := Real.le_log_one_add_of_nonneg (by linarith only [h] : 0 ≤ val y - 1)
      rw [add_sub_cancel] at k
      refine le_trans ?_ k
      rw [le_div_iff₀ (by linarith only [h])]
      linarith only [far, h3]
    · have := Real.log_le_log (by norm_num) h3.le
      have := Real.log_two_gt_d9
      linarith only [‹Real.log 2 ≤ _›, this]

/-- 1 has one binary64 word. -/
private theorem eq_one {y : Binary64} (fy : Fin64 y) (h : val y = 1) : y = d64 wOne64 := by
  have o := wOne64_spec
  have w1 : ExecFloat.Binary.toNatBits (d64 wOne64) = 0x3ff0000000000000 := by decide
  have c1 := (word_cmp o.1 (c := 0x3ff0000000000000) (by norm_num)).2.1 (by rw [w1]; norm_num)
  obtain ⟨a1, -, a3⟩ := word_cmp fy (c := 0x3ff0000000000000) (by norm_num)
  rw [← c1, h, o.2] at a1 a3
  have hs : ExecFloat.Binary.toNatBits y < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign y fy).2.1 (not_lt.1 hc)
    rw [h] at this; norm_num at this
  have e : ExecFloat.Binary.toNatBits y = 0x3ff0000000000000 := by
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits y % 2 ^ 63) 0x3ff0000000000000 with k | k | k
    · exact absurd (a1 k) (lt_irrefl _)
    · omega
    · exact absurd (a3 k) (lt_irrefl _)
  rw [← ExecFloat.Binary.ofNatBits_toNatBits y, e]; rfl

theorem isLog (nm : String) {l : Fn1D} (h : Log.LogSpec64 l.run 0) :
    IsLog (fun y => (lnIR nm l.body).eval (.cons y .nil)) lg 0 := by
  intro y fy hy
  dsimp only
  rw [lnIR_eval]
  have o := wOne64_spec
  by_cases k : y = d64 wOne64
  · rw [ite_eq_left (decide_eq_true (by rw [k]; decide))]
    have hg : lg (val y) = 0 := by unfold lg; rw [k, o.2, Real.log_one]
    refine ⟨zero64_spec.1, ?_⟩
    rw [hg, abs_zero, mul_zero, sub_zero]
    exact (abs_eq_zero.2 zero64_spec.2).le
  · have k' : ¬ Pair.wd y = 0x3ff0000000000000#64 := fun j =>
      k ((Pair.wd_eq_iff y (d64 wOne64)).1 (j.trans (by decide)))
    rw [ite_eq_right (fun j => k' (of_decide_eq_true j))]
    obtain ⟨f, e⟩ := h.1 y fy hy
    refine ⟨f, ?_⟩
    rw [zpow_zero, one_mul] at e
    have h1 : val y ≠ 1 := fun j => k (eq_one fy j)
    have := ulp_le_rel_mul (norm_of (log_ge fy hy h1))
    unfold lg
    linarith only [e, this, abs_nonneg (Real.log (val y))]

/-- **The binary64 `xlogy`**, around a binary64 `log` within one ulp. -/
theorem xlogy_spec (nm sfx : String) {l : Fn1D} (h : Log.LogSpec64 l.run 0) (name : String) :
    XlogySpec64 (xlFn "xlogy" sfx 0 0x3ff0000000000000 (lnIR nm l.body) name).run 2 :=
  xlFn_spec _ _ (by have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this)
    (by have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel); exact_mod_cast this)
    (by norm_num) (isLog nm h) _

end Mathri.Special.Xlogy.F64
