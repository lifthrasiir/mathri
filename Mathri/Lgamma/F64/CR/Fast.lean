/-
The fast path of the correctly rounded binary64 `lgamma`, as a Lean model in round-to-nearest
(`nf`: no FMA), on the kernels of `Mathri.Lgamma.F64.CR.FastKer`: the model in `…CR.FastPDef`,
each path's error in `…CR.FastP*`, the tests here (`lgZiv_spec`, `lgNear_spec`).
`(h, l, e)`: `h + l` near `L = log |Γ(x)|`, `e` the width of Ziv's test.

    |x| < 2^-56:          -log|x| - γ·x                                    e = |h|·2^-65
                          (`log` of a subnormal `x` from `x·2^54`)
    -17.5 < x < 8.5, x in the zero cell j (`zf`, the centers of `lgamma_p0`'s, rounded):
                          a0 + u·H(u), u = x - c (exact)          e = |h|·2^-65 + |a0|·2^-72
                          (`H` in the variable `u·2^e`, the coefficients scaled to match)
    -17.5 < x < 8.5 else: n = round(x), t = x - n, G = cell k at z ≈ log Γ(1 + t) (`lgC`),
                          n ≥ 2: G + lnDD((x-1)…(x-n+1));  n ≤ 0: G - lnDD(|t·x…(x-n-1)|)
                          (the chain renormalised before `lnDD`)
    8.5 ≤ x < 2^52:       stirDD(x, lnDD x)
    2^52 ≤ x:             x·(lnDD x - 1) - lnDD x/2 + log(2π)/2, in units of 2^520
    x ≤ -17.5:            G(t) + G(-t) - lnDD|t| - lnDD y - stirDD(y, lnDD y), y = -x,
                          t = ((y + 2^52) - 2^52) - y

A test also asks for `|l| < |h|·2^-30` and `|h| > 2^-900` (`lgOK`). The zero cell's index is p0's
(`Mathri.Lgamma.F64.Data.ZI`, `2·(n + 17) + [t < 0]`). Each path is
within `2^-66·|L|` (zero cells: `+ 2^-73·|a0|`).
-/
module

public import Mathri.Lgamma.F64.CR.FastPDef
public import Mathri.Lgamma.F64.CR.FastPZero
public import Mathri.Lgamma.F64.CR.FastPTiny
public import Mathri.Lgamma.F64.CR.FastPMid
public import Mathri.Lgamma.F64.CR.FastPStir
public import Mathri.Lgamma.F64.CR.FastPRefl
public import Mathri.F64.Ziv
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Lgamma

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Pow FloatLib.Floats

/-- The values of the widths: `|h|·2^-65` (plus `|a|·2^-72` in a zero cell), at least, and within
`2^960`. -/
theorem lgEW_spec {h : Binary64} (fh : Fin64 h) (h0 : 1 / 2 ^ 900 ≤ |val h|) :
    Fin64 (lgEW h) ∧ |val h| / 2 ^ 65 = val (lgEW h) := by
  have d : decodes 0x3be0000000000000 (1 / 2 ^ 65) = true := by decide +kernel
  obtain ⟨fE, vE⟩ := of_decodes d
  change Fin64 lgE at fE
  change val lgE = _ at vE
  push_cast at vE
  have fa := abs_fin fh
  have va := val_abs fh
  have big : |val h| ≤ 2 ^ (1025 : ℤ) := by
    have h1 := abs_val_le_fmax fh
    refine h1.trans ?_
    rw [fmax, show (1025 : ℤ) = (54 : ℕ) + (971 : ℤ) by norm_num, zpow_add₀ (by norm_num),
      zpow_natCast]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have e : val (ExecFloat.Binary.abs h) * val lgE = |val h| / 2 ^ 65 := by rw [va, vE]; ring
  have small : |val h| / 2 ^ 65 ≤ 2 ^ (1023 : ℤ) := by
    refine (div_le_div_of_nonneg_right big (by positivity)).trans ?_
    norm_num
  have f : Fin64 (lgEW h) := mul_fin fa fE (by
    rw [e, abs_of_nonneg (by positivity)]; exact small)
  refine ⟨f, ?_⟩
  unfold lgEW at f ⊢
  have g : OnGrid (|val h| / 2 ^ 65) := by
    have g1 : OnGrid |val h| := by rw [← va]; exact onGrid_val fa
    obtain ⟨m, k, he, hm, hk⟩ := g1
    by_cases hk' : -1009 ≤ k
    · refine ⟨m, k - 65, ?_, hm, by omega⟩
      rw [he, zpow_sub₀ (by norm_num)]; norm_num; ring
    · exfalso
      have hlt : |val h| < 1 / 2 ^ 900 := by
        have h1 : |(m : ℝ) * 2 ^ k| < 2 ^ 53 * 2 ^ (-1009 : ℤ) := by
          rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) k)]
          refine mul_lt_mul'' ?_ (zpow_lt_zpow_right₀ (by norm_num) (by omega))
            (abs_nonneg _) (by positivity)
          rw [← Int.cast_abs]; exact_mod_cast hm
        rw [← he, abs_abs] at h1
        refine h1.trans_le ?_
        norm_num
      exact absurd h0 (not_le.2 hlt)
  rw [mul_val f, e, roundAt_of_onGrid g]

/-- The guard of the tests. -/
theorem lgOK_spec {h l : Binary64} (fh : Fin64 h) (fl : Fin64 l) (hk : lgOK h l = true) :
    1 / 2 ^ 900 ≤ |val h| ∧ |val l| ≤ |val h| / 2 ^ 29 := by
  unfold lgOK at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨h1, h2⟩ := hk
  have d1 : decodes 0x3e10000000000000 (1 / 2 ^ 30) = true := by decide +kernel
  have d2 : decodes 0x07b0000000000000 (1 / 2 ^ 900) = true := by decide +kernel
  obtain ⟨fc, vc⟩ := of_decodes d1
  obtain ⟨ft, vt⟩ := of_decodes d2
  change Fin64 (fw 0x3e10000000000000) at fc
  change val (fw 0x3e10000000000000) = _ at vc
  change Fin64 (fw 0x07b0000000000000) at ft
  change val (fw 0x07b0000000000000) = _ at vt
  push_cast at vc vt
  have fa := abs_fin fh
  have va := val_abs fh
  have H : 1 / 2 ^ 900 ≤ |val h| := by
    have := (lt_iff ft fa).1 h2
    rw [vt, va] at this
    exact this.le
  refine ⟨H, ?_⟩
  have big : |val h| / 2 ^ 30 ≤ 2 ^ (1023 : ℤ) := by
    have h1 := abs_val_le_fmax fh
    refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
    rw [fmax]; norm_num
  have e : val (ExecFloat.Binary.abs h) * val (fw 0x3e10000000000000) = |val h| / 2 ^ 30 := by
    rw [va, vc]; ring
  have fm : Fin64 (ExecFloat.Binary.abs h * fw 0x3e10000000000000) := mul_fin fa fc (by
    rw [e, abs_of_nonneg (by positivity)]; exact big)
  have hlt := (lt_iff (abs_fin fl) fm).1 h1
  rw [val_abs fl, mul_val fm, e] at hlt
  have er := roundAt_err (|val h| / 2 ^ 30)
  rw [abs_of_nonneg (show 0 ≤ |val h| / 2 ^ 30 by positivity)] at er
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : η ≤ |val h| / 2 ^ 100 := by
    have h1 : η = 1 / 2 ^ 1075 := by unfold η; rw [zpow_neg, one_div]; norm_cast
    have h2 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 900 / 2 ^ 100 := by norm_num
    rw [h1]; exact h2.trans (div_le_div_of_nonneg_right H (by positivity))
  have := (abs_le.1 er).2
  rw [hu] at this
  have n : (1 : ℝ) / 2 ^ 30 + 1 / 2 ^ 53 * (1 / 2 ^ 30) + 1 / 2 ^ 100 ≤ 1 / 2 ^ 29 := by norm_num
  have m := mul_le_mul_of_nonneg_left n (abs_nonneg (val h))
  have e1 : |val h| * (1 / 2 ^ 30 + 1 / 2 ^ 53 * (1 / 2 ^ 30) + 1 / 2 ^ 100) =
      |val h| / 2 ^ 30 + 1 / 2 ^ 53 * (|val h| / 2 ^ 30) + |val h| / 2 ^ 100 := by ring
  have e2 : |val h| * (1 / 2 ^ 29) = |val h| / 2 ^ 29 := by ring
  linarith only [hlt, this, hη, m, e1, e2]

/-- The margin of the tests: from the guard and the path's bound, `h + l` is within `3e/4` of `v`,
`e` past `|h|·2^-66·3/2 + |a|·2^-73·3/2`. -/
private theorem lg_margin {H L v a E : ℝ} (hv : |H + L - v| ≤ |v| / 2 ^ 66 + |a| / 2 ^ 73)
    (hl : |L| ≤ |H| / 2 ^ 29) (he : 3 / 2 * (|H| / 2 ^ 66 + |a| / 2 ^ 73) ≤ E) :
    |H + L - v| ≤ 2 / 3 * (1 + 1 / 2 ^ 20) * E := by
  have h1 := abs_sub_abs_le_abs_sub v (H + L)
  rw [abs_sub_comm] at h1
  have h2 := abs_add_le H L
  have H0 := abs_nonneg H
  have a0 := abs_nonneg a
  have v0 := abs_nonneg v
  have vb : |v| ≤ (1 + 1 / 2 ^ 25) * |H| + |a| / 2 ^ 72 := by
    have e1 : |v| / 2 ^ 66 = 1 / 2 ^ 66 * |v| := by ring
    have c : |v| ≤ 1 / 2 ^ 66 * |v| + |H| + |H| / 2 ^ 29 + |a| / 2 ^ 73 := by
      linarith only [h1, h2, hv, hl, e1]
    have n : (1 + 1 / 2 ^ 29 : ℝ) ≤ (1 - 1 / 2 ^ 66) * (1 + 1 / 2 ^ 25) := by norm_num
    have m := mul_le_mul_of_nonneg_right n H0
    have n2 : (1 / 2 ^ 73 : ℝ) ≤ (1 - 1 / 2 ^ 66) * (1 / 2 ^ 72) := by norm_num
    have m2 := mul_le_mul_of_nonneg_right n2 a0
    have key : (1 - 1 / 2 ^ 66) * |v| ≤
        (1 - 1 / 2 ^ 66) * ((1 + 1 / 2 ^ 25) * |H| + |a| / 2 ^ 72) := by
      have e2 : (1 - 1 / 2 ^ 66) * |v| = |v| - 1 / 2 ^ 66 * |v| := by ring
      have e3 : (1 - 1 / 2 ^ 66) * ((1 + 1 / 2 ^ 25) * |H| + |a| / 2 ^ 72) =
          (1 - 1 / 2 ^ 66) * (1 + 1 / 2 ^ 25) * |H| +
            (1 - 1 / 2 ^ 66) * (1 / 2 ^ 72) * |a| := by ring
      have e4 : (1 + 1 / 2 ^ 29 : ℝ) * |H| = |H| + |H| / 2 ^ 29 := by ring
      have e5 : (1 / 2 ^ 73 : ℝ) * |a| = |a| / 2 ^ 73 := by ring
      linarith only [c, m, m2, e2, e3, e4, e5]
    exact le_of_mul_le_mul_left key (by norm_num)
  refine hv.trans ?_
  have d := div_le_div_of_nonneg_right vb (show (0 : ℝ) ≤ 2 ^ 66 by positivity)
  have n3 : (1 + 1 / 2 ^ 25 : ℝ) / 2 ^ 66 ≤ (1 + 1 / 2 ^ 20) * (1 / 2 ^ 66) := by norm_num
  have m3 := mul_le_mul_of_nonneg_right n3 H0
  have n4 : (1 : ℝ) / 2 ^ 72 / 2 ^ 66 + 1 / 2 ^ 73 ≤ (1 + 1 / 2 ^ 20) * (1 / 2 ^ 73) := by norm_num
  have m4 := mul_le_mul_of_nonneg_right n4 a0
  have m5 := mul_le_mul_of_nonneg_left he
    (show (0 : ℝ) ≤ 2 / 3 * (1 + 1 / 2 ^ 20) by positivity)
  have e6 : ((1 + 1 / 2 ^ 25) * |H| + |a| / 2 ^ 72) / 2 ^ 66 + |a| / 2 ^ 73 =
      (1 + 1 / 2 ^ 25) / 2 ^ 66 * |H| + (1 / 2 ^ 72 / 2 ^ 66 + 1 / 2 ^ 73) * |a| := by ring
  have e7 : 2 / 3 * (1 + 1 / 2 ^ 20) * (3 / 2 * (|H| / 2 ^ 66 + |a| / 2 ^ 73)) =
      (1 + 1 / 2 ^ 20) * (1 / 2 ^ 66) * |H| + (1 + 1 / 2 ^ 20) * (1 / 2 ^ 73) * |a| := by ring
  linarith only [d, m3, m4, m5, e6, e7]

/-- **Ziv's test**: a path's pair within `2^-66·|v| + 2^-73·|a|` of `v` (`a = 0` off the zero
cells) that passes the test rounds as `v` does in round-to-nearest. -/
theorem lgZiv_spec {h l e : Binary64} {v a : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fe : Fin64 e)
    (hv : |val h + val l - v| ≤ |v| / 2 ^ 66 + |a| / 2 ^ 73)
    (he1 : 1 / 2 ^ 900 ≤ |val h| → 3 / 2 * (|val h| / 2 ^ 66 + |a| / 2 ^ 73) ≤ val e)
    (he2 : val e ≤ 2 ^ 960) (vtop : |v| ≤ fmax) (hz : lgZiv h l e = true) :
    Fin64 (h + (l - e)) ∧ val (h + (l - e)) = Formats.BinaryInterchange.Model.roundAt fmt v := by
  unfold lgZiv at hz
  simp only [Bool.and_eq_true, beq_iff_eq] at hz
  obtain ⟨hk, bits⟩ := hz
  obtain ⟨H0, Ll⟩ := lgOK_spec fh fl hk
  have he := he1 H0
  have a0 : (0 : ℝ) ≤ |a| / 2 ^ 73 := by positivity
  have E1 : |val h| / 2 ^ 66 ≤ val e := by
    have : (0 : ℝ) ≤ |val h| / 2 ^ 66 := by positivity
    linarith only [he, a0, this]
  have E0 : 0 ≤ val e := le_trans (by positivity) E1
  have m := lg_margin hv Ll he
  refine f64_ziv fh fl fe (m.trans (mul_le_mul_of_nonneg_right (by norm_num) E0)) ?_ ?_ he2 vtop
    bits
  · have h1 : |val h| ≤ 2 ^ 66 * val e := by
      have := mul_le_mul_of_nonneg_left E1 (show (0 : ℝ) ≤ 2 ^ 66 by positivity)
      linarith only [this]
    refine Ll.trans ?_
    refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
    have e1 : 2 ^ 66 * val e / 2 ^ 29 = 2 ^ 37 * val e := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by norm_num) E0
  · refine le_trans ?_ E1
    have := div_le_div_of_nonneg_right H0 (show (0 : ℝ) ≤ 2 ^ 66 by positivity)
    refine le_trans ?_ this
    norm_num

/-- **The interval version's test**: as `lgZiv_spec`, `Mathri.F64.f64_near`'s conclusion. -/
theorem lgNear_spec {h l e : Binary64} {v a : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fe : Fin64 e)
    (hv : |val h + val l - v| ≤ |v| / 2 ^ 66 + |a| / 2 ^ 73)
    (he1 : 1 / 2 ^ 900 ≤ |val h| → 3 / 2 * (|val h| / 2 ^ 66 + |a| / 2 ^ 73) ≤ val e)
    (vtop : |val h + val l| ≤ fmax) (hz : lgNear h l e = true) :
    Fin64 (h + l) ∧ val (h + l) ≠ 0 ∧ Nearest (h + l) (val h + val l) ∧
      |v - (val h + val l)| < |val h + val l - val (h + l)| ∧
      SignW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h - (h + l) + l)))
        (val h + val l - val (h + l)) := by
  unfold lgNear at hz
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨hk, bits⟩ := hz
  obtain ⟨H0, Ll⟩ := lgOK_spec fh fl hk
  have he := he1 H0
  have a0 : (0 : ℝ) ≤ |a| / 2 ^ 73 := by positivity
  have E1 : |val h| / 2 ^ 66 ≤ val e := by
    have : (0 : ℝ) ≤ |val h| / 2 ^ 66 := by positivity
    linarith only [he, a0, this]
  have E0 : 0 ≤ val e := le_trans (by positivity) E1
  have E2 : 1 / 2 ^ 966 ≤ val e := by
    refine le_trans ?_ E1
    have := div_le_div_of_nonneg_right H0 (show (0 : ℝ) ≤ 2 ^ 66 by positivity)
    refine le_trans ?_ this
    norm_num
  have m := lg_margin hv Ll he
  refine f64_near fh fl fe m ?_ ?_ vtop E0 ?_ bits
  · refine Ll.trans (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num))
  · refine le_trans ?_ H0
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  · have h1 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 100 * val e := by
      have := mul_le_mul_of_nonneg_left E2 (show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity)
      refine le_trans ?_ this
      norm_num
    have n : (2 : ℝ) / 3 * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 100 ≤ 1 - 1 / 2 ^ 52 := by norm_num
    have m := mul_le_mul_of_nonneg_right n E0
    have e1 : (2 / 3 * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 100) * val e =
        2 / 3 * (1 + 1 / 2 ^ 20) * val e + 1 / 2 ^ 100 * val e := by ring
    have e2 : val e * (1 - 1 / 2 ^ 52) = (1 - 1 / 2 ^ 52) * val e := by ring
    linarith only [h1, m, e1, e2]

end Mathri.Lgamma
