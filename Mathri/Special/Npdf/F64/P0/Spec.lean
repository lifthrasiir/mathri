/-
`mathri_npdf_p0`, faithful with no axiom and no FMA: the density is `e^Z`, `Z = -(a²/2 + log √(2π))`
on `a = |x|`. `a² = p + e` exactly (Dekker's product), `p/2 + Lh = s + r` exactly (2Sum), and
`Z ≈ -s - (r + (e/2 + Ll))` goes to `exp`'s kernel (`Mathri.Special.Ndtr.ddKer`, `Mathri.Special.Ndtr.shellF`);
`1/√(2π)` below `2^-28`, `+0` from `38.5703125` on. `log √(2π)` is checked against
an enclosure of `log 2π` (`l_close`).
-/
module

public import Mathri.Special.Ndtr.F64.Square
public import Mathri.Special.Npdf.Promise
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.Log2
public import Mathri.F64.TwoSum
import Mathri.Real.Log2Pi
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Npdf

open Mathri.IR Mathri.F64 Mathri.Special.Ndtr FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The end of the main path, `38.5703125`: from there the density is below `2^-1074`. -/
def wHi64 : BitVec 64 := 0x4043490000000000#64

/-- The word after the greatest binary64 `a` with `a²/2 + log √(2π) ≤ 1022·log 2`: below it the
result is normal. -/
def wSub : BitVec 64 := 0x4042ced56331fce1#64

/-- `1/√(2π)` rounded to nearest, and `Lh + Ll ≈ log √(2π)`. -/
def wC64 : Nat := 0x3fd9884533d43651
def wLh : Nat := 0x3fed67f1c864beb5
def wLl : Nat := 0xbc865b5a1b7ff5df

private theorem zero64' : Fin64 (f64w (0#64).toNat) ∧ val (f64w (0#64).toNat) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := (0#64).toNat) (q := 0) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

theorem npdf_abs64 (x : ℝ) : npdf |x| = npdf x := by unfold npdf; rw [sq_abs]

private theorem npdf_pos' (x : ℝ) : 0 < npdf x := by unfold npdf; positivity

/-- `log √(2π)`. -/
noncomputable def lC : ℝ := Real.log (2 * Real.pi) / 2

theorem npdf_eq_exp (x : ℝ) : npdf x = Real.exp (-(x ^ 2 / 2 + lC)) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have h : √(2 * Real.pi) = Real.exp lC := by
    unfold lC
    rw [Real.exp_half, Real.exp_log hp]
  unfold npdf
  rw [h, neg_add, Real.exp_add, Real.exp_neg lC, div_eq_mul_inv]

/-- **`Lh + Ll` against `log √(2π)`** (`Mathri.Real.log_two_pi_mem`). -/
private theorem l_close : |8277062471433909 / 2 ^ 53 - 6292892054189535 / 2 ^ 107 - lC| ≤ 5 / 2 ^ 63 := by
  obtain ⟨a1, a2⟩ := Mathri.Real.log_two_pi_mem
  unfold lC
  rw [abs_le]
  norm_num at a1 a2 ⊢
  constructor <;> linarith only [a1, a2]

private theorem c_close64 : |7186705221432913 / 2 ^ 54 - 1 / √(2 * Real.pi)| ≤ 1 / 2 ^ 55 := by
  have hs : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have a1 : √(2 * Real.pi) ≤ 1 / (7186705221432913 / 2 ^ 54 - 1 / 2 ^ 55) :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num at p2 ⊢; linarith only [p2]⟩
  have a2 : 1 / (7186705221432913 / 2 ^ 54 + 1 / 2 ^ 55) ≤ √(2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by norm_num at p1 ⊢; linarith only [p1])
  have b1 := one_div_le_one_div_of_le hs a1
  have b2 := one_div_le_one_div_of_le (by norm_num) a2
  rw [one_div_one_div] at b1 b2
  rw [abs_le]; constructor <;> linarith only [b1, b2]

private theorem wa_hi : wordAbs 0x4043490000000000 = 4937 / 128 := by unfold wordAbs; norm_num
private theorem wa_sub : wordAbs 0x4042ced56331fce1 = 5293965468368097 / 2 ^ 47 := by
  unfold wordAbs; norm_num
private theorem wa_sub' : wordAbs 0x4042ced56331fce0 = 5293965468368096 / 2 ^ 47 := by
  unfold wordAbs; norm_num

/-- `-(a²/2 + log √(2π))` as a pair. -/
def expDD (a : Binary64) : Binary64 × Binary64 :=
  let q := sqDD a
  let s := t2s (q.1 * f64w wHalf64) (f64w wLh)
  (-s.1, -(s.2 + (q.2 * f64w wHalf64 + f64w wLl)))

/-- `expDD` as a program. -/
def expDDIR : PairIR := fun {_} =>
  .unpack sqDDIR
  -- hp: [hp, e, p, a, …]
  (.let_ "s" (.mul64 (v# 1) (.f64 wHalf64))
  -- s: [s, hp, e, p, a, …]
  (.let_ "bb" (.add64 (v# 0) (.f64 wLh))
  -- bb: [bb, s, hp, e, p, a, …]
  (.let_ "r" (.sub64 (v# 0) (v# 1))
  -- r: [r, bb, s, hp, e, p, a, …]
  (.let_ "" (.add64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 0))) (.sub64 (.f64 wLh) (v# 0)))
  (.tcons (.neg64 (v# 2)) (.tcons (.neg64 (.add64 (v# 0)
    (.add64 (.mul64 (v# 4) (.f64 wHalf64)) (.f64 wLl)))) .tnil))))))

theorem expDDIR_Eval : PairIR.Eval expDDIR expDD := by
  intro pool Γ a ρ
  have h := sqDDIR_Eval
  unfold PairIR.Eval at h
  simp only [expDDIR, Exp.evalP, h, Env.pushT, List.reverseAux, Env.get]
  rfl

/-- Half of a binary64 `2^-100 ≤ |p|` is exact. -/
private theorem half_exact {p : Binary64} (fp : Fin64 p) (h0 : 1 / 2 ^ 100 ≤ |val p|)
    (h1 : |val p| ≤ 2 ^ 100) :
    Fin64 (p * f64w wHalf64) ∧ val (p * f64w wHalf64) = val p / 2 := by
  obtain ⟨hf, hv⟩ := half64_spec
  have hb : |val p * val (f64w wHalf64)| ≤ 2 ^ (1023 : ℤ) := by
    rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : (2 : ℝ) ^ 100 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [this, h1, abs_nonneg (val p)]
  have f := mul_fin fp hf hb
  refine ⟨f, ?_⟩
  rw [mul_val f, hv]
  obtain ⟨n, e, hp, hn, he⟩ := onGrid_val fp
  have he' : -1073 ≤ e := by
    by_contra hc
    have h2 : |val p| < 2 ^ 53 * 2 ^ (-1073 : ℤ) := by
      rw [hp, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
      have a1 : |(n : ℝ)| < 2 ^ 53 := by exact_mod_cast hn
      have a2 : (2 : ℝ) ^ e ≤ 2 ^ (-1073 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact mul_lt_mul a1 a2 (zpow_pos (by norm_num) _) (by norm_num)
    have h3 : (2 : ℝ) ^ 53 * 2 ^ (-1073 : ℤ) ≤ 1 / 2 ^ 100 := by norm_num
    exact absurd (h2.trans_le h3) (not_lt.2 h0)
  have hg : OnGrid (val p * (1 / 2)) := by
    rw [hp, show (n : ℝ) * 2 ^ e * (1 / 2) = n * 2 ^ (e - 1) by
      rw [zpow_sub_one₀ (by norm_num)]; ring]
    exact onGrid_of_int n _ hn (by omega)
  rw [Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 hg)]
  ring

/-- From the end of the main path on, the value is at most `2^-1074`. -/
private theorem tail_le {v : ℝ} (h : 4937 / 128 ≤ v) : npdf v ≤ 2 ^ (-1074 : ℤ) := by
  have h1 := pow_le_pow_left₀ (by norm_num) h 2
  have l2 := ln2_num.2
  have e : (2 : ℝ) ^ (-1074 : ℤ) = Real.exp (-(((1074 : ℕ) : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), zpow_neg]; norm_num
  rw [e]
  rw [npdf_eq_exp]
  refine Real.exp_le_exp.2 ?_
  have h3 := (abs_le.1 l_close).2
  norm_num at h1 l2 h3 ⊢
  linarith only [h1, l2, h3]

/-- Below `2^-28` the result is `1/√(2π)`. -/
private theorem tiny_ok {v : ℝ} (h0 : 0 ≤ v) (h : v < 1 / 2 ^ 28) :
    Fin64 (f64w wC64) ∧ |val (f64w wC64) - npdf v| ≤ ulp (npdf v) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wC64) (q := 7186705221432913 / 2 ^ 54)
    (by unfold wC64; decide +kernel)
  have v1' : val (f64w wC64) = 7186705221432913 / 2 ^ 54 := by unfold f64w; rw [v1]; push_cast; ring
  refine ⟨f1, ?_⟩
  have h2 : v ^ 2 ≤ (1 / 2 ^ 28) ^ 2 := pow_le_pow_left₀ h0 h.le 2
  have h20 : 0 ≤ v ^ 2 := by positivity
  have he := Real.add_one_le_exp (-(v ^ 2 / 2))
  have he1 : Real.exp (-(v ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h20])
  obtain ⟨c1, c2⟩ := abs_le.1 c_close64
  have hc0 : (0 : ℝ) ≤ 1 / √(2 * Real.pi) := by positivity
  have e : npdf v = Real.exp (-(v ^ 2 / 2)) * (1 / √(2 * Real.pi)) := by unfold npdf; ring
  have b1 := mul_le_mul_of_nonneg_right he1 hc0
  have b2 := mul_le_mul_of_nonneg_right (by norm_num at h2 ⊢; linarith only [he, h2] :
    1 - 1 / 2 ^ 57 ≤ Real.exp (-(v ^ 2 / 2))) hc0
  have hg := ulp_ge (npdf v)
  rw [abs_of_pos (npdf_pos' v), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hg
  rw [v1']
  rw [← e] at b1 b2
  refine le_trans ?_ hg
  generalize 1 / √(2 * Real.pi) = c at b1 b2 c1 c2
  rw [abs_le]
  constructor
  · norm_num at b1 b2 c1 c2 ⊢
    linarith only [b1, b2, c1, c2]
  · norm_num at b1 b2 c1 c2 ⊢
    linarith only [b1, b2, c1, c2]

set_option maxHeartbeats 1000000 in
private theorem main_ok {a : Binary64} (fa : Fin64 a) (h1 : 1 / 2 ^ 28 ≤ val a)
    (h2 : ExecFloat.Binary.toNatBits a < wHi64.toNat) :
    Fin64 (Exp2.e64MainG wSub (ddKer En expDD) a) ∧
      |val (Exp2.e64MainG wSub (ddKer En expDD) a) - npdf (val a)| ≤ ulp (npdf (val a)) := by
  have ha0 : 0 ≤ val a := le_trans (by norm_num) h1
  have hw : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a :=
    Nat.mod_eq_of_lt (by rw [show wHi64.toNat = 0x4043490000000000 from rfl] at h2; omega)
  have hv := mag_le fa ha0 (by norm_num) wa_hi (by
    rw [hw]; rw [show wHi64.toNat = 0x4043490000000000 from rfl] at h2; omega)
  obtain ⟨g1, g2, e1, e2⟩ := sqDD_spec fa h1 (by linarith only [hv])
  have hs := pow_le_pow_left₀ ha0 hv 2
  have hl := pow_le_pow_left₀ (by norm_num) h1 2
  have hs0 : 0 ≤ val a ^ 2 := by positivity
  obtain ⟨l1, l2⟩ := ln2_num
  have hs' : val a ^ 2 ≤ 1488 := by norm_num at hs ⊢; linarith only [hs]
  have hl' : 1 / 2 ^ 56 ≤ val a ^ 2 := by norm_num at hl ⊢; linarith only [hl]
  have h1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 := by norm_num
  have he : |val (sqDD a).2| ≤ 1 / 2 ^ 53 * val a ^ 2 + 1 / 2 ^ 120 := by linarith only [e2, h1000]
  have hp1 : 1 / 2 ^ 57 ≤ val (sqDD a).1 := by
    have := (abs_le.1 he).2; norm_num at this hl' ⊢; linarith only [this, hl', e1, hs0]
  have hp2 : val (sqDD a).1 ≤ 1489 := by
    have := (abs_le.1 he).1; norm_num at this ⊢; linarith only [this, hs', e1]
  have hp0 : 0 ≤ val (sqDD a).1 := le_trans (by norm_num) hp1
  obtain ⟨q1, q2⟩ := half_exact g1 (by rw [abs_of_nonneg hp0]; exact le_trans (by norm_num) hp1)
    (by rw [abs_of_nonneg hp0]; exact hp2.trans (by norm_num))
  obtain ⟨hf, hhv⟩ := half64_spec
  obtain ⟨lf, lv⟩ : Fin64 (f64w wLh) ∧ val (f64w wLh) = 8277062471433909 / 2 ^ 53 := by
    obtain ⟨f, v⟩ := of_decodes (w := wLh) (q := 8277062471433909 / 2 ^ 53) (by unfold wLh; decide +kernel)
    exact ⟨f, by unfold f64w; rw [v]; push_cast; ring⟩
  obtain ⟨mf, mv⟩ : Fin64 (f64w wLl) ∧ val (f64w wLl) = -(6292892054189535 / 2 ^ 107) := by
    obtain ⟨f, v⟩ := of_decodes (w := wLl) (q := -(6292892054189535 / 2 ^ 107)) (by unfold wLl; decide +kernel)
    exact ⟨f, by unfold f64w; rw [v]; push_cast; ring⟩
  have h900 : (1000 : ℝ) ≤ 2 ^ 900 := by norm_num
  obtain ⟨s1, s2, s3, s4⟩ := t2s_spec q1 lf
    (by rw [q2, abs_of_nonneg (by linarith only [hp0])]; linarith only [hp2, h900])
    (by rw [lv]; exact le_trans (by norm_num [abs_le]) h900)
  set s := t2s ((sqDD a).1 * f64w wHalf64) (f64w wLh) with hsd
  rw [q2, lv] at s3 s4
  have hsr := rerr (val (sqDD a).1 / 2 + 8277062471433909 / 2 ^ 53)
  rw [← s3] at hsr
  have hS0 : 0 ≤ val (sqDD a).1 / 2 + 8277062471433909 / 2 ^ 53 := by positivity
  rw [abs_of_nonneg hS0] at hsr
  -- the low part
  have hr : |val s.2| ≤ 1 / 2 ^ 53 * 746 + 1 / 2 ^ 120 := by
    have : val s.2 = -(val s.1 - (val (sqDD a).1 / 2 + 8277062471433909 / 2 ^ 53)) := by linarith only [s4]
    rw [this, abs_neg]
    norm_num at hsr h1000 ⊢
    linarith only [hsr, hp2, h1000]
  have he' : |val (sqDD a).2| ≤ 1 / 2 ^ 53 * 1489 := by norm_num at he ⊢; linarith only [he, hs']
  obtain ⟨u1, -, u3⟩ := op_mul g2 hf (by
    rw [hhv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact le_trans (by linarith only [he'] : _ ≤ (1 : ℝ)) (by norm_num))
  rw [hhv] at u3
  have u4 : |val (sqDD a).2 * (1 / 2)| ≤ 1 / 2 ^ 53 * 745 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [he']
  have u5 : |val ((sqDD a).2 * f64w wHalf64)| ≤ 1 / 2 ^ 53 * 746 := by
    have := abs_sub_abs_le_abs_sub (val ((sqDD a).2 * f64w wHalf64)) (val (sqDD a).2 * (1 / 2))
    norm_num at this u3 u4 h1000 ⊢; linarith only [this, u3, u4, h1000]
  have mva : |val (f64w wLl)| ≤ 1 / 2 ^ 53 := by rw [mv]; norm_num [abs_le]
  have w0 : |val ((sqDD a).2 * f64w wHalf64) + val (f64w wLl)| ≤ 1 / 2 ^ 53 * 747 := by
    have := abs_add_le (val ((sqDD a).2 * f64w wHalf64)) (val (f64w wLl)); linarith only [this, u5, mva]
  obtain ⟨w1, -, w3⟩ := op_add u1 mf (w0.trans (by norm_num))
  have w4 : |val ((sqDD a).2 * f64w wHalf64 + f64w wLl)| ≤ 1 / 2 ^ 53 * 748 := by
    have := abs_sub_abs_le_abs_sub (val ((sqDD a).2 * f64w wHalf64 + f64w wLl))
      (val ((sqDD a).2 * f64w wHalf64) + val (f64w wLl))
    norm_num at this w3 w0 h1000 ⊢; linarith only [this, w3, w0, h1000]
  have x0 : |val s.2 + val ((sqDD a).2 * f64w wHalf64 + f64w wLl)| ≤ 1 / 2 ^ 53 * 1495 := by
    have := abs_add_le (val s.2) (val ((sqDD a).2 * f64w wHalf64 + f64w wLl))
    norm_num at this hr w4 ⊢; linarith only [this, hr, w4]
  obtain ⟨x1, -, x3⟩ := op_add s2 w1 (x0.trans (by norm_num))
  have x4 : |val (s.2 + ((sqDD a).2 * f64w wHalf64 + f64w wLl))| ≤ 1 / 2 ^ 53 * 1500 := by
    have := abs_sub_abs_le_abs_sub (val (s.2 + ((sqDD a).2 * f64w wHalf64 + f64w wLl)))
      (val s.2 + val ((sqDD a).2 * f64w wHalf64 + f64w wLl))
    norm_num at this x3 x0 h1000 ⊢; linarith only [this, x3, x0, h1000]
  have v1 : val (expDD a).1 = -val s.1 := val_neg s1
  have v2 : val (expDD a).2 = -val (s.2 + ((sqDD a).2 * f64w wHalf64 + f64w wLl)) := val_neg x1
  have hL := Mathri.Real.log2_pos
  obtain ⟨c1, c2⟩ := abs_le.1 l_close
  have hsum : |val s.1 + val (s.2 + ((sqDD a).2 * f64w wHalf64 + f64w wLl)) - (val a ^ 2 / 2 + lC)| ≤
      1 / 2 ^ 60 := by
    obtain ⟨x5, x6⟩ := abs_le.1 (x3.trans (add_le_add_left (mul_le_mul_of_nonneg_left x0
      (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)) _))
    obtain ⟨w5, w6⟩ := abs_le.1 (w3.trans (add_le_add_left (mul_le_mul_of_nonneg_left w0
      (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)) _))
    obtain ⟨u6, u7⟩ := abs_le.1 (u3.trans (add_le_add_left (mul_le_mul_of_nonneg_left u4
      (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)) _))
    rw [mv] at w5 w6
    rw [abs_le]
    norm_num at x5 x6 w5 w6 u6 u7 c1 c2 h1000 s4 ⊢
    constructor
    · linarith only [x5, w5, u6, c1, c2, h1000, s4, e1]
    · linarith only [x6, w6, u7, c1, c2, h1000, s4, e1]
  have hZs : -(val a ^ 2 / 2 + lC) ≤ 0 := by norm_num at c2 ⊢; linarith only [c2, hs0]
  rw [npdf_eq_exp]
  refine main_exp (neg_fin s1) (neg_fin x1) (by
      rw [v2, abs_neg]; exact x4.trans (by norm_num))
    (by rw [v1, v2, show -val s.1 + -val (s.2 + ((sqDD a).2 * f64w wHalf64 + f64w wLl)) -
          -(val a ^ 2 / 2 + lC) = -(val s.1 + val (s.2 + ((sqDD a).2 * f64w wHalf64 + f64w wLl)) -
          (val a ^ 2 / 2 + lC)) by ring, abs_neg]; exact hsum) ?_ ?_ ?_ ?_
  · norm_num at l1 c1 hs ⊢; linarith only [hs, l1, c1]
  · have : 0 ≤ (1024 - 1 / 2 ^ 45) * Real.log 2 := mul_nonneg (by norm_num) hL.le
    linarith only [this, hZs]
  · rw [v1]
    have h3 := (abs_le.1 hsr).1
    norm_num at h3 h1000 l1 ⊢
    linarith only [h3, h1000, hp0, hp2, l1]
  · rw [show wSub.toNat = 0x4042ced56331fce1 from rfl]
    constructor
    · intro h
      have := pow_le_pow_left₀ ha0 (mag_le fa ha0 (by norm_num) wa_sub' (by rw [hw]; omega)) 2
      norm_num at this l1 c1 ⊢
      linarith only [this, l1, c1]
    · intro h
      by_contra hc
      have := pow_le_pow_left₀ (by norm_num) (le_mag fa ha0 (by norm_num) wa_sub (by rw [hw]; omega)) 2
      norm_num at this l2 h c2
      linarith only [this, l2, h, c2]

/-- **The program is faithful** (`_p0`). -/
theorem p0_spec (name : String) :
    Spec64 (⟨name, shellIR wTinySq wHi64 wSub wC64 0#64 expDDIR⟩ : Fn1D).run 0 := by
  rw [show (⟨name, shellIR wTinySq wHi64 wSub wC64 0#64 expDDIR⟩ : Fn1D).run =
    shellF wTinySq wHi64 wSub wC64 0#64 expDD from
    funext (shellIR_run _ _ _ _ _ expDDIR_Eval name)]
  obtain ⟨s1, s2, s3⟩ := shellF_special wTinySq wHi64 wSub wC64 0#64 expDD (by decide)
  refine ⟨fun x hx => ?_, s1, s2, s3⟩
  rw [zpow_zero, one_mul, ← npdf_abs64]
  obtain ⟨fa, va, wa⟩ := mag_spec hx
  have ha0 : 0 ≤ val (f64w (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by rw [va]; exact abs_nonneg _
  have wa' : ExecFloat.Binary.toNatBits (f64w (ExecFloat.Binary.toNatBits x % 2 ^ 63)) % 2 ^ 63 =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [wa]; exact Nat.mod_mod _ _
  rcases shellF_fin wTinySq wHi64 wSub wC64 0#64 expDD hx with
    ⟨h, he⟩ | ⟨h, h', he⟩ | ⟨h, he⟩
  · rw [he]
    have hv := mag_lt fa ha0 (by norm_num) wa_tinySq (by rw [wa']; exact h)
    rw [va] at hv
    exact tiny_ok (abs_nonneg _) hv
  · rw [he, ← va]
    exact main_ok fa (le_mag fa ha0 (by norm_num) wa_tinySq (by rw [wa']; exact h)) (by rw [wa]; exact h')
  · rw [he]
    have hv := le_mag fa ha0 (by norm_num) wa_hi (by rw [wa']; exact h)
    rw [va] at hv
    obtain ⟨f0, v0⟩ := zero64'
    refine ⟨f0, ?_⟩
    rw [v0, zero_sub, abs_neg, abs_of_pos (npdf_pos' _)]
    exact (tail_le hv).trans (ulp64_ge_min _)

