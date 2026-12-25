/-
The error calculus of the binary64 inverse sines and cosines, for `x, y ≥ 0` below `2^500`: the roots
`A = √(|1-x| + |1-x+iy|)` and `C = √(1+x + |1+x+iy|)` within `3U`, and from them `(P + y (y/P))/2`,
`P = A C`, within `11U` (`mF_near`) and `y ((A/C + C/A)/2)` within `10U` and half the least subnormal
(`tF64_near`): only its last product can underflow.
-/
module

public import Mathri.Complex.Sqrt.Parts64
public import Mathri.Complex.Asin.Bounds
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Asin

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val zero64)
open Hypot (norm)

abbrev one64 : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000
abbrev half64 : Binary64 := ExecFloat.Binary.ofNatBits 0x3fe0000000000000

/-- `√(p + hypot(p, y))`. -/
def rtF (h : Fn2D) (p Y : Binary64) : Binary64 := ExecFloat.Binary.sqrt (p + h.run p Y)

def mF (A C Y : Binary64) : Binary64 := (A * C + Y * (Y / (A * C))) * half64
def tF64 (A C Y : Binary64) : Binary64 := Y * ((A / C + C / A) * half64)

variable {h : Fn2D} {X Y p v w : Binary64} {r : ℝ} {n b : ℕ}

/-- The root of a value within `3U` is itself within `3U`. -/
theorem sqrt_three (h : Nr 3 (2 * b) v r) (hb : b ≤ 1000) :
    Nr 3 b (ExecFloat.Binary.sqrt v) (√r) := by
  have hv := h.val_nn (by norm_num)
  have hU : U = 1048577 / 2 ^ 73 := rfl
  have hk : |√(val v) - √r| ≤ (3 / 2 * U + 1 / 2 ^ 90) * |√r| := by
    have h1 := h.rel.2
    push_cast at h1
    have hr := h.nn
    rw [abs_of_nonneg hr] at h1
    rw [abs_of_nonneg (Real.sqrt_nonneg r)]
    have e1 := Real.mul_self_sqrt hv
    have e2 := Real.mul_self_sqrt hr
    have p := Real.sqrt_nonneg (val v)
    have q := Real.sqrt_nonneg r
    generalize √(val v) = a at *
    generalize √r = c at *
    rw [← e1, ← e2] at h1
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have hcc := mul_nonneg q q
    rw [hU] at *
    rw [abs_le]
    constructor
    · by_contra hc
      have ha : a < c * (1 - (3 / 2 * (1048577 / 2 ^ 73) + 1 / 2 ^ 90)) := by linarith only [hc]
      have := mul_self_lt_mul_self p ha
      nlinarith only [this, h2, hcc]
    · by_contra hc
      have ha : c * (1 + (3 / 2 * (1048577 / 2 ^ 73) + 1 / 2 ^ 90)) < a := by linarith only [hc]
      have := mul_self_lt_mul_self (mul_nonneg q (by norm_num)) ha
      nlinarith only [this, h3, hcc]
  have hg : Rg b (√r) := by
    rcases h.rg with rfl | ⟨g1, g2⟩
    · exact .inl Real.sqrt_zero
    · rw [abs_of_nonneg h.nn] at g1 g2
      refine .inr ?_
      rw [abs_of_nonneg (Real.sqrt_nonneg r)]
      constructor
      · refine Real.le_sqrt_of_sq_le ?_
        rw [div_pow, one_pow, ← pow_mul, mul_comm b 2]; exact g1
      · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [← pow_mul, mul_comm b 2]; exact g2
  refine ⟨.of_op (z := √(val v)) (by rw [hU]; norm_num) hk (hg.nml hb)
    (fun _ => ⟨F64.sqrt_fin h.rel.1 hv, F64.sqrt_val h.rel.1 hv⟩) ?_, Real.sqrt_nonneg _, hg⟩
  rw [hU]; norm_num

/-- `x` is 1 or at least `2^-53` away. -/
theorem one_sub_ge (hX : Fin64 X) (h1 : val X ≠ 1) : 1 / 2 ^ 53 ≤ |1 - val X| := by
  obtain ⟨m, e, hm, hm1, -⟩ := F64.onGrid_val hX
  by_cases he : -53 ≤ e
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ e + 53 by omega)
    have e1 : 1 - val X = ((2 ^ 53 - m * 2 ^ k : ℤ) : ℝ) * (1 / 2 ^ 53) := by
      rw [hm, show e = (k : ℤ) - 53 by omega, zpow_sub₀ (by norm_num), zpow_natCast]
      push_cast
      rw [show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 by norm_cast]
      field_simp
      norm_num
    have h0 : (2 ^ 53 - m * 2 ^ k : ℤ) ≠ 0 := fun h => by
      rw [h] at e1; apply h1; push_cast at e1; linarith only [e1]
    have h2 : (1 : ℝ) ≤ |((2 ^ 53 - m * 2 ^ k : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 53)]
    exact le_mul_of_one_le_left (by positivity) h2
  · have h2 : |val X| ≤ 1 / 2 := by
      rw [hm, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e), ← Int.cast_abs]
      calc ((|m| : ℤ) : ℝ) * 2 ^ e ≤ 2 ^ (53 : ℤ) * 2 ^ (-54 : ℤ) := by
            refine mul_le_mul ?_ (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)
              (by positivity)
            exact_mod_cast hm1.le
        _ = 1 / 2 := by rw [← zpow_add₀ (by norm_num)]; norm_num
    have h3 := (abs_le.1 h2).2
    rw [abs_of_nonneg (by linarith only [h3])]
    have : (1 : ℝ) / 2 ^ 53 ≤ 1 / 2 := by norm_num
    linarith only [h3, this]

/-- `|1-x|` and `1+x`. -/
theorem ends_near (hX : Fin64 X) (px : 0 ≤ val X) (bx : val X ≤ 2 ^ 500) :
    Nr 1 501 (abs64F (one64 - X)) |1 - val X| ∧ Nr 1 501 (one64 + X) (1 + val X) := by
  obtain ⟨o1, o2⟩ := F64.wOne64_spec
  have h1 : (1 : ℝ) ≤ 2 ^ 500 := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ 501 = 2 ^ 500 * 2 := pow_succ 2 500
  have h3 : (1 : ℝ) / 2 ^ 501 ≤ 1 / 2 ^ 53 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h4 : (1 : ℝ) / 2 ^ 53 ≤ 1 := by norm_num
  have g1 : Rg 501 (1 - val X) := by
    by_cases hx : val X = 1
    · left; rw [hx, sub_self]
    · refine .inr ⟨h3.trans (one_sub_ge hX hx), ?_⟩
      rw [h2, abs_le]
      clear h2 h3
      generalize (2 : ℝ) ^ 500 = q at *
      constructor <;> linarith only [px, bx, h1]
  have g2 : Rg 501 (1 + val X) := by
    refine .inr ?_
    rw [abs_of_nonneg (by linarith only [px])]
    constructor
    · linarith only [px, h3, h4]
    · rw [h2]
      clear h2 h3
      generalize (2 : ℝ) ^ 500 = q at *
      linarith only [px, bx, h1]
  have r1 : Rel (one64 - X) (1 - val X) ((1 : ℕ) * U) := by
    refine .of_op (z := 1 - val X) (k := 0) (by norm_num) (by simp) (g1.nml (by norm_num))
      (fun hz => ?_) (by unfold U; norm_num)
    have f := F64.sub_fin o1 hX (by rw [o2]; exact hz)
    have e := F64.sub_val f
    rw [o2] at e; exact ⟨f, e⟩
  refine ⟨?_, .of_op (z := 1 + val X) (k := 0) (by norm_num) (by simp) (g2.nml (by norm_num))
      (fun hz => ?_) (by unfold U; norm_num), by linarith only [px], g2⟩
  · obtain ⟨a1, a2⟩ := abs64F_spec r1.1
    refine ⟨⟨a1, ?_⟩, abs_nonneg _, g1.abs⟩
    rw [a2, abs_abs]; exact (abs_abs_sub_abs_le _ _).trans r1.2
  · have f := F64.add_fin o1 hX (by rw [o2]; exact hz)
    have e := F64.add_val f
    rw [o2] at e; exact ⟨f, e⟩

private theorem not_ovf {z : ℝ} (h : z ≤ 2 ^ (1023 : ℤ)) : z < F64.ovf64 := by
  refine h.trans_lt ?_
  have h1 : (2 : ℝ) ^ 970 < 2 ^ 1023 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
  rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_ofNat 2 1023, F64.ovf64_def,
    show (2 : ℝ) ^ 1024 = 2 ^ 1023 * 2 from pow_succ 2 1023]
  generalize (2 : ℝ) ^ 1023 = p at *
  generalize (2 : ℝ) ^ 970 = q at *
  linarith only [h1]

/-- The root for `p` away from 0. -/
theorem rt_far {u : ℝ} (hh : Hypot.HypotSpec64CR h.run) (hp : Nr 1 501 p |u|) (hY : Fin64 Y)
    (py : 0 ≤ val Y) (by' : val Y ≤ 2 ^ 500) (hu : 1 / 2 ^ 53 ≤ |u|) :
    Nr 3 252 (rtF h p Y) (rt u (val Y)) := by
  have n1 := abs_le_norm u (val Y)
  have n2 := norm_le_add u (val Y)
  have e1 : norm |u| (val Y) = norm u (val Y) := by unfold Hypot.norm; rw [sq_abs]
  have pu := hp.rg.le
  rw [abs_abs] at pu
  have h2 : (2 : ℝ) ^ 501 = 2 ^ 500 * 2 := pow_succ 2 500
  have h3 : (2 : ℝ) ^ 502 = 2 ^ 501 * 2 := pow_succ 2 501
  have h5 : (0 : ℝ) < 2 ^ 500 := by positivity
  have hg : Rg 502 (norm u (val Y)) := by
    refine .inr ?_
    rw [abs_of_nonneg (norm_nonneg' _ _)]
    constructor
    · refine le_trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))) (hu.trans n1)
    · rw [abs_of_nonneg py] at n2
      rw [h3]
      rw [h2] at pu ⊢
      clear h2 h3
      generalize (2 : ℝ) ^ 500 = q at *
      linarith only [n2, pu, by', h5]
  have hH : Nr 2 502 (h.run p Y) (norm u (val Y)) := by
    have hr := norm_rel (k := (1 : ℕ) * U) (by have := U_pos; positivity) (by unfold U; norm_num)
      hp.rel.2 (show |val Y - val Y| ≤ _ by
        rw [sub_self, abs_zero]; have := U_pos; positivity)
    rw [e1] at hr
    refine .of_rn (fun hz => hh.1 p Y hp.rel.1 hY ?_) hr (norm_nonneg' _ _) hg (by norm_num)
      (by norm_num)
    rw [abs_of_nonneg (norm_nonneg' _ _)] at hz
    exact not_ovf hz
  exact sqrt_three ((hp.mono (by norm_num) (by norm_num)).add hH (by norm_num) (by norm_num)
    |>.mono le_rfl (by norm_num)) (by norm_num)

/-- And for `p = 0`. -/
theorem rt_zero (hh : Hypot.HypotSpec64CR h.run) (hp : Nr 1 501 p |(0 : ℝ)|) (hY : Fin64 Y)
    (py : 0 ≤ val Y) (by' : val Y ≤ 2 ^ 500) :
    Nr 3 537 (rtF h p Y) (rt 0 (val Y)) := by
  have h0 := hp.zero abs_zero
  have hn : ∀ y : ℝ, 0 ≤ y → norm 0 y = y := fun y hy => by
    unfold Hypot.norm; rw [sq, mul_zero, zero_add]; exact Real.sqrt_sq hy
  have b : val Y ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_ofNat 2 1023]
    exact by'.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨f1, f2⟩ := hh.1 p Y hp.rel.1 hY (by rw [h0, hn _ py]; exact not_ovf b)
  rw [h0, hn _ py, F64.roundAt_of_onGrid (F64.onGrid_val hY)] at f2
  have f3 := F64.add_fin hp.rel.1 f1 (by rw [h0, f2, zero_add, abs_of_nonneg py]; exact b)
  have f4 := F64.add_exact f3 (by rw [h0, f2, zero_add]; exact F64.onGrid_val hY)
  rw [h0, f2, zero_add] at f4
  have e : rt 0 (val Y) = √(val Y) := by unfold rt; rw [abs_zero, zero_add, hn _ py]
  rw [e]
  refine sqrt_three ⟨⟨f3, ?_⟩, py, ?_⟩ (by norm_num)
  · rw [f4, sub_self, abs_zero]; have := U_pos; positivity
  · by_cases hy : val Y = 0
    · exact .inl hy
    · right
      have g := val_ge hY hy
      rw [zpow_neg, ← one_div, show (2 : ℝ) ^ (1074 : ℤ) = 2 ^ 1074 from zpow_ofNat 2 1074] at g
      refine ⟨g, ?_⟩
      rw [abs_of_nonneg py]
      exact by'.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- `A` and `C`. -/
theorem roots_near (hh : Hypot.HypotSpec64CR h.run) (hX : Fin64 X) (hY : Fin64 Y)
    (px : 0 ≤ val X) (py : 0 ≤ val Y) (bx : val X ≤ 2 ^ 500) (by' : val Y ≤ 2 ^ 500) :
    Nr 3 537 (rtF h (abs64F (one64 - X)) Y) (rt (1 - val X) (val Y)) ∧
      Nr 3 252 (rtF h (one64 + X) Y) (rt (1 + val X) (val Y)) := by
  obtain ⟨h1, h2⟩ := ends_near hX px bx
  constructor
  · by_cases hx : val X = 1
    · rw [hx, sub_self] at h1 ⊢; exact rt_zero hh h1 hY py by'
    · exact (rt_far hh h1 hY py by' (one_sub_ge hX hx)).mono le_rfl (by norm_num)
  · have e : |1 + val X| = 1 + val X := abs_of_nonneg (by linarith only [px])
    rw [← e] at h2
    refine rt_far hh h2 hY py by' ?_
    rw [e]
    have : (1 : ℝ) / 2 ^ 53 ≤ 1 := by norm_num
    linarith only [this, px]

/-! ## The two parts -/

theorem _root_.Mathri.Complex.Ab.mono {m : ℕ} {e g : ℝ} (h : Ab n e w r) (hn : n ≤ m) (he : e ≤ g) : Ab m g w r := by
  refine ⟨h.fin, h.nn, h.err.trans ?_⟩
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (n : ℝ) ≤ m by exact_mod_cast hn) U_pos.le) h.nn
  linarith only [this, he]

theorem _root_.Mathri.Complex.Nr.ab (h : Nr n b w r) : Ab n 0 w r :=
  ⟨h.rel.1, h.nn, by have := h.rel.2; rwa [abs_of_nonneg h.nn, ← add_zero (_ * r)] at this⟩

theorem _root_.Mathri.Complex.Ab.absF {e : ℝ} (h : Ab n e w r) : Ab n e (abs64F w) r := by
  obtain ⟨a1, a2⟩ := abs64F_spec h.fin
  refine ⟨a1, h.nn, ?_⟩
  rw [a2]
  have hn := abs_abs_sub_abs_le (val w) r
  rw [abs_of_nonneg h.nn] at hn
  exact hn.trans h.err

/-- `y` times a value within a relative and an absolute error. -/
theorem _root_.Mathri.Complex.Ab.mulY {e : ℝ} (hY : Fin64 Y) (py : 0 ≤ val Y) (h : Ab n e w r) (hn : n ≤ 99) (he : 0 ≤ e)
    (hb : val Y * r ≤ 2 ^ 1000) (hb2 : val Y * e ≤ 2 ^ 1000) :
    Ab (n + 1) (val Y * e * (1 + 1 / 2 ^ 50) + eta) (Y * w) (val Y * r) := by
  have hr : 0 ≤ val Y * r := mul_nonneg py h.nn
  have hz : |val Y * val w - val Y * r| ≤ (n * U + 1 / 2 ^ 80) * (val Y * r) + val Y * e := by
    rw [← mul_sub, abs_mul, abs_of_nonneg py]
    have := mul_le_mul_of_nonneg_left h.err py
    linarith only [this, hr]
  have hf : |val Y * val w| ≤ 2 ^ (1023 : ℤ) := by
    have h1 : (n : ℝ) * U + 1 / 2 ^ 80 ≤ 1 := by
      have h2 := (nU_le (show n ≤ 1000 by omega)).2
      have : (1 : ℝ) / 2 ^ 42 + 1 / 2 ^ 80 ≤ 1 := by norm_num
      linarith only [h2, this]
    have h2 := mul_le_mul_of_nonneg_right h1 hr
    have h3 : (2 : ℝ) ^ 1000 * 2 ^ 3 ≤ 2 ^ (1023 : ℤ) := by
      rw [← pow_add]; exact pow_big (by norm_num)
    obtain ⟨z1, z2⟩ := abs_le.1 hz
    have h4 : (0 : ℝ) < 2 ^ 1000 := by positivity
    refine le_trans ?_ h3
    generalize (2 : ℝ) ^ 1000 = q at *
    rw [abs_le]
    constructor <;> linarith only [z1, z2, h2, hb, hb2, hr, h4, mul_nonneg py he]
  have f := F64.mul_fin hY h.fin hf
  exact Ab.round (by omega) (mul_nonneg py he) hr hz ⟨f, F64.mul_val f⟩

variable {A C : Binary64} {a c : ℝ}

theorem tF64_near (hA : Nr 3 537 A a) (hC : Nr 3 252 C c) (ha : a ≠ 0) (hc : c ≠ 0) (hY : Fin64 Y)
    (py : 0 ≤ val Y) (hb : tR a c (val Y) ≤ 2 ^ 1000) :
    Ab 10 eta (tF64 A C Y) (tR a c (val Y)) := by
  have q1 := hA.div hC hc (by norm_num) (by norm_num)
  have q2 := hC.div hA ha (by norm_num) (by norm_num)
  have s := q1.add (q2.mono le_rfl (by norm_num)) (by norm_num) (by norm_num)
  have s2 := s.mul half_spec (by norm_num) (by norm_num)
  have e : (a / c + c / a) * (1 / 2) = (a / c + c / a) / 2 := by ring
  rw [e] at s2
  have := Ab.mulY hY py s2.ab (by norm_num) le_rfl hb (by rw [mul_zero]; positivity)
  exact this.mono (by norm_num) (by rw [mul_zero, zero_mul, zero_add])

theorem mF_near (hA : Nr 3 537 A a) (hC : Nr 3 252 C c) (ha : 0 < a) (hc : 1 ≤ c) (hY : Fin64 Y)
    (py : 0 ≤ val Y) (by' : val Y ≤ 2 ^ 500) (hP : val Y ≤ a * c) :
    Nr 11 791 (mF A C Y) (mR a c (val Y)) := by
  have P := hA.mul hC (by norm_num) (by norm_num)
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc
  have p0 : 0 < a * c := mul_pos ha hc0
  have he := eta_pos
  have q1 : val Y / (a * c) ≤ 1 := by rw [div_le_one p0]; exact hP
  have q0 : 0 ≤ val Y / (a * c) := div_nonneg py p0.le
  have one : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have D := Ab.div (n := 0) (e := 0) (a := Y) (r := val Y) ⟨hY, py, by simp⟩ P.rel p0 (by norm_num)
    le_rfl (q1.trans one) (by rw [zero_div]; norm_num)
  have D' : Ab 8 eta (Y / (A * C)) (val Y / (a * c)) :=
    D.mono (by norm_num) (by rw [zero_div, zero_mul, zero_add])
  have eta1 : eta ≤ 1 := by unfold eta; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have ye : val Y * eta ≤ a * c * eta := mul_le_mul_of_nonneg_right hP he.le
  have b500 : (2 : ℝ) ^ 500 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have yq : val Y * (val Y / (a * c)) ≤ val Y := mul_le_of_le_one_right py q1
  have E := Ab.mulY hY py D' (by norm_num) he.le (yq.trans (by'.trans b500))
    ((mul_le_of_le_one_right py eta1).trans (by'.trans b500))
  have y0 : 0 ≤ val Y * (val Y / (a * c)) := mul_nonneg py q0
  -- the absolute error against `P ≥ 2^-537`
  have pl : 1 / 2 ^ 537 ≤ a * c := by
    rcases hA.rg with h | h
    · exact absurd h ha.ne'
    · rw [abs_of_pos ha] at h; exact h.1.trans (le_mul_of_one_le_right ha.le hc)
  have et : eta ≤ 1 / 2 ^ 90 * (1 / 2 ^ 537) := by
    unfold eta
    rw [one_div_mul_one_div, ← pow_add, zpow_neg, one_div]
    refine inv_anti₀ (by positivity) ?_
    rw [show ((2 : ℝ) ^ (1075 : ℤ)) = 2 ^ 1075 from zpow_ofNat 2 1075]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have et1 : eta ≤ 1 / 2 ^ 90 := et.trans (mul_le_of_le_one_right (by positivity)
    ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))))
  have et2 : eta ≤ 1 / 2 ^ 90 * (a * c) := et.trans (mul_le_mul_of_nonneg_left pl (by positivity))
  have et3 : val Y * eta ≤ 1 / 2 ^ 90 * (a * c) := by
    refine ye.trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right et1 p0.le
  have hz : |val (A * C) + val (Y * (Y / (A * C))) - (a * c + val Y * (val Y / (a * c)))| ≤
      ((9 : ℕ) * U + 1 / 2 ^ 80) * |a * c + val Y * (val Y / (a * c))| := by
    have h1 := P.rel.2
    have h2 := E.err
    rw [abs_of_pos p0] at h1
    rw [abs_of_nonneg (add_nonneg p0.le y0), show val (A * C) + val (Y * (Y / (A * C))) -
      (a * c + val Y * (val Y / (a * c))) = (val (A * C) - a * c) +
        (val (Y * (Y / (A * C))) - val Y * (val Y / (a * c))) by ring]
    refine (abs_add_le _ _).trans ?_
    have h3 : U ≤ 1 := by unfold U; norm_num
    have h4 := mul_nonneg U_pos.le p0.le
    push_cast at h1 h2 ⊢
    linarith only [h1, h2, et2, et3, y0, p0, h4]
  have hg : Rg 790 (a * c + val Y * (val Y / (a * c))) := by
    rcases P.rg with h | h
    · exact absurd h p0.ne'
    · rw [abs_of_pos p0] at h
      refine .inr ?_
      rw [abs_of_nonneg (add_nonneg p0.le y0)]
      constructor
      · refine (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans (h.1.trans ?_)
        linarith only [y0]
      · have : (2 : ℝ) ^ 790 = 2 ^ 789 * 2 := pow_succ 2 789
        rw [this]
        have h2 : a * c ≤ 2 ^ 789 := h.2
        generalize (2 : ℝ) ^ 789 = q at *
        linarith only [h2, yq, hP]
  have S : Nr 10 790 (A * C + Y * (Y / (A * C))) (a * c + val Y * (val Y / (a * c))) := by
    refine ⟨.of_op (k := (9 : ℕ) * U + 1 / 2 ^ 80) (by unfold U; norm_num) hz (hg.nml (by norm_num))
      (fun hz' => ?_) (unit_step (n := 9) (by norm_num) le_rfl), add_nonneg p0.le y0, hg⟩
    have f := F64.add_fin P.rel.1 E.fin hz'
    exact ⟨f, F64.add_val f⟩
  have R := S.mul half_spec (by norm_num) (by norm_num)
  have e : (a * c + val Y * (val Y / (a * c))) * (1 / 2) = mR a c (val Y) := by unfold mR; ring
  rw [e] at R
  exact R

end Mathri.Complex.Asin
