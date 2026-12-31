/-
On the domain of the kernel, `(h, l, w)` of the FMA-free `asinh`, `acosh` and `atanh` in any rounding
mode are close to the value (`Mathri.Asinh.NF.NK`): below `2^25` from the reductions of `Args`, past it
from `log 2x ± 1/(4x^2)`.
-/
module

public import Mathri.Asinh.F64.AnyMode.NoFma.Spec
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Mode
import Mathri.F64.EndsZ
import Mathri.F64.Exact
import Mathri.F64.ModeDD
import Mathri.F64.MagExact
import Mathri.Asinh.F64.RedSpec

@[expose] public section

namespace Mathri.Asinh.NF

open Mathri.IR Mathri.F64 Mathri.Asinh Mathri.Log Mathri.Log.LFN Mathri.Log2 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Words -/

/-- A word below that of `+inf` is a finite binary64 of value `wordVal`. -/
theorem nf_word {n : ℕ} (h : n < 0x7ff0000000000000) :
    Fin64 (ExecFloat.Binary.ofNatBits n : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits n : Binary64) = wordVal n := by
  have e : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits n : Binary64) = n :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)
  have f : Fin64 (ExecFloat.Binary.ofNatBits n : Binary64) :=
    (fin_iff_word64 _).2 (by rw [e]; omega)
  exact ⟨f, by rw [val_eq_wordVal f (by rw [e]; omega), e]⟩

theorem nf_const {w : ℕ} {q : ℚ} (hw : w < 0x7ff0000000000000) (h : decodes w q = true) :
    wordVal w = q := by
  rw [← (nf_word hw).2]; exact (of_decodes h).2

/-- The greatest binary64 below `2^1023`, and below `1`. -/
theorem wv_predTop : wordVal 0x7fdfffffffffffff = 2 ^ 1023 - 2 ^ 970 := by
  rw [wordVal, ite_eq_right (by norm_num), wordAbs]; norm_num

theorem wv_predOne : wordVal 0x3fefffffffffffff = 1 - 1 / 2 ^ 53 := by
  rw [wordVal, ite_eq_right (by norm_num), wordAbs]; norm_num

theorem wv_w26i : wordVal 0x3e53000000000000 = 19 / 16 / 2 ^ 26 := by
  have := nf_const (w := 0x3e53000000000000) (q := 19 / 16 / 2 ^ 26) (by norm_num) (by decide +kernel)
  push_cast at this; exact this

theorem wv_w25 : wordVal 0x4180000000000000 = 2 ^ 25 := by
  have := nf_const (w := 0x4180000000000000) (q := 2 ^ 25) (by norm_num) (by decide +kernel)
  push_cast at this; exact this

theorem wv_wTop : wordVal 0x7fe0000000000000 = 2 ^ 1023 := by
  have := nf_const (w := 0x7fe0000000000000) (q := 2 ^ 1023) (by norm_num) (by decide +kernel)
  push_cast at this; exact this

theorem wv_wOneUp : wordVal 0x3ff0000000000001 = 1 + 1 / 2 ^ 52 := by
  have := nf_const (w := 0x3ff0000000000001) (q := 1 + 1 / 2 ^ 52) (by norm_num) (by decide +kernel)
  push_cast at this; exact this

theorem wv_w27i : wordVal 0x3e48000000000000 = 3 / 2 / 2 ^ 27 := by
  have := nf_const (w := 0x3e48000000000000) (q := 3 / 2 / 2 ^ 27) (by norm_num) (by decide +kernel)
  push_cast at this; exact this

theorem wv_one : wordVal 0x3ff0000000000000 = 1 := by
  have := nf_const (w := 0x3ff0000000000000) (q := 1) (by norm_num) (by decide +kernel)
  push_cast at this; exact this

/-! ## Logarithms -/

/-- `log` of a double-double `t + tl` close to `S`. -/
private theorem nf_log_dd {t tl S : ℝ} (ht : 0 < t) (hS : 0 < S) (hl : |tl| ≤ t / 2 ^ 47)
    (h : |t + tl - S| ≤ S / 2 ^ 94) : |Real.log S - (Real.log t + tl / t)| ≤ 1 / 2 ^ 92 := by
  set e := tl / t with hed
  have he : |e| ≤ 1 / 2 ^ 47 := by
    rw [hed, abs_div, abs_of_pos ht, div_le_iff₀ ht]; linarith only [hl]
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have h1e : 0 < 1 + e := by linarith only [e1]
  have ettl : t + tl = t * (1 + e) := by rw [hed]; field_simp
  have le1 : Real.log (1 + e) ≤ e := by
    have := Real.log_le_sub_one_of_pos h1e; linarith only [this]
  have le2 : e - 2 * e ^ 2 ≤ Real.log (1 + e) := by
    have h1 := Real.one_sub_inv_le_log_of_pos h1e
    refine le_trans ?_ h1
    have h3 : (1 + e)⁻¹ ≤ 1 - e + 2 * e ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ h1e]
      have h4 := mul_nonneg (sq_nonneg e) (show (0 : ℝ) ≤ 1 + 2 * e by linarith only [e1])
      nlinarith only [h4]
    linarith only [h3]
  have e2' : e ^ 2 ≤ 1 / 2 ^ 94 := by
    have := mul_le_mul he he (abs_nonneg _) (by norm_num)
    rw [abs_mul_abs_self] at this; rw [sq]; exact this.trans (by norm_num)
  set r := (t + tl) / S with hrd
  have hr : |r - 1| ≤ 1 / 2 ^ 94 := by
    rw [show r - 1 = (t + tl - S) / S by rw [hrd]; field_simp, abs_div, abs_of_pos hS,
      div_le_iff₀ hS]
    linarith only [h]
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have hr0 : 0 < r := by linarith only [r1]
  have lr1 : Real.log r ≤ 1 / 2 ^ 94 := by
    have := Real.log_le_sub_one_of_pos hr0; linarith only [this, r2]
  have lr2 : -(1 / 2 ^ 93) ≤ Real.log r := by
    have h1 := Real.one_sub_inv_le_log_of_pos hr0
    refine le_trans ?_ h1
    have h3 : r⁻¹ ≤ 1 + 1 / 2 ^ 93 := by
      rw [inv_le_iff_one_le_mul₀ hr0]
      have h4 := mul_le_mul_of_nonneg_left (show 1 - 1 / 2 ^ 94 ≤ r by linarith only [r1])
        (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 93)
      exact le_trans (by norm_num) h4
    linarith only [h3]
  have elog : Real.log r = Real.log t + Real.log (1 + e) - Real.log S := by
    rw [hrd, Real.log_div (by rw [ettl]; exact (mul_pos ht h1e).ne') hS.ne', ettl,
      Real.log_mul ht.ne' h1e.ne']
  have c : (1 : ℝ) / 2 ^ 92 = 1 / 2 ^ 93 + 1 / 2 ^ 93 := by norm_num
  have c2 : (1 : ℝ) / 2 ^ 93 = 2 * (1 / 2 ^ 94) := by norm_num
  rw [abs_le]; constructor
  · linarith only [elog, lr1, le2, e2', c, c2]
  · linarith only [elog, lr2, le1, c, c2]

/-- `log ((1 + √(1 + σ y))/2)` is `σ y/4` to `y²/2`. -/
theorem nf_log_far {σ y : ℝ} (hσ : σ = 1 ∨ σ = -1) (y0 : 0 < y) (y1 : y ≤ 1 / 2 ^ 50) :
    |Real.log ((1 + √(1 + σ * y)) / 2) - σ * y / 4| ≤ y ^ 2 / 2 ∧
      |Real.log ((1 + √(1 + σ * y)) / 2)| ≤ y / 2 := by
  have hs : |σ * y| = y := by
    rcases hσ with rfl | rfl
    · rw [one_mul, abs_of_pos y0]
    · rw [neg_one_mul, abs_neg, abs_of_pos y0]
  set x := σ * y with hx
  obtain ⟨x1, x2⟩ := abs_le.1 hs.le
  have y2 : y ^ 2 ≤ y / 2 ^ 50 := by
    have := mul_le_mul_of_nonneg_left y1 y0.le; rw [sq]; linarith only [this]
  have xx : x ^ 2 = y ^ 2 := by rw [← sq_abs, hs]
  have h1x : 0 ≤ 1 + x := by linarith only [x1, y1]
  have s1 : √(1 + x) ≤ 1 + x / 2 := by
    rw [Real.sqrt_le_left (by linarith only [x1, y1])]
    have := sq_nonneg x
    nlinarith only [this]
  have s2 : 1 + x / 2 - y ^ 2 / 4 ≤ √(1 + x) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (1 + x / 2 - y ^ 2 / 4) ^ 2 = 1 + x + x ^ 2 / 4 - y ^ 2 / 2 - x * y ^ 2 / 4 +
        (y ^ 2) ^ 2 / 16 := by ring
    have h2 : -(y * y ^ 2) ≤ x * y ^ 2 := by
      have := mul_le_mul_of_nonneg_right x1 (sq_nonneg y); linarith only [this]
    have h3 : y * y ^ 2 ≤ y ^ 2 / 2 ^ 50 := by
      have := mul_le_mul_of_nonneg_right y1 (sq_nonneg y); linarith only [this]
    have h4 : (y ^ 2) ^ 2 ≤ y ^ 2 / 2 ^ 50 := by
      have h5 : y ^ 2 ≤ 1 / 2 ^ 50 := y2.trans (by linarith only [y1])
      have := mul_le_mul_of_nonneg_right h5 (sq_nonneg y); linarith only [this]
    have := sq_nonneg y
    linarith only [h1, h2, h3, h4, xx, this]
  set z := (√(1 + x) - 1) / 2 with hz
  have e : (1 + √(1 + x)) / 2 = 1 + z := by rw [hz]; ring
  rw [e]
  have z1 : z ≤ x / 4 := by rw [hz]; linarith only [s1]
  have z2 : x / 4 - y ^ 2 / 8 ≤ z := by rw [hz]; linarith only [s2]
  have zb : |z| ≤ y / 3 := abs_le.2 ⟨by linarith only [z2, x1, y2, y0], by linarith only [z1, x2, y0]⟩
  obtain ⟨b1, b2⟩ := abs_le.1 zb
  have h1z : 0 < 1 + z := by linarith only [b1, y1]
  have le1 : Real.log (1 + z) ≤ z := by
    have := Real.log_le_sub_one_of_pos h1z; linarith only [this]
  have le2 : z - 2 * z ^ 2 ≤ Real.log (1 + z) := by
    have h1 := Real.one_sub_inv_le_log_of_pos h1z
    refine le_trans ?_ h1
    have h3 : (1 + z)⁻¹ ≤ 1 - z + 2 * z ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ h1z]
      have h4 := mul_nonneg (sq_nonneg z) (show (0 : ℝ) ≤ 1 + 2 * z by linarith only [b1, y1])
      nlinarith only [h4]
    linarith only [h3]
  have zz : z ^ 2 ≤ y ^ 2 / 9 := by
    have := mul_le_mul zb zb (abs_nonneg _) (by linarith only [y0])
    rw [abs_mul_abs_self] at this; rw [sq, sq]; linarith only [this]
  have y20 := sq_nonneg y
  refine ⟨?_, ?_⟩
  · rw [abs_le]; constructor
    · linarith only [le2, z2, zz, y20]
    · linarith only [le1, z1, y20]
  · rw [abs_le]; constructor
    · linarith only [le2, z2, zz, y2, x1, y0]
    · linarith only [le1, z1, x2, y0]

/-! ## The kernel past `2^25` -/

/-- Exact doubling on the common large-argument domain of the hyperbolic logarithms. -/
theorem nf_double (m : Mode) {a : Binary64} (fa : Fin64 a)
    (ha0 : 2 ^ 25 ≤ val a) (ha1 : val a ≤ 2 ^ 1023 - 2 ^ 970) :
    let t := ExecFloat.Binary.add a a m
    Fin64 t ∧ val t = 2 * val a := by
  intro t
  set A := val a with hA
  have A0 : 0 < A := lt_of_lt_of_le (by norm_num) ha0
  have g2 : OnGrid (2 * A) := by
    obtain ⟨M, e, hM, hMa, he⟩ := onGrid_val fa
    refine ⟨M, e + 1, ?_, hMa, by omega⟩
    rw [hA, hM, zpow_add₀ (by norm_num), zpow_one]; ring
  have ft_vt : Fin64 t ∧ val t = 2 * A := by
    have hmax : |val a + val a| ≤ (Model.posMaxFinite fmt).toReal := by
      rw [← hA, ← two_mul, abs_of_pos (by linarith only [A0]), posMax_eq]
      have e : ((2 : ℝ) ^ 1023 - 2 ^ 970) * 2 = 9007199254740991 * 2 ^ (971 : ℤ) := by norm_num
      linarith only [ha1, e]
    have h : Fin64 t ∧ val t = Model.roundAt fmt (val a + val a) m := by
      unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
      change (ExecFloat.Binary.toModel (ExecFloat.Binary.add a a m)).isFinite = true ∧ _
      rw [ExecFloat.Binary.toModel_add]
      exact Model.add_finite_roundAt fmt_ieee fa fa hmax
    refine ⟨h.1, ?_⟩
    rw [h.2, ← hA, ← two_mul, roundAtM_of_onGrid m g2]
  exact ft_vt

/-- **Past `2^25`**: `th = 2a` and `n/q = σ/th²`, for `T = log (a (1 + √(1 + σ/a²)))`. -/
private theorem nf_far (m : Mode) {a n : Binary64} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (fa : Fin64 a)
    (ha0 : 2 ^ 25 ≤ val a) (ha1 : val a ≤ 2 ^ 1023 - 2 ^ 970) (fn : Fin64 n) (vn : val n = σ) :
    let t := ExecFloat.Binary.add a a m
    let T := Real.log (2 * val a) + Real.log ((1 + √(1 + σ * (val a ^ 2)⁻¹)) / 2)
    NK (kH m t) (kL m t n (nfSq m t)) (kW m t) T ∧
      NKS (kH m t) (kL m t n (nfSq m t)) (kW m t) T ∧ (2 : ℝ) ^ (-70 : ℤ) ≤ |T| := by
  intro t T
  set A := val a with hA
  have A0 : 0 < A := lt_of_lt_of_le (by norm_num) ha0
  have ft_vt : Fin64 t ∧ val t = 2 * A := nf_double m fa ha0 ha1
  obtain ⟨ft, vt⟩ := ft_vt
  have v40 : Fin64 (d64 w40) ∧ val (d64 w40) = 2 ^ 40 := by
    obtain ⟨f, v⟩ := nf_word (n := 0x4270000000000000) (by norm_num)
    have e : d64 w40 = ExecFloat.Binary.ofNatBits 0x4270000000000000 := rfl
    rw [e, v, wordVal, ite_eq_right (by norm_num), wordAbs]
    exact ⟨f, by norm_num⟩
  set c := if t < d64 w40 then t else d64 w40 with hcd
  have hc : Fin64 c ∧ 2 ^ 26 ≤ val c ∧ val c ≤ 2 ^ 40 ∧ (A ≤ 2 ^ 31 → val c = 2 * A) ∧
      (2 ^ 31 < A → 2 ^ 32 ≤ val c) := by
    have h40 : (2 : ℝ) ^ 26 = 2 * 2 ^ 25 := by norm_num
    by_cases h : t < d64 w40
    · have h' := (lt_iff ft v40.1).1 h
      rw [vt, v40.2] at h'
      rw [hcd, ite_eq_left h, vt]
      refine ⟨ft, by linarith only [ha0, h40], h'.le, fun _ => rfl, fun h31 => ?_⟩
      have : (2 : ℝ) ^ 32 = 2 * 2 ^ 31 := by norm_num
      linarith only [h31, this]
    · have h' : 2 ^ 40 ≤ val t := by
        rw [← v40.2]; exact le_of_not_gt fun hh => h ((lt_iff ft v40.1).2 hh)
      rw [vt] at h'
      rw [hcd, ite_eq_right h, v40.2]
      refine ⟨v40.1, by norm_num, le_rfl, fun h31 => ?_, fun _ => by norm_num⟩
      exfalso
      have : (2 : ℝ) ^ 40 = 2 * 2 ^ 39 := by norm_num
      have e : (2 : ℝ) ^ 31 < 2 ^ 39 := by norm_num
      linarith only [h', h31, this, e]
  obtain ⟨fc, c0, c1, cA, cB⟩ := hc
  have eq : nfSq m t = ExecFloat.Binary.mul c c m := rfl
  rw [eq]
  have cc0 : 2 ^ 52 ≤ val c * val c := by
    exact le_trans (by norm_num) (mul_le_mul c0 c0 (by positivity) (le_trans (by positivity) c0))
  have cc1 : val c * val c ≤ 2 ^ 80 := by
    exact (mul_le_mul c1 c1 (le_trans (by positivity) c0) (by positivity)).trans (by norm_num)
  have ccp : 0 < val c * val c := lt_of_lt_of_le (by positivity) cc0
  obtain ⟨fq, eq'⟩ := mulM_err m fc fc (by
    rw [abs_of_pos ccp]; exact cc1.trans (by norm_num))
  set q := ExecFloat.Binary.mul c c m with hqd
  rw [abs_of_pos ccp, u_eq] at eq'
  have rq : |val q - val c * val c| ≤ val c * val c / 2 ^ 51 := by
    have h1 : 2 * η ≤ 1 := by norm_num
    have h2 : (1 : ℝ) ≤ val c * val c / 2 ^ 52 := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact cc0
    have h3 : 2 * (1 / 9007199254740992) * (val c * val c) = val c * val c / 2 ^ 52 := by
      rw [show (9007199254740992 : ℝ) = 2 ^ 53 by norm_num]; ring
    have h4 : val c * val c / 2 ^ 51 = val c * val c / 2 ^ 52 + val c * val c / 2 ^ 52 := by ring
    linarith only [eq', h1, h2, h3, h4]
  obtain ⟨q1, q2⟩ := abs_le.1 rq
  have q0 : 2 ^ 51 ≤ val q := by
    have h1 : (2 : ℝ) ^ 51 = 2 ^ 52 - 2 ^ 51 := by norm_num
    have h2 : val c * val c / 2 ^ 51 ≤ val c * val c / 2 := by
      exact div_le_div_of_nonneg_left ccp.le (by norm_num) (by norm_num)
    linarith only [q1, cc0, h1, h2]
  have qp : 0 < val q := lt_of_lt_of_le (by positivity) q0
  -- `log (2a)`
  have vtb : 2 ^ 26 ≤ val t := by
    rw [vt]; have : (2 : ℝ) ^ 26 = 2 * 2 ^ 25 := by norm_num
    linarith only [ha0, this]
  have hlog : 17 ≤ Real.log (val t) := by
    have h1 : Real.log (2 ^ 26) ≤ Real.log (val t) := Real.log_le_log (by positivity) vtb
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_gt_d9
    push_cast at h1
    linarith only [h1, h2]
  set y := (A ^ 2)⁻¹ with hy
  have y0 : 0 < y := inv_pos.2 (pow_pos A0 2)
  have y1 : y ≤ 1 / 2 ^ 50 := by
    rw [hy, one_div]
    refine inv_anti₀ (by positivity) ?_
    calc (2 : ℝ) ^ 50 = (2 ^ 25) ^ 2 := by norm_num
      _ ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) ha0 2
  obtain ⟨d1, d2⟩ := nf_log_far hσ y0 y1
  set δ := Real.log ((1 + √(1 + σ * y)) / 2) with hδ
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hnq : |val n / val q| = (val q)⁻¹ := by
    rw [vn, abs_div, hσa, abs_of_pos qp, one_div]
  have hnq' : (val q)⁻¹ ≤ 1 / 2 ^ 51 := by
    rw [one_div]; exact inv_anti₀ (by positivity) q0
  have hdq : |δ - val n / val q| ≤ 1 / 2 ^ 62 := by
    rcases le_or_gt A (2 ^ 31) with hA31 | hA31
    · have ec := cA hA31
      have e4 : σ * y / 4 = σ / (val c * val c) := by
        rw [hy, ec]; field_simp; ring
      have h1 : |σ / (val c * val c) - val n / val q| ≤ 1 / 2 ^ 90 := by
        rw [vn, show σ / (val c * val c) - σ / val q =
          σ * ((val q - val c * val c) / (val c * val c * val q)) by
            field_simp [ccp.ne', qp.ne'], abs_mul, hσa, one_mul, abs_div,
          abs_of_pos (mul_pos ccp qp), div_le_iff₀ (mul_pos ccp qp)]
        refine rq.trans ?_
        have h2 : (2 : ℝ) ^ 40 ≤ val q := le_trans (by norm_num) q0
        have h3 := mul_le_mul_of_nonneg_left h2 ccp.le
        have h4 : val c * val c / 2 ^ 51 ≤ 1 / 2 ^ 90 * (val c * val c * 2 ^ 40) := by
          have e : (1 : ℝ) / 2 ^ 90 * (val c * val c * 2 ^ 40) = val c * val c / 2 ^ 50 := by ring
          rw [e]; exact div_le_div_of_nonneg_left ccp.le (by positivity) (by norm_num)
        exact h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      have h5 : y ^ 2 / 2 ≤ 1 / 2 ^ 90 := by
        have := pow_le_pow_left₀ y0.le y1 2
        have e : ((1 : ℝ) / 2 ^ 50) ^ 2 / 2 ≤ 1 / 2 ^ 90 := by norm_num
        exact (div_le_div_of_nonneg_right this (by norm_num)).trans e
      have h6 := abs_sub_le δ (σ * y / 4) (val n / val q)
      rw [e4] at h6 d1
      have e : (1 : ℝ) / 2 ^ 90 + 1 / 2 ^ 90 ≤ 1 / 2 ^ 62 := by norm_num
      linarith only [h6, d1, h5, h1, e]
    · have ec := cB hA31
      have y62 : y ≤ 1 / 2 ^ 62 := by
        rw [hy, one_div]
        refine inv_anti₀ (by positivity) ?_
        calc (2 : ℝ) ^ 62 = (2 ^ 31) ^ 2 := by norm_num
          _ ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) hA31.le 2
      have q63 : 2 ^ 63 ≤ val q := by
        have h1 : 2 ^ 64 ≤ val c * val c :=
          le_trans (by norm_num) (mul_le_mul ec ec (by positivity) (le_trans (by positivity) ec))
        have h2 : val c * val c / 2 ^ 51 ≤ val c * val c / 2 :=
          div_le_div_of_nonneg_left ccp.le (by norm_num) (by norm_num)
        have h3 : (2 : ℝ) ^ 63 = 2 ^ 64 / 2 := by norm_num
        linarith only [q1, h1, h2, h3]
      have h4 : (val q)⁻¹ ≤ 1 / 2 ^ 63 := by rw [one_div]; exact inv_anti₀ (by positivity) q63
      have h5 := abs_sub δ (val n / val q)
      have e : (1 : ℝ) / 2 ^ 62 / 2 + 1 / 2 ^ 63 = 1 / 2 ^ 62 := by norm_num
      linarith only [h5, d2, y62, hnq, h4, e]
  have T' : T = Real.log (val t) + δ := by rw [vt]
  have k62 : (1 : ℝ) / 2 ^ 62 ≤ Real.log (val t) / 2 ^ 66 := by
    have h1 : (1 : ℝ) / 2 ^ 62 = 16 / 2 ^ 66 := by norm_num
    rw [h1]; exact div_le_div_of_nonneg_right (by linarith only [hlog]) (by positivity)
  refine k_spec m ft fn fq ?_ ?_ ?_ ?_ ?_
  · have : (1 : ℝ) + 1 / 2 ^ 40 ≤ 2 ^ 26 := by norm_num
    linarith only [vtb, this]
  · rw [abs_of_pos qp]; exact le_trans (by norm_num) q0
  · rw [vn, hσa]; norm_num
  · rw [hnq]
    refine hnq'.trans ?_
    have h1 : (1 : ℝ) / 2 ^ 51 ≤ 17 / 2 ^ 17 := by norm_num
    exact h1.trans (div_le_div_of_nonneg_right hlog (by positivity))
  · rw [T', show Real.log (val t) + δ - (Real.log (val t) + val n / val q) = δ - val n / val q by
      ring]
    exact hdq.trans k62

/-! ## The three functions -/

/-- **Below `2^25`**: `th + tl` close to `S`, `T = log S`. -/
private theorem nf_near (m : Mode) {t tl : Binary64} {S : ℝ} (ft : Fin64 t) (fl : Fin64 tl)
    (ht : 1 + 9 / 8 / 2 ^ 26 ≤ val t) (_ : val t ≤ 2 ^ 60) (hS : 0 < S)
    (hl : |val tl| ≤ val t / 2 ^ 47) (hb : |val tl| ≤ 2 ^ 20)
    (h : |val t + val tl - S| ≤ S / 2 ^ 94) :
    NK (kH m t) (kL m t tl t) (kW m t) (Real.log S) ∧
      NKS (kH m t) (kL m t tl t) (kW m t) (Real.log S) ∧ (2 : ℝ) ^ (-70 : ℤ) ≤ |Real.log S| := by
  have t1 : (1 : ℝ) ≤ val t := le_trans (by norm_num) ht
  have t0 : 0 < val t := lt_of_lt_of_le one_pos t1
  have hlog : 1 / 2 ^ 26 ≤ Real.log (val t) := by
    have h1 := Real.one_sub_inv_le_log_of_pos t0
    have h2 : (val t)⁻¹ ≤ 1 - 1 / 2 ^ 26 := by
      rw [inv_le_iff_one_le_mul₀ t0]
      have := mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 26)
      exact le_trans (by norm_num) this
    linarith only [h1, h2]
  have hq : |val tl / val t| ≤ 1 / 2 ^ 47 := by
    rw [abs_div, abs_of_pos t0, div_le_iff₀ t0]; linarith only [hl]
  refine k_spec m ft fl ft ?_ ?_ hb ?_ ?_
  · have : (1 : ℝ) + 1 / 2 ^ 40 ≤ 1 + 9 / 8 / 2 ^ 26 := by norm_num
    exact this.trans ht
  · rw [abs_of_pos t0]; linarith only [t1]
  · refine hq.trans ?_
    have h1 : (1 : ℝ) / 2 ^ 47 ≤ 1 / 2 ^ 26 / 2 ^ 17 := by norm_num
    exact h1.trans (div_le_div_of_nonneg_right hlog (by positivity))
  · refine (nf_log_dd t0 hS hl h).trans ?_
    have h1 : (1 : ℝ) / 2 ^ 92 = 1 / 2 ^ 26 / 2 ^ 66 := by norm_num
    rw [h1]; exact div_le_div_of_nonneg_right hlog (by positivity)

/-- The sign word of `x`, and `x` from `|x|`. -/
theorem nf_abs {x : Binary64} (fx : Fin64 x) {ux ax : BitVec 64}
    (hux : ux = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (hax : ax = ux &&& 0x7fffffffffffffff#64) (h : ax.toNat < 0x7ff0000000000000) :
    let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
    Fin64 a ∧ val a = wordVal ax.toNat ∧ |val x| = val a ∧
      ((ux &&& 0x8000000000000000#64 = 0#64 ∧ val x = val a) ∨
        (ux &&& 0x8000000000000000#64 = 0x8000000000000000#64 ∧ val x = -val a)) := by
  intro a
  obtain ⟨fa, va⟩ := nf_word h
  have haxn : ax.toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [hax, hux, word64_abs_toNat]
  have habs : |val x| = val a := by
    change _ = val (ExecFloat.Binary.ofNatBits ax.toNat : Binary64)
    rw [va, haxn, abs_val_word fx]
  refine ⟨fa, va, habs, ?_⟩
  have hs : ux &&& 0x8000000000000000#64 = 0#64 ∨
      ux &&& 0x8000000000000000#64 = 0x8000000000000000#64 := by
    have h2 := Nat.and_two_pow ux.toNat 63
    have e : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
    cases hb : ux.toNat.testBit 63
    · left
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, e, h2, hb]; rfl
    · right
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, e, h2, hb]; rfl
  have hsplit : ax ^^^ (ux &&& 0x8000000000000000#64) = ux := by
    have hn : (0x8000000000000000#64 : BitVec 64) = ~~~(0x7fffffffffffffff#64) := by decide
    rw [hax, hn]
    ext i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
    cases ux[i] <;> cases (0x7fffffffffffffff#64)[i] <;> rfl
  have hx : kSgn (ux &&& 0x8000000000000000#64) a = x := by
    have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) = ax := by
      have : ExecFloat.Binary.toNatBits a = ax.toNat :=
        ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)
      rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    unfold kSgn
    rw [hw, hsplit, hux, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x),
      ExecFloat.Binary.ofNatBits_toNatBits]
  rcases hs with h0 | h1
  · left
    rw [h0, sp_xor0] at hx
    exact ⟨h0, by rw [hx]⟩
  · right
    rw [h1] at hx
    refine ⟨h1, ?_⟩
    have := (sp_xor a fa).2
    rwa [hx] at this

/-- `asinh a` and `acosh a` as `log 2a` and the rest. -/
theorem nf_split {A σ : ℝ} (A0 : 0 < A) (_ : 0 ≤ 1 + σ * (A ^ 2)⁻¹) :
    Real.log (A + √(A ^ 2 + σ)) = Real.log (2 * A) + Real.log ((1 + √(1 + σ * (A ^ 2)⁻¹)) / 2) := by
  have e : √(A ^ 2 + σ) = A * √(1 + σ * (A ^ 2)⁻¹) := by
    have h1 : A ^ 2 + σ = A ^ 2 * (1 + σ * (A ^ 2)⁻¹) := by field_simp
    rw [h1, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq A0.le]
  have h2 : 0 < (1 + √(1 + σ * (A ^ 2)⁻¹)) / 2 := by
    have := Real.sqrt_nonneg (1 + σ * (A ^ 2)⁻¹); linarith only [this]
  rw [e, ← Real.log_mul (by linarith only [A0]) h2.ne']
  congr 1; ring

/-- **`asinh`** on `19/16·2^-26 ≤ |x| < 2^1023`. -/
theorem asn_nk (m : Mode) {x : Binary64} (fx : Fin64 x) {ux ax : BitVec 64}
    (hux : ux = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (hax : ax = ux &&& 0x7fffffffffffffff#64) (hlo : 0x3e53000000000000 ≤ ax.toNat)
    (hhi : ax.toNat < 0x7fe0000000000000) :
    NK (hlOf m false (asnA m ux ax x)).1 (hlOf m false (asnA m ux ax x)).2.1
      (hlOf m false (asnA m ux ax x)).2.2 (Real.arsinh (val x)) := by
  obtain ⟨fa, va, -, hs⟩ := nf_abs fx hux hax (by omega)
  set a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat with had
  have a0 : 19 / 16 / 2 ^ 26 ≤ val a := by rw [va, ← wv_w26i]; exact wordVal_le hlo
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have big : BitVec.ult 0x417fffffffffffff#64 ax = decide (0x4180000000000000 ≤ ax.toNat) := by
    rw [BitVec.ult_eq_decide, show (0x417fffffffffffff#64).toNat = 0x417fffffffffffff from rfl]
    rfl
  -- the value on `|x|`
  have key : ∀ t n q : Binary64, (asnA m ux ax x) = (t, n, q, ux &&& 0x8000000000000000#64) →
      NK (kH m t) (kL m t n q) (kW m t) (Real.arsinh (val a)) →
      NK (hlOf m false (asnA m ux ax x)).1 (hlOf m false (asnA m ux ax x)).2.1
        (hlOf m false (asnA m ux ax x)).2.2 (Real.arsinh (val x)) := by
    intro t n q e H
    rw [e]
    rcases hs with ⟨s0, vx⟩ | ⟨s1, vx⟩
    · rw [s0, vx]
      change NK (kSgn 0#64 (kH m t)) (kSgn 0#64 (kL m t n q)) (kW m t) _
      rw [sp_xor0, sp_xor0]; exact H
    · rw [s1, vx, Real.arsinh_neg]
      exact H.neg
  by_cases hb : 0x4180000000000000 ≤ ax.toNat
  · have a1 : 2 ^ 25 ≤ val a := by rw [va, ← wv_w25]; exact wordVal_le hb
    have a2 : val a ≤ 2 ^ 1023 - 2 ^ 970 := by
      rw [va, ← wv_predTop]; exact wordVal_le (by omega)
    obtain ⟨f1, v1⟩ := w1_spec
    refine key (ExecFloat.Binary.add a a m) (d64 wOne64)
      (nfSq m (ExecFloat.Binary.add a a m)) ?_ ?_
    · unfold asnA
      simp only [big, hb, decide_true, ite_true, ← had]
    · have H := (nf_far m (σ := 1) (Or.inl rfl) fa a1 a2 f1 v1).1
      have e : Real.arsinh (val a) =
          Real.log (2 * val a) + Real.log ((1 + √(1 + 1 * (val a ^ 2)⁻¹)) / 2) := by
        rw [← nf_split ap (by positivity), add_comm (val a ^ 2)]; rfl
      rw [e]; exact H
  · have a1 : val a ≤ 2 ^ 25 := by rw [va, ← wv_w25]; exact wordVal_le (by omega)
    have cond : BitVec.ult (ax - w26i) (w25 - w26i) = true := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_sub,
        show (w25 - w26i).toNat = 0x4180000000000000 - 0x3e53000000000000 by decide,
        show w26i.toNat = 0x3e53000000000000 from rfl]
      omega
    obtain ⟨ft, fl, hl, h⟩ := nsT_spec m fa (le_trans (by norm_num) a0) a1
    set A := val a with hA
    have sq1 : 1 ≤ √(1 + A ^ 2) := by
      rw [show (1 : ℝ) = √1 by rw [Real.sqrt_one]]
      exact Real.sqrt_le_sqrt (by rw [Real.sqrt_one]; linarith only [sq_nonneg A])
    have sq2 : √(1 + A ^ 2) ≤ 1 + A := by
      rw [Real.sqrt_le_left (by linarith only [ap])]
      nlinarith only [ap]
    set S := A + √(1 + A ^ 2) with hSd
    have S0 : 0 < S := by linarith only [ap, sq1]
    set t := (nsT m a).1
    set tl := (nsT m a).2
    obtain ⟨h1, h2⟩ := abs_le.1 h
    have tt : val t ≤ 2 ^ 27 ∧ 1 + 9 / 8 / 2 ^ 26 ≤ val t := by
      have ht0 : 0 ≤ val t := by
        have := (abs_nonneg _).trans hl
        have e : val t / 2 ^ 47 * 2 ^ 47 = val t := by field_simp
        rw [← e]; exact mul_nonneg this (by positivity)
      obtain ⟨l1, l2⟩ := abs_le.1 hl
      have S27 : S ≤ 2 ^ 26 + 2 := by
        have e : (2 : ℝ) ^ 26 = 2 * 2 ^ 25 := by norm_num
        linarith only [a1, sq2, e]
      have Slo : 1 + 19 / 16 / 2 ^ 26 ≤ S := by linarith only [a0, sq1]
      constructor
      · have e : (2 : ℝ) ^ 27 = 2 * 2 ^ 26 := by norm_num
        have e2 : (16 : ℝ) ≤ 2 ^ 26 := by norm_num
        linarith only [h2, l1, S27, e, e2, ht0, S0]
      · have e : (1 : ℝ) + 9 / 8 / 2 ^ 26 ≤ (1 + 19 / 16 / 2 ^ 26) * (1 - 1 / 2 ^ 45) := by
          norm_num
        have k := mul_le_mul_of_nonneg_right Slo (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 45)
        linarith only [e, k, h1, l2, ht0, S0]
    have btl : |val tl| ≤ 2 ^ 20 := by
      refine hl.trans ?_
      have e : (2 : ℝ) ^ 27 / 2 ^ 47 = 1 / 2 ^ 20 := by norm_num
      exact (div_le_div_of_nonneg_right tt.1 (by positivity)).trans (e ▸ by norm_num)
    refine key t tl t ?_ ?_
    · unfold asnA
      simp only [big, hb, decide_false, Bool.false_eq_true, ↓reduceIte, cond, ← had]
      rfl
    · exact (nf_near m ft fl tt.2 (tt.1.trans (by norm_num)) S0 hl btl h).1

/-- **`acosh`** on `1 < x < 2^1023`. -/
theorem acn_nk (m : Mode) {x : Binary64} {ux : BitVec 64}
    (hux : ux = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (hlo : 0x3ff0000000000001 ≤ ux.toNat) (hhi : ux.toNat < 0x7fe0000000000000) :
    Fin64 x ∧ 1 + 1 / 2 ^ 52 ≤ val x ∧
      NK (hlOf m false (acnA m ux x)).1 (hlOf m false (acnA m ux x)).2.1
        (hlOf m false (acnA m ux x)).2.2 (Real.arcosh (val x)) := by
  have hb' : ux.toNat = ExecFloat.Binary.toNatBits x := by
    rw [hux, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have hxw : (ExecFloat.Binary.ofNatBits ux.toNat : Binary64) = x := by
    rw [hb', ExecFloat.Binary.ofNatBits_toNatBits]
  obtain ⟨fx, vx⟩ := nf_word (n := ux.toNat) (by omega)
  rw [hxw] at fx vx
  have x0 : 1 + 1 / 2 ^ 52 ≤ val x := by rw [vx, ← wv_wOneUp]; exact wordVal_le hlo
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  refine ⟨fx, x0, ?_⟩
  have big : BitVec.ult (ux - w25) 0x3e70000000000000#64 =
      decide (0x4180000000000000 ≤ ux.toNat) := by
    rw [BitVec.ult_eq_decide, BitVec.toNat_sub,
      show w25.toNat = 0x4180000000000000 from rfl,
      show (0x3e70000000000000#64).toNat = 0x3e70000000000000 from rfl]
    exact decide_eq_decide.2 (by omega)
  have key : ∀ t n q : Binary64, (acnA m ux x) = (t, n, q, 0#64) →
      NK (kH m t) (kL m t n q) (kW m t) (Real.arcosh (val x)) →
      NK (hlOf m false (acnA m ux x)).1 (hlOf m false (acnA m ux x)).2.1
        (hlOf m false (acnA m ux x)).2.2 (Real.arcosh (val x)) := by
    intro t n q e H
    rw [e]
    change NK (kSgn 0#64 (kH m t)) (kSgn 0#64 (kL m t n q)) (kW m t) _
    rw [sp_xor0, sp_xor0]; exact H
  by_cases hb : 0x4180000000000000 ≤ ux.toNat
  · have a1 : 2 ^ 25 ≤ val x := by rw [vx, ← wv_w25]; exact wordVal_le hb
    have a2 : val x ≤ 2 ^ 1023 - 2 ^ 970 := by
      rw [vx, ← wv_predTop]; exact wordVal_le (by omega)
    obtain ⟨f1, v1⟩ := of_decodes (w := wMOne64) (q := -1) (by decide +kernel)
    push_cast at v1
    refine key (ExecFloat.Binary.add x x m) (d64 wMOne64)
      (nfSq m (ExecFloat.Binary.add x x m)) ?_ ?_
    · unfold acnA
      simp only [big, hb, decide_true, ite_true]
    · have H := (nf_far m (σ := -1) (Or.inr rfl) fx a1 a2 f1 v1).1
      have e : Real.arcosh (val x) =
          Real.log (2 * val x) + Real.log ((1 + √(1 + -1 * (val x ^ 2)⁻¹)) / 2) := by
        rw [← nf_split xp, ← sub_eq_add_neg]; rfl
        rw [neg_one_mul, ← sub_eq_add_neg, sub_nonneg]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_trans (by norm_num) x0))
      rw [e]; exact H
  · have a1 : val x ≤ 2 ^ 25 := by rw [vx, ← wv_w25]; exact wordVal_le (by omega)
    have cond : BitVec.ult (ux - wOneUp) (w25 - wOneUp) = true := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_sub,
        show (w25 - wOneUp).toNat = 0x4180000000000000 - 0x3ff0000000000001 by decide,
        show wOneUp.toNat = 0x3ff0000000000001 from rfl]
      omega
    obtain ⟨ft, fl, hl, h⟩ := ncT_spec m fx x0 a1
    set X := val x with hX
    have x2 : 1 + 1 / 2 ^ 51 ≤ X ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) x0 2
      refine le_trans ?_ h1
      have e : ((1 : ℝ) + 1 / 2 ^ 52) ^ 2 = 1 + 1 / 2 ^ 51 + 1 / 2 ^ 104 := by norm_num
      have : (0 : ℝ) ≤ 1 / 2 ^ 104 := by positivity
      linarith only [e, this]
    have sq1 : 1 / 2 ^ 26 ≤ √(X ^ 2 - 1) := by
      rw [show (1 : ℝ) / 2 ^ 26 = √(1 / 2 ^ 52) by
        rw [show (1 : ℝ) / 2 ^ 52 = (1 / 2 ^ 26) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      refine Real.sqrt_le_sqrt ?_
      have e : (1 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 51 := by norm_num
      linarith only [x2, e]
    have sq2 : √(X ^ 2 - 1) ≤ X := by
      rw [Real.sqrt_le_left xp.le]; linarith only
    set S := X + √(X ^ 2 - 1) with hSd
    have S0 : 0 < S := by linarith only [xp, Real.sqrt_nonneg (X ^ 2 - 1)]
    set t := (ncT m x).1
    set tl := (ncT m x).2
    obtain ⟨h1, h2⟩ := abs_le.1 h
    have tt : val t ≤ 2 ^ 27 ∧ 1 + 9 / 8 / 2 ^ 26 ≤ val t := by
      have ht0 : 0 ≤ val t := by
        have := (abs_nonneg _).trans hl
        have e : val t / 2 ^ 47 * 2 ^ 47 = val t := by field_simp
        rw [← e]; exact mul_nonneg this (by positivity)
      obtain ⟨l1, l2⟩ := abs_le.1 hl
      have S27 : S ≤ 2 ^ 26 := by
        have e : (2 : ℝ) ^ 26 = 2 * 2 ^ 25 := by norm_num
        linarith only [a1, sq2, e]
      have Slo : 1 + 19 / 16 / 2 ^ 26 ≤ S := by
        -- `√(x² - 1) ≥ 2^-26` from `x ≥ 1 + 2^-52`, and `√(2^-51) ≥ 19/16·2^-26`
        have s3 : 19 / 16 / 2 ^ 26 ≤ √(X ^ 2 - 1) := by
          refine Real.le_sqrt_of_sq_le ?_
          have e : ((19 : ℝ) / 16 / 2 ^ 26) ^ 2 ≤ 1 / 2 ^ 51 := by norm_num
          linarith only [x2, e]
        have e : (0 : ℝ) ≤ 1 / 2 ^ 52 := by positivity
        linarith only [x0, s3, e]
      constructor
      · have e : (2 : ℝ) ^ 27 = 2 * 2 ^ 26 := by norm_num
        linarith only [h2, l1, S27, e, ht0, S0]
      · have e : (1 : ℝ) + 9 / 8 / 2 ^ 26 ≤ (1 + 19 / 16 / 2 ^ 26) * (1 - 1 / 2 ^ 45) := by
          norm_num
        have k := mul_le_mul_of_nonneg_right Slo (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 45)
        linarith only [e, k, h1, l2, ht0, S0]
    have btl : |val tl| ≤ 2 ^ 20 := by
      refine hl.trans ?_
      have e : (2 : ℝ) ^ 27 / 2 ^ 47 = 1 / 2 ^ 20 := by norm_num
      exact (div_le_div_of_nonneg_right tt.1 (by positivity)).trans (e ▸ by norm_num)
    refine key t tl t ?_ ?_
    · unfold acnA
      simp only [big, hb, decide_false, Bool.false_eq_true, ↓reduceIte, cond]
      rfl
    · exact (nf_near m ft fl tt.2 (tt.1.trans (by norm_num)) S0 hl btl h).1

/-- **`atanh`** on `3/2·2^-27 ≤ |x| < 1`. -/
theorem atn_nk (m : Mode) {x : Binary64} (fx : Fin64 x) {ux ax : BitVec 64}
    (hux : ux = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (hax : ax = ux &&& 0x7fffffffffffffff#64) (hlo : 0x3e48000000000000 ≤ ax.toNat)
    (hhi : ax.toNat < 0x3ff0000000000000) :
    |val x| < 1 ∧ NK (hlOf m true (atnA m ux ax)).1 (hlOf m true (atnA m ux ax)).2.1
      (hlOf m true (atnA m ux ax)).2.2 (Real.artanh (val x)) := by
  obtain ⟨fa, va, habs, hs⟩ := nf_abs fx hux hax (by omega)
  set a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat with had
  have a0 : 3 / 2 / 2 ^ 27 ≤ val a := by rw [va, ← wv_w27i]; exact wordVal_le hlo
  have a1 : val a ≤ 1 - 1 / 2 ^ 53 := by
    rw [va, ← wv_predOne]; exact wordVal_le (by omega)
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have a2 : val a < 1 := by
    have : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
    linarith only [a1, this]
  refine ⟨habs ▸ a2, ?_⟩
  have cond : BitVec.ult (ax - w27i) (wOneW - w27i) = true := by
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_sub,
      show (wOneW - w27i).toNat = 0x3ff0000000000000 - 0x3e48000000000000 by decide,
      show w27i.toNat = 0x3e48000000000000 from rfl]
    omega
  obtain ⟨ft, fl, t0, hl, h⟩ := naT_spec m fa (le_trans (by norm_num) a0) a1
  set A := val a with hA
  have dp : 0 < 1 - A := by linarith only [a2]
  set S := (1 + A) / (1 - A) with hSd
  have S0 : 0 < S := div_pos (by linarith only [ap]) dp
  have Slo : 1 + 2 * A ≤ S := by
    rw [hSd, le_div_iff₀ dp]; nlinarith only [ap]
  have Shi : S ≤ 2 ^ 55 := by
    rw [hSd, div_le_iff₀ dp]
    have e : (2 : ℝ) ^ 55 * (1 / 2 ^ 53) = 4 := by norm_num
    have k := mul_le_mul_of_nonneg_left (show 1 / 2 ^ 53 ≤ 1 - A by linarith only [a1])
      (by positivity : (0 : ℝ) ≤ 2 ^ 55)
    linarith only [e, k, a2]
  set t := (naT m a).1
  set tl := (naT m a).2
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have h' : |val t + val tl - S| ≤ S / 2 ^ 94 :=
    h.trans (div_le_div_of_nonneg_left S0.le (by positivity) (by norm_num))
  have tt : val t ≤ 2 ^ 60 ∧ 1 + 9 / 8 / 2 ^ 26 ≤ val t := by
    constructor
    · have e : (2 : ℝ) ^ 60 = 32 * 2 ^ 55 := by norm_num
      linarith only [h2, l1, Shi, e, t0, S0]
    · have Sl : 1 + 3 / 2 / 2 ^ 26 ≤ S := by
        have e : (3 : ℝ) / 2 / 2 ^ 26 = 2 * (3 / 2 / 2 ^ 27) := by norm_num
        linarith only [a0, Slo, e]
      have e : (1 : ℝ) + 9 / 8 / 2 ^ 26 ≤ (1 + 3 / 2 / 2 ^ 26) * (1 - 1 / 2 ^ 45) := by norm_num
      have k := mul_le_mul_of_nonneg_right Sl (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 45)
      linarith only [e, k, h1, l2, t0, S0]
  have btl : |val tl| ≤ 2 ^ 20 := by
    refine hl.trans ?_
    have e : (2 : ℝ) ^ 60 / 2 ^ 47 = 2 ^ 13 := by norm_num
    exact (div_le_div_of_nonneg_right tt.1 (by positivity)).trans (e ▸ by norm_num)
  obtain ⟨H, HS, H70⟩ := nf_near m ft fl tt.2 tt.1 S0 hl btl h'
  have eS : Real.artanh A = Real.log S / 2 := by
    rw [Real.artanh_eq_half_log ⟨by linarith only [ap], a2.le⟩, hSd]; ring
  have e : atnA m ux ax = (t, tl, t, ux &&& 0x8000000000000000#64) := by
    unfold atnA
    simp only [cond, ite_true, ← had]
    rfl
  rw [e]
  rcases hs with ⟨s0, vx⟩ | ⟨s1, vx⟩
  · rw [s0, vx, eS]
    change NK (kHalf m true (kSgn 0#64 (kH m t))) (kHalf m true (kSgn 0#64 (kL m t tl t)))
      (kHalf m true (kW m t)) _
    rw [sp_xor0, sp_xor0]
    exact H.half m H70 HS
  · have en : Real.artanh (-A) = -Real.log S / 2 := by
      rw [Real.artanh_eq_half_log ⟨by linarith only [a2], by linarith only [ap]⟩,
        show (1 + -A) / (1 - -A) = S⁻¹ by rw [hSd, inv_div]; ring, Real.log_inv]; ring
    rw [s1, vx, en]
    exact H.neg.half m (by rwa [abs_neg]) (HS.neg H.fh H.fl)

end Mathri.Asinh.NF
