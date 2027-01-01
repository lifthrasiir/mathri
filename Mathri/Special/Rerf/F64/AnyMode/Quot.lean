/-
The quotient `C/D` of the tiny arguments of `rerf` in the directed modes (`Mathri.Special.Rerf.F64.raQuotIR`): within
an ulp of every value near `C/D`.
-/
module

public import Mathri.Special.Rerf.F64.AnyMode.Fn
public import Mathri.F64.ModeQuot
public import Mathri.F64.ModeDiv
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Special.Rerf.F64

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `raQuotIR` in the mode `m`. -/
def raQuotM (m : Mode) (D : Binary64) : Binary64 :=
  let q := ExecFloat.Binary.div (f64w wC) D m
  let t := ExecFloat.Binary.fma (-q) D (f64w wC) m
  let w := ExecFloat.Binary.mul q (f64w raK) m
  ExecFloat.Binary.fma t w q m

theorem raQuotIR_evalM {Γ : List Ty} (m : Mode) (D : Binary64) (ρ : Env Γ) :
    raQuotIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons D ρ) = raQuotM m D := rfl

theorem wC_val : Fin64 (f64w wC) ∧ val (f64w wC) = 7982422502469483 / 2 ^ 53 := by
  have := of_decodes (w := wC) (q := 7982422502469483 / 2 ^ 53) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem wK_val : Fin64 (f64w raK) ∧ val (f64w raK) = 5081767996463976 / 2 ^ 51 := by
  have := of_decodes (w := raK) (q := 5081767996463976 / 2 ^ 51) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- A residual `c - q·D` near `2^-52` is zero or at least `2^-107`. -/
private theorem resid_big {q D : ℝ} (gq : OnGrid q) (gD : OnGrid D) (q0 : 0 < q) (D0 : 0 < D) (h : 3 / 4 ≤ q * D)
    (h0 : (7982422502469483 : ℝ) / 2 ^ 53 - q * D ≠ 0) :
    (2 : ℝ) ^ (-1022 : ℤ) ≤ |(7982422502469483 : ℝ) / 2 ^ 53 - q * D| := by
  obtain ⟨a, a1, a2⟩ := exists_mem_Ico_zpow q0 (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨b, b1, b2⟩ := exists_mem_Ico_zpow D0 (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨M, hM⟩ := exists_int_of_le gq a (by rw [abs_of_pos q0]; exact a1)
  obtain ⟨N, hN⟩ := exists_int_of_le gD b (by rw [abs_of_pos D0]; exact b1)
  have hab : -3 < a + b := by
    have l : q * D < 2 ^ (a + 1) * 2 ^ (b + 1) := mul_lt_mul'' a2 b2 q0.le D0.le
    rw [← zpow_add₀ (by norm_num)] at l
    by_contra hc
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show a + 1 + (b + 1) ≤ -1 by omega)
    norm_num at this
    linarith only [this, l, h]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, a + b - 104 + 107 = k := ⟨(a + b + 3).toNat, by omega⟩
  have e : ((7982422502469483 : ℝ) / 2 ^ 53 - q * D) * 2 ^ 107 =
      ((7982422502469483 * 2 ^ 54 - M * N * 2 ^ k : ℤ) : ℝ) := by
    have e1 : q * D * 2 ^ 107 = M * N * 2 ^ k := by
      rw [hM, hN, show (2 : ℝ) ^ 107 = 2 ^ (107 : ℤ) by norm_cast, ← zpow_natCast (2 : ℝ) k, ← hk,
        zpow_add₀ (by norm_num) (a + b - 104), show a + b - 104 = (a - 52) + (b - 52) by ring,
        zpow_add₀ (by norm_num) (a - 52)]
      ring
    rw [sub_mul, e1]; push_cast; ring
  have hne : (7982422502469483 * 2 ^ 54 - M * N * 2 ^ k : ℤ) ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at e
    exact h0 ((mul_eq_zero.1 e).resolve_right (by positivity))
  have h1 : (1 : ℝ) ≤ |((7982422502469483 * 2 ^ 54 - M * N * 2 ^ k : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  rw [← e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 107)] at h1
  have h2 : (1 : ℝ) / 2 ^ 107 ≤ |(7982422502469483 : ℝ) / 2 ^ 53 - q * D| := by
    rw [div_le_iff₀ (by positivity)]; exact h1
  refine le_trans ?_ h2
  rw [show (1 : ℝ) / 2 ^ 107 = 2 ^ (-107 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- A product of two factors near `1`. -/
private theorem fac {a b e d : ℝ} (ha : |a - 1| ≤ e) (hb : |b - 1| ≤ d) (he : e ≤ 1 / 8) :
    |a * b - 1| ≤ e + 9 / 8 * d := by
  have h1 : |a| ≤ 9 / 8 := by
    have := abs_sub_abs_le_abs_sub a 1; rw [abs_one] at this; linarith only [this, ha, he]
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have := mul_le_mul h1 hb (abs_nonneg _) (by norm_num)
  linarith only [this, ha]

/-- A rounded normal value as a factor. -/
private theorem rel (m : Mode) {z : ℝ} (h : z = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |z|) :
    ∃ a : ℝ, Model.roundAt fmt z m = z * a ∧ |a - 1| ≤ 1 / 2 ^ 52 := by
  rcases eq_or_ne z 0 with h0 | h0
  · exact ⟨1, by rw [h0, roundAtM_of_onGrid m onGrid_zero, zero_mul], by norm_num⟩
  · have e := roundAtM_relErr m (h.resolve_left h0)
    refine ⟨Model.roundAt fmt z m / z, by field_simp, ?_⟩
    rw [show Model.roundAt fmt z m / z - 1 = (Model.roundAt fmt z m - z) / z by field_simp, abs_div,
      div_le_iff₀ (abs_pos.2 h0)]
    rw [u_eq] at e
    refine e.trans (le_of_eq ?_); norm_num

/-- **The quotient**: within an ulp of any `R` near `C/D`. -/
theorem raQuot_ok {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {D : Binary64} (fD : Fin64 D)
    (h0 : (2 : ℝ) ^ (-1020 : ℤ) ≤ val D) (h1 : val D ≤ 1 / 2 ^ 20) {R : ℝ} (hR : 0 < R)
    (h : |(7982422502469483 : ℝ) / 2 ^ 53 / val D - R| ≤ 7 / 8 * (1 / 2 ^ 54) * R) :
    Fin64 (raQuotM m D) ∧ |val (raQuotM m D) - R| ≤ ulp R := by
  obtain ⟨fC, vC⟩ := wC_val
  obtain ⟨fK, vK⟩ := wK_val
  have D0 : 0 < val D := (two_zpow_pos _).trans_le h0
  set V := (7982422502469483 : ℝ) / 2 ^ 53 / val D with hV
  have VD : V * val D = (7982422502469483 : ℝ) / 2 ^ 53 := by rw [hV]; field_simp
  have V1 : V ≤ 2 ^ (1020 : ℤ) := by
    rw [hV, div_le_iff₀ D0]
    have := mul_le_mul_of_nonneg_left h0 (two_zpow_pos 1020).le
    rw [← zpow_add₀ (by norm_num), show (1020 : ℤ) + -1020 = 0 by norm_num, zpow_zero] at this
    exact le_trans (by norm_num) this
  have V0 : 1 ≤ V := by
    rw [hV, le_div_iff₀ D0]; norm_num at h1 ⊢; linarith only [h1]
  have Vp : 0 < V := lt_of_lt_of_le one_pos V0
  have big6 : 6 * 2 ^ (1020 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 3 + 1020 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_pos 1020).le
  have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 := by
    rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  -- `q = V·a`
  obtain ⟨fq, vq⟩ := divM_spec m fC fD D0.ne' (by
    rw [vC, ← hV, abs_of_pos Vp]
    exact V1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  rw [vC, ← hV] at vq
  obtain ⟨a, qa, ha⟩ := rel m (.inr (show (2 : ℝ) ^ (-1022 : ℤ) ≤ |V| by
    rw [abs_of_pos Vp]; exact n1.trans (by linarith only [V0])))
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  unfold raQuotM
  dsimp only
  set q := ExecFloat.Binary.div (f64w wC) D m
  have vqa : val q = V * a := vq.trans qa
  have a0 : 1 / 2 ≤ a := by norm_num at a1; linarith only [a1]
  have a3 : a ≤ 2 := by norm_num at a2; linarith only [a2]
  have qp : 0 < val q := by rw [vqa]; exact mul_pos Vp (by linarith only [a0])
  have q1 : val q ≤ 2 * 2 ^ (1020 : ℤ) := by
    rw [vqa, mul_comm]; exact mul_le_mul a3 V1 Vp.le (by norm_num)
  have q2 : 1 / 2 ≤ val q := by
    rw [vqa]; have := mul_le_mul V0 a0 (by norm_num) Vp.le; linarith only [this]
  have qD : val q * val D = (7982422502469483 : ℝ) / 2 ^ 53 * a := by rw [vqa, ← VD]; ring
  -- the remainder, `t = x·b`
  set x := (7982422502469483 : ℝ) / 2 ^ 53 - val q * val D with hx
  have xρ : x = (V - val q) * val D := by rw [hx, sub_mul, VD]
  have hx1 : |x| ≤ 1 := by
    rw [hx, qD, show (7982422502469483 : ℝ) / 2 ^ 53 - 7982422502469483 / 2 ^ 53 * a =
      -(7982422502469483 / 2 ^ 53 * (a - 1)) by ring, abs_neg, abs_mul]
    have := mul_le_mul_of_nonneg_left ha (abs_nonneg ((7982422502469483 : ℝ) / 2 ^ 53))
    exact this.trans (by norm_num)
  have en : val (-q) * val D + val (f64w wC) = x := by rw [val_neg fq, vC, hx]; ring
  obtain ⟨ft, vt⟩ := fmaM_val m (neg_fin fq) fD fC (by
    rw [en]; exact hx1.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  rw [en] at vt
  obtain ⟨b, tb, hb⟩ := rel m (z := x) (by
    by_cases hz : x = 0
    · exact .inl hz
    · refine .inr (resid_big (onGrid_val fq) (onGrid_val fD) qp D0 ?_ hz)
      rw [qD]; norm_num at a1 ⊢; linarith only [a1])
  set t := ExecFloat.Binary.fma (-q) D (f64w wC) m
  have vtb : val t = x * b := vt.trans tb
  -- the multiplier, `w = q·K·c`
  have kq0 : 0 < val q * val (f64w raK) := mul_pos qp (by rw [vK]; norm_num)
  have kq1 : val q * val (f64w raK) ≤ 6 * 2 ^ (1020 : ℤ) := by
    rw [vK]
    have := mul_le_mul_of_nonneg_right q1 (show (0 : ℝ) ≤ 5081767996463976 / 2 ^ 51 by norm_num)
    have p := two_zpow_pos 1020
    generalize (2 : ℝ) ^ (1020 : ℤ) = T at this p ⊢
    norm_num at this ⊢
    linarith only [this, p]
  obtain ⟨fw, vw⟩ := mulM_spec m fq fK (by
    rw [abs_of_pos kq0]; exact kq1.trans big6)
  obtain ⟨c, wc, hc⟩ := rel m (.inr (show (2 : ℝ) ^ (-1022 : ℤ) ≤ |val q * val (f64w raK)| by
    rw [abs_of_pos kq0, vK]; refine n1.trans ?_
    have := mul_le_mul_of_nonneg_right q2 (show (0 : ℝ) ≤ 5081767996463976 / 2 ^ 51 by norm_num)
    exact le_trans (by norm_num) this))
  set w := ExecFloat.Binary.mul q (f64w raK) m
  have vwc : val w = val q * val (f64w raK) * c := vw.trans wc
  -- together: `t·w = 2·(V - q)·F`
  have abc := fac (fac ha hb (by norm_num)) hc (by norm_num)
  set F := (a * b * c) * ((7982422502469483 : ℝ) / 2 ^ 53 * (5081767996463976 / 2 ^ 51) / 2) with hF
  have etw : val t * val w = 2 * ((V - val q) * F) := by
    rw [vtb, vwc, vK, hF, xρ, vqa]
    have : val D * V = (7982422502469483 : ℝ) / 2 ^ 53 := by rw [mul_comm]; exact VD
    calc (V - V * a) * val D * b * (V * a * (5081767996463976 / 2 ^ 51) * c)
        = (V - V * a) * b * a * c * (5081767996463976 / 2 ^ 51) * (val D * V) := by ring
      _ = _ := by rw [this]; ring
  obtain ⟨g1, g2⟩ := abs_le.1 abc
  have F0 : 1 - 1 / 2 ^ 20 ≤ F := by
    rw [hF]; generalize a * b * c = y at g1 g2; norm_num at g1 ⊢; linarith only [g1]
  have F1 : F ≤ 1 := by
    rw [hF]; generalize a * b * c = y at g1 g2; norm_num at g2 ⊢; linarith only [g2]
  have hVR : V ≤ 2 * R := by
    have := (abs_le.1 h).2; norm_num at this; linarith only [this, hR]
  have R0 : 1 / 2 ≤ R := by linarith only [hVR, V0]
  have tw : |val t * val w| ≤ 2 * (V * 2) := by
    rw [etw, abs_mul, abs_two, abs_mul, abs_of_nonneg (show 0 ≤ F from le_trans (by norm_num) F0)]
    have e : |V - val q| ≤ V * 2 := by
      rw [vqa, show V - V * a = V * (1 - a) by ring, abs_mul, abs_of_pos Vp]
      refine mul_le_mul_of_nonneg_left ?_ Vp.le
      rw [abs_le]; constructor <;> linarith only [a0, a3]
    have := mul_le_mul e F1 (le_trans (by norm_num) F0) (by linarith only [Vp])
    linarith only [this]
  obtain ⟨fy, vy⟩ := fmaM_val m ft fw fq (by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos qp]
    refine le_trans ?_ big6
    generalize (2 : ℝ) ^ (1020 : ℤ) = T at V1 q1 ⊢
    linarith only [tw, V1, q1])
  refine ⟨fy, ?_⟩
  rw [vy, etw, add_comm, vq]
  have small : (2 : ℝ) ^ (-890 : ℤ) ≤ 1 / 2 := by
    rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine fixQ_faithful hm (small.trans (by linarith only [V0])) F0 F1 ?_ ?_
  · rw [abs_of_pos hR]
    exact ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1000 : ℤ) ≤ -890)).trans small).trans R0
  · rw [abs_of_pos hR]; norm_num at h ⊢; linarith only [h, hR]

end Mathri.Special.Rerf.F64
