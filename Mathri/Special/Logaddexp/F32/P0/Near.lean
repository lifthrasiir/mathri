/-
`near` (`Mathri.Special.Logaddexp.F32.near`) is `log(e^M + e^m)` within `2^-26` relative where that is
small against `M < 0` (`near_spec`), given how small it can be (`Mathri.TMD.logaddexpf_zero`).

`S` is `S₀ = e^M + e^m - 1` within `(3/4)·2^-26·|s|`: for `M < -2^-13` its error is that of the two
double-doubles, about `2^-92` (`nearA_spec`), against `|s| ≥ 2^-65`; for `-2^-13 ≤ M` it is that of
the series of `e^M - 1`, about `2^-79·|M|` (`nearB_spec`), against `|s| ≥ 2^-52·|M|`.
-/
module

public import Mathri.Special.Logaddexp.F32.P0.Dd
public import Mathri.Special.Logaddexp.F32.P0.NearB
import Mathri.Special.Logaddexp.F32.P0.Real
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Logaddexp.F32

open Mathri.F64 Mathri.Exp2 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `S - (S/2)·S`. -/
private theorem nearL_spec {S : Binary64} (fS : Fin64 S) (h : |val S| ≤ 1 / 2 ^ 12) :
    Fin64 (nearL S) ∧
      |val (nearL S) - (val S - val S ^ 2 / 2)| ≤ |val S| / 2 ^ 51 + 1 / 2 ^ 998 := by
  obtain ⟨fh, vh⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  push_cast at vh
  have a0 := abs_nonneg (val S)
  have t60 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have t98 : (1 : ℝ) / 2 ^ 998 = 4 * (1 / 2 ^ 1000) := by
    rw [show (1000 : ℕ) = 998 + 2 from rfl, pow_add]; field_simp; norm_num
  rw [t98]
  unfold nearL
  have e1 : |val S * val (d64 wHalf)| = |val S| / 2 := by
    rw [show val (d64 wHalf) = _ from vh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
  obtain ⟨f1, -, h1⟩ := op_mul fS fh (big1000 (by rw [e1]; linarith only [h, a0]))
  rw [e1, show val (d64 wHalf) = _ from vh] at h1
  set A := S * d64 wHalf
  obtain ⟨η', hη⟩ : ∃ η', η' = (1 : ℝ) / 2 ^ 1000 := ⟨_, rfl⟩
  rw [← hη] at h1 t60 t0 ⊢
  have h1' : |val A - val S * (1 / 2)| ≤ |val S| / 2 ^ 54 + η' := by linarith only [h1]
  have hA : |val A| ≤ |val S| * (51 / 100) + η' := by
    have := abs_sub_abs_le_abs_sub (val A) (val S * (1 / 2))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    linarith only [this, h1', a0]
  have hAS : |val A * val S| ≤ (|val S| * (51 / 100) + η') * (1 / 2 ^ 12) := by
    rw [abs_mul]; exact mul_le_mul hA h a0 (by positivity)
  obtain ⟨f2, -, h2⟩ := op_mul f1 fS (big1000 (by linarith only [hAS, h, t60]))
  rw [← hη] at h2
  have h3 : |val A * val S - val S ^ 2 / 2| ≤ (|val S| / 2 ^ 54 + η') * (1 / 2 ^ 12) := by
    rw [show val A * val S - val S ^ 2 / 2 = (val A - val S * (1 / 2)) * val S by ring, abs_mul]
    exact mul_le_mul h1' h a0 (by positivity)
  set B := A * S
  obtain ⟨g1, g2⟩ := abs_le.1 h2
  obtain ⟨g3, g4⟩ := abs_le.1 h3
  obtain ⟨g5, g6⟩ := abs_le.1 hAS
  obtain ⟨g7, g8⟩ := abs_le.1 (le_refl |val S|)
  have h4 : |val S - val B| ≤ 2 * |val S| + 2 * η' := by
    rw [abs_le]; constructor <;> linarith only [g1, g2, g5, g6, g7, g8, hAS, a0, t0]
  obtain ⟨f3, -, h5⟩ := op_sub fS f2 (big1000 (by linarith only [h4, h, t60]))
  rw [← hη] at h5
  refine ⟨f3, ?_⟩
  obtain ⟨g9, g10⟩ := abs_le.1 h5
  rw [abs_le]
  constructor <;> linarith only [g1, g2, g3, g4, g9, g10, h4, hAS, a0, t0]

/-- **`near` is `s = log(e^M + e^m)`** within `2^-26` relative, for `M < 0` and `m ≤ M` with values
in binary32 and `s` below `2^-14·|M|`. -/
theorem near_spec {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {Q : DdWords}
    (hQ : ddQOK Q = true) {M m : Binary64} (fM : Fin64 M) (fm : Fin64 m)
    (gM : F32.OnGrid (val M)) (gm : F32.OnGrid (val m)) (hM : val M < 0) (hm : val m ≤ val M)
    (hu : 1 / 2 ^ 149 ≤ -val M)
    (hs : |value (val M) (val m)| ≤ -val M * (65 / 64) / 2 ^ 14)
    (hT : -val M / 2 ^ 57 ≤ |value (val M) (val m)|)
    (hT' : -(1 / 2) < val M → -val M / 2 ^ 52 ≤ |value (val M) (val m)|) :
    Fin64 (near E Q M m) ∧
      |val (near E Q M m) - value (val M) (val m)| ≤
        1 / 2 ^ 26 * |value (val M) (val m)| := by
  obtain ⟨hu1, hm1, hS, hv1, hv2, hSe⟩ := near_facts hM hm hu hs
  have D2 := dd_spec hE hQ fm gm hm1 (by linarith only [hm, hu])
  set s := value (val M) (val m)
  obtain ⟨u, hud⟩ : ∃ u, u = -val M := ⟨_, rfl⟩
  rw [← hud] at hu hs hT hT' hu1 hv1 hv2
  have hs43 : |s| ≤ 44 / 1000000 := by linarith only [hs, hu1]
  have u0 : 0 < u := by linarith only [hud, hM]
  have p0 := abs_nonneg s
  have key : ∃ S, near E Q M m = nearL S ∧ Fin64 S ∧
      |val S - (Real.exp s - 1)| ≤ 3 / 4 / 2 ^ 26 * |s| := by
    obtain ⟨fc, vc⟩ := of_decodes (w := wm13) (q := -1 / 2 ^ 13) (by decide +kernel)
    push_cast at vc
    unfold near
    by_cases hc : M < d64 wm13
    · have hc' := (lt_iff fM fc).1 hc
      rw [show val (d64 wm13) = _ from vc] at hc'
      have D1 := dd_spec hE hQ fM gM (by linarith only [hu1, hud]) (by linarith only [hud, hu])
      obtain ⟨f, e⟩ := nearA_spec D1 D2
        (by have := Real.add_one_le_exp (val M); linarith only [this, hud, hu1])
        (Real.exp_le_one_iff.2 hM.le) (by linarith only [hv1, hc', hud])
        (by linarith only [hv2, hu1, u0]) (by linarith only [hS, hs, hv1, u0])
      refine ⟨_, by rw [ite_eq_left (decide_eq_true hc)], f, ?_⟩
      rw [hSe] at e hS
      have : 1 / 2 ^ 65 ≤ |s| := by
        by_cases h2 : -(1 / 2) < val M
        · linarith only [hT' h2, hc', hud]
        · linarith only [hT, h2, hud]
      linarith only [e, hS, this, p0]
    · have hc' := not_lt.1 (fun h => hc ((lt_iff fM fc).2 h))
      rw [show val (d64 wm13) = _ from vc] at hc'
      obtain ⟨f, e⟩ := nearB_spec fM gM hM (by linarith only [hc']) (by rw [← hud]; exact hu) D2
        (by rw [← hud]; exact hv1) (by rw [← hud]; exact hv2)
        (by rw [← hud]; linarith only [hS, hs, u0])
      refine ⟨_, by rw [ite_eq_right (fun h => hc (of_decide_eq_true h))], f, ?_⟩
      rw [hSe] at e hS
      rw [← hud] at e
      have := hT' (by linarith only [hc'])
      linarith only [e, hS, this, p0]
  obtain ⟨S, hn, fS, hSs⟩ := key
  rw [hn]
  obtain ⟨k1, k2, k3⟩ := log1p_close hs43 hSs
  obtain ⟨f, e⟩ := nearL_spec fS k1
  refine ⟨f, ?_⟩
  have tiny : (1 : ℝ) / 2 ^ 998 ≤ |s| / 2 ^ 60 := by
    have e : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 149 / 2 ^ 57 / 2 ^ 60 := by
      rw [div_div, div_div, ← pow_add, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact e.trans (div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right hu (by positivity)).trans hT) (by positivity))
  have tri := abs_sub_le (val (nearL S)) (val S - val S ^ 2 / 2) s
  linarith only [tri, e, k2, k3, tiny, p0]

end Mathri.Special.Logaddexp.F32
