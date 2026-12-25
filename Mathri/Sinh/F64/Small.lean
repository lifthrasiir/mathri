/-
Proof of the path for small arguments of the `sinh` and `tanh` programs on tables
(`Mathri.Sinh.F64.SmallFn`), with no axiom: `x + n` is within `|x|³·(3·2^-53 + 2^-57)` of the function
and `|n| ≤ 0.36·|x|³` (`small_spec`), by the bounds of the `_cr` programs' polynomials
(`Mathri.Sinh.shCR_outer`, `thCR_polyR`) on `|x|`. The rest is the composition: `smallSinh_spec` and the
like take the promises of `main` and `slow`.
-/
module

public import Mathri.Sinh.F64.IN.Promise
public import Mathri.Sinh.F64.SmallFn
public import Mathri.Sinh.Spec
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Err
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.Sinh
import Mathri.Real.Tanh
import Mathri.Sinh.F32.Poly
import Mathri.Sinh.F64.CR.SinhFastPoly
import Mathri.Sinh.F64.AnyMode.TanhPath
import Mathri.Sinh.F64.IN.Tiny
import Mathri.Sinh.F64.NoFma.Poly
import Mathri.Sinh.F64.P0.Hyp
import Mathri.Sinh.F64.Wide
import Mathri.Sinh.F64.SinhPoly
import Mathri.Sinh.F64.TanhPoly

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The polynomials -/

/-- The sign of `x`. -/
private theorem sgn_ex (X : ℝ) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ |X| = σ * X := by
  rcases le_total 0 X with h | h
  · exact ⟨1, .inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos h]; ring⟩

private theorem sgn_abs' {σ : ℝ} (h : σ = 1 ∨ σ = -1) (a : ℝ) : |σ * a| = |a| := by
  rcases h with h | h <;> rw [h]
  · rw [one_mul]
  · rw [neg_one_mul, abs_neg]

/-- What a polynomial gives. -/
private def Small (f : ℝ → ℝ) (x n : Binary64) : Prop :=
  Fin64 n ∧ |val x + val n - f (val x)| ≤ |val x| ^ 3 * (3 / 2 ^ 53 + 1 / 2 ^ 57) + 1 / 2 ^ 190 ∧
    |val n| ≤ 36 / 100 * |val x| ^ 3 + 1 / 2 ^ 190

private theorem shSmall_spec {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 27 ≤ |val x|)
    (h1 : |val x| ≤ 1 / 16) : Small Real.sinh x (shSmallF x) := by
  obtain ⟨⟨f3, r3⟩, ⟨f5, r5⟩, ⟨f7, r7⟩, ⟨f9, r9⟩⟩ := shCoefs64
  have one : ∀ {c d e : ℝ}, |c - d| ≤ e → |d| + e ≤ 1 → |c| ≤ 1 := fun h h' => (abs_le_of_sub h).trans h'
  have b3 := one r3 (by norm_num [abs_of_pos])
  have b5 := one r5 (by norm_num [abs_of_pos])
  have b7 := one r7 (by norm_num [abs_of_pos])
  have b9 := one r9 (by norm_num [abs_of_pos])
  have hA0 : 0 < |val x| := lt_of_lt_of_le (by norm_num) h0
  have hA : |val x| ≤ 1 / 8 := h1.trans (by norm_num)
  obtain ⟨g2, e2, a2b⟩ := rn_mul fx fx hA hA (by norm_num)
  obtain ⟨g9, e9, a9⟩ := rn_mul g2 f9 a2b b9 (by norm_num)
  obtain ⟨g7, e7, a7⟩ := rn_add f7 g9 b7 a9 (by norm_num)
  obtain ⟨g7', e7', a7'⟩ := rn_mul g2 g7 a2b a7 (by norm_num)
  obtain ⟨g5, e5, a5⟩ := rn_add f5 g7' b5 a7' (by norm_num)
  obtain ⟨g5', e5', a5'⟩ := rn_mul g2 g5 a2b a5 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rn_add f3 g5' b3 a5' (by norm_num)
  obtain ⟨gm, em, am⟩ := rn_mul fx g2 hA a2b (by norm_num)
  obtain ⟨gn, en, -⟩ := rn_mul gm g3 am a3 (by norm_num)
  unfold shSmallF Small
  dsimp only
  have hη0 : 0 ≤ η := by unfold η; positivity
  have hX : val x * val x = |val x| * |val x| := (abs_mul_abs_self _).symm
  have hX0 : 0 ≤ |val x| * |val x| := by positivity
  have hX1 : |val x| * |val x| ≤ 1 / 64 := by
    have := mul_le_mul hA hA hA0.le (by norm_num); linarith only [this]
  rw [hX] at e2
  have ep' := e2
  rw [abs_of_nonneg hX0] at ep'
  obtain ⟨hq, hq'⟩ := sh_horner u_eq η_le hX0 hX1 ep' r3 r5 r7 r9 e9 e7 e7' e5 e5' e3
  obtain ⟨σ, hσ, hs⟩ := sgn_ex (val x)
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  set m := x * (x * x)
  set q := d64 wS3d + x * x * (d64 wS5d + x * x * (d64 wS7d + x * x * d64 wS9d))
  set n := m * q
  obtain ⟨key, kn0, kn1⟩ := shCR_outer (m := σ * val m) (n := σ * val n) u_eq hA0 h1 hη0 e2 rfl hq hq'
    (by rw [show σ * val m - |val x| * val (x * x) = σ * (val m - val x * val (x * x)) by rw [hs]; ring,
          show |val x| * val (x * x) = σ * (val x * val (x * x)) by rw [hs]; ring, sgn_abs' hσ,
          sgn_abs' hσ]; exact em)
    (by rw [show σ * val n - σ * val m * val q = σ * (val n - val m * val q) by ring,
          show σ * val m * val q = σ * (val m * val q) by ring, sgn_abs' hσ, sgn_abs' hσ]; exact en)
    (Mathri.Real.sinh_taylor9 hA0.le (h1.trans (by norm_num)))
  have hη := η_le
  have hT0 : 0 ≤ |val x| ^ 3 := by positivity
  have hsh : Real.sinh |val x| = σ * Real.sinh (val x) := by
    rcases hσ with h | h <;> rw [hs, h]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, Real.sinh_neg]
  rw [hsh, show |val x| + σ * val n - σ * Real.sinh (val x) =
    σ * (val x + val n - Real.sinh (val x)) by rw [hs]; ring, sgn_abs' hσ] at key
  refine ⟨gn, ?_, ?_⟩
  · norm_num at key hη ⊢; linarith only [key, hη, hT0]
  · rw [← sgn_abs' hσ (val n), abs_le]
    norm_num at kn0 kn1 hη ⊢; constructor <;> linarith only [kn0, kn1, hη, hT0]

private theorem thSmall_spec {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 27 ≤ |val x|)
    (h1 : |val x| ≤ 1 / 16) : Small Real.tanh x (thSmallF x) := by
  have ha0 : 0 < |val x| := lt_of_lt_of_le (by norm_num) h0
  have aa : |val x| ≤ 1 / 8 := h1.trans (by norm_num)
  obtain ⟨s, hsd⟩ : ∃ s, s = |val x| ^ 2 := ⟨_, rfl⟩
  have hs0 : 1 / 2 ^ 54 ≤ s := by
    have : (1 / 2 ^ 27 : ℝ) ^ 2 ≤ |val x| ^ 2 := pow_le_pow_left₀ (by norm_num) h0 2
    rw [hsd]; norm_num at this ⊢; linarith only [this]
  have hs1 : s ≤ 1 / 64 := by
    have := pow_le_pow_left₀ ha0.le aa 2
    rw [hsd]; norm_num at this ⊢; linarith only [this]
  have hsp : 0 ≤ s := le_trans (by norm_num) hs0
  obtain ⟨fz, ez, -⟩ := rn_mul fx fx aa aa (by norm_num)
  have ez' := weaken_η ez
  rw [show val x * val x = s by rw [hsd, sq_abs, sq]] at ez'
  have hz : |val (x * x) - s| ≤ s / 2 ^ 52 := by
    rw [abs_of_nonneg hsp] at ez'
    norm_num at ez' hs0 ⊢; linarith only [ez', hs0]
  have az : |val (x * x)| ≤ 1 := by
    have := abs_le_of_sub hz
    rw [abs_of_nonneg hsp] at this; norm_num at this; linarith only [this, hs1, hsp]
  obtain ⟨f3, v3⟩ := tc3
  obtain ⟨f5, v5⟩ := tc5
  obtain ⟨f7, v7⟩ := tc7
  obtain ⟨f9, v9⟩ := tc9
  obtain ⟨f11, v11⟩ := tc11
  obtain ⟨f13, v13⟩ := tc13
  obtain ⟨f15, v15⟩ := tc15
  have c3 : |val (d64 wTC3)| ≤ 34 / 100 := by rw [v3, abs_le]; constructor <;> norm_num
  have c5 : |val (d64 wTC5)| ≤ 34 / 100 := by rw [v5, abs_le]; constructor <;> norm_num
  have c7 : |val (d64 wTC7)| ≤ 34 / 100 := by rw [v7, abs_le]; constructor <;> norm_num
  have c9 : |val (d64 wTC9)| ≤ 34 / 100 := by rw [v9, abs_le]; constructor <;> norm_num
  have c11 : |val (d64 wTC11)| ≤ 34 / 100 := by rw [v11, abs_le]; constructor <;> norm_num
  have c13 : |val (d64 wTC13)| ≤ 34 / 100 := by rw [v13, abs_le]; constructor <;> norm_num
  have c15 : |val (d64 wTC15)| ≤ 34 / 100 := by rw [v15, abs_le]; constructor <;> norm_num
  have a1 : ∀ c : ℝ, |c| ≤ 34 / 100 → |c| ≤ 1 := fun c h => h.trans (by norm_num)
  have a15 : |val (d64 wTC15) - val (d64 wTC15)| ≤ 1 / 2 ^ 51 := by simp
  unfold thSmallF Small
  dsimp only
  obtain ⟨g13, e13, -⟩ := rn_fma fz f15 f13 az (a1 _ c15) (a1 _ c13) (by norm_num)
  obtain ⟨d13, b13, a13⟩ := th_step hz hsp hs1 a15 (c15.trans (by norm_num)) c13 (weaken_η e13)
  obtain ⟨g11, e11, -⟩ := rn_fma fz g13 f11 az a13 (a1 _ c11) (by norm_num)
  obtain ⟨d11, b11, a11⟩ := th_step hz hsp hs1 d13 b13 c11 (weaken_η e11)
  obtain ⟨g9, e9, -⟩ := rn_fma fz g11 f9 az a11 (a1 _ c9) (by norm_num)
  obtain ⟨d9, b9, a9⟩ := th_step hz hsp hs1 d11 b11 c9 (weaken_η e9)
  obtain ⟨g7, e7, -⟩ := rn_fma fz g9 f7 az a9 (a1 _ c7) (by norm_num)
  obtain ⟨d7, b7, a7⟩ := th_step hz hsp hs1 d9 b9 c7 (weaken_η e7)
  obtain ⟨g5, e5, -⟩ := rn_fma fz g7 f5 az a7 (a1 _ c5) (by norm_num)
  obtain ⟨d5, b5, a5⟩ := th_step hz hsp hs1 d7 b7 c5 (weaken_η e5)
  obtain ⟨g3, e3, -⟩ := rn_fma fz g5 f3 az a5 (a1 _ c3) (by norm_num)
  obtain ⟨-, -, a3⟩ := th_step hz hsp hs1 d5 b5 c3 (weaken_η e3)
  obtain ⟨gw, ew, aw⟩ := rn_mul fz g3 az a3 (by norm_num)
  obtain ⟨gl, el, -⟩ := rn_mul fx gw aa (B := 3) (by linarith only [aw]) (by norm_num)
  have e3' := weaken_η e3
  rw [v3] at e3'
  obtain ⟨σ, hσ, hs⟩ := sgn_ex (val x)
  set w := x * x * ExecFloat.Binary.fma (x * x) _ (d64 wTC3)
  -- `tanh |x|` against the exact polynomial
  have hp : |(|val x|) * (1 + |val x| ^ 2 * thP (|val x| ^ 2))| ≤ 1 := by
    have hP := abs_le.1 (thP_small (sq_nonneg |val x|) (by rw [← hsd]; exact hs1))
    rw [← hsd] at hP ⊢
    have h2 : |1 + s * thP s| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [hP.1, hP.2, hs1, hsp]
    have h3 : |(|val x|)| ≤ 1 / 8 := by rw [abs_abs]; exact aa
    exact (pm h3 h2).trans (by norm_num)
  have g := tanh_poly_hb thR ha0.le aa hp (by
      rw [show |val x| * expSd (|val x| ^ 2) - |val x| * (1 + |val x| ^ 2 * thP (|val x| ^ 2)) *
        expCs (|val x| ^ 2) = |val x| * (expSd (|val x| ^ 2) - (1 + |val x| ^ 2 * thP (|val x| ^ 2)) *
        expCs (|val x| ^ 2)) by ring, thR_eq]
      ring) thR_abs
  rw [← hsd] at g
  have hP : -6004799503160661 / 2 ^ 54 + s * (val (d64 wTC5) + s * (val (d64 wTC7) +
      s * (val (d64 wTC9) + s * (val (d64 wTC11) + s * (val (d64 wTC13) + s * val (d64 wTC15)))))) =
      thP s := by
    rw [v5, v7, v9, v11, v13, v15, thP]
  rw [← hP] at g
  push_cast at g
  obtain ⟨k1, k2, k3, -, -⟩ := thCR_polyR (l := σ * val (x * w)) (le_trans (by norm_num) h0)
    (lt_of_le_of_lt h1 (by norm_num)) hsd ez' d5 b5 e3' (weaken_η ew)
    (by rw [show σ * val (x * w) - |val x| * val w = σ * (val (x * w) - val x * val w) by rw [hs]; ring,
          show |val x| * val w = σ * (val x * val w) by rw [hs]; ring, sgn_abs' hσ, sgn_abs' hσ]
        exact weaken_η el) g
  have hth : Real.tanh |val x| = σ * Real.tanh (val x) := by
    rcases hσ with h | h <;> rw [hs, h]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, Real.tanh_neg]
  have has : |val x| * s = |val x| ^ 3 := by rw [hsd]; ring
  rw [has] at k1 k2 k3
  rw [hth, show |val x| + σ * val (x * w) - σ * Real.tanh (val x) =
    σ * (val x + val (x * w) - Real.tanh (val x)) by rw [hs]; ring, sgn_abs' hσ] at k1
  have hT0 : 0 ≤ |val x| ^ 3 := by positivity
  refine ⟨gl, ?_, ?_⟩
  · norm_num at k1 ⊢; linarith only [k1, hT0]
  · rw [← sgn_abs' hσ (val (x * w)), abs_le]
    norm_num at k2 k3 ⊢; constructor <;> linarith only [k2, k3, hT0]

private theorem thSmallN_spec {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 27 ≤ |val x|)
    (h1 : |val x| ≤ 1 / 16) : Small Real.tanh x (thSmallNF x) := by
  have ha0 : 0 < |val x| := lt_of_lt_of_le (by norm_num) h0
  have aa : |val x| ≤ 1 / 8 := h1.trans (by norm_num)
  obtain ⟨s, hsd⟩ : ∃ s, s = |val x| ^ 2 := ⟨_, rfl⟩
  have hs0 : 1 / 2 ^ 54 ≤ s := by
    have : (1 / 2 ^ 27 : ℝ) ^ 2 ≤ |val x| ^ 2 := pow_le_pow_left₀ (by norm_num) h0 2
    rw [hsd]; norm_num at this ⊢; linarith only [this]
  have hs1 : s ≤ 1 / 64 := by
    have := pow_le_pow_left₀ ha0.le aa 2
    rw [hsd]; norm_num at this ⊢; linarith only [this]
  have hsp : 0 ≤ s := le_trans (by norm_num) hs0
  obtain ⟨fz, ez, -⟩ := rn_mul fx fx aa aa (by norm_num)
  have ez' := weaken_η ez
  rw [show val x * val x = s by rw [hsd, sq_abs, sq]] at ez'
  have hz : |val (x * x) - s| ≤ s / 2 ^ 52 := by
    rw [abs_of_nonneg hsp] at ez'
    norm_num at ez' hs0 ⊢; linarith only [ez', hs0]
  have az : |val (x * x)| ≤ 1 := by
    have := abs_le_of_sub hz
    rw [abs_of_nonneg hsp] at this; norm_num at this; linarith only [this, hs1, hsp]
  obtain ⟨f3, v3⟩ := tc3
  have c3 : |val (d64 wTC3)| ≤ 34 / 100 := by rw [v3, abs_le]; constructor <;> norm_num
  obtain ⟨g5, d5, b5, a5⟩ := nf_th_h5 fz hz az hsp hs1
  unfold thSmallNF Small
  dsimp only
  unfold nfThH5 at g5 d5 a5
  obtain ⟨m3, e3, am3⟩ := rn_mul fz g5 az a5 (by norm_num)
  obtain ⟨g3, e3', -⟩ := rn_add m3 f3 am3 (c3.trans (by norm_num : (34 : ℝ) / 100 ≤ 1)) (by norm_num)
  obtain ⟨-, -, a3⟩ := nf_th_step hz hsp hs1 d5 b5 c3 (weaken_η e3) (weaken_η e3')
  obtain ⟨gw, ew, aw⟩ := rn_mul fz g3 az a3 (by norm_num)
  obtain ⟨gl, el, -⟩ := rn_mul fx gw aa (B := 3) (by linarith only [aw]) (by norm_num)
  have e3'' := weaken_η e3'
  rw [v3] at e3''
  have d3 := nf_th_d3 ez' hsp hs1 d5 b5 (weaken_η e3) e3''
  obtain ⟨σ, hσ, hs⟩ := sgn_ex (val x)
  set w := x * x * _
  -- `tanh |x|` against the exact polynomial
  have hp : |(|val x|) * (1 + |val x| ^ 2 * thP (|val x| ^ 2))| ≤ 1 := by
    have hP := abs_le.1 (thP_small (sq_nonneg |val x|) (by rw [← hsd]; exact hs1))
    rw [← hsd] at hP ⊢
    have h2 : |1 + s * thP s| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [hP.1, hP.2, hs1, hsp]
    have h3 : |(|val x|)| ≤ 1 / 8 := by rw [abs_abs]; exact aa
    exact (pm h3 h2).trans (by norm_num)
  have g := tanh_poly_hb thR ha0.le aa hp (by
      rw [show |val x| * expSd (|val x| ^ 2) - |val x| * (1 + |val x| ^ 2 * thP (|val x| ^ 2)) *
        expCs (|val x| ^ 2) = |val x| * (expSd (|val x| ^ 2) - (1 + |val x| ^ 2 * thP (|val x| ^ 2)) *
        expCs (|val x| ^ 2)) by ring, thR_eq]
      ring) thR_abs
  rw [← hsd] at g
  have hP : -6004799503160661 / 2 ^ 54 + s * (val (d64 wTC5) + s * (val (d64 wTC7) +
      s * (val (d64 wTC9) + s * (val (d64 wTC11) + s * (val (d64 wTC13) + s * val (d64 wTC15)))))) =
      thP s := by
    obtain ⟨-, v5⟩ := tc5
    obtain ⟨-, v7⟩ := tc7
    obtain ⟨-, v9⟩ := tc9
    obtain ⟨-, v11⟩ := tc11
    obtain ⟨-, v13⟩ := tc13
    obtain ⟨-, v15⟩ := tc15
    rw [v5, v7, v9, v11, v13, v15, thP]
  rw [← hP] at g
  push_cast at g
  obtain ⟨k1, k2, k3, -, -⟩ := thCR_polyR3 (l := σ * val (x * w)) (le_trans (by norm_num) h0)
    (lt_of_le_of_lt h1 (by norm_num)) hsd ez' b5 d3 (weaken_η ew)
    (by rw [show σ * val (x * w) - |val x| * val w = σ * (val (x * w) - val x * val w) by rw [hs]; ring,
          show |val x| * val w = σ * (val x * val w) by rw [hs]; ring, sgn_abs' hσ, sgn_abs' hσ]
        exact weaken_η el) g
  have hth : Real.tanh |val x| = σ * Real.tanh (val x) := by
    rcases hσ with h | h <;> rw [hs, h]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, Real.tanh_neg]
  have has : |val x| * s = |val x| ^ 3 := by rw [hsd]; ring
  rw [has] at k1 k2 k3
  rw [hth, show |val x| + σ * val (x * w) - σ * Real.tanh (val x) =
    σ * (val x + val (x * w) - Real.tanh (val x)) by rw [hs]; ring, sgn_abs' hσ] at k1
  have hT0 : 0 ≤ |val x| ^ 3 := by positivity
  refine ⟨gl, ?_, ?_⟩
  · norm_num at k1 ⊢; linarith only [k1, hT0]
  · rw [← sgn_abs' hσ (val (x * w)), abs_le]
    norm_num at k2 k3 ⊢; constructor <;> linarith only [k2, k3, hT0]

/-- The function of a polynomial. -/
noncomputable def smallR (p : SmallP) (t : ℝ) : ℝ :=
  match p with
  | .sinh => Real.sinh t
  | _ => Real.tanh t

/-- **The polynomials**, relatively to `|x|`. -/
theorem small_spec (p : SmallP) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 27 ≤ |val x|)
    (h1 : |val x| ≤ 1 / 16) :
    Fin64 (smallN p x) ∧ |val x + val (smallN p x) - smallR p (val x)| ≤
      31 / 10 / 2 ^ 61 * |val x| ∧ |val (smallN p x)| ≤ 37 / 100 / 2 ^ 8 * |val x| := by
  have h : Small (smallR p) x (smallN p x) := by
    cases p with
    | sinh => exact shSmall_spec fx h0 h1
    | tanh => exact thSmall_spec fx h0 h1
    | tanhN => exact thSmallN_spec fx h0 h1
  obtain ⟨f, e, n⟩ := h
  have h3 : |val x| ^ 3 ≤ 1 / 256 * |val x| := by
    have h2 := pow_le_pow_left₀ (abs_nonneg (val x)) h1 2
    have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (val x))
    rw [show |val x| ^ 3 = |val x| * |val x| ^ 2 by ring]
    norm_num at this ⊢; linarith only [this]
  refine ⟨f, ?_, ?_⟩
  · norm_num at e h0 ⊢; linarith only [e, h0, h3]
  · norm_num at n h0 ⊢; linarith only [n, h0, h3]

/-! ## The ends -/

private theorem wordAbs_small : wordAbs wSmallLo.toNat = 1 / 2 ^ 27 ∧ wordAbs wSmallHi.toNat = 1 / 16 := by
  change wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 ∧ wordAbs 0x3fb0000000000000 = 1 / 16
  unfold wordAbs; norm_num

/-- `x + n` is faithful. -/
private theorem small_faithful (p : SmallP) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 27 ≤ |val x|)
    (h1 : |val x| ≤ 1 / 16) : Fin64 (x + smallN p x) ∧
      |val (x + smallN p x) - smallR p (val x)| ≤ ulp (smallR p (val x)) := by
  obtain ⟨f, e, n⟩ := small_spec p fx h0 h1
  refine add_faithful_big fx f ((abs_add_le _ _).trans (le_trans (b := 1) (by linarith only [n, h1])
    (one_le_zpow₀ (by norm_num) (by norm_num)))) (e.trans ?_)
  have a1 := abs_sub_abs_le_abs_sub (val x) (smallR p (val x))
  have a2 := abs_sub (val x + val (smallN p x) - smallR p (val x)) (val (smallN p x))
  rw [show val x + val (smallN p x) - smallR p (val x) - val (smallN p x) =
    val x - smallR p (val x) by ring] at a2
  norm_num at e n ⊢; linarith only [a1, a2, e, n, abs_nonneg (val x)]

/-- The neighbour test on `x + n`. -/
private theorem small_encl (p : SmallP) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 27 ≤ |val x|)
    (h1 : |val x| ≤ 1 / 16) {z : Binary64 × Binary64} (hz : EnclX z.1 z.2 (smallR p (val x))) :
    EnclX (nbrSelS (nbrAB wNbrS x x (smallN p x)) z).1
      (nbrSelS (nbrAB wNbrS x x (smallN p x)) z).2 (smallR p (val x)) := by
  obtain ⟨f, e, n⟩ := small_spec p fx h0 h1
  have hx0 := abs_nonneg (val x)
  refine nbrSelS_enclX (fun h => nbr_ab (D := 2 ^ 48) (ε := 31 / 10 / 2 ^ 61) (κ := 37 / 100 / 2 ^ 8)
    (by decide) (by norm_num) (by norm_num) fx fx f ?_ (by linarith only [hx0]) ?_ (by norm_num) n e ?_ h) hz
  · have : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-27 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (le_trans (by norm_num) h0)
  · have : (1 : ℝ) ≤ 2 ^ (1001 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    exact (h1.trans (by norm_num)).trans this
  · norm_num; linarith only [hx0]

/-! ## The functions -/

/-- A property of the composition from those of its three parts. -/
private theorem small_comp {α : Type} {P : Binary64 → α → Prop} {lo hi : BitVec 64}
    {main small slow : Binary64 → α} (hm : ∀ x, P x (main x)) (hs : ∀ x, P x (slow x))
    (h : ∀ x, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → |val x| ≤ 1 / 16 → P x (small x)) (x : Binary64) :
    P x (quickShellF lo hi main (quickShellF wSmallLo wSmallHi small slow) x) := by
  have hin : P x (quickShellF wSmallLo wSmallHi small slow x) := by
    obtain ⟨w1, w2⟩ := wordAbs_small
    rcases quickShell_ge (lo := wSmallLo) (by decide) (by decide) (by decide) w1 w2 small slow x with
      ⟨hx, a, b, e⟩ | e
    · rw [e]; exact h x hx a b.le
    · rw [e]; exact hs x
  unfold quickShellF at hin ⊢
  split_ifs at hin ⊢
  all_goals first | exact hm x | exact hin

/-- `x` is no small argument, for the special inputs. -/
private theorem small_ne {x : Binary64} (h : 1 / 2 ^ 27 ≤ |val x|) (h0 : val x = 0) : False := by
  rw [h0, abs_zero] at h; norm_num at h

/-- **`sinh`** within `2^p` ulp with the path for small arguments. -/
theorem smallSinh_spec {p : ℤ} (hp : 0 ≤ p) {lo hi : BitVec 64} {main slow : Fn1D}
    (hm : SinhSpec64 main.run p) (hs : SinhSpec64 slow.run 0) (name : String) :
    SinhSpec64 (smallFn .sinh lo hi main slow name).run p := by
  rw [funext (smallFn_run .sinh lo hi main slow name)]
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hm
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hs
  have up : ∀ Y : ℝ, 2 ^ (0 : ℤ) * ulp Y ≤ 2 ^ p * ulp Y := fun Y =>
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp)
      ((by positivity : (0 : ℝ) ≤ 2 ^ (-53 : ℤ) * |Y|).trans (ulp_ge Y))
  have lt1 : ∀ x : Binary64, |val x| ≤ 1 / 16 → |Real.sinh (val x)| < 2 := fun x hx => by
    have h1 : |Real.sinh (val x)| ≤ Real.sinh 1 := by
      rw [Real.abs_sinh]; exact Real.sinh_le_sinh.2 (hx.trans (by norm_num))
    refine lt_of_le_of_lt h1 ?_
    rw [Real.sinh_eq]
    have := Real.exp_one_lt_d9
    have := Real.exp_pos (-1)
    linarith only [‹Real.exp 1 < _›, this]
  have two : (2 : ℝ) ≤ 2 ^ 1024 := le_self_pow₀ (by norm_num) (by norm_num)
  refine ⟨small_comp (P := fun x y => Fin64 x → |Real.sinh (val x)| < 2 ^ 1024 →
      Fin64 y ∧ |val y - Real.sinh (val x)| ≤ 2 ^ p * ulp (Real.sinh (val x))) m1
      (fun x hx h => ⟨(s1 x hx h).1, (s1 x hx h).2.trans (up _)⟩) (fun x hx a b _ _ => ?_),
    small_comp (P := fun x y => Fin64 x → 2 ^ 1024 ≤ Real.sinh (val x) → y = inf64) m2 s2
      (fun x _ _ b _ h => ?_),
    small_comp (P := fun x y => Fin64 x → Real.sinh (val x) ≤ -2 ^ 1024 → y = ninf64) m3 s3
      (fun x _ _ b _ h => ?_),
    small_comp (P := fun x y => x = inf64 → y = inf64) (fun x h => h ▸ m4) (fun x h => h ▸ s4)
      (fun x hx _ _ h => absurd (h ▸ hx) (by decide)) inf64 rfl,
    small_comp (P := fun x y => x = ninf64 → y = ninf64) (fun x h => h ▸ m5) (fun x h => h ▸ s5)
      (fun x hx _ _ h => absurd (h ▸ hx) (by decide)) ninf64 rfl,
    small_comp (P := fun x y => ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN y = true)
      m6 s6 (fun x hx _ _ h => absurd hx (not_fin_of_nan h)),
    small_comp (P := fun x y => Fin64 x → val x = 0 → y = x) m7 s7
      (fun x _ a _ _ h => (small_ne a h).elim)⟩
  · obtain ⟨f, e⟩ := small_faithful .sinh hx a b
    exact ⟨f, (le_of_le_of_eq e (by rw [zpow_zero, one_mul]; rfl)).trans (up _)⟩
  · linarith only [h, two, (abs_lt.1 (lt1 x b)).2]
  · linarith only [h, two, (abs_lt.1 (lt1 x b)).1]

/-- **`tanh`** within `2^p` ulp with the path for small arguments. -/
theorem smallTanh_spec {k : SmallP} (hk : smallR k = Real.tanh) {p : ℤ} (hp : 0 ≤ p) {lo hi : BitVec 64} {main slow : Fn1D}
    (hm : TanhSpec64 main.run p) (hs : TanhSpec64 slow.run p) (name : String) :
    TanhSpec64 (smallFn k lo hi main slow name).run p := by
  rw [funext (smallFn_run k lo hi main slow name)]
  obtain ⟨m1, m4, m5, m6, m7⟩ := hm
  obtain ⟨s1, s4, s5, s6, s7⟩ := hs
  have up : ∀ Y : ℝ, 2 ^ (0 : ℤ) * ulp Y ≤ 2 ^ p * ulp Y := fun Y =>
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp)
      ((by positivity : (0 : ℝ) ≤ 2 ^ (-53 : ℤ) * |Y|).trans (ulp_ge Y))
  refine ⟨small_comp (P := fun x y => Fin64 x →
      Fin64 y ∧ |val y - Real.tanh (val x)| ≤ 2 ^ p * ulp (Real.tanh (val x))) m1 s1
      (fun x hx a b _ => ?_),
    small_comp (P := fun x y => x = inf64 → y = one64) (fun x h => h ▸ m4) (fun x h => h ▸ s4)
      (fun x hx _ _ h => absurd (h ▸ hx) (by decide)) inf64 rfl,
    small_comp (P := fun x y => x = ninf64 → y = none64) (fun x h => h ▸ m5) (fun x h => h ▸ s5)
      (fun x hx _ _ h => absurd (h ▸ hx) (by decide)) ninf64 rfl,
    small_comp (P := fun x y => ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN y = true)
      m6 s6 (fun x hx _ _ h => absurd hx (not_fin_of_nan h)),
    small_comp (P := fun x y => Fin64 x → val x = 0 → y = x) m7 s7
      (fun x _ a _ _ h => (small_ne a h).elim)⟩
  obtain ⟨f, e⟩ := small_faithful k hx a b
  rw [hk] at e
  exact ⟨f, (le_of_le_of_eq e (by rw [zpow_zero, one_mul])).trans (up _)⟩

/-- **`sinh_in`** with the path for small arguments. -/
theorem smallSinhIn_spec {lo hi : BitVec 64} {main slow : Fn1DI} (hm : SinhSpec64In main.run)
    (hs : SinhSpec64In slow.run) (slowName name : String) :
    SinhSpec64In (smallInFn .sinh lo hi main slow slowName name).run := by
  rw [funext (smallInFn_run .sinh lo hi main slow slowName name)]
  obtain ⟨m1, m4, m5, m6, m7⟩ := hm
  obtain ⟨s1, s4, s5, s6, s7⟩ := hs
  exact ⟨small_comp (P := fun x (y : Binary64 × Binary64) => Fin64 x → EnclX y.1 y.2 (Real.sinh (val x))) m1 s1
      (fun x hx a b _ => small_encl .sinh hx a b (s1 x hx)),
    small_comp (P := fun x (y : Binary64 × Binary64) => x = inf64 → y = (inf64, inf64)) (fun x h => h ▸ m4) (fun x h => h ▸ s4)
      (fun x hx _ _ h => absurd (h ▸ hx) (by decide)) inf64 rfl,
    small_comp (P := fun x (y : Binary64 × Binary64) => x = ninf64 → y = (ninf64, ninf64)) (fun x h => h ▸ m5)
      (fun x h => h ▸ s5) (fun x hx _ _ h => absurd (h ▸ hx) (by decide)) ninf64 rfl,
    small_comp (P := fun x (y : Binary64 × Binary64) => ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN y.1 = true ∧ ExecFloat.Binary.isNaN y.2 = true)
      m6 s6 (fun x hx _ _ h => absurd hx (not_fin_of_nan h)),
    small_comp (P := fun x (y : Binary64 × Binary64) => Fin64 x → val x = 0 → y = (x, x)) m7 s7
      (fun x _ a _ _ h => (small_ne a h).elim)⟩

/-- **`tanh_in`** with the path for small arguments. -/
theorem smallTanhIn_spec {k : SmallP} (hk : smallR k = Real.tanh) {lo hi : BitVec 64} {main slow : Fn1DI} (hm : TanhSpec64In main.run)
    (hs : TanhSpec64In slow.run) (slowName name : String) :
    TanhSpec64In (smallInFn k lo hi main slow slowName name).run := by
  rw [funext (smallInFn_run k lo hi main slow slowName name)]
  obtain ⟨m1, m4, m5, m6, m7⟩ := hm
  obtain ⟨s1, s4, s5, s6, s7⟩ := hs
  exact ⟨small_comp (P := fun x (y : Binary64 × Binary64) => Fin64 x → EnclX y.1 y.2 (Real.tanh (val x))) m1 s1
      (fun x hx a b _ => hk ▸ small_encl k hx a b (hk ▸ s1 x hx)),
    small_comp (P := fun x (y : Binary64 × Binary64) => x = inf64 → y = (one64, one64)) (fun x h => h ▸ m4) (fun x h => h ▸ s4)
      (fun x hx _ _ h => absurd (h ▸ hx) (by decide)) inf64 rfl,
    small_comp (P := fun x (y : Binary64 × Binary64) => x = ninf64 → y = (none64, none64)) (fun x h => h ▸ m5)
      (fun x h => h ▸ s5) (fun x hx _ _ h => absurd (h ▸ hx) (by decide)) ninf64 rfl,
    small_comp (P := fun x (y : Binary64 × Binary64) => ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN y.1 = true ∧ ExecFloat.Binary.isNaN y.2 = true)
      m6 s6 (fun x hx _ _ h => absurd hx (not_fin_of_nan h)),
    small_comp (P := fun x (y : Binary64 × Binary64) => Fin64 x → val x = 0 → y = (x, x)) m7 s7
      (fun x _ a _ _ h => (small_ne a h).elim)⟩

/-! ## Below `2^-27` -/

/-- A property of the composition from those of its two parts. -/
private theorem tiny_comp {α : Type} {P : Binary64 → α → Prop} {tiny slow : Binary64 → α}
    (hs : ∀ x, P x (slow x)) (h : ∀ x, Fin64 x → |val x| < 1 / 2 ^ 27 → P x (tiny x)) (x : Binary64) :
    P x (tinyShellF tiny slow x) := by
  unfold tinyShellF
  split_ifs with hw
  · rw [sp64_absW] at hw
    have e : wSmallLo.toNat = 0x3e40000000000000 := rfl
    have hx : Fin64 x := fin_of_magword (by omega)
    have := (word_cmp hx (c := wSmallLo.toNat) (by rw [e]; norm_num)).1 hw
    rw [wordAbs_small.1] at this
    exact h x hx this
  · exact hs x

private theorem sinh_tiny_ulp {X : ℝ} (h : |X| < 1 / 2 ^ 27) : |X - Real.sinh X| ≤ ulp (Real.sinh X) := by
  have a0 := abs_nonneg X
  have h1 := sinh_sub_small a0 (h.trans (by norm_num))
  have h2 : |X - Real.sinh X| = abs (Real.sinh |X| - |X|) := by
    rcases le_total 0 X with hX | hX
    · rw [abs_of_nonneg hX, abs_sub_comm]
    · rw [abs_of_nonpos hX, Real.sinh_neg]; congr 1; ring
  have h3 : |X| ≤ |Real.sinh X| := by rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 a0
  have h4 := ulp_ge (Real.sinh X)
  rw [zpow_neg] at h4
  rw [h2]; norm_num at h1 h4 ⊢; linarith only [h1, h3, h4, a0]

private theorem lt1_sinh {X : ℝ} (h : |X| < 1 / 2 ^ 27) : |Real.sinh X| < 2 := by
  have h1 : |Real.sinh X| ≤ Real.sinh 1 := by
    rw [Real.abs_sinh]; exact Real.sinh_le_sinh.2 (h.le.trans (by norm_num))
  refine lt_of_le_of_lt h1 ?_
  rw [Real.sinh_eq]
  have e1 := Real.exp_one_lt_d9
  have e2 := Real.exp_pos (-1)
  linarith only [e1, e2]

theorem tinySinh_spec {slow : Fn1D} (hs : SinhSpec64 slow.run 0) (slowName name : String) :
    SinhSpec64 (tinyFn slow slowName name).run 0 := by
  rw [funext (tinyFn_run slow slowName name)]
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hs
  have two : (2 : ℝ) ≤ 2 ^ 1024 := le_self_pow₀ (by norm_num) (by norm_num)
  exact ⟨tiny_comp (P := fun x y => Fin64 x → |Real.sinh (val x)| < 2 ^ 1024 →
      Fin64 y ∧ |val y - Real.sinh (val x)| ≤ 2 ^ (0 : ℤ) * ulp (Real.sinh (val x))) s1
      (fun x hx a _ _ => ⟨hx, by rw [zpow_zero, one_mul]; exact sinh_tiny_ulp a⟩),
    tiny_comp (P := fun x y => Fin64 x → 2 ^ 1024 ≤ Real.sinh (val x) → y = inf64) s2
      (fun x _ a _ h => by linarith only [h, two, (abs_lt.1 (lt1_sinh a)).2]),
    tiny_comp (P := fun x y => Fin64 x → Real.sinh (val x) ≤ -2 ^ 1024 → y = ninf64) s3
      (fun x _ a _ h => by linarith only [h, two, (abs_lt.1 (lt1_sinh a)).1]),
    tiny_comp (P := fun x y => x = inf64 → y = inf64) (fun x h => h ▸ s4)
      (fun x hx _ h => absurd (h ▸ hx) (by decide)) inf64 rfl,
    tiny_comp (P := fun x y => x = ninf64 → y = ninf64) (fun x h => h ▸ s5)
      (fun x hx _ h => absurd (h ▸ hx) (by decide)) ninf64 rfl,
    tiny_comp (P := fun x y => ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN y = true)
      s6 (fun x hx _ h => absurd hx (not_fin_of_nan h)),
    tiny_comp (P := fun x y => Fin64 x → val x = 0 → y = x) s7 (fun x _ _ _ _ => rfl)⟩

/-- `x` in front of a `tanh`. -/
theorem tinyTanh_shell {p : ℤ} (hp : 0 ≤ p) {slow : Binary64 → Binary64} (hs : TanhSpec64 slow p) :
    TanhSpec64 (tinyShellF (fun x => x) slow) p := by
  obtain ⟨s1, s4, s5, s6, s7⟩ := hs
  exact ⟨tiny_comp (P := fun x y => Fin64 x →
      Fin64 y ∧ |val y - Real.tanh (val x)| ≤ 2 ^ p * ulp (Real.tanh (val x))) s1
      (fun x hx a _ => ⟨hx, (thaTiny a.le).trans (le_mul_of_one_le_left
        ((abs_nonneg _).trans (thaTiny a.le)) (one_le_zpow₀ (by norm_num) hp))⟩),
    tiny_comp (P := fun x y => x = inf64 → y = one64) (fun x h => h ▸ s4)
      (fun x hx _ h => absurd (h ▸ hx) (by decide)) inf64 rfl,
    tiny_comp (P := fun x y => x = ninf64 → y = none64) (fun x h => h ▸ s5)
      (fun x hx _ h => absurd (h ▸ hx) (by decide)) ninf64 rfl,
    tiny_comp (P := fun x y => ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN y = true)
      s6 (fun x hx _ h => absurd hx (not_fin_of_nan h)),
    tiny_comp (P := fun x y => Fin64 x → val x = 0 → y = x) s7 (fun x _ _ _ _ => rfl)⟩

theorem tinySinhIn_spec {slow : Fn1DI} (hs : SinhSpec64In slow.run) (slowName name : String) :
    SinhSpec64In (tinyInFn slow slowName name).run := by
  rw [funext (tinyInFn_run slow slowName name)]
  obtain ⟨s1, s4, s5, s6, s7⟩ := hs
  exact ⟨tiny_comp (P := fun x (y : Binary64 × Binary64) => Fin64 x → EnclX y.1 y.2 (Real.sinh (val x))) s1
      (fun x hx a _ => sinh_tiny_encl hx (a.trans (by norm_num))),
    tiny_comp (P := fun x (y : Binary64 × Binary64) => x = inf64 → y = (inf64, inf64)) (fun x h => h ▸ s4)
      (fun x hx _ h => absurd (h ▸ hx) (by decide)) inf64 rfl,
    tiny_comp (P := fun x (y : Binary64 × Binary64) => x = ninf64 → y = (ninf64, ninf64))
      (fun x h => h ▸ s5) (fun x hx _ h => absurd (h ▸ hx) (by decide)) ninf64 rfl,
    tiny_comp (P := fun x (y : Binary64 × Binary64) => ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN y.1 = true ∧ ExecFloat.Binary.isNaN y.2 = true)
      s6 (fun x hx _ h => absurd hx (not_fin_of_nan h)),
    tiny_comp (P := fun x (y : Binary64 × Binary64) => Fin64 x → val x = 0 → y = (x, x)) s7
      (fun x hx _ _ h => endsSF_zero_mag x (mag_zero hx h))⟩

/-- `x` and its neighbour in front of `tanh_in`. -/
theorem tinyTanhIn_shell {slow : Binary64 → Binary64 × Binary64} (hs : TanhSpec64In slow) :
    TanhSpec64In (tinyShellF (fun x =>
      endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-x)))) slow) := by
  obtain ⟨s1, s4, s5, s6, s7⟩ := hs
  exact ⟨tiny_comp (P := fun x (y : Binary64 × Binary64) => Fin64 x → EnclX y.1 y.2 (Real.tanh (val x))) s1
      (fun x hx a _ => tanh_tiny_encl hx (a.trans (by norm_num))),
    tiny_comp (P := fun x (y : Binary64 × Binary64) => x = inf64 → y = (one64, one64)) (fun x h => h ▸ s4)
      (fun x hx _ h => absurd (h ▸ hx) (by decide)) inf64 rfl,
    tiny_comp (P := fun x (y : Binary64 × Binary64) => x = ninf64 → y = (none64, none64))
      (fun x h => h ▸ s5) (fun x hx _ h => absurd (h ▸ hx) (by decide)) ninf64 rfl,
    tiny_comp (P := fun x (y : Binary64 × Binary64) => ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN y.1 = true ∧ ExecFloat.Binary.isNaN y.2 = true)
      s6 (fun x hx _ h => absurd hx (not_fin_of_nan h)),
    tiny_comp (P := fun x (y : Binary64 × Binary64) => Fin64 x → val x = 0 → y = (x, x)) s7
      (fun x hx _ _ h => by
        have hz : val (-x) = 0 := by rw [val_neg hx, h, neg_zero]
        exact endsSF_zero_mag x (mag_zero (neg_fin hx) hz))⟩

end Mathri.Sinh
