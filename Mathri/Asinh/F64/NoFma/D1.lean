/-
The part of `T` in `log(X + T)` without FMA, to third order: with `d ≈ T/X·(1 + v)` and `v² = v·v`,

    d1 = d·((1 - v) + v²)

is within `v³·T/X` and a little of `log(1 + T/X)`, where `d·(1 - v)` (`Mathri.Log1p.lfD1N`) is within
`v²·T/X`: the rounding test need not pay for it. `v²` is the kernel's, and `1 - v` waits for nothing.
-/
module

public import Mathri.Log.F64.CR.FastDD
import Mathri.F64.Exact
import Mathri.Log.F64.CR.FastDDErr

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `d·((1 - v) + v·v)`. -/
def nkD1 (v d : Binary64) : Binary64 := d * ((d64 wOne64 - v) + v * v)

/-- Its operations. -/
theorem nkD1_ops {v d : Binary64} (fv : Fin64 v) (hv : |val v| ≤ 23 / 4000) (fd : Fin64 d) (hd : |val d| ≤ 2) :
    Fin64 (nkD1 v d) ∧ |val (nkD1 v d) - val d * (1 - val v + val v * val v)| ≤
      31 / 10 * |val d| / 2 ^ 53 + 1 / 2 ^ 198 := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨i1, i2⟩ := abs_le.1 hv
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 4 / 100000 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv hv (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨g1, r1⟩ := lf_mul fv fv (by rw [abs_of_nonneg hW0]; linarith only [hW1])
  obtain ⟨e1, -⟩ := r1.abs_le (X := 4 / 100000) (by rw [abs_of_nonneg hW0]; exact hW1)
  obtain ⟨g2, w2⟩ := sub_ok f1 fv (by
    rw [v1, abs_of_nonneg (by linarith only [i2])]
    exact le_trans (by linarith only [i1]) (by norm_num : (2 : ℝ) ≤ _))
  rw [v1] at w2
  have r2 := rn_err (1 - val v)
  rw [← w2, abs_of_nonneg (by linarith only [i2] : 0 ≤ 1 - val v)] at r2
  obtain ⟨x1, x2⟩ := abs_le.1 e1
  obtain ⟨y1, y2⟩ := abs_le.1 r2
  have b3 : |val (d64 wOne64 - v) + val (v * v)| ≤ 10059 / 10000 := by
    rw [abs_le]; constructor <;> linarith only [x1, x2, y1, y2, i1, i2, hW0, hW1]
  obtain ⟨g3, r3⟩ := lf_add g2 g1 (b3.trans (by norm_num))
  obtain ⟨e3, b3'⟩ := r3.abs_le b3
  set w := (d64 wOne64 - v) + v * v
  obtain ⟨z1, z2⟩ := abs_le.1 e3
  have ew : |val w - (1 - val v + val v * val v)| ≤ 2013 / 1000 / 2 ^ 53 := by
    rw [abs_le]; constructor <;> linarith only [x1, x2, y1, y2, z1, z2, i1, i2]
  have d0 := abs_nonneg (val d)
  have b4 : |val d * val w| ≤ 1007 / 1000 * |val d| := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left b3' d0; linarith only [this, d0]
  obtain ⟨g4, r4⟩ := lf_mul fd g3 (by linarith only [b4, hd])
  obtain ⟨e4, -⟩ := r4.abs_le b4
  refine ⟨g4, ?_⟩
  have h1 := abs_add_le (val (d * w) - val d * val w) (val d * (val w - (1 - val v + val v * val v)))
  rw [show val (d * w) - val d * val w + val d * (val w - (1 - val v + val v * val v)) =
    val (nkD1 v d) - val d * (1 - val v + val v * val v) by unfold nkD1; ring, abs_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left ew d0
  linarith only [h1, h2, e4, d0]

/-- `d1` against `log(1 + δ)` on real numbers, `K = k·log 2 - log r`. -/
private theorem d1_real {τ v D d d1 K ℓ δ : ℝ} (hτ : τ ≤ 13 / 4) (hv : |v| ≤ 23 / 4000)
    (hδ : |δ| ≤ τ / 2 ^ 53) (hD : D = δ * (1 + v)) (hd : Rnd d D)
    (hd1 : |d1 - d * (1 - v + v * v)| ≤ 31 / 10 * |d| / 2 ^ 53 + 1 / 2 ^ 198)
    (hℓ : ℓ = K + Real.log (1 + v) + Real.log (1 + δ)) :
    |d1| ≤ 83 / 100 / 2 ^ 51 ∧
      |K + Real.log (1 + v) + d1 - ℓ| ≤ 1 / 2 ^ 101 + 1 / 50 / 2 ^ 53 * (v * v) := by
  have hδ3 : |δ| ≤ 13 / 4 / 2 ^ 53 := hδ.trans (by linarith only [hτ])
  have hlog := log_one_add_sq (hδ3.trans (by norm_num))
  have hδ2 : δ ^ 2 ≤ 11 / 2 ^ 106 := by
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg δ) hδ3 2
    linarith only [this]
  obtain ⟨i1, i2⟩ := abs_le.1 hv
  have h1v : |1 + v| ≤ 1006 / 1000 := by rw [abs_le]; constructor <;> linarith only [i1, i2]
  have hW0 : 0 ≤ v * v := mul_self_nonneg _
  have hW1 : v * v ≤ 4 / 100000 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv hv (abs_nonneg _) (by norm_num); linarith only [this]
  have h2v : |1 - v + v * v| ≤ 1006 / 1000 := by
    rw [abs_le]; constructor <;> linarith only [i1, i2, hW0, hW1]
  have bD : |D| ≤ 327 / 100 / 2 ^ 53 := by
    rw [hD, abs_mul]
    have := mul_le_mul hδ3 h1v (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨ed, bd⟩ := hd.abs_le bD
  have bd' : |d| ≤ 328 / 100 / 2 ^ 53 := by linarith only [bd]
  have bm : |d * (1 - v + v * v)| ≤ 330 / 100 / 2 ^ 53 := by
    rw [abs_mul]
    have := mul_le_mul bd' h2v (abs_nonneg _) (by norm_num); linarith only [this]
  have b1 : |d1| ≤ 331 / 100 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub d1 (d * (1 - v + v * v)); linarith only [this, hd1, bd', bm]
  refine ⟨by linarith only [b1], ?_⟩
  have k1 : |d * (1 - v + v * v) - δ| ≤ (327 / 100 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 200) * (1006 / 1000) +
      1 / 50 / 2 ^ 53 * (v * v) := by
    rw [show d * (1 - v + v * v) - δ = (d - D) * (1 - v + v * v) + δ * v * (v * v) by rw [hD]; ring]
    have h2 := abs_add_le ((d - D) * (1 - v + v * v)) (δ * v * (v * v))
    rw [abs_mul, abs_mul (δ * v), abs_mul δ, abs_of_nonneg hW0] at h2
    have h3 := mul_le_mul ed h2v (abs_nonneg _) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul hδ3 hv (abs_nonneg _) (by norm_num)) hW0
    linarith only [h2, h3, h4, hW0]
  have a1 := abs_add_le ((d1 - d * (1 - v + v * v)) + (d * (1 - v + v * v) - δ)) (-(Real.log (1 + δ) - δ))
  have a2 := abs_add_le (d1 - d * (1 - v + v * v)) (d * (1 - v + v * v) - δ)
  rw [abs_neg] at a1
  rw [show K + Real.log (1 + v) + d1 - ℓ = (d1 - d * (1 - v + v * v)) + (d * (1 - v + v * v) - δ) +
      -(Real.log (1 + δ) - δ) by rw [hℓ]; ring]
  linarith only [a1, a2, hd1, bd', k1, hlog, hδ2]

/-- **The kernel's rest** with `nkD1`: `κ = 1/50`. -/
theorem nkD1_pre {P : LFWords} {X T v s lo : Binary64} {k : ℤ} {r Y : ℝ} (h : LFRedV P 1 X k r v s lo)
    (fT : Fin64 T) (hX0 : 2 ^ (-1022 : ℤ) ≤ val X)
    (hX1 : val X ≤ 2 ^ (1020 : ℤ) ∨ val T = 0 ∧ val X ≤ 2 ^ (1023 : ℤ))
    (hT : |val T| ≤ 13 / 4 / 2 ^ 53 * val X)
    (hY0 : 1 / 2 ^ 27 ≤ |Y|) (hY : |Real.log (val X + val T) - Y| ≤ |Y| / 2 ^ 71) :
    LFPreF (lfG 1) (1 / 50 : ℚ) v s v (lo + nkD1 v (lfD P X T)) Y := by
  obtain ⟨fd, bd, hδ, rd, hℓ⟩ := lfD_spec h le_rfl hX0 hX1 fT hT
  obtain ⟨f1, e1⟩ := nkD1_ops h.fv h.hv fd bd
  obtain ⟨b1, hr⟩ := d1_real le_rfl h.hv hδ rfl rd e1 hℓ
  exact lfDD_preR h (by norm_num) (by norm_num) f1 b1 (by push_cast; exact hr) hY0 hY

end Mathri.Asinh
