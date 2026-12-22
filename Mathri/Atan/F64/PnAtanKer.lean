/-
The polynomial kernel of the binary64 `atan` pN programs on `[0, 1]`, on its own (no shell), for
any polynomial `P` and its evaluation `pe` (`AtanPolyOK`):

    w = RN(z·z),  r = RN(z + RN(fma(RN(z·w), pe(w), 0)))       (`pnAtanKer`, the tail `pnTail`)

* `pn_atan_poly`: on real numbers, `z + z·W·P(W)` within `(ε + L·2^-52)·z` of `arctan z` when `W`
  is `z²` rounded once;
* `pn_atan_ker`: for `2^-27 ≤ z ≤ 1`, `|r - arctan z| ≤ (3/2·D + 2^-52)·arctan z`, with `D` the
  kernel's bound `pnAtanD` (`arctan z ≥ 2z/3` on `[0, 1]`, `pn_arctan_ge`).

`ε` bounds the approximation (`|arctan z - (z + z³·P(z²))| ≤ ε·z`), `L` the Lipschitz constant of
`v·P(v)`, `EP` the evaluation error and `MP` a bound of `|P|`, on `[0, 1]`.
-/
module

public import Mathri.Atan.F64.PnTail
public import Mathri.F64.Word
import Mathri.F64.EFT
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `arctan x ≥ x - x³/3` for `x ≥ 0`. -/
theorem pn_arctan_ge {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ Real.arctan x := by
  set g : ℝ → ℝ := fun t => Real.arctan t - t + t ^ 3 / 3
  have hd : ∀ t, HasDerivAt g (1 / (1 + t ^ 2) - 1 + (3 * t ^ 2) / 3) t := by
    intro t
    have := ((Real.hasDerivAt_arctan t).sub (hasDerivAt_id t)).add
      ((hasDerivAt_pow 3 t).div_const 3)
    convert this using 1
    funext t; simp only [g, Pi.add_apply, Pi.sub_apply, id]
  have hm : Monotone g := monotone_of_hasDerivAt_nonneg hd (fun t => by
    have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have h2 : 1 - t ^ 2 ≤ 1 / (1 + t ^ 2) := by
      rw [le_div_iff₀ h1]; nlinarith only [sq_nonneg (t ^ 2)]
    show 0 ≤ 1 / (1 + t ^ 2) - 1 + (3 * t ^ 2) / 3
    linarith only [h2])
  have := hm hx
  simp only [g, Real.arctan_zero] at this
  linarith only [this]

/-- What the polynomial `P` (on real numbers) and its evaluation `pe` satisfy on `[0, 1]`: `EP` is
the error bound that the tail needs (`pnK`), the evaluation itself is within `pnEP0 nf EP MP`. -/
def AtanPolyOK (pe : Binary64 → Binary64) (P : ℝ → ℝ) (ε L EP MP : ℝ) (nf : Bool := false) :
    Prop :=
  (∀ z : ℝ, 0 ≤ z → z ≤ 1 → |Real.arctan z - (z + z ^ 3 * P (z ^ 2))| ≤ ε * z) ∧
  (∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |x * P x - y * P y| ≤ L * |x - y|) ∧
  (∀ w : Binary64, Fin64 w → 0 ≤ val w → val w ≤ 1 →
    Fin64 (pe w) ∧ |val (pe w) - P (val w)| ≤ pnEP0 nf EP MP) ∧
  (∀ v : ℝ, 0 ≤ v → v ≤ 1 → |P v| ≤ MP) ∧ 0 ≤ ε ∧ 0 ≤ L ∧ L ≤ 1 ∧ EP ≤ 1 ∧ MP ≤ 2

/-- The kernel's bound before the last rounding, relative to `z`. -/
noncomputable def pnAtanD (ε L EP MP : ℝ) : ℝ := ε + L / 2 ^ 52 + pnK EP MP * (1 + 1 / 2 ^ 50)

/-- **The polynomial on real numbers**: `z + z·W·P(W)` within `(ε + L·2^-52)·z` of `arctan z`,
for `W` the rounding of `z²`. -/
theorem pn_atan_poly {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ}
    (ok : AtanPolyOK pe P ε L EP MP nf) {z W : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hW0 : 0 ≤ W)
    (hW1 : W ≤ 1) (hW : |W - z * z| ≤ 1 / 9007199254740992 * |z * z| + 1 / 2 ^ 200) :
    |z + z * W * P W - Real.arctan z| ≤ (ε + L / 2 ^ 52) * z := by
  obtain ⟨hap, hlip, -, -, -, hL0, hL1, -, -⟩ := id ok
  have hzz : z * z ≤ 1 := by nlinarith only [hz0, hz1]
  have hzz0 : 0 ≤ z * z := mul_nonneg hz0 hz0
  have ha := hap z hz0 hz1
  have hl := hlip W (z * z) hW0 hW1 hzz0 hzz
  rw [abs_of_nonneg hzz0] at hW
  have hW' : |W - z * z| ≤ 1 / 2 ^ 52 := by linarith only [hW, hzz]
  have hl' : |W * P W - z * z * P (z * z)| ≤ L / 2 ^ 52 :=
    hl.trans (by
      have := mul_le_mul_of_nonneg_left hW' hL0
      linarith only [this])
  have e : z + z * W * P W - Real.arctan z =
      z * (W * P W - z * z * P (z * z)) - (Real.arctan z - (z + z ^ 3 * P (z ^ 2))) := by
    rw [sq]; ring
  rw [e]
  have h1 : |z * (W * P W - z * z * P (z * z))| ≤ z * (L / 2 ^ 52) := by
    rw [abs_mul, abs_of_nonneg hz0]; exact mul_le_mul_of_nonneg_left hl' hz0
  have h2 := abs_sub (z * (W * P W - z * z * P (z * z))) (Real.arctan z - (z + z ^ 3 * P (z ^ 2)))
  have h3 : z * (L / 2 ^ 52) = L / 2 ^ 52 * z := by ring
  have h4 : (ε + L / 2 ^ 52) * z = ε * z + L / 2 ^ 52 * z := by ring
  linarith only [h1, h2, ha, h3, h4]

/-- `w = RN(z·z)` in `[0, 1]`, for `0 ≤ z ≤ 1`. -/
theorem pn_sq {z : Binary64} (fz : Fin64 z) (h0 : 0 ≤ val z) (h1 : val z ≤ 1) :
    Fin64 (z * z) ∧ 0 ≤ val (z * z) ∧ val (z * z) ≤ 1 ∧
      |val (z * z) - val z * val z| ≤ 1 / 9007199254740992 * |val z * val z| + 1 / 2 ^ 200 := by
  have ha : |val z| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  obtain ⟨f, e⟩ := mul_ok fz fz ((pm ha ha).trans (by norm_num))
  refine ⟨f, by rw [e]; exact rn_ge onGrid_zero (mul_self_nonneg _), ?_,
    by rw [e]; exact weaken_η (roundAt_err _)⟩
  rw [e]; exact rn_le onGrid_one (by nlinarith only [h0, h1])

/-- The kernel: `atan` of `z` in `[0, 1]`. -/
def pnAtanKerG (nf : Bool) (pe : Binary64 → Binary64) (z : Binary64) : Binary64 :=
  pnTailG nf pe (z * z) z (d64 wZero64) (d64 wZero64)

/-- The kernel with FMA. -/
abbrev pnAtanKer : (Binary64 → Binary64) → Binary64 → Binary64 := pnAtanKerG false

/-- **The kernel before the last rounding**: `RN(v)` with `v` within `D·z + 2^-98` of
`arctan z`. -/
theorem pn_atan_ker_v {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ}
    (ok : AtanPolyOK pe P ε L EP MP nf) {z : Binary64} (fz : Fin64 z) (hz0 : 0 ≤ val z)
    (hz1 : val z ≤ 1) :
    Fin64 (pnAtanKerG nf pe z) ∧ ∃ v : ℝ, val (pnAtanKerG nf pe z) = Model.roundAt fmt v ∧
      |v - Real.arctan (val z)| ≤ pnAtanD ε L EP MP * val z + 1 / 2 ^ 98 := by
  obtain ⟨fw, hw0, hw1, ew⟩ := pn_sq fz hz0 hz1
  obtain ⟨fzr, vzr⟩ := sp64_zero64
  have hz : |val z| ≤ 1 := by rw [abs_of_nonneg hz0]; exact hz1
  obtain ⟨-, -, hpe, hP, -, -, -, hEP, hMP⟩ := id ok
  obtain ⟨fp, ep⟩ := hpe _ fw hw0 hw1
  obtain ⟨fy, v, hv, hvb⟩ := pnTailG_err nf fw fz fzr fzr (by rw [abs_of_nonneg hw0]; exact hw1) hz
    (by rw [vzr]; norm_num) (by rw [vzr]; norm_num) (sq_sub0 fzr fz vzr hz) fp ep
    (hP _ hw0 hw1) hEP hMP
  rw [vzr, zero_add, zero_add] at hvb
  refine ⟨fy, v, hv, ?_⟩
  have hc := pn_atan_poly ok hz0 hz1 hw0 hw1 ew
  have hMP0 : 0 ≤ MP := (abs_nonneg _).trans (hP _ hw0 hw1)
  have hEP0 : 0 ≤ EP := pnEP_nonneg nf hMP0 ((abs_nonneg _).trans ep)
  have hK0 : 0 ≤ pnK EP MP := by unfold pnK; positivity
  -- `|z·w| ≤ (1 + 2^-50)·z`
  have hzw : |val z * val (z * z)| ≤ (1 + 1 / 2 ^ 50) * val z := by
    rw [abs_mul, abs_of_nonneg hz0, abs_of_nonneg hw0, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [hw1]) hz0
  have hK := mul_le_mul_of_nonneg_left hzw hK0
  have s := abs_add_le (v - (val z + val z * val (z * z) * P (val (z * z))))
    (val z + val z * val (z * z) * P (val (z * z)) - Real.arctan (val z))
  rw [show v - (val z + val z * val (z * z) * P (val (z * z))) +
    (val z + val z * val (z * z) * P (val (z * z)) - Real.arctan (val z)) =
    v - Real.arctan (val z) by ring] at s
  have e : pnAtanD ε L EP MP * val z =
      (ε + L / 2 ^ 52) * val z + pnK EP MP * ((1 + 1 / 2 ^ 50) * val z) := by
    unfold pnAtanD; ring
  rw [e]
  linarith only [s, hvb, hc, hK]

/-- **The kernel**: for `2^-27 ≤ z ≤ 1`, within `(3/2·D + 2^-52)·arctan z` of `arctan z`. -/
theorem pn_atan_ker {nf : Bool} {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ}
    (ok : AtanPolyOK pe P ε L EP MP nf) (hD : pnAtanD ε L EP MP ≤ 1 / 2 ^ 20) {z : Binary64}
    (fz : Fin64 z) (hz0 : 1 / 2 ^ 27 ≤ val z) (hz1 : val z ≤ 1) :
    Fin64 (pnAtanKerG nf pe z) ∧ |val (pnAtanKerG nf pe z) - Real.arctan (val z)| ≤
      (3 / 2 * pnAtanD ε L EP MP + 1 / 2 ^ 52) * Real.arctan (val z) := by
  have hz0' : 0 ≤ val z := le_trans (by norm_num) hz0
  obtain ⟨fy, v, hv, hvb⟩ := pn_atan_ker_v ok fz hz0' hz1
  refine ⟨fy, ?_⟩
  set D := pnAtanD ε L EP MP
  set f := Real.arctan (val z)
  have hD0 : 0 ≤ D := by
    obtain ⟨-, -, hpe, hP, hε, hL0, -, -, -⟩ := id ok
    have hw := hpe (d64 wZero64) sp64_zero64.1 (le_of_eq sp64_zero64.2.symm)
      (by rw [sp64_zero64.2]; norm_num)
    have hMP0 : 0 ≤ MP := (abs_nonneg _).trans (hP 0 le_rfl zero_le_one)
    have hEP0 : 0 ≤ EP := pnEP_nonneg nf hMP0 ((abs_nonneg _).trans hw.2)
    simp only [D, pnAtanD, pnK]; positivity
  -- `f ≥ 2z/3`
  have hf : 2 / 3 * val z ≤ f := by
    have := pn_arctan_ge hz0'
    have h3 : val z ^ 3 ≤ val z := by nlinarith only [hz0', hz1, mul_nonneg hz0' hz0']
    linarith only [this, h3]
  have hf0 : 0 ≤ f := le_trans (by linarith only [hz0']) hf
  have hB : D * val z + 1 / 2 ^ 98 ≤ (3 / 2 * D + 1 / 2 ^ 70) * f := by
    have h1 : D * val z ≤ D * (3 / 2 * f) := mul_le_mul_of_nonneg_left (by linarith only [hf]) hD0
    have h2 : 1 / 2 ^ 98 ≤ 1 / 2 ^ 70 * f := by
      have := mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 70)
      linarith only [this, hz0]
    linarith only [h1, h2]
  have hr := pn_round hv (hvb.trans hB)
  rw [abs_of_nonneg hf0] at hr
  have hDf : D * f ≤ 1 / 2 ^ 20 * f := mul_le_mul_of_nonneg_right hD hf0
  have h200 : 1 / 2 ^ 200 ≤ 1 / 2 ^ 150 * f := by
    have := mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 150)
    linarith only [this, hz0]
  have e1 : (3 / 2 * D + 1 / 2 ^ 70) * f = 3 / 2 * (D * f) + 1 / 2 ^ 70 * f := by ring
  have e2 : (3 / 2 * D + 1 / 2 ^ 52) * f = 3 / 2 * (D * f) + 1 / 2 ^ 52 * f := by ring
  rw [e1] at hr; rw [e2]
  linarith only [hr, hDf, h200, hf0]

end Mathri.Atan
