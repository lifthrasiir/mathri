/-
The kernel of the rows without compensation, `v = ma(g·h, p, ma(g, t, C))` with `h` the quotient
`Mathri.Atan2.Row.quotF` and `p` near `κ·arctan h/h`, for any polynomial `p` (`kerP_close`): its error
against `F = κ·atan2(y, x)` from that of `p`, taken for `|h|` up to `1/32` (the row of the centre `0`,
where `h` is the whole result) and up to `0.0387` (the others, where it is at most a seventh of it).
`ma` is an `fma`, or a product and a sum: the products rounded on their own add up to about
`5.5·2^-53` (`Mathri.Atan2.Row.nof`).
-/
module

public import Mathri.Atan2.Row.Arg
public import Mathri.Atan2.F32.CR.Row.Quot
import Mathri.Atan2.F32.CR.Row.Ker
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real

set_option exponentiation.threshold 2000

/-- `v`, from `h` and `p`. -/
def kerP (h p t C g : Binary64) (fm : Bool := true) : Binary64 := ma fm (g * h) p (ma fm g t C)

variable {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64}

/-- **The quotient `h`** (`quot_err`). -/
theorem RowArg.quot (A : RowArg κ F H A₀ C₀ a b c t C g) (fm : Bool := true) :
    Fin64 (quotF a b c fm) ∧ |val (quotF a b c fm) - H| ≤
      (4 + 1.2 * nof fm) / 2 ^ 53 * |H| + 1.1 * nof fm / 2 ^ 53 * val c + 1 / 2 ^ 450 ∧
      (val c = 0 → |val (quotF a b c fm) - H| ≤ 1 / 2 ^ 53 * |H| + 1 / 2 ^ 450) :=
  quot_err fm A.fa A.fb A.fc A.a0 A.ab A.b0 A.b1 A.c0 A.c1 A.eH

private theorem arctan_lip (x y : ℝ) : |arctan x - arctan y| ≤ |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := arctan) (C := 1) (s := Set.univ) (x := y)
    (y := x) (fun z _ => differentiableAt_arctan z) (fun z _ => by
      rw [_root_.Real.deriv_arctan, norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
      nlinarith only [sq_nonneg z]) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa using this

/-- `σ·h·p` against `σ·κ·arctan H`. -/
private theorem prod_real {κ σ h H p E q w : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hσ : |σ| = 1) (hE0 : 0 ≤ E)
    (hE1 : E ≤ 1 / 8) (hq : q ≤ 1 / 2 ^ 50) (hh : |h - H| ≤ q * |H| + w + 1 / 2 ^ 450)
    (hp : |h * p - κ * arctan h| ≤ E * (κ * |h|)) :
    |σ * h * p - σ * (κ * arctan H)| ≤ (E * (1 + 1 / 2 ^ 50) + q) * (κ * |H|) +
      (1 + E) * (κ * w) + 1 / 2 ^ 440 ∧ |h| ≤ (1 + q) * |H| + w + 1 / 2 ^ 450 := by
  have h1 : |h| ≤ (1 + q) * |H| + w + 1 / 2 ^ 450 := by
    have := abs_sub_abs_le_abs_sub h H; linarith only [this, hh]
  refine ⟨?_, h1⟩
  have hH := abs_nonneg H
  have e3 : κ * (1 / 2 ^ 450) ≤ 1 / 2 ^ 450 := mul_le_of_le_one_left (by positivity) hκ1
  have h2 : κ * |h| ≤ (1 + 1 / 2 ^ 50) * (κ * |H|) + κ * w + 1 / 2 ^ 450 := by
    have e1 := mul_le_mul_of_nonneg_left h1 hκ
    have e2 := mul_le_mul_of_nonneg_right hq (mul_nonneg hκ hH)
    linarith only [e1, e2, e3]
  have h3 : |κ * (arctan h - arctan H)| ≤ q * (κ * |H|) + κ * w + 1 / 2 ^ 450 := by
    rw [abs_mul, abs_of_nonneg hκ]
    have e1 := mul_le_mul_of_nonneg_left ((arctan_lip h H).trans hh) hκ
    linarith only [e1, e3]
  have e : σ * h * p - σ * (κ * arctan H) =
      σ * ((h * p - κ * arctan h) + κ * (arctan h - arctan H)) := by ring
  rw [e, abs_mul, hσ, one_mul]
  refine (abs_add_le _ _).trans ?_
  have h4 := mul_le_mul_of_nonneg_left h2 hE0
  have h5 : E * (1 / 2 ^ 450) ≤ 1 / 2 ^ 450 := mul_le_of_le_one_left (by positivity) (by linarith only [hE1])
  have h6 : (1 : ℝ) / 2 ^ 450 + 1 / 2 ^ 450 ≤ 1 / 2 ^ 440 := by norm_num
  linarith only [hp, h3, h4, h5, h6]

/-- **The kernel** is within `B` of `F`, relatively, when `h·p` is within `E₀` of `κ·arctan h` for
`|h| ≤ 1/32 + 2^-50` and within `E₁` of it for every `h`. -/
theorem kerP_close (fm : Bool) (A : RowArg κ F H A₀ C₀ a b c t C g) {p : Binary64} (fp : Fin64 p)
    {E₀ E₁ B : ℝ} (h00 : 0 ≤ E₀) (h01 : E₀ ≤ 1 / 8) (h10 : 0 ≤ E₁) (h11 : E₁ ≤ 1 / 8)
    (hp2 : |val p| ≤ 2)
    (hp0 : |val (quotF a b c fm)| ≤ 1 / 32 + 1 / 2 ^ 50 →
      |val (quotF a b c fm) * val p - κ * arctan (val (quotF a b c fm))| ≤
        E₀ * (κ * |val (quotF a b c fm)|))
    (hp1 : |val (quotF a b c fm) * val p - κ * arctan (val (quotF a b c fm))| ≤
      E₁ * (κ * |val (quotF a b c fm)|))
    (hB0 : 1.002 * E₀ + (2.1 + 1.2 * nof fm) / 2 ^ 53 ≤ B)
    (hB1 : 0.137 * E₁ + (6.8 + 5.5 * nof fm) / 2 ^ 53 ≤ B) :
    Fin64 (kerP (quotF a b c fm) p t C g fm) ∧
      |val (kerP (quotF a b c fm) p t C g fm) - F| ≤ B * |F| := by
  obtain ⟨n0, n1⟩ := nof_01 fm
  obtain ⟨fh, q1, q0⟩ := A.quot fm
  have hκ0 : 0 ≤ κ := by linarith only [A.κ0]
  have hw0 : 0 ≤ 1.1 * nof fm / 2 ^ 53 * val c := mul_nonneg (by positivity) A.c0
  have hw1 : 1.1 * nof fm / 2 ^ 53 * val c ≤ 1 / 2 ^ 50 := by
    have := (mul_le_of_le_one_left A.c0 n1).trans A.c1
    linarith only [this]
  have hq5 : (4 + 1.2 * nof fm) / 2 ^ 53 ≤ 1 / 2 ^ 50 := by linarith only [n1]
  have hh : |val (quotF a b c fm)| ≤ 1 / 16 := by
    have := abs_sub_abs_le_abs_sub (val (quotF a b c fm)) H
    have h2 := mul_le_mul_of_nonneg_right hq5 (abs_nonneg H)
    have h3 : (1 : ℝ) / 2 ^ 50 * 0.0387 + 1 / 2 ^ 50 + 1 / 2 ^ 450 ≤ 1 / 100 := by norm_num
    linarith only [this, q1, A.H0, h2, h3, hw1]
  obtain ⟨fgh, vgh⟩ := sign_mul A.fg fh A.g1 (hh.trans (by norm_num))
  have hgh : |val (g * quotF a b c fm)| ≤ 1 := by
    rw [vgh, abs_mul, A.g1, one_mul]; exact hh.trans (by norm_num)
  have ht1' : |val t| ≤ 1 := by rw [abs_of_nonneg A.t0]; exact A.t1
  have hgt : |val g * val t + val C| ≤ 5 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, A.g1, one_mul]; linarith only [ht1', A.C4]
  obtain ⟨fz, vz⟩ := ma_exact fm A.fg A.ft A.fC (sign_mul A.fg A.ft A.g1 ht1') (hgt.trans (by norm_num))
  have t60 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 1060 := by norm_num
  have ez : |val (ma fm g t C) - (val g * val t + val C)| ≤
      1 / 2 ^ 53 * |val g * val t + val C| + 1 / 2 ^ 1060 := by
    have := roundAt_err (val g * val t + val C)
    rw [← vz, u_val] at this
    linarith only [this, η_neg, t60]
  have bz : |val (ma fm g t C)| ≤ 6 := by
    have := abs_sub_abs_le_abs_sub (val (ma fm g t C)) (val g * val t + val C)
    have t1 : (1 : ℝ) / 2 ^ 1060 ≤ 1 / 4 := by norm_num
    linarith only [this, ez, hgt, t1]
  obtain ⟨fv, ev, -⟩ := rn_ma fm fgh fp fz hgh hp2 bz (by norm_num)
  refine ⟨fv, ?_⟩
  unfold kerP
  rw [vgh] at ev
  have hF0 := A.F0
  have hFn := abs_nonneg F
  have eF := A.eF
  have tiny : (1 : ℝ) / 2 ^ 440 * 2 + 4 / 2 ^ 1060 ≤ 0.001 / 2 ^ 53 * (1 / 2 ^ 300) := by norm_num
  -- the rounding of the product alone
  obtain ⟨T, hT⟩ : ∃ T, T = nof fm * (1.001 / 2 ^ 53 * |val g * val (quotF a b c fm) * val p|) := ⟨_, rfl⟩
  rw [← hT] at ev
  generalize quotF a b c fm = h at *
  generalize ma fm g t C = z at *
  generalize ma fm (g * h) p z = v at *
  generalize nof fm = m at *
  -- `T` against a bound `X` of the product
  have hTX : ∀ X : ℝ, |val g * val h * val p| ≤ X → T ≤ m * (1.001 / 2 ^ 53 * X) := fun X hX => by
    rw [hT]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX (by positivity)) n0
  rcases A.cases with ⟨c0, t0, C0, hH, hκH⟩ | ⟨hκH, hS⟩
  · -- the centre `0`, in the octant of the constant `0`
    have hh0 := q0 c0
    have hz0 : val z = 0 := by
      have hC := A.eC
      rw [C0, abs_zero, mul_zero, sub_zero] at hC
      have hC' : val C = 0 := abs_eq_zero.1 (le_antisymm hC (abs_nonneg _))
      rw [vz, t0, hC', mul_zero, add_zero]; exact roundAt_of_onGrid onGrid_zero
    have hA : A₀ = 0 := by rw [A.eA, c0, arctan_zero]
    have hh1 : |val h| ≤ 1 / 32 + 1 / 2 ^ 50 := by
      have := abs_sub_abs_le_abs_sub (val h) H
      have h2 : (1 : ℝ) / 2 ^ 53 * (1 / 32) + 1 / 2 ^ 450 ≤ 1 / 2 ^ 50 := by norm_num
      linarith only [this, hh0, hH, h2]
    obtain ⟨hm, -⟩ := prod_real (w := 0) (q := 1 / 2 ^ 53) hκ0 A.κ1 A.g1 h00 h01 (by norm_num)
      (by rw [add_zero]; exact hh0) (hp0 hh1)
    rw [mul_zero, mul_zero, add_zero] at hm
    rw [hz0, add_zero] at ev
    have e1 : F = val g * (κ * arctan H) := by rw [eF, C0, hA]; ring
    rw [← e1] at hm
    have h1 : (E₀ * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 53) * (κ * |H|) ≤
        (E₀ * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 53) * (1.001 * |F|) :=
      mul_le_mul_of_nonneg_left hκH (by positivity)
    have h2 := mul_nonneg h00 hFn
    have h3 := mul_le_mul_of_nonneg_right hB0 hFn
    have h4 := mul_le_mul_of_nonneg_right h01 hFn
    have k1 := abs_sub_le (val v) (val g * val h * val p) F
    have k2 := abs_sub_abs_le_abs_sub (val g * val h * val p) F
    have k3 : T ≤ m * (1.001 / 2 ^ 53 * (1.127 * |F|)) :=
      hTX _ (by linarith only [k2, hm, h1, h2, h4, tiny, hF0, hFn])
    have k4 : 0 ≤ m * |F| := mul_nonneg n0 hFn
    linarith only [k1, k2, k3, k4, ev, hm, h1, h2, h3, h4, tiny, hF0, hFn]
  · obtain ⟨hm, hhb⟩ := prod_real hκ0 A.κ1 A.g1 h10 h11 hq5 q1 hp1
    have h1 : (E₁ * (1 + 1 / 2 ^ 50) + (4 + 1.2 * m) / 2 ^ 53) * (κ * |H|) ≤
        (E₁ * (1 + 1 / 2 ^ 50) + (4 + 1.2 * m) / 2 ^ 53) * (0.136 * |F|) :=
      mul_le_mul_of_nonneg_left hκH (by positivity)
    have h2 := mul_nonneg h10 hFn
    have h3 := mul_le_mul_of_nonneg_right hB1 hFn
    have h4 := mul_le_mul_of_nonneg_right h11 hFn
    have hC := A.eC
    have ht : |val g * (val t - κ * A₀)| ≤ val t / 2 ^ 52 := by rw [abs_mul, A.g1, one_mul]; exact A.et
    -- the rounding of `c·b` alone
    have hκc : κ * val c ≤ 4.03 * |F| := by
      have e1 := mul_le_mul_of_nonneg_left (le_arctan A.c0 A.c1) hκ0
      rw [← A.eA] at e1
      have e2 := (abs_le.1 A.et).1
      linarith only [e1, e2, hS, abs_nonneg C₀, A.t0, hFn]
    have hW : (1 + E₁) * (κ * (1.1 * m / 2 ^ 53 * val c)) ≤ m * (5.02 / 2 ^ 53 * |F|) := by
      have e1 := mul_le_mul_of_nonneg_left hκc (mul_nonneg (by positivity : (0 : ℝ) ≤ 1.1 / 2 ^ 53) n0)
      have e2 : 0 ≤ κ * (1.1 * m / 2 ^ 53 * val c) := mul_nonneg hκ0 hw0
      have e3 := mul_le_mul_of_nonneg_right (by linarith only [h11] : 1 + E₁ ≤ 1.125) e2
      have e4 : 0 ≤ m * |F| := mul_nonneg n0 hFn
      linarith only [e1, e3, e4]
    -- `g·t + C` against `F - g·κ·arctan H`
    have hg : |val g * (κ * arctan H)| ≤ κ * |H| := by
      rw [abs_mul, A.g1, one_mul, abs_mul, abs_of_nonneg hκ0]
      exact mul_le_mul_of_nonneg_left (Mathri.Real.abs_arctan_le H) hκ0
    have e1 : val g * val t + val C = F - val g * (κ * arctan H) + val g * (val t - κ * A₀) +
        (val C - C₀) := by rw [eF]; ring
    have d1 : |val g * val t + val C - (F - val g * (κ * arctan H))| ≤ 4.03 / 2 ^ 53 * |F| := by
      rw [e1, show ∀ x y z : ℝ, x + y + z - x = y + z by intros; ring]
      refine (abs_add_le _ _).trans ?_
      linarith only [ht, hC, hS, hFn]
    have d2 : |val g * val t + val C| ≤ 1.15 * |F| := by
      have k1 := abs_sub_abs_le_abs_sub (val g * val t + val C) (F - val g * (κ * arctan H))
      have k2 := abs_sub F (val g * (κ * arctan H))
      linarith only [k1, k2, d1, hg, hκH, hFn]
    have mF : 0 ≤ m * |F| := mul_nonneg n0 hFn
    have mF1 : m * |F| ≤ |F| := mul_le_of_le_one_left hFn n1
    have k1 := abs_sub_le (val v) (val g * val h * val p + val z) F
    have k2 := abs_sub_abs_le_abs_sub (val g * val h * val p + val z) F
    have k3 : |val g * val h * val p + val z - F| ≤ |val g * val h * val p - val g * (κ * arctan H)| +
        |val z - (val g * val t + val C)| +
        |val g * val t + val C - (F - val g * (κ * arctan H))| := by
      have e : val g * val h * val p + val z - F = (val g * val h * val p - val g * (κ * arctan H)) +
        (val z - (val g * val t + val C)) + (val g * val t + val C - (F - val g * (κ * arctan H))) := by
        ring
      rw [e]; exact abs_add_three _ _ _
    have k5 : T ≤ m * (1.001 / 2 ^ 53 * (0.17 * |F|)) := by
      refine hTX _ ?_
      have k6 := abs_sub_abs_le_abs_sub (val g * val h * val p) (val g * (κ * arctan H))
      linarith only [k6, hm, h1, h2, h4, hW, hg, hκH, tiny, hF0, hFn, mF, mF1]
    linarith only [k1, k2, k3, k5, ev, ez, hm, h1, h2, h3, h4, hW, d1, d2, tiny, hF0, hFn, mF, mF1]

end Mathri.Atan2.Row
