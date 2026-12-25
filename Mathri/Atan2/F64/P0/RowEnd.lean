/-
The binary64 `p0` of `atan2` and `atan2pi` on the rows of `Mathri.Atan2.Row`: the words of the polynomial
of the kernel and its check (`kcW`, `kcW_poly`, for both functions), the constants of the quadrants as
multiples of `κ·π/2` rounded (`oct_const`), and the program around a kernel (`rowP0_cases`).
-/
module

public import Mathri.Atan2.F64.P0.RowSpec
public import Mathri.Atan2.Row.End64
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-! ## The polynomial -/

/-- `q`, the interpolant of `(arctan h - h)/h³` in `h²` at 4 Chebyshev nodes of `[0, 0.0387²]`. -/
def kcW : KcW where
  p0 := 0xbfd5555555555515
  p1 := 0x3fc99999996fbaf4
  p2 := 0xbfc24922702648ae
  p3 := 0x3fbc5ff6807093da

private theorem kc_chk : polyG 1571 100 7000000000 1 1 1267650600228229401496703205376
    [1267650600228229401496703205376, -422550200076071940109692305408, 253530119949100892155008778240,
      -181092620507855330463818186752, 140505476788978337772726124544] = true := by
  decide +kernel

theorem kcW_poly (fm : Bool) : KcPoly kcW fm := by
  intro h fh hh
  obtain ⟨f, b, e⟩ := rp3_err (fm := fm) (P := 100) (a0 := -422550200076071940109692305408)
    (a1 := 253530119949100892155008778240) (a2 := -181092620507855330463818186752)
    (a3 := 140505476788978337772726124544) (k0 := kcW.p0) (k1 := kcW.p1) (k2 := kcW.p2) (k3 := kcW.p3)
    (K0 := 0.334) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [abs_div]) (by norm_num) (by norm_num [abs_div]) (by norm_num [abs_div])
    (by norm_num [abs_div]) fh hh
  refine ⟨f, b, ?_⟩
  have hs : val h * val h ≤ 0.0015 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hh hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have g := polyG_atan (κ := 1) (by norm_num) (by norm_num) kc_chk (h := val h) (by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hh hh (abs_nonneg _) (by norm_num)).trans (by norm_num))
  change |val (kcQ kcW fm (h * h)) - _| ≤ _ at e
  generalize val (kcQ kcW fm (h * h)) = q at e ⊢
  rw [evS] at g
  generalize evS [-422550200076071940109692305408, 253530119949100892155008778240,
    -181092620507855330463818186752, 140505476788978337772726124544] (val h * val h) = E at e g
  push_cast at g
  have h0 := abs_nonneg (val h)
  have k1 : |val h * (val h * val h) * (q - E / 2 ^ 100)| ≤ |val h| * (0.0015 * ((2 * 0.334 + 0.005) / 2 ^ 53)) := by
    rw [abs_mul, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h0
    exact mul_le_mul (by rw [abs_of_nonneg (mul_self_nonneg _)]; exact hs) e (abs_nonneg _) (by norm_num)
  rw [show val h * (val h * val h) * q - (Real.arctan (val h) - val h) =
    val h * (val h * val h) * (q - E / 2 ^ 100) +
      (val h * ((1267650600228229401496703205376 + val h * val h * E) / 2 ^ 100) - 1 * Real.arctan (val h)) by
    ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [k1, g, h0]

/-! ## The constants -/

/-- The constant `C` of a row of the signs is `n·h` where `C₀ = n·κ·π/2`. -/
theorem oct_const {K : Tab} {κ F H A₀ C₀ : ℝ} {h : ℚ} (ho : octsOK K.O h = true)
    (hh : |(h : ℝ) - κ * (Real.pi / 2)| ≤ 1 / 2 ^ 53 * (κ * (Real.pi / 2))) {a b c t g : Binary64}
    {j : BitVec 32} (hj : j.toNat < 2 ^ 3) (A : RowArg κ F H A₀ C₀ a b c t (at2 K.O j 0) g) :
    ∃ n : ℤ, C₀ = n * (κ * (Real.pi / 2)) ∧ val (at2 K.O j 0) = n * h := by
  obtain ⟨n, hn⟩ := A.nC
  refine ⟨n, hn, ?_⟩
  have hX : 0 < κ * (Real.pi / 2) := mul_pos (by linarith only [A.κ0]) (by positivity)
  have hm : ∃ m : ℤ, |m| ≤ 2 ∧ val (at2 K.O j 0) = m * h := by
    simp only [octsOK, List.all_eq_true, Bool.and_eq_true] at ho
    obtain ⟨d0, -⟩ := ho j.toNat (List.mem_range.2 hj)
    obtain ⟨-, v0⟩ := of_decodes d0
    rw [(at2_eq K.O (i := j) (by omega)).1]
    change val (f64w (K.O.getD (2 * j.toNat) 0).toNat) = _ at v0
    rw [v0]
    split_ifs
    · exact ⟨-1, by norm_num, by push_cast; ring⟩
    · exact ⟨-2, by norm_num, by push_cast; ring⟩
    · exact ⟨0, by norm_num, by push_cast; ring⟩
    · exact ⟨1, by norm_num, by push_cast; ring⟩
    · exact ⟨2, by norm_num, by push_cast; ring⟩
    · exact ⟨0, by norm_num, by push_cast; ring⟩
  obtain ⟨m, hm2, hm⟩ := hm
  rw [hm]
  have hC := A.eC
  rw [hm, hn] at hC
  generalize κ * (Real.pi / 2) = X at *
  have hm2' : |(m : ℝ)| ≤ 2 := by rw [← Int.cast_abs]; exact_mod_cast hm2
  have e : m * (h : ℝ) - n * X = ((m - n : ℤ) : ℝ) * X + m * ((h : ℝ) - X) := by push_cast; ring
  have hmn : |((m - n : ℤ) : ℝ)| < 1 := by
    have k1 : |((m - n : ℤ) : ℝ) * X| ≤ |m * (h : ℝ) - n * X| + |m * ((h : ℝ) - X)| := by
      have := abs_sub (m * (h : ℝ) - n * X) (m * ((h : ℝ) - X))
      rwa [show m * (h : ℝ) - n * X - m * ((h : ℝ) - X) = ((m - n : ℤ) : ℝ) * X by push_cast; ring] at this
    have k2 := pm hm2' hh
    have k3 : |(n : ℝ)| ≤ |((m - n : ℤ) : ℝ)| + 2 := by
      have := abs_sub (m : ℝ) ((m - n : ℤ) : ℝ)
      rw [show (m : ℝ) - ((m - n : ℤ) : ℝ) = n by push_cast; ring] at this
      linarith only [this, hm2']
    rw [abs_mul, abs_of_pos hX] at k1
    rw [abs_mul, abs_of_pos hX] at hC
    have k4 := mul_le_mul_of_nonneg_right k3 hX.le
    have k5 : |((m - n : ℤ) : ℝ)| * X ≤ 1 / 2 ^ 50 * X * (|((m - n : ℤ) : ℝ)| + 1) := by
      have := mul_nonneg (abs_nonneg ((m - n : ℤ) : ℝ)) hX.le
      linarith only [k1, k2, k4, hC, hX, this]
    by_contra hc
    push Not at hc
    have k6 := mul_le_mul_of_nonneg_right hc hX.le
    linarith only [k5, k6, hX]
  have h0 : m - n = 0 := by
    have : |m - n| < 1 := by rw [← Int.cast_abs] at hmn; exact_mod_cast hmn
    exact Int.abs_lt_one_iff.1 this
  rw [show m = n by omega]

/-! ## The program -/

/-- **The program** around a faithful kernel `kf` of the rows: `f`, computed by `rest`, or faithful. -/
theorem rowP0_cases {K : Tab} {κ : ℝ} (hK : TabOK K κ) (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64)
    (hT : K.T.length = 2 ^ 10) (hO : K.O.length = 2 ^ 4) {ker : Exp Ctx64 .f64}
    {kf : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64}
    (he : ∀ (a b c t C g : Binary64) (ρ : Env Rest64),
      ker.eval (.cons g (.cons C (.cons t (.cons c (.cons b (.cons a ρ)))))) = kf a b c t C g)
    (hk : ∀ {F H A₀ C₀ : ℝ} {a b c t : Binary64} {j : BitVec 32}, j.toNat < 2 ^ 3 →
      1 / 2 ^ 58 ≤ val a / val b → RowArg κ F H A₀ C₀ a b c t (at2 K.O j 0) (at2 K.O j 1) →
      Fin64 (kf a b c t (at2 K.O j 0) (at2 K.O j 1)) ∧
        |val (kf a b c t (at2 K.O j 0) (at2 K.O j 1)) - F| ≤ ulp F)
    {rest : Exp Flat .f64} {f : Binary64 → Binary64 → Binary64} (hr : ∀ y x, rest.eval (flatEnv y x) = f y x)
    (name : String) (y x : Binary64) :
    (⟨name, flatIR (rowNearIR K ker) rest⟩ : Fn2D).run y x = f y x ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧
        Fin64 ((⟨name, flatIR (rowNearIR K ker) rest⟩ : Fn2D).run y x) ∧
        |val ((⟨name, flatIR (rowNearIR K ker) rest⟩ : Fn2D).run y x) - κ * atan2R (val y) (val x)| ≤
          ulp (κ * atan2R (val y) (val x))) := by
  rcases rowNear_cases hK hz hT hO ker rest y x with h | ⟨fy, fx, y0, x0, H, A₀, C₀, i, j, a, b,
      ρ, hj, hq, A, e⟩
  · exact .inl (h.trans (hr y x))
  · refine .inr ⟨fy, fx, y0, x0, ?_⟩
    rw [show (⟨name, flatIR (rowNearIR K ker) rest⟩ : Fn2D).run y x = _ from e.trans (he _ _ _ _ _ _ ρ)]
    exact hk hj hq A

end Mathri.Atan2.Row
