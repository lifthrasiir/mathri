/-
Relative errors for the binary32 `tgamma` kernel: their composition through products and
quotients (`rel_mul`, `rel_div`), a rounding of a value bounded away from zero (`rel_round`), a
node of `Chain` as a relative error (`onode_rel`), and the last two operations of the general path,
`(p·N)/D`, from the relative errors of `p`, `N` and `D` (`assemble`).
-/
module

public import Mathri.Tgamma.F32.Chain
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Tgamma

set_option exponentiation.threshold 2000

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

theorem rel_mul {a a' b b' α β : ℝ} (hα : 0 ≤ α) (ha : |a' - a| ≤ α * |a|)
    (hb : |b' - b| ≤ β * |b|) : |a' * b' - a * b| ≤ ((1 + α) * (1 + β) - 1) * |a * b| := by
  have e : a' * b' - a * b = (a' - a) * b' + a * (b' - b) := by ring
  have hb' : |b'| ≤ (1 + β) * |b| := by
    have := abs_sub_abs_le_abs_sub b' b; linarith only [hb, this]
  rw [e, abs_mul a b]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |a' - a| * |b'| ≤ α * |a| * ((1 + β) * |b|) :=
    mul_le_mul ha hb' (abs_nonneg _) (by positivity)
  have h2 : |a| * |b' - b| ≤ |a| * (β * |b|) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have e2 : ((1 + α) * (1 + β) - 1) * (|a| * |b|) = α * |a| * ((1 + β) * |b|) + |a| * (β * |b|) := by
    ring
  linarith only [h1, h2]

theorem rel_div {a a' b b' α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hβ1 : β < 1) (hb0 : b ≠ 0)
    (ha : |a' - a| ≤ α * |a|) (hb : |b' - b| ≤ β * |b|) :
    |a' / b' - a / b| ≤ ((1 + α) / (1 - β) - 1) * |a / b| := by
  have hbpos : 0 < |b| := abs_pos.2 hb0
  have hb' : (1 - β) * |b| ≤ |b'| := by
    have := abs_sub_abs_le_abs_sub b b'; rw [abs_sub_comm] at this; linarith only [hb, this]
  have h1β : 0 < 1 - β := by linarith only [hβ1]
  have hb'pos : 0 < |b'| := lt_of_lt_of_le (by positivity) hb'
  have hb'0 : b' ≠ 0 := abs_pos.1 hb'pos
  have e : a' / b' - a / b = ((a' - a) * b - a * (b' - b)) / (b' * b) := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_div]
  have hn : |(a' - a) * b - a * (b' - b)| ≤ (α + β) * |a| * |b| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_right ha (abs_nonneg b)
    have h2 := mul_le_mul_of_nonneg_left hb (abs_nonneg a)
    have e : (α + β) * |a| * |b| = α * |a| * |b| + |a| * (β * |b|) := by ring
    linarith only [h1, h2, e]
  have hd : (1 - β) * |b| * |b| ≤ |b'| * |b| := mul_le_mul_of_nonneg_right hb' (abs_nonneg _)
  have e2 : ((1 + α) / (1 - β) - 1) * (|a| / |b|) = (α + β) * |a| * |b| / ((1 - β) * |b| * |b|) := by
    field_simp; ring
  rw [e2]
  calc |(a' - a) * b - a * (b' - b)| / (|b'| * |b|) ≤ (α + β) * |a| * |b| / (|b'| * |b|) :=
        div_le_div_of_nonneg_right hn (by positivity)
    _ ≤ (α + β) * |a| * |b| / ((1 - β) * |b| * |b|) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hd

theorem rel_trans {a b c α β : ℝ} (hβ : 0 ≤ β) (hb : |b - a| ≤ α * |a|)
    (hc : |c - b| ≤ β * |b|) : |c - a| ≤ ((1 + α) * (1 + β) - 1) * |a| := by
  have hb' : |b| ≤ (1 + α) * |a| := by
    have := abs_sub_abs_le_abs_sub b a; linarith only [hb, this]
  have h1 : |c - a| ≤ |c - b| + |b - a| := abs_sub_le _ _ _
  have h2 : β * |b| ≤ β * ((1 + α) * |a|) := mul_le_mul_of_nonneg_left hb' hβ
  have e : ((1 + α) * (1 + β) - 1) * |a| = β * ((1 + α) * |a|) + α * |a| := by ring
  linarith only [hb, hc, h1, h2]

/-- A rounding as a relative error, for a value at least `L`. -/
theorem rel_round {r v L : ℝ} (hL : 0 < L) (hv : L ≤ |v|) (h : |r - v| ≤ 2 * u * |v| + 2 * η) :
    |r - v| ≤ (2 * u + 2 * η / L) * |v| := by
  have hη : 0 ≤ η := by unfold η; positivity
  have : 2 * η ≤ 2 * η / L * |v| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]; exact mul_le_mul_of_nonneg_left hv (by positivity)
  calc |r - v| ≤ 2 * u * |v| + 2 * η := h
    _ ≤ 2 * u * |v| + 2 * η / L * |v| := add_le_add_right this _
    _ = (2 * u + 2 * η / L) * |v| := by ring

/-- A node as a relative error, for a product at least `L`. -/
theorem onode_rel {n : ℕ} {c : Binary64} {r L : ℝ} (hL : 0 < L) (hr : L ≤ |r|) (h : ONode n c r) :
    Fin64 c ∧ |val c - r| ≤ (relE n + absE n / L) * |r| := by
  rcases h with ⟨-, f, v, rfl⟩ | ⟨-, f, e, -⟩
  · refine ⟨f, ?_⟩
    rw [v, sub_self, abs_zero]
    have := relE_nonneg n
    have : 0 ≤ absE n / L := by unfold absE; positivity
    positivity
  · refine ⟨f, e.trans ?_⟩
    have h1 : absE n ≤ absE n / L * |r| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL]
      exact mul_le_mul_of_nonneg_left hr (by unfold absE; positivity)
    have h2 : (relE n + absE n / L) * |r| = relE n * |r| + absE n / L * |r| := by ring
    linarith only [h1, h2]

private theorem pow1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) := by norm_cast

private theorem sc_mul {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1 / 100) (hb : 0 ≤ b ∧ b ≤ 1 / 100) :
    0 ≤ (1 + a) * (1 + b) - 1 ∧ (1 + a) * (1 + b) - 1 ≤ 1 / 40 := by
  have e : (1 + a) * (1 + b) - 1 = a + b + a * b := by ring
  have h0 := mul_nonneg ha.1 hb.1
  have h1 : a * b ≤ 1 / 100 * (1 / 100) := mul_le_mul ha.2 hb.2 hb.1 (by norm_num)
  rw [e]; constructor <;> linarith only [ha.1, hb.1, ha.2, hb.2, h0, h1]

private theorem sc_mul2 {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1 / 40) (hb : 0 ≤ b ∧ b ≤ 1 / 100) :
    0 ≤ (1 + a) * (1 + b) - 1 ∧ (1 + a) * (1 + b) - 1 ≤ 1 / 20 := by
  have e : (1 + a) * (1 + b) - 1 = a + b + a * b := by ring
  have h0 := mul_nonneg ha.1 hb.1
  have h1 : a * b ≤ 1 / 40 * (1 / 100) := mul_le_mul ha.2 hb.2 hb.1 (by norm_num)
  rw [e]; constructor <;> linarith only [ha.1, hb.1, ha.2, hb.2, h0, h1]

private theorem sc_div {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1 / 20) (hb : 0 ≤ b ∧ b ≤ 1 / 100) :
    0 ≤ (1 + a) / (1 - b) - 1 ∧ (1 + a) / (1 - b) - 1 ≤ 1 / 10 := by
  have h1 : 0 < 1 - b := by linarith only [hb]
  rw [div_sub_one h1.ne']
  constructor
  · exact div_nonneg (by linarith only [ha, hb]) h1.le
  · rw [div_le_iff₀ h1]
    have : 1 / 10 * (1 - b) = 1 / 10 - b / 10 := by ring
    linarith only [ha.2, hb.1, hb.2, this]

/-- **The last two operations** `(p·N)/D` of the general path. -/
theorem assemble (m : Mode) {p Nc Dc : Binary64} {G N D εp ρN ρD : ℝ}
    (hp : Fin64 p) (hpe : |val p - G| ≤ εp * |G|) (hG : 1 ≤ G) (hG4 : G ≤ 4)
    (hεp : 0 ≤ εp ∧ εp ≤ 1 / 100)
    (hN : Fin64 Nc) (hNe : |val Nc - N| ≤ ρN * |N|) (hN1 : 1 ≤ |N|) (hN2 : |N| ≤ 2 ^ 200)
    (hρN : 0 ≤ ρN ∧ ρN ≤ 1 / 100)
    (hD : Fin64 Dc) (hDe : |val Dc - D| ≤ ρD * |D|) (hD1 : 1 / 2 ^ 90 ≤ |D|) (hD2 : |D| ≤ 2 ^ 300)
    (hρD : 0 ≤ ρD ∧ ρD ≤ 1 / 100) :
    Fin64 (div64M m (mul64M m p Nc) Dc) ∧
      |val (div64M m (mul64M m p Nc) Dc) - G * N / D| ≤
        ((1 + εp) * (1 + ρN) * (1 + (2 * u + 2 * η * 4)) / (1 - ρD) *
          (1 + (2 * u + 2 * η * 2 ^ 400)) - 1) * |G * N / D| := by
  have hu : 0 ≤ 2 * u ∧ 2 * u ≤ 1 / 2 ^ 52 := by unfold u; norm_num
  have hη : 0 ≤ η ∧ η ≤ 1 / 2 ^ 1075 := by unfold η; norm_num
  have hd1 : 0 ≤ 2 * u + 2 * η * 4 ∧ 2 * u + 2 * η * 4 ≤ 1 / 100 := by
    constructor <;> linarith only [hu.1, hu.2, hη.1, hη.2]
  have hd2 : 0 ≤ 2 * u + 2 * η * 2 ^ 400 ∧ 2 * u + 2 * η * 2 ^ 400 ≤ 1 / 100 := by
    have : η * 2 ^ 400 ≤ 1 / 2 ^ 1075 * 2 ^ 400 := mul_le_mul_of_nonneg_right hη.2 (by norm_num)
    have : (0 : ℝ) ≤ η * 2 ^ 400 := mul_nonneg hη.1 (by norm_num)
    have e1 : 2 * η * 2 ^ 400 = 2 * (η * 2 ^ 400) := by ring
    have e2 : (1 : ℝ) / 2 ^ 1075 * 2 ^ 400 ≤ 1 / 1000 := by norm_num
    rw [e1]; constructor <;> linarith only [hu.1, hu.2, this, e2, ‹η * 2 ^ 400 ≤ 1 / 2 ^ 1075 * 2 ^ 400›]
  obtain ⟨hα1n, hα1u⟩ := sc_mul hεp hρN
  obtain ⟨hβn, hβu⟩ := sc_mul2 ⟨hα1n, hα1u⟩ hd1
  obtain ⟨hα2n, hα2u⟩ := sc_div ⟨hβn, hβu⟩ hρD
  -- the product
  have hGa : |G| = G := abs_of_pos (by linarith only [hG])
  have hpN := rel_mul hεp.1 hpe hNe
  have hpa : |val p| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub (val p) G
    have h1 : εp * |G| ≤ 1 := by
      rw [hGa]
      have := mul_le_mul hεp.2 hG4 (by linarith only [hG]) (by norm_num)
      linarith only [this]
    linarith only [hpe, h1, this, hGa, hG4]
  have hNa : |val Nc| ≤ 2 * 2 ^ 200 := by
    have := abs_sub_abs_le_abs_sub (val Nc) N
    have h1 : ρN * |N| ≤ 1 / 100 * |N| := mul_le_mul_of_nonneg_right hρN.2 (abs_nonneg N)
    linarith only [hNe, h1, this, hN2, abs_nonneg N]
  have hpNa : |val p * val Nc| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul, pow1023]
    calc |val p| * |val Nc| ≤ 5 * (2 * 2 ^ 200) := mul_le_mul hpa hNa (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ 1023 := by norm_num
  obtain ⟨hmf, hme⟩ := mulM_err m hp hN hpNa
  have hGN : 1 ≤ |G * N| := by
    rw [abs_mul, hGa]
    have := mul_le_mul hG hN1 (by norm_num) (by linarith only [hG])
    linarith only [this]
  have hpNlo : 1 / 4 ≤ |val p * val Nc| := by
    have h0 := abs_sub_abs_le_abs_sub (G * N) (val p * val Nc)
    rw [abs_sub_comm] at h0
    have : ((1 + εp) * (1 + ρN) - 1) * |G * N| ≤ 1 / 40 * |G * N| :=
      mul_le_mul_of_nonneg_right hα1u (abs_nonneg _)
    linarith only [hpN, hGN, h0, this]
  have hm := rel_round (by norm_num) hpNlo hme
  rw [show 2 * η / (1 / 4) = 2 * η * 4 by ring] at hm
  have hα1 := rel_trans hd1.1 hpN hm
  -- the quotient
  have hD0 : D ≠ 0 := by intro h; rw [h, abs_zero] at hD1; norm_num at hD1
  have hqD := rel_div hβn hρD.1 (by linarith only [hρD]) hD0 hα1 hDe
  have hGND : 1 / 2 ^ 300 ≤ |G * N / D| := by
    rw [abs_div, le_div_iff₀ (abs_pos.2 hD0)]
    calc 1 / 2 ^ 300 * |D| ≤ 1 / 2 ^ 300 * 2 ^ 300 := mul_le_mul_of_nonneg_left hD2 (by norm_num)
      _ = 1 := by norm_num
      _ ≤ |G * N| := hGN
  have hDc : (1 - ρD) * |D| ≤ |val Dc| := by
    have := abs_sub_abs_le_abs_sub D (val Dc); rw [abs_sub_comm] at this; linarith only [hDe, this]
  have hDc0 : val Dc ≠ 0 := by
    intro h; rw [h, abs_zero] at hDc
    have : 0 < (1 - ρD) * |D| := mul_pos (by linarith) (abs_pos.2 hD0)
    linarith
  have hb2 : ((1 + ((1 + ((1 + εp) * (1 + ρN) - 1)) * (1 + (2 * u + 2 * η * 4)) - 1)) / (1 - ρD) - 1) *
      |G * N / D| ≤ 1 / 10 * |G * N / D| := mul_le_mul_of_nonneg_right hα2u (abs_nonneg _)
  have hqDlo : 1 / 2 ^ 400 ≤ |val (mul64M m p Nc) / val Dc| := by
    have h0 := abs_sub_abs_le_abs_sub (G * N / D) (val (mul64M m p Nc) / val Dc)
    rw [abs_sub_comm] at h0
    have : (1 : ℝ) / 2 ^ 400 ≤ 9 / 10 * (1 / 2 ^ 300) := by norm_num
    linarith
  have hqDhi : |val (mul64M m p Nc) / val Dc| ≤ 2 ^ (1023 : ℤ) := by
    have hGNhi : |G * N / D| ≤ 2 ^ 300 := by
      rw [abs_div, div_le_iff₀ (abs_pos.2 hD0), abs_mul, hGa]
      calc G * |N| ≤ 4 * 2 ^ 200 := mul_le_mul hG4 hN2 (abs_nonneg _) (by norm_num)
        _ ≤ 2 ^ 300 * (1 / 2 ^ 90) := by norm_num
        _ ≤ 2 ^ 300 * |D| := mul_le_mul_of_nonneg_left hD1 (by norm_num)
    have := abs_sub_abs_le_abs_sub (val (mul64M m p Nc) / val Dc) (G * N / D)
    rw [pow1023]
    have : (2 : ℝ) ^ 300 * 2 ≤ 2 ^ 1023 := by norm_num
    linarith
  obtain ⟨hyf, hye⟩ := divM_err m hmf hD hDc0 hqDhi
  have hy := rel_round (by norm_num) hqDlo hye
  rw [show 2 * η / (1 / 2 ^ 400) = 2 * η * 2 ^ 400 by ring] at hy
  refine ⟨hyf, ?_⟩
  have := rel_trans hd2.1 hqD hy
  have e : 1 + ((1 + ((1 + ((1 + εp) * (1 + ρN) - 1)) * (1 + (2 * u + 2 * η * 4)) - 1)) /
      (1 - ρD) - 1) = (1 + εp) * (1 + ρN) * (1 + (2 * u + 2 * η * 4)) / (1 - ρD) := by ring
  rw [e] at this
  exact this

/-! ## The totals -/

/-- The total relative error of the general path. -/
noncomputable def etot (εp ρN ρD : ℝ) : ℝ :=
  (1 + εp) * (1 + ρN) * (1 + (2 * u + 2 * η * 4)) / (1 - ρD) * (1 + (2 * u + 2 * η * 2 ^ 400)) - 1

theorem etot_mono {εp ρN ρD a b : ℝ} (hε : 0 ≤ εp) (hN : 0 ≤ ρN) (hNa : ρN ≤ a) (hD : ρD ≤ b)
    (hb : b < 1) : etot εp ρN ρD ≤ etot εp a b := by
  unfold etot
  have hu : 0 ≤ 2 * u + 2 * η * 4 := by unfold u η; positivity
  have hu' : 0 ≤ 2 * u + 2 * η * 2 ^ 400 := by unfold u η; positivity
  have h1 : (1 + εp) * (1 + ρN) * (1 + (2 * u + 2 * η * 4)) ≤ (1 + εp) * (1 + a) * (1 + (2 * u + 2 * η * 4)) := by
    gcongr
  have h2 : 0 < 1 - b := by linarith only [hb]
  have h3 : 1 - b ≤ 1 - ρD := by linarith only [hD]
  have h4 : (1 + εp) * (1 + ρN) * (1 + (2 * u + 2 * η * 4)) / (1 - ρD) ≤
      (1 + εp) * (1 + a) * (1 + (2 * u + 2 * η * 4)) / (1 - b) :=
    div_le_div₀ (by have : 0 ≤ a := hN.trans hNa; positivity) h1 h2 h3
  have := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ 1 + (2 * u + 2 * η * 2 ^ 400) by linarith only [hu'])
  linarith only [this]

theorem relE_mono {n n' : ℕ} (h : n ≤ n') : relE n ≤ relE n' := by
  unfold relE
  have : (1 + 2 * u) ^ (n - 1) ≤ (1 + 2 * u) ^ (n' - 1) :=
    pow_le_pow_right₀ (by unfold u; norm_num) (by omega)
  linarith only [this]

theorem absE_mono {n n' : ℕ} (h : n ≤ n') : absE n ≤ absE n' := by
  unfold absE
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by unfold η; positivity)

/-- The short path: at most `3` and `5` factors. -/
theorem etot_short : etot (11 / 2 ^ 53) (relE 3 + absE 3 / 1) (relE 5 + absE 5 / (1 / 2 ^ 90)) ≤
    1 / 2 ^ 48 := by
  unfold etot relE absE u η; norm_num

/-- The long path above `x = 6.5`: at most `32` factors in the numerator, none in the denominator. -/
theorem etot_longN : etot (11 / 2 ^ 53) (relE 32 + absE 32 / 1) (relE 0 + absE 0 / (1 / 2 ^ 90)) ≤
    1 / 2 ^ 46 := by
  unfold etot relE absE u η; norm_num

/-- The long path below `x = -2.5`: at most `45` factors in the denominator, none in the
numerator. -/
theorem etot_longD : etot (11 / 2 ^ 53) (relE 0 + absE 0 / 1) (relE 45 + absE 45 / (1 / 2 ^ 90)) ≤
    1 / 2 ^ 46 := by
  unfold etot relE absE u η; norm_num

end Mathri.Tgamma
