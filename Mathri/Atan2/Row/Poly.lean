/-
The polynomials of the row kernels, of any degree: `polyG` checks by integers that `Σ a_k·s^k/2^P` is
near `κ·arctan h/h`, `s = h²`, for `s ≤ 2m/2^21` (`polyG_atan`), and `ma_step` bounds one step of its
evaluation in binary64. `PolyP κ p E₀ E₁` is what `Mathri.Atan2.Row.kerP_close` needs of `p`.
-/
module

public import Mathri.Atan2.Row.Ker
public import Mathri.Real.PolyBound
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64 FloatLib.Floats _root_.Real

set_option exponentiation.threshold 2000

/-! ## Against the series -/

open Mathri.Poly in
/-- `2^(21·(n - 1))·Σ a_k·s^k` for `s = m/2^21·(1 + x)`, `n` coefficients. -/
def compG (m : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: l => force (compG m l) fun r => add [a * 2 ^ (21 * l.length)] (mulLin m m r)

open Mathri.Poly in
private theorem compG_spec (m : ℤ) (x : ℝ) : ∀ l : List ℤ,
    ev (compG m l) x * 2 ^ 21 = 2 ^ (21 * l.length) * evS l (m / 2 ^ 21 * (1 + x))
  | [] => by simp [compG, ev, evS]
  | a :: l => by
    have h := compG_spec m x l
    simp only [compG, force_eq, ev_add, ev_mulLin, ev, evS, List.length_cons, mul_add, mul_one, pow_add]
    push_cast
    have e : (m + m * x) * ev (compG m l) x * 2 ^ 21 =
        (m + m * x) * (2 ^ (21 * l.length) * evS l (m / 2 ^ 21 * (1 + x))) := by rw [← h]; ring
    rw [show (m : ℝ) / 2 ^ 21 * (1 + x) = m / 2 ^ 21 + m / 2 ^ 21 * x by ring] at e
    rw [mul_zero, add_zero]
    linear_combination e

private theorem evS_add (s : ℝ) : ∀ p q : List ℤ, evS (Mathri.Poly.add p q) s = evS p s + evS q s
  | [], q => by simp [Mathri.Poly.add, evS]
  | a :: p, [] => by simp [Mathri.Poly.add, evS]
  | a :: p, b :: q => by
    simp only [Mathri.Poly.add, evS, evS_add s p q]
    rw [show Int.add a b = a + b from rfl]; push_cast; ring

private theorem evS_smul (c : ℤ) (s : ℝ) : ∀ p : List ℤ, evS (Mathri.Poly.smul c p) s = c * evS p s
  | [] => by simp [Mathri.Poly.smul, evS]
  | a :: p => by
    have := evS_smul c s p
    unfold Mathri.Poly.smul at this ⊢
    rw [List.map_cons, evS, evS, this]; push_cast; ring

/-- `45045·(Σ a_k·s^k - k·Σ (-s)^i/(2·i + 1))`, eight terms of the series. -/
def diffG (k : ℤ) (a : List ℤ) : List ℤ :=
  Mathri.Poly.add (Mathri.Poly.smul 45045 a)
    [-45045 * k, 15015 * k, -9009 * k, 6435 * k, -5005 * k, 4095 * k, -3465 * k, 3003 * k]

/-- The check: `|Σ a_k·s^k/2^P - κ·arctan h/h| ≤ E/2^90` for `s ≤ 2m/2^21`, `κ` in `[kl, kh]`. -/
def polyG (m P E : ℕ) (kl kh : ℚ) (k : ℤ) (a : List ℤ) : Bool :=
  decide (kl ≤ 1) && decide (0 < kl) && decide (k / 2 ^ P - kl ≤ 1 / 2 ^ 70) &&
  decide (kh - k / 2 ^ P ≤ 1 / 2 ^ 70) && decide (m ≤ 1571) && decide ((diffG k a).length = 8) &&
  Mathri.Poly.supLe (compG m (diffG k a)) (45045 * E * 2 ^ P * 2 ^ (21 * 7) / 2 ^ 90)

private theorem diffG_le {m P E : ℕ} {l : List ℤ} (hl : l.length = 8)
    (hs : Mathri.Poly.supLe (compG m l) (45045 * E * 2 ^ P * 2 ^ (21 * 7) / 2 ^ 90) = true) {s : ℝ}
    (s0 : 0 ≤ s) (s1 : s ≤ 2 * m / 2 ^ 21) : |evS l s| ≤ 45045 * E * 2 ^ P / 2 ^ 90 := by
  have key : ∃ x : ℝ, |x| ≤ 1 ∧ (m : ℝ) / 2 ^ 21 * (1 + x) = s := by
    rcases Nat.eq_zero_or_pos m with h | h
    · refine ⟨0, by simp, ?_⟩
      rw [h] at s1 ⊢; push_cast at s1 ⊢
      linarith only [s0, s1]
    · have hm : (0 : ℝ) < m := by exact_mod_cast h
      refine ⟨s * 2 ^ 21 / m - 1, ?_, by field_simp; ring⟩
      rw [abs_le]
      constructor
      · have : 0 ≤ s * 2 ^ 21 / m := by positivity
        linarith only [this]
      · have : s * 2 ^ 21 / m ≤ 2 := by
          rw [div_le_iff₀ hm]
          have := mul_le_mul_of_nonneg_right s1 (by positivity : (0 : ℝ) ≤ 2 ^ 21)
          linarith only [this]
        linarith only [this]
  obtain ⟨x, hx1, ex⟩ := key
  have h1 := Mathri.Poly.supLe_spec hs hx1
  have h2 := compG_spec m x l
  rw [Int.cast_natCast, ex, hl] at h2
  have h3 : ((45045 * E * 2 ^ P * 2 ^ (21 * 7) / 2 ^ 90 : ℕ) : ℝ) ≤
      45045 * E * 2 ^ P * 2 ^ (21 * 7) / 2 ^ 90 := by
    refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring
  have e : evS l s = Mathri.Poly.ev (compG m l) x / 2 ^ (21 * 7) := by
    rw [eq_div_iff (by positivity)]
    have : (2 : ℝ) ^ (21 * 8) = 2 ^ (21 * 7) * 2 ^ 21 := by rw [← pow_add]
    rw [this] at h2
    exact mul_right_cancel₀ (by positivity : (2 : ℝ) ^ 21 ≠ 0) (by linarith only [h2])
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (21 * 7)), div_le_iff₀ (by positivity)]
  refine (h1.trans h3).trans (le_of_eq ?_); ring

/-- **`h·Σ a_k·h^(2k)/2^P` is near `κ·arctan h`.** -/
theorem polyG_atan {κ : ℝ} {kl kh : ℚ} {m P E : ℕ} {k : ℤ} {a : List ℤ} (h1 : (kl : ℝ) ≤ κ)
    (h2 : κ ≤ kh) (hc : polyG m P E kl kh k a = true) {h : ℝ} (hh : h * h ≤ 2 * m / 2 ^ 21) :
    |h * (evS a (h * h) / 2 ^ P) - κ * arctan h| ≤ (E / 2 ^ 90 + 1 / 2 ^ 60) * |h| := by
  simp only [polyG, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, e1⟩, e2⟩, c3⟩, c4⟩, hs⟩ := hc
  have c1' := (Rat.cast_le (K := ℝ)).2 c1
  have e1' := (Rat.cast_le (K := ℝ)).2 e1
  have e2' := (Rat.cast_le (K := ℝ)).2 e2
  have c2' := (Rat.cast_lt (K := ℝ)).2 c2
  push_cast at c1' c2' e1' e2'
  have hm : (m : ℝ) ≤ 1571 := by exact_mod_cast c3
  have s0 := mul_self_nonneg h
  have hd := diffG_le c4 hs s0 hh
  have hsq : h * h ≤ 0.0015 := hh.trans (by
    have : 2 * (m : ℝ) / 2 ^ 21 ≤ 2 * 1571 / 2 ^ 21 := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith only [hm]
    exact this.trans (by norm_num))
  have hh1 : |h| < 1 := by
    have : |h| * |h| ≤ 0.0015 := by rw [abs_mul_abs_self]; exact hsq
    by_contra hc
    have := mul_le_mul (not_lt.1 hc) (not_lt.1 hc) (by norm_num) (abs_nonneg h)
    linarith only [this, ‹|h| * |h| ≤ 0.0015›]
  have ha := Mathri.Real.atan_series_err (h := h) hh1 8
  have e8 : ∑ i ∈ Finset.range 8, (-1 : ℝ) ^ i * h ^ (2 * i + 1) / (2 * i + 1) =
      h * (1 - h * h / 3 + (h * h) ^ 2 / 5 - (h * h) ^ 3 / 7 + (h * h) ^ 4 / 9 - (h * h) ^ 5 / 11 +
        (h * h) ^ 6 / 13 - (h * h) ^ 7 / 15) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
  rw [e8] at ha
  have h3 : |h| * (h ^ 2) ^ 8 / (1 - h ^ 2) ≤ 1 / 2 ^ 70 * |h| := by
    have p1 : (h ^ 2) ^ 8 ≤ (0.0015 : ℝ) ^ 8 :=
      pow_le_pow_left₀ (sq_nonneg h) (by rw [sq]; exact hsq) 8
    rw [div_le_iff₀ (by rw [sq]; linarith only [hsq])]
    have p2 : (0.0015 : ℝ) ^ 8 ≤ 1 / 2 ^ 71 := by norm_num
    have p3 : (h ^ 2) ^ 8 ≤ 1 / 2 ^ 70 * (1 - h ^ 2) := by
      have : (1 : ℝ) / 2 ^ 71 ≤ 1 / 2 ^ 70 * (1 - h ^ 2) := by rw [sq]; linarith only [hsq]
      exact (p1.trans p2).trans this
    have := mul_le_mul_of_nonneg_left p3 (abs_nonneg h)
    linarith only [this]
  generalize hsd : h * h = s at *
  have s2 : s ≤ 1 := hsq.trans (by norm_num)
  have pw : ∀ n : ℕ, 0 ≤ s ^ n ∧ s ^ n ≤ 1 := fun n => ⟨pow_nonneg s0 n, pow_le_one₀ s0 s2⟩
  set T := 1 - s / 3 + s ^ 2 / 5 - s ^ 3 / 7 + s ^ 4 / 9 - s ^ 5 / 11 + s ^ 6 / 13 - s ^ 7 / 15 with hT
  have T1 : |T| ≤ 3 := by
    rw [hT, abs_le]
    constructor <;> linarith only [s0, s2, (pw 2).1, (pw 2).2, (pw 3).1, (pw 3).2, (pw 4).1, (pw 4).2,
      (pw 5).1, (pw 5).2, (pw 6).1, (pw 6).2, (pw 7).1, (pw 7).2]
  have hq : (0 : ℝ) < 2 ^ P := by positivity
  have e : evS (diffG k a) s = 45045 * 2 ^ P * (evS a s / 2 ^ P - k / 2 ^ P * T) := by
    unfold diffG
    rw [evS_add, evS_smul, hT]; simp only [evS]; push_cast; field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 45045 * 2 ^ P)] at hd
  have h4 : |evS a s / 2 ^ P - k / 2 ^ P * T| ≤ E / 2 ^ 90 := by
    refine le_of_mul_le_mul_left (hd.trans (le_of_eq ?_)) (by positivity : (0 : ℝ) < 45045 * 2 ^ P)
    ring
  have h5 : |((k : ℝ) / 2 ^ P - κ) * T| ≤ 1 / 2 ^ 70 * 3 := by
    rw [abs_mul]
    refine mul_le_mul ?_ T1 (abs_nonneg _) (by positivity)
    rw [abs_le]; constructor <;> linarith only [e1', e2', h1, h2]
  have hκ0 : 0 ≤ κ := by linarith only [h1, c2']
  have hκ2 : κ ≤ 2 := by
    have : (kh : ℝ) ≤ kl + 2 / 2 ^ 70 := by linarith only [e1', e2']
    have h7 : (2 : ℝ) / 2 ^ 70 ≤ 1 := by norm_num
    linarith only [this, h2, c1', h7]
  have e3 : h * (evS a s / 2 ^ P) - κ * arctan h =
      h * ((evS a s / 2 ^ P - k / 2 ^ P * T) + (k / 2 ^ P - κ) * T) - κ * (arctan h - h * T) := by ring
  rw [e3]
  refine (abs_sub _ _).trans ?_
  have b1 : |h * ((evS a s / 2 ^ P - k / 2 ^ P * T) + (k / 2 ^ P - κ) * T)| ≤
      |h| * (E / 2 ^ 90 + 1 / 2 ^ 70 * 3) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h4 h5)) (abs_nonneg _)
  have b2 : |κ * (arctan h - h * T)| ≤ 2 * (1 / 2 ^ 70 * |h|) := by
    rw [abs_mul, abs_of_nonneg hκ0]
    exact mul_le_mul hκ2 (ha.trans h3) (abs_nonneg _) (by norm_num)
  have h6 : (5 : ℝ) / 2 ^ 70 * |h| ≤ 1 / 2 ^ 60 * |h| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  linarith only [b1, b2, h6]

/-! ## The evaluation -/

/-- One step `s·p + q` of a polynomial (`Mathri.Atan2.Row.ma`), from the errors of its parts. -/
theorem ma_step (fm : Bool) {s p q : Binary64} {σ P Q es ep eq S Pm Qm e M : ℝ} (fs : Fin64 s)
    (fp : Fin64 p) (fq : Fin64 q) (hs : |val s| ≤ S) (es' : |val s - σ| ≤ es) (hp : |val p| ≤ Pm)
    (ep' : |val p - P| ≤ ep) (hq : |val q| ≤ Qm) (eq' : |val q - Q| ≤ eq) (hb : S * Pm + Qm ≤ 2 ^ 60)
    (he : 1 / 2 ^ 53 * (S * Pm + Qm) + 1.001 / 2 ^ 53 * (S * Pm) + 1 / 2 ^ 200 + S * ep +
      es * (Pm + ep) + eq ≤ e)
    (hM : S * Pm + Qm + (1 / 2 ^ 53 * (S * Pm + Qm) + 1.001 / 2 ^ 53 * (S * Pm) + 1 / 2 ^ 200) ≤ M) :
    Fin64 (ma fm s p q) ∧ |val (ma fm s p q)| ≤ M ∧ |val (ma fm s p q) - (σ * P + Q)| ≤ e := by
  obtain ⟨f, r, -⟩ := rn_ma fm fs fp fq hs hp hq (hb.trans (by norm_num))
  have hη : (1 : ℝ) / 2 ^ 1060 ≤ 1 / 2 ^ 200 := by norm_num
  have hS := (abs_nonneg _).trans hs
  have hsp : |val s * val p| ≤ S * Pm := by
    rw [abs_mul]; exact mul_le_mul hs hp (abs_nonneg _) hS
  have hpq : |val s * val p + val q| ≤ S * Pm + Qm := (abs_add_le _ _).trans (add_le_add hsp hq)
  have r1 := mul_le_of_le_one_left (by positivity : 0 ≤ 1.001 / 2 ^ 53 * |val s * val p|) (nof_01 fm).2
  refine ⟨f, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (ma fm s p q)) (val s * val p + val q)
    linarith only [this, r, r1, hη, hsp, hpq, hM]
  · have e1 : val (ma fm s p q) - (σ * P + Q) =
        (val (ma fm s p q) - (val s * val p + val q)) + val s * (val p - P) +
          ((val s - σ) * P + (val q - Q)) := by ring
    have hP : |P| ≤ Pm + ep := by
      have := abs_sub_abs_le_abs_sub P (val p); rw [abs_sub_comm] at this
      linarith only [this, hp, ep']
    have a1 : |val s * (val p - P)| ≤ S * ep := by
      rw [abs_mul]; exact mul_le_mul hs ep' (abs_nonneg _) hS
    have a2 : |(val s - σ) * P| ≤ es * (Pm + ep) := by
      rw [abs_mul]; exact mul_le_mul es' hP (abs_nonneg _) ((abs_nonneg _).trans es')
    rw [e1]
    refine (abs_add_three _ _ _).trans ?_
    have a3 := abs_add_le ((val s - σ) * P) (val q - Q)
    linarith only [a1, a2, a3, r, r1, hη, hsp, hpq, he, eq']

/-- `h·h`, for the `h` of the kernels. -/
theorem sq_step {h : Binary64} (fh : Fin64 h) (hh : |val h| ≤ 0.0387 + 1 / 2 ^ 40) :
    Fin64 (h * h) ∧ |val (h * h)| ≤ 0.0015 ∧ |val (h * h) - val h * val h| ≤ 0.0016 / 2 ^ 53 := by
  obtain ⟨f, r, -⟩ := rn_mul fh fh hh hh (by norm_num)
  rw [u_val] at r
  have hη : η ≤ 1 / 2 ^ 200 := by
    unfold η
    rw [one_div, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h1 : |val h * val h| ≤ 0.001498 := by
    rw [abs_mul]; exact (mul_le_mul hh hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have t : (1 : ℝ) / 2 ^ 200 ≤ 0.000001 / 2 ^ 53 := by norm_num
  have t2 : (0.0016 : ℝ) / 2 ^ 53 ≤ 0.000001 := by norm_num
  have h2 : |val (h * h) - val h * val h| ≤ 0.0016 / 2 ^ 53 := by linarith only [r, hη, h1, t]
  have := abs_sub_abs_le_abs_sub (val (h * h)) (val h * val h)
  exact ⟨f, by linarith only [this, h1, h2, t2], h2⟩

/-- `s·s`. -/
theorem sq2_step {s : Binary64} {σ : ℝ} (fs : Fin64 s) (hs : |val s| ≤ 0.0015)
    (es : |val s - σ| ≤ 0.0016 / 2 ^ 53) :
    Fin64 (s * s) ∧ |val (s * s)| ≤ 0.0000023 ∧ |val (s * s) - σ * σ| ≤ 0.00001 / 2 ^ 53 := by
  obtain ⟨f, r, -⟩ := rn_mul fs fs hs hs (by norm_num)
  rw [u_val] at r
  have hη : η ≤ 1 / 2 ^ 200 := by
    unfold η
    rw [one_div, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h1 : |val s * val s| ≤ 0.00000225 := by
    rw [abs_mul]; exact (mul_le_mul hs hs (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have t : (1 : ℝ) / 2 ^ 200 ≤ 0.000001 / 2 ^ 53 := by norm_num
  have t2 : (0.00001 : ℝ) / 2 ^ 53 ≤ 0.00000001 := by norm_num
  have h3 : |σ| ≤ 0.00151 := by
    have := abs_sub_abs_le_abs_sub σ (val s); rw [abs_sub_comm] at this
    have t3 : (0.0016 : ℝ) / 2 ^ 53 ≤ 0.00001 := by norm_num
    linarith only [this, hs, es, t3]
  have e : val s * val s - σ * σ = (val s - σ) * (val s + σ) := by ring
  have h4 : |val s * val s - σ * σ| ≤ 0.0016 / 2 ^ 53 * 0.00301 := by
    rw [e, abs_mul]
    refine mul_le_mul es ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
    linarith only [hs, h3]
  have a := abs_sub_abs_le_abs_sub (val (s * s)) (val s * val s)
  have b := abs_sub_le (val (s * s)) (val s * val s) (σ * σ)
  refine ⟨f, by linarith only [a, r, h1, hη, t, t2], by linarith only [b, r, h1, h4, hη, t]⟩

/-- What a kernel needs of the polynomial `p`, a function of `h`: `h·p(h)` is within `E₀`
(`|h| ≤ 1/32 + 2^-50`) and `E₁` of `κ·arctan h`, relatively to `κ·|h|`. -/
def PolyP (κ : ℝ) (p : Binary64 → Binary64) (E₀ E₁ : ℝ) : Prop :=
  ∀ h : Binary64, Fin64 h → |val h| ≤ 0.0387 + 1 / 2 ^ 40 → Fin64 (p h) ∧ |val (p h)| ≤ 2 ∧
    (|val h| ≤ 1 / 32 + 1 / 2 ^ 50 → |val h * val (p h) - κ * arctan (val h)| ≤ E₀ * (κ * |val h|)) ∧
    |val h * val (p h) - κ * arctan (val h)| ≤ E₁ * (κ * |val h|)

/-- A polynomial near `Σ a_k·s^k/2^P` within `r`, with the checks of the two ranges. -/
theorem polyP_of {κ : ℝ} {p : Binary64 → Binary64} {kl kh : ℚ} {P m₀ e₀ e₁ : ℕ} {k : ℤ} {a : List ℤ}
    {r E₀ E₁ : ℝ} (h1 : (kl : ℝ) ≤ κ) (h2 : κ ≤ kh)
    (c0 : polyG m₀ P e₀ kl kh k a = true) (c1 : polyG 1571 P e₁ kl kh k a = true)
    (hm : 1025 ≤ m₀) (hr : ∀ h : Binary64, Fin64 h → |val h| ≤ 0.0387 + 1 / 2 ^ 40 →
      Fin64 (p h) ∧ |val (p h)| ≤ 2 ∧ |val (p h) - evS a (val h * val h) / 2 ^ P| ≤ r)
    (hE0 : 0 ≤ E₀) (hE1 : 0 ≤ E₁) (hE0' : r + (e₀ / 2 ^ 90 + 1 / 2 ^ 60) ≤ E₀ * kl)
    (hE1' : r + (e₁ / 2 ^ 90 + 1 / 2 ^ 60) ≤ E₁ * kl) : PolyP κ p E₀ E₁ := by
  intro h fh hh
  obtain ⟨f, b, e⟩ := hr h fh hh
  have key : ∀ {m e' : ℕ} {E' : ℝ}, polyG m P e' kl kh k a = true → 0 ≤ E' →
      r + (e' / 2 ^ 90 + 1 / 2 ^ 60) ≤ E' * kl → val h * val h ≤ 2 * m / 2 ^ 21 →
      |val h * val (p h) - κ * arctan (val h)| ≤ E' * (κ * |val h|) := by
    intro m e' E' c hE hE' hs
    have g := polyG_atan h1 h2 c hs
    have s1 : |val h * (val (p h) - evS a (val h * val h) / 2 ^ P)| ≤ r * |val h| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right e (abs_nonneg _)
    have e1 : val h * val (p h) - κ * arctan (val h) =
        val h * (val (p h) - evS a (val h * val h) / 2 ^ P) +
          (val h * (evS a (val h * val h) / 2 ^ P) - κ * arctan (val h)) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have s2 := mul_le_mul_of_nonneg_right (hE'.trans (mul_le_mul_of_nonneg_left h1 hE)) (abs_nonneg (val h))
    linarith only [s1, g, s2]
  refine ⟨f, b, fun h0 => key c0 hE0 hE0' ?_, key c1 hE1 hE1' ?_⟩
  · rw [← abs_mul_abs_self]
    have hm' : (1025 : ℝ) ≤ m₀ := by exact_mod_cast hm
    refine (mul_le_mul h0 h0 (abs_nonneg _) (by norm_num)).trans ?_
    have : 2 * 1025 / 2 ^ 21 ≤ 2 * (m₀ : ℝ) / 2 ^ 21 := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith only [hm']
    exact le_trans (by norm_num) this
  · rw [← abs_mul_abs_self]
    exact (mul_le_mul hh hh (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- **The kernel with a polynomial of `h`.** -/
theorem RowArg.close {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg κ F H A₀ C₀ a b c t C g)
    {p : Binary64 → Binary64} {E₀ E₁ B : ℝ} (hp : PolyP κ p E₀ E₁) (h00 : 0 ≤ E₀) (h01 : E₀ ≤ 1 / 8)
    (h10 : 0 ≤ E₁) (h11 : E₁ ≤ 1 / 8) (fm : Bool)
    (hB0 : 1.002 * E₀ + (2.1 + 1.2 * nof fm) / 2 ^ 53 ≤ B)
    (hB1 : 0.137 * E₁ + (6.8 + 5.5 * nof fm) / 2 ^ 53 ≤ B) :
    Fin64 (kerP (quotF a b c fm) (p (quotF a b c fm)) t C g fm) ∧
      |val (kerP (quotF a b c fm) (p (quotF a b c fm)) t C g fm) - F| ≤ B * |F| := by
  obtain ⟨fh, q1, -⟩ := A.quot fm
  have hh : |val (quotF a b c fm)| ≤ 0.0387 + 1 / 2 ^ 40 := by
    obtain ⟨n0, n1⟩ := nof_01 fm
    have := abs_sub_abs_le_abs_sub (val (quotF a b c fm)) H
    have h2 : (5.2 : ℝ) / 2 ^ 53 * 0.0387 + 1.1 / 2 ^ 53 + 1 / 2 ^ 450 ≤ 1 / 2 ^ 40 := by norm_num
    have h3 := mul_le_of_le_one_left (abs_nonneg H) n1
    have h4 := (mul_le_of_le_one_left A.c0 n1).trans A.c1
    linarith only [this, q1, A.H0, h2, h3, h4]
  obtain ⟨f, b, r0, r1⟩ := hp _ fh hh
  exact kerP_close fm A f h00 h01 h10 h11 b r0 r1 hB0 hB1

end Mathri.Atan2.Row
