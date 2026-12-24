/-
What the checks of the polynomials of `Mathri.Atan.ArcRow.Check` mean (`approx1_spec`,
`approx2_spec`): the polynomial `p` of a row against `κ·arcsin a`.
-/
module

public import Mathri.Atan.F32.CR.ArcRow.Check

@[expose] public section

namespace Mathri.Atan.ArcRow

open Mathri.IR Mathri.Poly Mathri.F64 _root_.Real
open Mathri.Atan.Row (coefP coefOK coefP_val)

set_option exponentiation.threshold 2000

/-- The exact polynomial of a row. -/
noncomputable def polyR (ws : List ℕ) (a : ℝ) : ℝ :=
  let c := fun k => val (SL.word (ws.getD k 0))
  c 0 + a * (c 1 + a * (c 2 + a * (c 3 + a * (c 4 + a * c 5))))

theorem ev_polyP {ws : List ℕ} (hc : ∀ k < 6, coefOK 0 (ws.getD k 0) = true) (C H : ℤ) (x : ℝ) :
    ev (polyP C H ws) x = 2 ^ 311 * polyR ws ((C + H * x) / 2048) := by
  have q : ∀ k < 6, ((coefP 1 0 (ws.getD k 0) : ℤ) : ℝ) = val (SL.word (ws.getD k 0)) * 2 ^ 256 :=
    fun k hk => by rw [coefP_val (by norm_num) (hc k hk)]; norm_num
  simp only [polyP, force_eq, ev_add, ev_mulLin, ev, polyR]
  push_cast
  rw [q 0 (by norm_num), q 1 (by norm_num), q 2 (by norm_num), q 3 (by norm_num),
    q 4 (by norm_num), q 5 (by norm_num)]
  have e : (C + H * x : ℝ) = (C + H * x) / 2048 * 2048 := by field_simp
  rw [e]
  generalize (C + H * x : ℝ) / 2048 = a
  rw [show a * 2048 / 2048 = a by field_simp]
  norm_num
  ring

private theorem mul_bound {x k0 κ y A : ℝ} {ek : ℝ} (hκ : |κ * 2 ^ 256 - k0| ≤ ek) (hy : |y| ≤ A)
    (hx : x = (k0 - κ * 2 ^ 256) * y) : |x| ≤ ek * A := by
  rw [hx, abs_mul, abs_sub_comm]
  exact mul_le_mul hκ hy (abs_nonneg _) ((abs_nonneg _).trans hκ)

set_option maxHeartbeats 400000 in
theorem approx1_spec {φ : Fam} {C H : ℤ} {X : Cert} {ws : List ℕ} {E : ℕ}
    (h : approx1 φ C H X ws = some E) (hc : ∀ k < 6, coefOK 0 (ws.getD k 0) = true) {κ : ℝ}
    (hκ : |κ * 2 ^ 256 - φ.k0| ≤ (φ.ek : ℝ)) (h0 : 0 ≤ κ) (h1 : κ ≤ 1) {x : ℝ} (hx : |x| ≤ 1) :
    |(C + H * x) / 2048 * polyR ws ((C + H * x) / 2048) + κ * arcsin ((C + H * x) / 2048)| * 2 ^ 256 ≤
      E + slack1 φ := by
  simp only [approx1, force_eq] at h
  split_ifs at h with hh
  obtain ⟨⟨b1, b2, b3⟩, hV0, hV, hY, hYl, hA⟩ := hh
  obtain rfl := Option.some.inj h
  set V := vser C H nser 0 X.w 0
  set Y := ((X.θ * 2 ^ 146 : ℕ) : ℤ) :: yser H 0 V with hYd
  have hS : (0 : ℝ) < 2048 := by norm_num
  have hk : (0 : ℝ) < 2 ^ 256 := by positivity
  -- the constant coefficient
  obtain ⟨A1, A2⟩ := ArcCell.asin_anchor hA
  push_cast at A1 A2
  have hY0 : |ev Y 0 - 2 ^ 256 * arcsin ((C : ℝ) / 2048)| ≤ 2 ^ 146 := by
    have e : ev Y 0 = X.θ * 2 ^ 146 := by rw [hYd]; simp only [ev, zero_mul, add_zero]; push_cast; ring
    rw [e]
    have t1 := mul_le_mul_of_nonneg_left A1 hk.le
    have t2 := mul_le_mul_of_nonneg_left A2 hk.le
    rw [show (2 : ℝ) ^ 256 * (X.θ / 2 ^ 110) = X.θ * 2 ^ 146 by
      rw [show (2 : ℝ) ^ 256 = 2 ^ 146 * 2 ^ 110 by rw [← pow_add]]; field_simp] at t1
    rw [show (2 : ℝ) ^ 256 * ((X.θ + 1) / 2 ^ 110) = X.θ * 2 ^ 146 + 2 ^ 146 by
      rw [show (2 : ℝ) ^ 256 = 2 ^ 146 * 2 ^ 110 by rw [← pow_add]]; field_simp] at t2
    rw [abs_le]
    constructor <;> linarith only [t1, t2, (by positivity : (0 : ℝ) ≤ 2 ^ 146)]
  -- `V`
  have hVr : ∀ y : ℝ, |y| ≤ 1 →
      |(ev V y / 2 ^ 256) ^ 2 * (1 - ((C + H * y) / 2048) ^ 2) - 1| ≤ 1 / 2 ^ 96 := fun y hy => by
    have r := (ev_le_l1 _ hy).trans (by exact_mod_cast hV : _ ≤ ((2 : ℝ) ^ 416 * (2048 * 2048)))
    simp only [ev_add, ev_mulLin, ev_smul, ev, ev_mul, mul_zero, add_zero] at r
    push_cast at r
    have e : (ev V y / 2 ^ 256) ^ 2 * (1 - ((C + H * y) / 2048) ^ 2) - 1 =
        (2048 * 2048 * (ev V y * ev V y) + (-1 * ((C + H * y) * ((C + H * y) * (ev V y * ev V y))) +
          -(2 ^ 512 * (2048 * 2048)))) / (2 ^ 512 * (2048 * 2048)) := by
      rw [show (2 : ℝ) ^ 512 = 2 ^ 256 * 2 ^ 256 by rw [← pow_add]]; field_simp; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 512 * (2048 * 2048)),
      div_le_iff₀ (by positivity)]
    exact (le_of_eq (congrArg abs (by ring))).trans (r.trans (le_of_eq (by norm_num)))
  have hYr : ∀ y : ℝ, |y| ≤ 1 → |ev (deriv Y) y - H / 2048 * ev V y| ≤ 2 ^ 160 := fun y hy => by
    have r := (ev_le_l1 _ hy).trans (by exact_mod_cast hY : _ ≤ ((2 : ℝ) ^ 160 * 2048))
    simp only [ev_add, ev_smul] at r
    push_cast at r
    have e : ev (deriv Y) y - H / 2048 * ev V y = (2048 * ev (deriv Y) y + -H * ev V y) / 2048 := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos hS, div_le_iff₀ hS]; exact r
  have hYx := ArcCell.asin_close (C := (C : ℝ)) (H := (H : ℝ)) hS (by exact_mod_cast b1) hk.le
    (by exact_mod_cast b2) (by exact_mod_cast b3) (fun y hy => posOK_spec hV0 hy) hVr hk hYr hY0 hx
  have hYa := (ev_le_l1 Y hx).trans (by exact_mod_cast hYl : _ ≤ ((2 : ℝ) ^ 256))
  -- the difference
  have hB := supB_spec (add (smul (2 ^ 256 : ℕ) (mulLin C H (polyP C H ws)))
    (smul (2 ^ 66 * φ.k0 : ℕ) Y)) hx
  rw [ev_add, ev_smul, ev_smul, ev_mulLin, ev_polyP hc] at hB
  push_cast at hB
  set B := supB (add (smul (2 ^ 256 : ℕ) (mulLin C H (polyP C H ws))) (smul (2 ^ 66 * φ.k0 : ℕ) Y))
  have hBE : (B : ℝ) ≤ ((B / 2 ^ 322 + 1 : ℕ) : ℝ) * 2 ^ 322 := by
    have := Nat.lt_div_mul_add (a := B) (b := 2 ^ 322) (by positivity)
    exact_mod_cast (by rw [Nat.add_mul, one_mul]; exact this.le : B ≤ (B / 2 ^ 322 + 1) * 2 ^ 322)
  set a : ℝ := (C + H * x) / 2048 with ha
  have hCa : (C + H * x : ℝ) = a * 2048 := by rw [ha]; field_simp
  rw [hCa] at hB
  set y := ev Y x
  set P := polyR ws a
  have e : (a * P + κ * arcsin a) * 2 ^ 256 =
      (2 ^ 256 * (a * 2048 * (2 ^ 311 * P)) + 2 ^ 66 * φ.k0 * y) / 2 ^ 322 -
        (φ.k0 - κ * 2 ^ 256) * (y / 2 ^ 256) - κ * (y - 2 ^ 256 * arcsin a) := by
    rw [show (2 : ℝ) ^ 311 = 2 ^ 55 * 2 ^ 256 by rw [← pow_add],
      show (2 : ℝ) ^ 322 = 2 ^ 66 * 2 ^ 256 by rw [← pow_add]]
    field_simp; ring
  have c1 : |(2 ^ 256 * (a * 2048 * (2 ^ 311 * P)) + 2 ^ 66 * φ.k0 * y) / 2 ^ 322| ≤
      ((B / 2 ^ 322 + 1 : ℕ) : ℝ) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 322), div_le_iff₀ (by positivity)]
    exact (le_of_eq (congrArg abs (by norm_num))).trans (hB.trans hBE)
  have c2 : |(φ.k0 - κ * 2 ^ 256) * (y / 2 ^ 256)| ≤ (φ.ek : ℝ) * 1 := mul_bound hκ (by
    rw [abs_div, abs_of_pos hk, div_le_one hk]; exact hYa) rfl
  have c3 : |κ * (y - 2 ^ 256 * arcsin a)| ≤ 1 * (2 ^ 146 + (2 ^ 160 + 2 * 2 ^ 256 * (1 / 2 ^ 96))) := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul h1 hYx (abs_nonneg _) zero_le_one
  have hs : ((slack1 φ : ℕ) : ℝ) = 2 ^ 162 + 2 * φ.ek := by unfold slack1; push_cast; ring
  have hek : (0 : ℝ) ≤ φ.ek := Nat.cast_nonneg _
  rw [show |a * P + κ * arcsin a| * 2 ^ 256 = |(a * P + κ * arcsin a) * 2 ^ 256| by
    rw [abs_mul, abs_of_pos hk], e, hs]
  refine ((abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)).trans ?_
  have n1 : (2 : ℝ) ^ 146 + (2 ^ 160 + 2 * 2 ^ 256 * (1 / 2 ^ 96)) ≤ 2 ^ 162 := by norm_num
  linarith only [c1, c2, c3, n1, hek]

/-- The value of `√(1 - a)·Q` at the centre. -/
private theorem anchor2 {κ k0 ek T s θ q r z ds : ℝ} (hT : 0 < T)
    (hκ : |κ * 2 ^ 256 - k0| ≤ ek) (hk0 : 0 ≤ k0) (hk1 : k0 ≤ 2 ^ 256) (hsT : s ≤ T)
    (hr1 : s / T ≤ r) (hr2 : r ≤ (s + 1) / T) (hz1 : θ / T ≤ z) (hz2 : z ≤ (θ + 1) / T) (hz : z ≤ 2)
    (hz0 : 0 ≤ z) (hq : |q| ≤ 2 ^ 257) (hq1 : q * s ≤ ds * T - k0 * θ) (hq2 : ds * T - k0 * θ ≤ q * s + s) :
    |r * q - (ds - κ * (2 ^ 256 * z))| ≤ (2 ^ 257 + 2 ^ 256) / T + 1 + 2 * ek := by
  have e : r * q - (ds - κ * (2 ^ 256 * z)) =
      (r - s / T) * q + -((ds * T - k0 * θ - q * s) / T) + k0 * (z - θ / T) + (κ * 2 ^ 256 - k0) * z := by
    field_simp; ring
  have a1 : |(r - s / T) * q| ≤ 1 / T * 2 ^ 257 := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hr1])]
    refine mul_le_mul ?_ hq (abs_nonneg _) (by positivity)
    rw [add_div] at hr2; linarith only [hr2]
  have a2 : |-((ds * T - k0 * θ - q * s) / T)| ≤ 1 := by
    rw [abs_neg, abs_div, abs_of_pos hT, abs_of_nonneg (by linarith only [hq1]), div_le_one hT]
    linarith only [hq2, hsT]
  have a3 : |k0 * (z - θ / T)| ≤ 2 ^ 256 * (1 / T) := by
    rw [abs_mul, abs_of_nonneg hk0, abs_of_nonneg (by linarith only [hz1])]
    refine mul_le_mul hk1 ?_ (by linarith only [hz1]) (by positivity)
    rw [add_div] at hz2; linarith only [hz2]
  have a4 : |(κ * 2 ^ 256 - k0) * z| ≤ ek * 2 := by
    rw [abs_mul, abs_of_nonneg hz0]
    exact mul_le_mul hκ hz hz0 ((abs_nonneg _).trans hκ)
  have this : (2 ^ 257 + 2 ^ 256) / T + 1 + 2 * ek =
      1 / T * 2 ^ 257 + 1 + 2 ^ 256 * (1 / T) + ek * 2 := by ring
  rw [e, this]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add a1 a2)) a3)) a4)

set_option maxHeartbeats 800000 in
theorem approx2_spec {φ : Fam} {C H : ℤ} {X : Cert} {ws : List ℕ} {ds : ℤ} {E : ℕ}
    (h : approx2 φ C H X ws ds = some E) (hc : ∀ k < 6, coefOK 0 (ws.getD k 0) = true)
    (hk1 : φ.k0 ≤ 2 ^ 256) {κ : ℝ}
    (hκ : |κ * 2 ^ 256 - φ.k0| ≤ (φ.ek : ℝ)) (h0 : 0 ≤ κ) (h1 : κ ≤ 1) {x : ℝ} (hx : |x| ≤ 1)
    (hx1 : (C + H * x) / 2048 ≤ 1 - 1 / 2 ^ 24) :
    |√(1 - (C + H * x) / 2048) * (2 ^ 256 * polyR ws ((C + H * x) / 2048)) -
        (ds - κ * (2 ^ 256 * arcsin ((C + H * x) / 2048)))| ≤
      √(1 - (C + H * x) / 2048) * E + slack2 φ := by
  simp only [approx2, force_eq] at h
  split_ifs at h with hh
  obtain ⟨⟨b1, b2, b3, b4⟩, hW0, hs0, hW, hQ, hWl, hQl, hs1, hs2, hs3, hA⟩ := hh
  obtain rfl := Option.some.inj h
  set W := wser C H nser 0 X.w
  set q0 : ℤ := (ds * (2 ^ 110 : ℕ) - φ.k0 * X.θ) / X.s with hq0
  set Q := qser C H φ.k0 0 q0 W with hQd
  have hS : (0 : ℝ) < 2048 := by norm_num
  have hk : (0 : ℝ) < 2 ^ 256 := by positivity
  have hek : (0 : ℝ) ≤ φ.ek := Nat.cast_nonneg _
  have hH : (0 : ℝ) ≤ H := by exact_mod_cast b1
  have hH1 : (H : ℝ) ≤ 2048 := by exact_mod_cast b3
  have hCS : (C : ℝ) / 2048 ≤ 1 - 1 / 2 ^ 24 := by
    have : (C : ℝ) * 2 ^ 24 ≤ 2048 * (2 ^ 24 - 1) := by exact_mod_cast b4
    rw [div_le_iff₀ hS]; norm_num at this ⊢; linarith only [this]
  -- `W`
  have hWr : ∀ y : ℝ, |y| ≤ 1 →
      |(ev W y / 2 ^ 256) ^ 2 * (1 + (C + H * y) / 2048) - 1| ≤ 1 / 2 ^ 96 := fun y hy => by
    have r := (ev_le_l1 _ hy).trans (by exact_mod_cast hW : _ ≤ ((2 : ℝ) ^ 416 * 2048))
    simp only [ev_add, ev_mulLin, ev, ev_mul, mul_zero, add_zero] at r
    push_cast at r
    have e : (ev W y / 2 ^ 256) ^ 2 * (1 + (C + H * y) / 2048) - 1 =
        ((2048 + C + H * y) * (ev W y * ev W y) + -(2 ^ 512 * 2048)) / (2 ^ 512 * 2048) := by
      rw [show (2 : ℝ) ^ 512 = 2 ^ 256 * 2 ^ 256 by rw [← pow_add]]; field_simp; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 512 * 2048), div_le_iff₀ (by positivity)]
    exact (le_of_eq (congrArg abs (by ring))).trans (r.trans (le_of_eq (by norm_num)))
  -- `Q`
  have hQr : ∀ y : ℝ, |y| ≤ 1 →
      |H * ev Q y - 2 * (2048 - C - H * y) * ev (deriv Q) y - 2 * H * (κ * ev W y)| ≤
        2 * 2048 * (2 ^ 160 + 2 * φ.ek) := fun y hy => by
    have r := (ev_le_l1 _ hy).trans
      (by exact_mod_cast hQ : _ ≤ ((2 : ℝ) * 2048 * 2 ^ 160 * 2 ^ 256))
    simp only [ev_add, ev_mulLin, ev_smul] at r
    push_cast at r
    have hwl := (ev_le_l1 W hy).trans (by exact_mod_cast hWl : _ ≤ ((2 : ℝ) ^ 257))
    have e : H * ev Q y - 2 * (2048 - C - H * y) * ev (deriv Q) y - 2 * H * (κ * ev W y) =
        (2 ^ 256 * (H * ev Q y + (-2 * (2048 - C) + 2 * H * y) * ev (deriv Q) y) +
          -(2 * H * φ.k0) * ev W y) / 2 ^ 256 + 2 * H * ((φ.k0 - κ * 2 ^ 256) * (ev W y / 2 ^ 256)) := by
      field_simp; ring
    have c1 := mul_bound hκ (y := ev W y / 2 ^ 256) (A := 2) (by
      rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
      exact hwl.trans (le_of_eq (by norm_num))) rfl
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have c2 : |(2 ^ 256 * (H * ev Q y + (-2 * (2048 - C) + 2 * H * y) * ev (deriv Q) y) +
          -(2 * H * φ.k0) * ev W y) / 2 ^ 256| ≤ 2 * 2048 * 2 ^ 160 := by
      rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
      exact (le_of_eq (congrArg abs (by ring))).trans r
    have c3 : |2 * H * ((φ.k0 - κ * 2 ^ 256) * (ev W y / 2 ^ 256))| ≤ 2 * 2048 * ((φ.ek : ℝ) * 2) := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hH] : (0 : ℝ) ≤ 2 * H)]
      exact mul_le_mul (by linarith only [hH1]) c1 (abs_nonneg _) (by norm_num)
    linarith only [c2, c3]
  -- the centre
  obtain ⟨A1, A2⟩ := ArcCell.asin_anchor hA
  push_cast at A1 A2
  have hsr : (0 : ℝ) < X.s := by exact_mod_cast hs0
  have hT : (0 : ℝ) < 2 ^ 110 := by positivity
  have hc0 : (0 : ℝ) ≤ 1 - C / 2048 := by norm_num at hCS; linarith only [hCS]
  have r1 : (X.s : ℝ) / 2 ^ 110 ≤ √(1 - C / 2048) := by
    apply Real.le_sqrt_of_sq_le
    have : (X.s : ℝ) * X.s * 2048 ≤ (2048 - C) * 2 ^ 220 := by exact_mod_cast hs1
    rw [div_pow, div_le_iff₀ (by positivity), show ((2 : ℝ) ^ 110) ^ 2 = 2 ^ 220 by rw [← pow_mul]]
    have e : (1 - (C : ℝ) / 2048) * 2 ^ 220 = (2048 - C) * 2 ^ 220 / 2048 := by field_simp
    rw [e, le_div_iff₀ hS, sq]; exact this
  have r2 : √(1 - (C : ℝ) / 2048) ≤ (X.s + 1) / 2 ^ 110 := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : (2048 - C) * (2 : ℝ) ^ 220 ≤ (X.s + 1) * (X.s + 1) * 2048 := by exact_mod_cast hs2
    rw [div_pow, le_div_iff₀ (by positivity), show ((2 : ℝ) ^ 110) ^ 2 = 2 ^ 220 by rw [← pow_mul]]
    have e : (1 - (C : ℝ) / 2048) * 2 ^ 220 = (2048 - C) * 2 ^ 220 / 2048 := by field_simp
    rw [e, div_le_iff₀ hS, sq]; exact this
  have hQ0 : ev Q 0 = q0 := by
    have : ∀ (n : ℕ) (q : ℤ) (L : List ℤ), ev (qser C H φ.k0 n q L) 0 = q := by
      intro n q L; cases L <;> simp [qser, ev]
    rw [hQd]; exact this _ _ _
  have d1 : (q0 : ℝ) * X.s ≤ ds * 2 ^ 110 - φ.k0 * X.θ := by
    have := Int.ediv_mul_le (ds * (2 ^ 110 : ℕ) - φ.k0 * X.θ) (by omega : (X.s : ℤ) ≠ 0)
    exact_mod_cast this
  have d2 : (ds : ℝ) * 2 ^ 110 - φ.k0 * X.θ ≤ q0 * X.s + X.s := by
    have := (Int.lt_ediv_add_one_mul_self (ds * (2 ^ 110 : ℕ) - φ.k0 * X.θ) (by omega : 0 < (X.s : ℤ))).le
    rw [add_mul, one_mul] at this
    exact_mod_cast this
  have hz2 : arcsin ((C : ℝ) / 2048) ≤ 2 := by
    have := Real.arcsin_le_pi_div_two ((C : ℝ) / 2048); have := Real.pi_le_four; linarith
  have hz0 : 0 ≤ arcsin ((C : ℝ) / 2048) := Real.arcsin_nonneg.2 (div_nonneg (by
    exact_mod_cast b1.trans b2) hS.le)
  have hq0l : |(q0 : ℝ)| ≤ 2 ^ 257 := by
    rw [← hQ0]; exact (ev_le_l1 Q (by norm_num)).trans (by exact_mod_cast hQl)
  have ha := anchor2 hT hκ (Nat.cast_nonneg _) (by exact_mod_cast hk1) (by exact_mod_cast hs3.le)
    r1 r2 A1 A2 hz2 hz0 hq0l d1 d2
  rw [← hQ0] at ha
  have hx2 := ArcCell.sqrt_close (C := (C : ℝ)) (H := (H : ℝ)) (D := (ds : ℝ)) hS hH
    (by exact_mod_cast b2) hCS hH1 hk h0 h1 (fun y hy => posOK_spec hW0 hy) hWr hQr ha hx hx1
  -- the difference
  have hB := supB_spec (add (polyP C H ws) (smul (-(2 ^ 55 : ℕ)) Q)) hx
  rw [ev_add, ev_smul, ev_polyP hc] at hB
  push_cast at hB
  set B := supB (add (polyP C H ws) (smul (-(2 ^ 55 : ℕ)) Q))
  have hBE : (B : ℝ) ≤ ((B / 2 ^ 55 + 1 : ℕ) : ℝ) * 2 ^ 55 := by
    have := Nat.lt_div_mul_add (a := B) (b := 2 ^ 55) (by positivity)
    exact_mod_cast (by rw [Nat.add_mul, one_mul]; exact this.le : B ≤ (B / 2 ^ 55 + 1) * 2 ^ 55)
  set a : ℝ := (C + H * x) / 2048 with hda
  set P := polyR ws a
  have hPQ : |2 ^ 256 * P - ev Q x| ≤ ((B / 2 ^ 55 + 1 : ℕ) : ℝ) := by
    have e : 2 ^ 256 * P - ev Q x = (2 ^ 311 * P + -(2 ^ 55) * ev Q x) / 2 ^ 55 := by
      rw [show (2 : ℝ) ^ 311 = 2 ^ 55 * 2 ^ 256 by rw [← pow_add]]; field_simp; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 55), div_le_iff₀ (by positivity)]
    exact (le_of_eq (congrArg abs (by norm_num))).trans (hB.trans hBE)
  have hr0 := Real.sqrt_nonneg (1 - a)
  have hsl : ((slack2 φ : ℕ) : ℝ) = 2 ^ 148 + 2 * φ.ek + 2 ^ 12 * (2 ^ 161 + 2 * φ.ek) := by
    unfold slack2; push_cast; ring
  have e : √(1 - a) * (2 ^ 256 * P) - (ds - κ * (2 ^ 256 * arcsin a)) =
      √(1 - a) * (2 ^ 256 * P - ev Q x) + (√(1 - a) * ev Q x - (ds - κ * (2 ^ 256 * arcsin a))) := by ring
  rw [e, hsl]
  refine (abs_add_le _ _).trans ?_
  have f1 : |√(1 - a) * (2 ^ 256 * P - ev Q x)| ≤ √(1 - a) * ((B / 2 ^ 55 + 1 : ℕ) : ℝ) := by
    rw [abs_mul, abs_of_nonneg hr0]; exact mul_le_mul_of_nonneg_left hPQ hr0
  have n1 : ((2 : ℝ) ^ 257 + 2 ^ 256) / 2 ^ 110 + 1 ≤ 2 ^ 148 := by norm_num
  have n2 : (2 : ℝ) ^ 256 * (1 / 2 ^ 96) = 2 ^ 160 := by norm_num
  rw [n2] at hx2
  have n3 : (2 : ℝ) ^ 161 = 2 ^ 160 + 2 ^ 160 := by norm_num
  rw [n3]
  linarith only [f1, hx2, n1]

end Mathri.Atan.ArcRow
