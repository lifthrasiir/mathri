/-
The rows of the tables of `mathri_betaf_p0`. For `0 ≤ k < 32` the row `k` is a polynomial of degree 7 in
`h = y - k/8`, `|h| ≤ 1/16`, for `Γ(1 + y)` or `1/Γ(1 + y)`. With `n = (k + 4)/8 - 2` and `t = k/8 - 2 - n
+ h`,

    Γ(1 + y)·D(t) = N(t)·Γ(3 + t)

for the products `N`, `D` of at most two factors `t + a`, so the checks `gOK` and `rOK` compare the
    polynomial
with a Taylor model of `Γ(3 + t)` on rationals (`gOK_spec`, `rOK_spec`).
-/
module

public import Mathri.Tgamma.F32.CR.Estrin.Wide
public import Mathri.Erf.F32.Poly
public import Mathri.F64.Cvt
import Mathri.Real.GammaBounds
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Beta.F32

open Mathri.Real Mathri.Tgamma Mathri.Erf Mathri.F64 FloatLib.Floats

/-- A Taylor model near another one. -/
theorem tm_near {r : ℚ} {f : ℝ → ℝ} {T S : TMod} (h : TM r f T)
    (hc : pabs (padd T.p (psmul (-1) S.p)) r + T.e ≤ S.e) : TM r f S := by
  intro x hx
  have h1 := h x hx
  have h2 := abs_pv_le hx (padd T.p (psmul (-1) S.p))
  rw [pv_padd, pv_psmul] at h2
  have hc' := (Rat.cast_le (K := ℝ)).2 hc
  push_cast at h2 hc'
  have h3 := abs_sub_le (f x) (pv T.p x) (pv S.p x)
  rw [show (-1 : ℝ) * pv S.p x = -pv S.p x by ring, ← sub_eq_add_neg] at h2
  linarith only [h1, h2, h3, hc']

/-- The coefficients of the row `k`. -/
def rowQ (ws : List ℕ) (k : ℕ) : List ℚ := (List.range 8).map fun j => dq (ws.getD (8 * k + j) 0)

/-- The words of the row `k` are finite and at most `64`. -/
def rowOK (ws : List ℕ) (k : ℕ) : Bool :=
  (List.range 8).all fun j => isFinW (ws.getD (8 * k + j) 0) && decide (|dq (ws.getD (8 * k + j) 0)| ≤ 64)

def nk (k : ℕ) : ℤ := (((k + 4) / 8 : ℕ) : ℤ) - 2
/-- `t` at the center of the row. -/
def tk (k : ℕ) : ℚ := k / 8 - 2 - nk k

def numP (k : ℕ) : List ℚ :=
  if nk k = 1 then [tk k + 3, 1] else if nk k = 2 then pmul [tk k + 3, 1] [tk k + 4, 1] else [1]

def denP (k : ℕ) : List ℚ :=
  if nk k = -2 then pmul [tk k + 1, 1] [tk k + 2, 1] else if nk k = -1 then [tk k + 2, 1] else [1]

/-- `p` is at most `e` on `|h| ≤ 1/16`: the terms below `h¹¹` on four pieces, the others from the center.
-/
def small (p : List ℚ) (e : ℚ) : Bool :=
  (List.range 4).all fun i =>
    decide (pieceB (p.take 11) (-1 / 16) (1 / 32) i + (1 / 16) ^ 11 * pabs (p.drop 11) (1 / 16) ≤ e)

/-- `Γ(3 + t) ≥ 5/4` on the row, from the model. -/
def lowOK (G : TMod) (k : ℕ) : Bool :=
  decide (5 / 4 + G.e + pabs (pshift G.p (tk k)).tail (1 / 16) / 16 ≤ (pshift G.p (tk k)).headD 0)

/-- The check of a row of `Γ(1 + y)`. -/
def gOK (G : TMod) (ws : List ℕ) (k : ℕ) : Bool :=
  rowOK ws k && lowOK G k &&
    small (padd (pmul (rowQ ws k) (denP k)) (psmul (-1) (pmul (numP k) (pshift G.p (tk k)))))
      (1 / 2 ^ 34 - pabs (numP k) (1 / 16) * G.e)

/-- The check of a row of `1/Γ(1 + y)`. -/
def rOK (G : TMod) (ws : List ℕ) (k : ℕ) : Bool :=
  rowOK ws k && lowOK G k &&
    small (padd (pmul (pmul (rowQ ws k) (numP k)) (pshift G.p (tk k))) (psmul (-1) (denP k)))
      (1 / 2 ^ 34 - pabs (pmul (rowQ ws k) (numP k)) (1 / 16) * G.e)

private theorem pv_split : ∀ (n : ℕ) (p : List ℚ) (x : ℝ), pv p x = pv (p.take n) x + x ^ n * pv (p.drop
    n) x
  | 0, p, x => by simp
  | n + 1, [], x => by simp
  | n + 1, a :: p, x => by
    rw [List.take_succ_cons, List.drop_succ_cons, pv_cons, pv_cons, pv_split n p x, pow_succ]
    ring

theorem small_spec {p : List ℚ} {e : ℚ} (h : small p e = true) {x : ℝ} (hx : |x| ≤ 1 / 16) :
    |pv p x| ≤ e := by
  have hp : ∀ i < 4, pieceB (p.take 11) (-1 / 16) (1 / 32) i ≤
      e - (1 / 16) ^ 11 * pabs (p.drop 11) (1 / 16) := fun i hi => by
    have := of_decide_eq_true (List.all_eq_true.1 h i (List.mem_range.2 hi))
    linarith only [this]
  have hx1 := abs_le.1 hx
  have h1 := abs_pv_le_of_pieces (p := p.take 11) (a := -1 / 16) (w := 1 / 32) (by norm_num) (m := 4)
    (by norm_num) hp (s := x) (by push_cast; linarith only [hx1.1]) (by push_cast; linarith only [hx1.2])
  have h2 := abs_pv_le (r := 1 / 16) (s := x) (by push_cast; exact hx) (p.drop 11)
  have h3 : |x ^ 11| ≤ (1 / 16) ^ 11 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 11
  have h4 : |x ^ 11 * pv (p.drop 11) x| ≤ (1 / 16) ^ 11 * (pabs (p.drop 11) (1 / 16) : ℚ) := by
    rw [abs_mul]; exact mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
  rw [pv_split 11 p x]
  refine (abs_add_le _ _).trans ?_
  push_cast at h1 h4 ⊢
  linarith only [h1, h4]

/-- The recurrence on a row. -/
theorem gamma_row {k : ℕ} (hk : k < 32) {h : ℝ} (hh : |h| ≤ 1 / 16) :
    Real.Gamma (1 + (k / 8 + h)) * pv (denP k) h = pv (numP k) h * Real.Gamma (3 + (tk k + h)) ∧
      1 / 2 ≤ pv (denP k) h ∧ 1 ≤ pv (numP k) h ∧ |(tk k : ℝ) + h| ≤ 9 / 16 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hh
  have ht : ∀ k < 32, -1 / 2 ≤ tk k ∧ tk k ≤ 1 / 2 := by decide +kernel
  obtain ⟨t1, t2⟩ := ht k hk
  have r1 := (Rat.cast_le (K := ℝ)).2 t1
  have r2 := (Rat.cast_le (K := ℝ)).2 t2
  push_cast at r1 r2
  set t : ℝ := tk k + h with e
  have a1 : -9 / 16 ≤ t := by rw [e]; linarith only [r1, h1]
  have a2 : t ≤ 9 / 16 := by rw [e]; linarith only [r2, h2]
  have ey : 1 + ((k : ℝ) / 8 + h) = 3 + t + (nk k : ℝ) := by rw [e]; unfold tk; push_cast; ring
  have s1 : Real.Gamma (t + 2) = (t + 1) * Real.Gamma (t + 1) := by
    rw [← Real.Gamma_add_one (by linarith only [a1] : t + 1 ≠ 0)]; congr 1; ring
  have s2 : Real.Gamma (3 + t) = (t + 2) * Real.Gamma (t + 2) := by
    rw [← Real.Gamma_add_one (by linarith only [a1] : t + 2 ≠ 0)]; congr 1; ring
  have s3 : Real.Gamma (t + 4) = (t + 3) * Real.Gamma (3 + t) := by
    rw [show 3 + t = t + 3 by ring, ← Real.Gamma_add_one (by linarith only [a1] : t + 3 ≠ 0)]; congr 1;
        ring
  have s4 : Real.Gamma (t + 5) = (t + 4) * Real.Gamma (t + 4) := by
    rw [← Real.Gamma_add_one (by linarith only [a1] : t + 4 ≠ 0)]; congr 1; ring
  have hn : nk k = -2 ∨ nk k = -1 ∨ nk k = 0 ∨ nk k = 1 ∨ nk k = 2 := by unfold nk; omega
  have lin : ∀ a : ℚ, pv [tk k + a, 1] h = t + a := fun a => by
    rw [pv_cons, pv_cons, pv_nil, e]; push_cast; ring
  have one : pv [1] h = 1 := by rw [pv_cons, pv_nil]; simp
  rw [ey]
  refine ⟨?_, ?_, ?_, abs_le.2 ⟨by linarith only [a1], a2⟩⟩
  · unfold denP numP
    rcases hn with c | c | c | c | c <;> rw [c] <;> norm_num only [reduceIte, Int.reduceEq,
      Int.reduceNeg, Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
    all_goals simp only [pv_pmul, lin, one]
    all_goals push_cast
    · rw [show 3 + t + -2 = t + 1 by ring, s2, s1]; ring
    · rw [show 3 + t + -1 = t + 2 by ring, s2]; ring
    · rw [show 3 + t + 0 = 3 + t by ring]; ring
    · rw [show 3 + t + 1 = t + 4 by ring, s3]; ring
    · rw [show 3 + t + 2 = t + 5 by ring, s4, s3]; ring
  · unfold denP
    split_ifs
    · rw [pv_pmul, lin, lin]; push_cast
      have := mul_le_mul (show 7 / 16 ≤ t + 1 by linarith only [a1]) (show 23 / 16 ≤ t + 2 by linarith
          only [a1])
        (by norm_num) (by linarith only [a1])
      linarith only [this]
    · rw [lin]; push_cast; linarith only [a1]
    · rw [one]; norm_num
  · unfold numP
    split_ifs
    · rw [lin]; push_cast; linarith only [a1]
    · rw [pv_pmul, lin, lin]; push_cast
      exact one_le_mul_of_one_le_of_one_le (by linarith only [a1]) (by linarith only [a1])
    · rw [one]

private theorem low_spec {G : TMod} (hG : GammaWTM G) {k : ℕ} (hl : lowOK G k = true) {h : ℝ}
    (hh : |h| ≤ 1 / 16) (ht : |(tk k : ℝ) + h| ≤ 9 / 16) :
    |Real.Gamma (3 + (tk k + h)) - pv (pshift G.p (tk k)) h| ≤ G.e ∧ 5 / 4 ≤ Real.Gamma (3 + (tk k + h))
        := by
  have h1 := hG (tk k + h) (by push_cast; exact ht)
  simp only at h1
  rw [← pv_pshift] at h1
  refine ⟨h1, ?_⟩
  have h2 : ((pshift G.p (tk k)).headD 0 : ℝ) - 1 / 16 * pabs (pshift G.p (tk k)).tail (1 / 16) ≤
      pv (pshift G.p (tk k)) h := by
    generalize pshift G.p (tk k) = p
    cases p with
    | nil => simp [pabs]
    | cons a l =>
      have h3 := abs_pv_le (r := 1 / 16) (s := h) (by push_cast; exact hh) l
      have h4 : |h * pv l h| ≤ 1 / 16 * (pabs l (1 / 16) : ℚ) := by
        rw [abs_mul]; exact mul_le_mul hh h3 (abs_nonneg _) (by norm_num)
      rw [pv_cons]
      simp only [List.headD_cons, List.tail_cons]
      linarith only [(abs_le.1 h4).1]
  have h5 := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true hl)
  push_cast at h2 h5
  linarith only [h2, h5, (abs_le.1 h1).1]

/-- **A row of `Γ(1 + y)`**. -/
theorem gOK_spec {G : TMod} (hG : GammaWTM G) {ws : List ℕ} {k : ℕ} (hk : k < 32) (hok : gOK G ws k =
    true)
    {h : ℝ} (hh : |h| ≤ 1 / 16) :
    |pv (rowQ ws k) h - Real.Gamma (1 + (k / 8 + h))| ≤ 1 / 2 ^ 34 * Real.Gamma (1 + (k / 8 + h)) := by
  simp only [gOK, Bool.and_eq_true] at hok
  obtain ⟨⟨-, hl⟩, hs⟩ := hok
  obtain ⟨e, d, n, ht⟩ := gamma_row hk hh
  obtain ⟨hm, h54⟩ := low_spec hG hl hh ht
  have h1 := small_spec hs hh
  rw [pv_padd, pv_psmul, pv_pmul, pv_pmul] at h1
  have h2 := abs_pv_le (r := 1 / 16) (s := h) (by push_cast; exact hh) (numP k)
  set P := pv (rowQ ws k) h
  set D := pv (denP k) h
  set N := pv (numP k) h
  set S := pv (pshift G.p (tk k)) h
  set Γ3 := Real.Gamma (3 + (tk k + h))
  set Γ1 := Real.Gamma (1 + (k / 8 + h))
  push_cast at h1
  have h3 : |N * (S - Γ3)| ≤ (pabs (numP k) (1 / 16) : ℚ) * G.e := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul h2 hm (abs_nonneg _) ((abs_nonneg _).trans h2)
  have h4 : |(P - Γ1) * D| ≤ 1 / 2 ^ 34 := by
    have : (P - Γ1) * D = (P * D + -1 * (N * S)) + N * (S - Γ3) := by
      rw [sub_mul, e]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, h3]
  have D0 : 0 < D := by linarith only [d]
  have hΓD : 1 ≤ Γ1 * D := by
    rw [e]
    have := mul_le_mul n h54 (by norm_num) (by linarith only [n])
    linarith only [this]
  refine le_of_mul_le_mul_right ?_ D0
  calc |P - Γ1| * D = |(P - Γ1) * D| := by rw [abs_mul, abs_of_pos D0]
    _ ≤ 1 / 2 ^ 34 * 1 := by rw [mul_one]; exact h4
    _ ≤ 1 / 2 ^ 34 * (Γ1 * D) := mul_le_mul_of_nonneg_left hΓD (by norm_num)
    _ = 1 / 2 ^ 34 * Γ1 * D := by ring

/-- **A row of `1/Γ(1 + y)`**. -/
theorem rOK_spec {G : TMod} (hG : GammaWTM G) {ws : List ℕ} {k : ℕ} (hk : k < 32) (hok : rOK G ws k =
    true)
    {h : ℝ} (hh : |h| ≤ 1 / 16) :
    |pv (rowQ ws k) h - (Real.Gamma (1 + (k / 8 + h)))⁻¹| ≤ 1 / 2 ^ 33 * (Real.Gamma (1 + (k / 8 + h)))⁻¹
        := by
  simp only [rOK, Bool.and_eq_true] at hok
  obtain ⟨⟨-, hl⟩, hs⟩ := hok
  obtain ⟨e, d, n, ht⟩ := gamma_row hk hh
  obtain ⟨hm, h54⟩ := low_spec hG hl hh ht
  have h1 := small_spec hs hh
  rw [pv_padd, pv_psmul, pv_pmul] at h1
  have h2 := abs_pv_le (r := 1 / 16) (s := h) (by push_cast; exact hh) (pmul (rowQ ws k) (numP k))
  rw [pv_pmul] at h2 h1
  set P := pv (rowQ ws k) h
  set D := pv (denP k) h
  set N := pv (numP k) h
  set S := pv (pshift G.p (tk k)) h
  set Γ3 := Real.Gamma (3 + (tk k + h))
  set Γ1 := Real.Gamma (1 + (k / 8 + h))
  push_cast at h1
  have h3 : |P * N * (Γ3 - S)| ≤ (pabs (pmul (rowQ ws k) (numP k)) (1 / 16) : ℚ) * G.e := by
    rw [abs_mul]
    exact mul_le_mul h2 hm (abs_nonneg _) ((abs_nonneg _).trans h2)
  have h4 : |P * (N * Γ3) - D| ≤ 1 / 2 ^ 34 := by
    have : P * (N * Γ3) - D = (P * N * S + -1 * D) + P * N * (Γ3 - S) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, h3]
  have NG : 0 < N * Γ3 := mul_pos (by linarith only [n]) (by linarith only [h54])
  have Γ10 : 0 < Γ1 := by
    refine (mul_pos_iff_of_pos_right (by linarith only [d] : 0 < D)).1 ?_
    rw [e]; exact NG
  have eR : Γ1⁻¹ * (N * Γ3) = D := by rw [← e, ← mul_assoc, inv_mul_cancel₀ Γ10.ne', one_mul]
  refine le_of_mul_le_mul_right ?_ NG
  calc |P - Γ1⁻¹| * (N * Γ3) = |(P - Γ1⁻¹) * (N * Γ3)| := by rw [abs_mul, abs_of_pos NG]
    _ = |P * (N * Γ3) - D| := by rw [sub_mul, eR]
    _ ≤ 1 / 2 ^ 33 * D := by
        refine h4.trans ?_
        have : (1 : ℝ) / 2 ^ 34 = 1 / 2 ^ 33 * (1 / 2) := by norm_num
        rw [this]; exact mul_le_mul_of_nonneg_left d (by norm_num)
    _ = 1 / 2 ^ 33 * Γ1⁻¹ * (N * Γ3) := by rw [mul_assoc, eR]

/-- The words of a row. -/
theorem rowOK_spec {ws : List ℕ} {k : ℕ} (h : rowOK ws k = true) {j : ℕ} (hj : j < 8) :
    Fin64 (f64w (ws.getD (8 * k + j) 0)) ∧
      val (f64w (ws.getD (8 * k + j) 0)) = (dq (ws.getD (8 * k + j) 0) : ℝ) ∧
      |(dq (ws.getD (8 * k + j) 0) : ℝ)| ≤ 64 := by
  have := List.all_eq_true.1 h j (List.mem_range.2 hj)
  rw [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨f, v⟩ := of_decodes (decodes_dq this.1)
  exact ⟨f, v, by exact_mod_cast this.2⟩

end Mathri.Special.Beta.F32
