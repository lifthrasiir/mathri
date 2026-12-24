/-
The checks of the cells of `asinhf` and `acoshf` that the kernel of Lean evaluates (docs/asinhf.md),
and what they give.

Each cell has a polynomial `T` near the function (`Mathri.Asinh.Tab.arsinh_cell`, `arcosh_cell`), whose
coefficients are integers over `2^90`, and its row of the table, a polynomial `P` in `d = x - c` that
must lie near `(1 - ε)·T`: the coefficients of `P - (1 - ε)·T` in the Chebyshev polynomials add up to
at most `3ε/8` (`asinhf`) or `11ε/16` (`acoshf`) of the function (`nearZ`, `cheb_bound`). Everything
is computed on integers (`Mathri.Asinh.F32.CR.Tab.ZPoly`).

* `asWalk`, `asWalk_spec`: the cells of `arsinh`, one after the other;
* `acWalk`, `acWalk_spec`: those of `arcosh (1 + t) / √t`.
-/
module

public import Mathri.Asinh.F32.CR.Tab.ZPoly

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.Real Mathri.Real.Cheb

/-! ## Two polynomials -/

/-- The coefficients of `T`, over `2^90`. -/
def tOf (t : List ℤ) : List ℚ := sc (1 / 2 ^ 90) t

/-- `|p - (1 - 2^-e)·T| ≤ b·m/2^180` on `[-1, 1]`, `m/2^90` the lower bound `zlow` of `T`, for a `p`
with coefficients over `2^180`. -/
def nearZ (p : List ℚ) (t : List ℤ) (e : ℕ) (b : ℤ) : Bool :=
  decide (e ≤ 90) && p.all (fun q => (q * 2 ^ 180).den == 1) &&
    zsmall (zadd (p.map fun q => (q * 2 ^ 180).num) (zsmul (-((2 ^ e - 1) * 2 ^ (90 - e))) t))
      (b * zlow t)

private theorem sc_num : ∀ p : List ℚ, p.all (fun q => (q * 2 ^ 180).den == 1) = true →
    sc (1 / 2 ^ 180) (p.map fun q => (q * 2 ^ 180).num) = p
  | [], _ => rfl
  | q :: p, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have e : (((q * 2 ^ 180).num : ℤ) : ℚ) = q * 2 ^ 180 := (Rat.den_eq_one_iff _).1 h.1
    rw [List.map_cons, sc_cons, sc_num p h.2, e]
    congr 1; field_simp

theorem nearZ_spec {p : List ℚ} {t : List ℤ} {e : ℕ} {b : ℤ} (h : nearZ p t e b = true) {s : ℝ}
    (hs : |s| ≤ 1) :
    |pv p s - (1 - 1 / 2 ^ e) * pv (tOf t) s| ≤ b / 2 ^ 90 * (plow (tOf t) : ℝ) := by
  unfold nearZ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨he, h1⟩, h2⟩ := h
  have k := zsmall_spec h2 (k := 1 / 2 ^ 180) (by positivity) hs
  have e1 : (2 : ℚ) ^ e * 2 ^ (90 - e) = 2 ^ 90 := by rw [← pow_add, Nat.add_sub_cancel' he]
  have e2 : sc (1 / 2 ^ 180) (zadd (p.map fun q => (q * 2 ^ 180).num)
      (zsmul (-((2 ^ e - 1) * 2 ^ (90 - e))) t)) = psub p (psmul (1 - 1 / 2 ^ e) (tOf t)) := by
    rw [← padd_sc, sc_num p h1, psub, tOf, psmul_sc, psmul_sc, sc_zsmul]
    congr 2
    push_cast
    have e3 : ((2 : ℚ) ^ e - 1) * 2 ^ (90 - e) = (1 - 1 / 2 ^ e) * 2 ^ 90 := by
      rw [← e1]; field_simp
    rw [e3, show (2 : ℚ) ^ 180 = 2 ^ 90 * 2 ^ 90 by norm_num]
    field_simp
  rw [e2, pv_psub, pv_psmul] at k
  rw [show plow (tOf t) = 1 / 2 ^ 90 * zlow t from plow_sc (by positivity) t]
  push_cast at k ⊢
  refine k.trans (le_of_eq ?_)
  rw [show (2 : ℝ) ^ 180 = 2 ^ 90 * 2 ^ 90 by norm_num]
  field_simp

/-! ## The cells -/

/-- What a cell may add to the error of `T`, a third of it. -/
def gap : ℚ := 1 / 2 ^ 58

/-- The half width and the centre of the cell `i` of `asinhf`: 16 a binade from `2^-4` on. -/
def hA (i : ℕ) : ℚ := 2 ^ (i / 16) / 512
def cA (i : ℕ) : ℚ := hA i * (33 + 2 * (i % 16 : ℕ))

/-- A cell of `arsinh` after one whose `T` ends in `v`, on rationals. -/
def asCell (c h v : ℚ) (T : List ℚ) : Bool :=
  decide (0 < h) && decide (|pvQ T (-1) - v| ≤ gap) && decide (0 < plow (pder T)) &&
    decide (asRes c h T ≤ gap * h)

theorem asCell_spec {c h v E : ℚ} {T : List ℚ} (hk : asCell c h v T = true)
    (hv : |(v : ℝ) - Real.arsinh (c - h)| ≤ E) {s : ℝ} (hs : |s| ≤ 1) :
    |pv T s - Real.arsinh (c + h * s)| ≤ E + 3 * gap := by
  unfold asCell at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
  have k := arsinh_cell h1 h3 h4 hs
  have h2' : |pv T (-1) - (v : ℝ)| ≤ gap := by
    have : ((|pvQ T (-1) - v| : ℚ) : ℝ) ≤ gap := by exact_mod_cast h2
    push_cast [pvQ_cast] at this; exact this
  have := abs_sub_le (pv T (-1)) (v : ℝ) (Real.arsinh (c - h))
  linarith only [k, h2', this, hv]

/-- `asCell` on integers: `h = 1/M`, `c = C/M`, the values over `2^90`. -/
def asCellZ (M C v : ℤ) (t : List ℤ) : Bool :=
  let D := zder t
  decide (0 < M) && decide (|zatm1 t - v| ≤ 2 ^ 32) && decide (0 < zlow D) &&
    decide ((zsum (zadd (zmul (zmul D D) [M * M + C * C, 2 * C, 1]) [-2 ^ 180]) : ℤ) ≤ M * 2 ^ 122)

theorem asCell_of_Z {M C v : ℤ} {t : List ℤ} {c h : ℚ} (hk : asCellZ M C v t = true)
    (hM : M * h = 1) (hC : c = C * h) : asCell c h (v / 2 ^ 90) (tOf t) = true := by
  unfold asCellZ at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
  have M0 : (0 : ℚ) < M := by exact_mod_cast h1
  have eh : h = 1 / M := by field_simp; linarith only [hM]
  subst hC eh
  have h2' : |(zatm1 t : ℚ) - v| ≤ 2 ^ 32 := by exact_mod_cast h2
  have h3' : (0 : ℚ) < zlow (zder t) := by exact_mod_cast h3
  have h4' : ((zsum (zadd (zmul (zmul (zder t) (zder t)) [M * M + C * C, 2 * C, 1]) [-2 ^ 180]) : ℕ)
      : ℚ) ≤ M * 2 ^ 122 := by exact_mod_cast h4
  unfold asCell
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨by positivity, ?_⟩, ?_⟩, ?_⟩
  · rw [tOf, pvQ_sc_neg_one, show 1 / 2 ^ 90 * (zatm1 t : ℚ) - v / 2 ^ 90 =
      1 / 2 ^ 90 * (zatm1 t - v) by ring, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left h2' (by positivity)).trans ?_
    unfold gap; norm_num
  · rw [tOf, pder_sc, plow_sc (by positivity)]; positivity
  · have e1 : [1 + (C * (1 / M) : ℚ) * (C * (1 / M)), 2 * (C * (1 / M)) * (1 / M), 1 / M * (1 / M)] =
        sc (1 / (M * M)) [M * M + C * C, 2 * C, 1] := by
      simp only [sc_cons, sc_nil]; push_cast
      congr 1
      · field_simp
      · congr 1
        · field_simp
        · congr 1; field_simp
    have e2 : psmul (-1) [(1 / M * (1 / M) : ℚ)] =
        sc (1 / 2 ^ 90 * (1 / 2 ^ 90) * (1 / (M * M))) [-2 ^ 180] := by
      simp only [psmul, List.map_cons, List.map_nil, sc_cons, sc_nil]; push_cast
      congr 1
      field_simp; norm_num
    unfold asRes
    rw [psub, e2, e1, tOf, pder_sc, pmul_sc, pmul_sc, padd_sc, pabs_sc (by positivity)]
    refine (mul_le_mul_of_nonneg_left h4' (by positivity)).trans (le_of_eq ?_)
    unfold gap
    rw [show (2 : ℚ) ^ 90 = 2 ^ 32 * 2 ^ 58 by norm_num,
      show (2 : ℚ) ^ 122 = 2 ^ 32 * 2 ^ 32 * 2 ^ 58 by norm_num]
    field_simp

/-- The cells of `arsinh` from `i` on, with the check `chk` of each. -/
def asWalk (chk : ℕ → List ℤ → Bool) : ℕ → ℤ → List (List ℤ) → Bool
  | _, _, [] => true
  | i, v, t :: ts =>
    let M : ℤ := 512 / 2 ^ (i / 16)
    let C : ℤ := 33 + 2 * (i % 16 : ℕ)
    asCellZ M C v t && decide (M * hA i = 1) && chk i t &&
      decide (cA (i + 1) - hA (i + 1) = cA i + hA i) && asWalk chk (i + 1) (zat1 t) ts

theorem asWalk_spec {chk : ℕ → List ℤ → Bool} : ∀ (ts : List (List ℤ)) (i : ℕ) (v : ℤ) (E : ℚ),
    asWalk chk i v ts = true → |(v : ℝ) / 2 ^ 90 - Real.arsinh ((cA i : ℝ) - hA i)| ≤ (E : ℝ) → 0 ≤ E →
    ∀ k < ts.length, ∃ t : List ℤ, chk (i + k) t = true ∧
      ∀ s : ℝ, |s| ≤ 1 → |pv (tOf t) s - Real.arsinh ((cA (i + k) : ℝ) + hA (i + k) * s)| ≤
        E + 3 * gap * ts.length
  | [], _, _, _, _, _, _ => fun k hk => absurd hk (Nat.not_lt_zero k)
  | t :: ts, i, v, E, h, hv, hE => by
    simp only [asWalk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, hM⟩, h2⟩, h3⟩, h4⟩ := h
    have g0 : (0 : ℝ) < gap := by unfold gap; norm_num
    have g0' : (0 : ℚ) < gap := by unfold gap; norm_num
    have hc := asCell_of_Z h1 hM (c := cA i) (by
      unfold cA
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; ring)
    have k1 := fun s hs => asCell_spec hc (by push_cast; exact hv) (s := s) hs
    intro k hk
    rcases k with _ | k
    · refine ⟨t, h2, fun s hs => (k1 s hs).trans ?_⟩
      have : (1 : ℝ) ≤ (t :: ts).length := by
        rw [List.length_cons]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) ts.length]
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 3 * gap by linarith only [g0])
      linarith only [this]
    · have hv' : |((zat1 t : ℤ) : ℝ) / 2 ^ 90 - Real.arsinh ((cA (i + 1) : ℝ) - hA (i + 1))| ≤
          ((E + 3 * gap : ℚ) : ℝ) := by
        have a := k1 1 (by norm_num)
        have e : (cA (i + 1) : ℝ) - hA (i + 1) = cA i + hA i * 1 := by
          rw [mul_one]; exact_mod_cast h3
        have ev : ((zat1 t : ℤ) : ℝ) / 2 ^ 90 = pv (tOf t) 1 := by
          have := pvQ_cast 1 (tOf t)
          rw [tOf, pvQ_sc_one] at this
          rw [tOf]; push_cast at this; rw [← this]; ring
        rw [e, ev]; push_cast; exact a
      obtain ⟨T, c1, c2⟩ := asWalk_spec ts (i + 1) _ _ h4 hv' (by linarith only [hE, g0']) k
        (by simpa using hk)
      rw [show i + 1 + k = i + (k + 1) by omega] at c1 c2
      refine ⟨T, c1, fun s hs => (c2 s hs).trans (le_of_eq ?_)⟩
      rw [List.length_cons]; push_cast; ring

/-- The value at the upper end of the last cell. -/
def wend (v : ℤ) (ts : List (List ℤ)) : ℤ := ts.foldl (fun _ t => zat1 t) v

/-- Two runs of cells, checked apart. -/
theorem asWalk_append {chk : ℕ → List ℤ → Bool} : ∀ (a b : List (List ℤ)) (i : ℕ) (v : ℤ),
    asWalk chk i v a = true → asWalk chk (i + a.length) (wend v a) b = true →
      asWalk chk i v (a ++ b) = true
  | [], _, _, _, _, h => h
  | t :: a, b, i, v, h, h' => by
    simp only [asWalk, Bool.and_eq_true] at h
    simp only [List.cons_append, asWalk, Bool.and_eq_true]
    refine ⟨h.1, asWalk_append a b (i + 1) (zat1 t) h.2 ?_⟩
    rw [List.length_cons, show i + (a.length + 1) = i + 1 + a.length by omega] at h'
    exact h'

/-! ## The cells of `arcosh (1 + t) / √t` -/

/-- The half width and the centre of the cell `i` of `acoshf` in `t = x - 1`: 64 a binade of `x`. -/
def hC (i : ℕ) : ℚ := 2 ^ (i / 64) / 128
def cC (i : ℕ) : ℚ := hC i * (129 + 2 * (i % 64 : ℕ)) - 1

/-- A cell after one whose `T` ends in `v`. -/
def acCell (c h v : ℚ) (T : List ℚ) : Bool :=
  decide (0 < h) && decide (h ≤ c) && decide (|pvQ T (-1) - v| ≤ gap) &&
    decide (0 < plow (acR c h T)) && decide (acRes c h T ≤ gap)

/-- `|w·v - arcosh (1 + w²)| ≤ E·w` at the lower end of the cell gives the same for its `T`, up to
`gap`. -/
theorem acCell_spec {c h v E : ℚ} {T : List ℚ} (hk : acCell c h v T = true) (hE : 2 * gap ≤ E)
    (hv : |√((c : ℝ) - h) * v - Real.arcosh (1 + √((c : ℝ) - h) ^ 2)| ≤ E * √((c : ℝ) - h))
    {s : ℝ} (hs : |s| ≤ 1) :
    |√((c : ℝ) + h * s) * pv T s - Real.arcosh (1 + √((c : ℝ) + h * s) ^ 2)| ≤
      (E + gap) * √((c : ℝ) + h * s) := by
  unfold acCell at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨h1, h0⟩, h2⟩, h3⟩, h4⟩ := hk
  have h1' : (0 : ℝ) < h := by exact_mod_cast h1
  have h0' : (h : ℝ) ≤ c := by exact_mod_cast h0
  have hE' : 2 * (gap : ℝ) ≤ E := by exact_mod_cast hE
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have m1 := mul_le_mul_of_nonneg_left s1 h1'.le
  have m2 := mul_le_mul_of_nonneg_left s2 h1'.le
  set a := √((c : ℝ) - h) with ha
  set w := √((c : ℝ) + h * s) with hw
  have ha2 : a ^ 2 = c - h := Real.sq_sqrt (by linarith only [h0'])
  have hw2 : w ^ 2 = c + h * s := Real.sq_sqrt (by linarith only [h0', m1])
  have haw : a ≤ w := Real.sqrt_le_sqrt (by linarith only [m1])
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have k := arcosh_cell h1 h3 h4 ha0 haw (le_of_eq ha2.symm) (by rw [hw2]; linarith only [m2])
  have e1 : (w ^ 2 - c) / h = s := by rw [hw2]; field_simp; ring
  have e2 : (a ^ 2 - c) / h = -1 := by rw [ha2]; field_simp; ring
  rw [e1, e2] at k
  have h2' : |pv T (-1) - (v : ℝ)| ≤ gap := by
    have : ((|pvQ T (-1) - v| : ℚ) : ℝ) ≤ gap := by exact_mod_cast h2
    push_cast [pvQ_cast] at this; exact this
  have t1 : |a * pv T (-1) - Real.arcosh (1 + a ^ 2)| ≤ gap * a + E * a := by
    have t := abs_sub_le (a * pv T (-1)) (a * v) (Real.arcosh (1 + a ^ 2))
    rw [← mul_sub, abs_mul, abs_of_nonneg ha0] at t
    have := mul_le_mul_of_nonneg_left h2' ha0
    linarith only [t, this, hv]
  have g0 : (0 : ℝ) < gap := by unfold gap; norm_num
  have u1 := mul_le_mul_of_nonneg_right hE' (sub_nonneg.2 haw)
  have u2 := mul_le_mul_of_nonneg_left haw g0.le
  linarith only [k, t1, u1, u2]

/-- `acCell` on integers: `h = 1/M`, `c = C/M`, the values over `2^90`. -/
def acCellZ (M C v : ℤ) (t : List ℤ) : Bool :=
  let R := zadd t (zmul [2 * C, 2] (zder t))
  decide (0 < M) && decide (1 ≤ C) && decide (|zatm1 t - v| ≤ 2 ^ 32) && decide (0 < zlow R) &&
    decide ((zsum (zadd (zmul (zmul R R) [C + 2 * M, 1]) [-(2 ^ 182 * M)]) : ℤ) ≤ M * 2 ^ 124)

theorem acCell_of_Z {M C v : ℤ} {t : List ℤ} {c h : ℚ} (hk : acCellZ M C v t = true)
    (hM : M * h = 1) (hC : c = C * h) : acCell c h (v / 2 ^ 90) (tOf t) = true := by
  unfold acCellZ at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨h1, h0⟩, h2⟩, h3⟩, h4⟩ := hk
  have M0 : (0 : ℚ) < M := by exact_mod_cast h1
  have C1 : (1 : ℚ) ≤ C := by exact_mod_cast h0
  have eh : h = 1 / M := by field_simp; linarith only [hM]
  subst hC eh
  have h2' : |(zatm1 t : ℚ) - v| ≤ 2 ^ 32 := by exact_mod_cast h2
  set R := zadd t (zmul [2 * C, 2] (zder t)) with hR
  have h3' : (0 : ℚ) < zlow R := by exact_mod_cast h3
  have h4' : ((zsum (zadd (zmul (zmul R R) [C + 2 * M, 1]) [-(2 ^ 182 * M)]) : ℕ) : ℚ) ≤
      M * 2 ^ 124 := by exact_mod_cast h4
  have eR : acR (C * (1 / M)) (1 / M) (tOf t) = sc (1 / 2 ^ 91) R := by
    have e1 : [(C * (1 / M) : ℚ) / (1 / M), 1] = sc (1 / 2) [2 * C, 2] := by
      simp only [sc_cons, sc_nil]; push_cast
      congr 1
      · field_simp
      · congr 1; norm_num
    rw [acR, tOf, pder_sc, psmul_sc, e1, pmul_sc, padd_sc, hR]
    congr 1; norm_num
  unfold acCell
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by positivity, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · have := mul_le_mul_of_nonneg_right C1 (show (0 : ℚ) ≤ 1 / M by positivity)
    linarith only [this]
  · rw [tOf, pvQ_sc_neg_one, show 1 / 2 ^ 90 * (zatm1 t : ℚ) - v / 2 ^ 90 =
      1 / 2 ^ 90 * (zatm1 t - v) by ring, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left h2' (by positivity)).trans ?_
    unfold gap; norm_num
  · rw [eR, plow_sc (by positivity)]; positivity
  · have e1 : [(C * (1 / M) : ℚ) + 2, 1 / M] = sc (1 / M) [C + 2 * M, 1] := by
      simp only [sc_cons, sc_nil]; push_cast
      congr 1
      · field_simp
      · congr 1; ring
    have e2 : psmul (-1) [(1 : ℚ)] = sc (1 / 2 ^ 91 * (1 / 2 ^ 91) * (1 / M)) [-(2 ^ 182 * M)] := by
      simp only [psmul, List.map_cons, List.map_nil, sc_cons, sc_nil]; push_cast
      congr 1
      field_simp; norm_num
    unfold acRes
    rw [psub, e2, e1, eR, pmul_sc, pmul_sc, padd_sc, pabs_sc (by positivity)]
    refine (mul_le_mul_of_nonneg_left h4' (by positivity)).trans (le_of_eq ?_)
    unfold gap
    rw [show (2 : ℚ) ^ 91 = 2 ^ 33 * 2 ^ 58 by norm_num,
      show (2 : ℚ) ^ 124 = 2 ^ 33 * 2 ^ 33 * 2 ^ 58 by norm_num]
    field_simp

def acWalk (chk : ℕ → List ℤ → Bool) : ℕ → ℤ → List (List ℤ) → Bool
  | _, _, [] => true
  | i, v, t :: ts =>
    let M : ℤ := 128 / 2 ^ (i / 64)
    let C : ℤ := 129 + 2 * (i % 64 : ℕ) - M
    acCellZ M C v t && decide (M * hC i = 1) && chk i t &&
      decide (cC (i + 1) - hC (i + 1) = cC i + hC i) && acWalk chk (i + 1) (zat1 t) ts

theorem acWalk_spec {chk : ℕ → List ℤ → Bool} : ∀ (ts : List (List ℤ)) (i : ℕ) (v : ℤ) (E : ℚ),
    acWalk chk i v ts = true → 2 * gap ≤ E →
    |√((cC i : ℝ) - hC i) * (v / 2 ^ 90) - Real.arcosh (1 + √((cC i : ℝ) - hC i) ^ 2)| ≤
      (E : ℝ) * √((cC i : ℝ) - hC i) →
    ∀ k < ts.length, ∃ t : List ℤ, chk (i + k) t = true ∧ ∀ s : ℝ, |s| ≤ 1 →
      |√((cC (i + k) : ℝ) + hC (i + k) * s) * pv (tOf t) s -
          Real.arcosh (1 + √((cC (i + k) : ℝ) + hC (i + k) * s) ^ 2)| ≤
        (E + gap * ts.length) * √((cC (i + k) : ℝ) + hC (i + k) * s)
  | [], _, _, _, _, _, _ => fun k hk => absurd hk (Nat.not_lt_zero k)
  | t :: ts, i, v, E, h, hE, hv => by
    simp only [acWalk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, hM⟩, h2⟩, h3⟩, h4⟩ := h
    have g0 : (0 : ℝ) < gap := by unfold gap; norm_num
    have g0' : (0 : ℚ) < gap := by unfold gap; norm_num
    have hc := acCell_of_Z h1 hM (c := cC i) (by
      unfold cC
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      linear_combination hM)
    have k1 := fun s hs => acCell_spec hc hE (by push_cast; exact hv) (s := s) hs
    intro k hk
    rcases k with _ | k
    · refine ⟨t, h2, fun s hs => (k1 s hs).trans ?_⟩
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have : (1 : ℝ) ≤ (t :: ts).length := by
        rw [List.length_cons]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) ts.length]
      have := mul_le_mul_of_nonneg_left this g0.le
      linarith only [this]
    · have e : (cC (i + 1) : ℝ) - hC (i + 1) = cC i + hC i * 1 := by
        rw [mul_one]; exact_mod_cast h3
      have hv' : |√((cC (i + 1) : ℝ) - hC (i + 1)) * ((zat1 t : ℤ) / 2 ^ 90) -
          Real.arcosh (1 + √((cC (i + 1) : ℝ) - hC (i + 1)) ^ 2)| ≤
          ((E + gap : ℚ) : ℝ) * √((cC (i + 1) : ℝ) - hC (i + 1)) := by
        have ev : ((zat1 t : ℤ) : ℝ) / 2 ^ 90 = pv (tOf t) 1 := by
          have := pvQ_cast 1 (tOf t)
          rw [tOf, pvQ_sc_one] at this
          rw [tOf]; push_cast at this; rw [← this]; ring
        rw [e, ev]; push_cast; exact k1 1 (by norm_num)
      obtain ⟨T, c1, c2⟩ := acWalk_spec ts (i + 1) _ _ h4 (by linarith only [hE, g0']) hv' k
        (by simpa using hk)
      rw [show i + 1 + k = i + (k + 1) by omega] at c1 c2
      refine ⟨T, c1, fun s hs => (c2 s hs).trans (le_of_eq ?_)⟩
      rw [List.length_cons]; push_cast; ring

theorem acWalk_append {chk : ℕ → List ℤ → Bool} : ∀ (a b : List (List ℤ)) (i : ℕ) (v : ℤ),
    acWalk chk i v a = true → acWalk chk (i + a.length) (wend v a) b = true →
      acWalk chk i v (a ++ b) = true
  | [], _, _, _, _, h => h
  | t :: a, b, i, v, h, h' => by
    simp only [acWalk, Bool.and_eq_true] at h
    simp only [List.cons_append, acWalk, Bool.and_eq_true]
    refine ⟨h.1, acWalk_append a b (i + 1) (zat1 t) h.2 ?_⟩
    rw [List.length_cons, show i + (a.length + 1) = i + 1 + a.length by omega] at h'
    exact h'

end Mathri.Asinh.Tab
