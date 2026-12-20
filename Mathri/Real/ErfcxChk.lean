/-
A computable bound on `|P(h) - erfcx (c + h)|` for `|h| ≤ r < c`, from the Taylor polynomial of
`erfcx` at `c` (`Mathri.Real.abs_erfcx_sub_taylor`):

* `erfcxTay c n N k`: the Taylor coefficients `a_0 … a_N` of `erfcx` at `c`, each a centre (a
  multiple of `2^-k`) and a radius, from the enclosures of `erfcx c` and `2/√π` at precision `n` and
  the recurrence `a_1 = 2c·a_0 - 2/√π`, `(j+1)·a_(j+1) = 2c·a_j + 2·a_(j-1)` (`erfcxTay_ok`);
* `tayErr r T`: `Σ_j e_j·r^j`, the radii on `|h| ≤ r` (`abs_pv_sub_sum_le_tayErr`);
* `erfcxChk c r P n N k m`: `P` minus the centres bounded on `m` pieces of `[-r, r]`
  (`Mathri.Real.pbnd`), plus `tayErr`, plus the remainder `(r/(c - r))^(N+1)·0.5643/(c - r)`
  (`1/√π ≤ 0.5643`): `abs_sub_erfcx_le_chk`. On a polynomial fitted to `erfcx` (rather than its
  Taylor polynomial) the pieces matter: the difference from the Taylor polynomial is small on the
  cell but not coefficient by coefficient.

A generated certificate decides `decide (erfcxChk … ≤ E) = true` by `decide +kernel` (the bare
`≤` gets stuck reducing `Rat.num`).
-/
module

public import Mathri.Real.ErfK
public import Mathri.Real.ErfcxTay
public import FloatLib.Numerics.Enclosure.Special.Erfcx

@[expose] public section

open FloatLib.Numerics

namespace Mathri.Real

/-! ## The coefficients -/

/-- The coefficients `a_(j+1), a_(j+2), …` (`m` of them) from `p ≈ a_(j-1)` and `q ≈ a_j`. -/
def erfcxTayGo (c : ℚ) (k : ℕ) : ℕ → ℕ → ℚ × ℚ → ℚ × ℚ → List (ℚ × ℚ)
  | 0, _, _, _ => []
  | m + 1, j, p, q =>
    let v := rdyK k ((2 * c * q.1 + 2 * p.1) / (j + 1))
    let e := (2 * c * q.2 + 2 * p.2) / (j + 1) + 1 / 2 ^ k
    (v, e) :: erfcxTayGo c k m (j + 1) q (v, e)

/-- The Taylor coefficients `a_0 … a_N` (`N ≥ 1`) of `erfcx` at `c`, with their radii. -/
def erfcxTay (c : ℚ) (n N k : ℕ) : List (ℚ × ℚ) :=
  let A := enclMidK k (Enclosure.erfcx c n)
  let B := enclMidK k (erfK0Encl n)
  let a1 : ℚ × ℚ := (rdyK k (2 * c * A.1 - B.1), 2 * c * A.2 + B.2 + 1 / 2 ^ k)
  A :: a1 :: erfcxTayGo c k (N - 1) 1 A a1

theorem length_erfcxTayGo (c : ℚ) (k : ℕ) : ∀ m j p q, (erfcxTayGo c k m j p q).length = m
  | 0, _, _, _ => rfl
  | m + 1, j, p, q => by simp [erfcxTayGo, length_erfcxTayGo c k m]

theorem length_erfcxTay (c : ℚ) (n : ℕ) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (erfcxTay c n N k).length = N + 1 := by
  simp [erfcxTay, length_erfcxTayGo]; omega

/-- The coefficients `T` approximate `a_i, a_(i+1), …`. -/
def TayOK (a : ℕ → ℝ) : ℕ → List (ℚ × ℚ) → Prop
  | _, [] => True
  | i, t :: T => |a i - t.1| ≤ t.2 ∧ TayOK a (i + 1) T

theorem abs_sub_rdyK_le (k : ℕ) (q : ℚ) {x : ℝ} : |x - (rdyK k q : ℚ)| ≤ |x - q| + 1 / 2 ^ k := by
  have h1 : rdyK k q ≤ q := by
    unfold rdyK
    rw [div_le_iff₀ (by positivity)]
    exact Int.floor_le _
  have h2 : q - 1 / 2 ^ k ≤ rdyK k q := by
    unfold rdyK
    rw [show q - 1 / 2 ^ k = (q * 2 ^ k - 1) / 2 ^ k by field_simp]
    exact div_le_div_of_nonneg_right (by linarith [Int.lt_floor_add_one (q * 2 ^ k)])
      (by positivity)
  have h1' : ((rdyK k q : ℚ) : ℝ) ≤ q := by exact_mod_cast h1
  have h2' : ((q - 1 / 2 ^ k : ℚ) : ℝ) ≤ rdyK k q := by exact_mod_cast h2
  push_cast at h2'
  have := abs_sub_le x (q : ℝ) (rdyK k q : ℚ)
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (q : ℝ) - (rdyK k q : ℚ))] at this
  linarith

private theorem erfcxTayGo_ok {c : ℚ} (hc : 0 < c) (k : ℕ) :
    ∀ (m j : ℕ) (p q : ℚ × ℚ), 1 ≤ j → |erfcxA c (j - 1) - p.1| ≤ p.2 →
      |erfcxA c j - q.1| ≤ q.2 → TayOK (erfcxA c) (j + 1) (erfcxTayGo c k m j p q)
  | 0, _, _, _, _, _, _ => trivial
  | m + 1, j, p, q, hj, hp, hq => by
    have hcr : (0 : ℝ) < c := by exact_mod_cast hc
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hp
    have hrec := erfcxA_succ_succ hcr i
    have hv : |erfcxA c (i + 1 + 1) -
        ((rdyK k ((2 * c * q.1 + 2 * p.1) / ((i + 1 : ℕ) + 1)) : ℚ) : ℝ)| ≤
        (((2 * c * q.2 + 2 * p.2) / ((i + 1 : ℕ) + 1) + 1 / 2 ^ k : ℚ) : ℝ) := by
      refine (abs_sub_rdyK_le k _).trans ?_
      have hi : (0 : ℝ) < (i : ℝ) + 2 := by positivity
      have e : erfcxA c (i + 1 + 1) - (((2 * c * q.1 + 2 * p.1) / ((i + 1 : ℕ) + 1) : ℚ) : ℝ) =
          (2 * c * (erfcxA c (i + 1) - q.1) + 2 * (erfcxA c i - p.1)) / ((i : ℝ) + 2) := by
        have hi' : (i : ℝ) + 1 + 1 ≠ 0 := by positivity
        push_cast
        field_simp
        rw [show i + 1 + 1 = i + 2 from rfl]
        linear_combination ((i : ℝ) + 2) * hrec
      rw [e, abs_div, abs_of_pos hi]
      push_cast
      have t := abs_add_le (2 * c * (erfcxA c (i + 1) - q.1)) (2 * (erfcxA c i - p.1))
      have t1 : |2 * (c : ℝ) * (erfcxA c (i + 1) - q.1)| = 2 * c * |erfcxA c (i + 1) - q.1| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * c)]
      have t2 : |2 * (erfcxA c i - p.1)| = 2 * |erfcxA c i - p.1| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have t3 : 2 * (c : ℝ) * |erfcxA c (i + 1) - q.1| ≤ 2 * c * q.2 := by gcongr
      have : |2 * c * (erfcxA c (i + 1) - q.1) + 2 * (erfcxA c i - p.1)| ≤
          2 * c * q.2 + 2 * p.2 := by linarith
      rw [show ((i : ℝ) + 1 + 1) = (i : ℝ) + 2 by ring]
      gcongr
    refine ⟨hv, ?_⟩
    exact erfcxTayGo_ok hc k m (i + 1 + 1) q _ (by omega) (by simpa using hq) hv

theorem erfcxTay_ok {c : ℚ} (hc : 0 < c) (n N k : ℕ) :
    TayOK (erfcxA c) 0 (erfcxTay c n N k) := by
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  set A := enclMidK k (Enclosure.erfcx c n) with hA
  set B := enclMidK k (erfK0Encl n) with hB
  have hA1 : |erfcxA c 0 - A.1| ≤ A.2 := by
    rw [erfcxA_zero]; exact abs_sub_enclMidK k ((Enclosure.converges_erfcx c).contains n)
  have hB1 : |2 / √Real.pi - B.1| ≤ B.2 := abs_sub_enclMidK k (erfK0Encl_contains n)
  have h1 : |erfcxA c 1 - ((rdyK k (2 * c * A.1 - B.1) : ℚ) : ℝ)| ≤
      ((2 * c * A.2 + B.2 + 1 / 2 ^ k : ℚ) : ℝ) := by
    refine (abs_sub_rdyK_le k _).trans ?_
    rw [erfcxA_one hcr]
    have e : 2 * c * erfcxA c 0 - 2 / √Real.pi - ((2 * c * A.1 - B.1 : ℚ) : ℝ) =
        2 * c * (erfcxA c 0 - A.1) - (2 / √Real.pi - B.1) := by push_cast; ring
    rw [e]
    have t := abs_sub (2 * c * (erfcxA c 0 - A.1)) (2 / √Real.pi - B.1)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * c)] at t
    push_cast
    have : (2 * c : ℝ) * |erfcxA c 0 - A.1| ≤ 2 * c * A.2 := by gcongr
    linarith
  refine ⟨hA1, h1, ?_⟩
  exact erfcxTayGo_ok hc k (N - 1) 1 A _ le_rfl (by simpa using hA1) h1

/-! ## The sum -/

/-- `Σ_j e_j·r^j`. -/
def tayErr (r : ℚ) : List (ℚ × ℚ) → ℚ
  | [] => 0
  | t :: T => t.2 + r * tayErr r T

theorem abs_pv_sub_sum_le_tayErr {a : ℕ → ℝ} {r : ℚ} {h : ℝ} (hh : |h| ≤ r) :
    ∀ (T : List (ℚ × ℚ)) (i : ℕ), TayOK a i T →
      |pv (T.map Prod.fst) h - ∑ j ∈ Finset.range T.length, a (i + j) * h ^ j| ≤ tayErr r T
  | [], _, _ => by simp [tayErr]
  | t :: T, i, hT => by
    have ih := abs_pv_sub_sum_le_tayErr hh T (i + 1) hT.2
    simp only [List.map_cons, pv_cons, List.length_cons, tayErr]
    rw [Finset.sum_range_succ']
    simp only [add_zero, pow_zero, mul_one]
    have e : ∑ j ∈ Finset.range T.length, a (i + (j + 1)) * h ^ (j + 1) =
        h * ∑ j ∈ Finset.range T.length, a (i + 1 + j) * h ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [show i + (j + 1) = i + 1 + j by ring]; ring
    rw [e]; push_cast
    have e2 : (t.1 : ℝ) + h * pv (T.map Prod.fst) h -
        (h * ∑ j ∈ Finset.range T.length, a (i + 1 + j) * h ^ j + a i) =
        (t.1 - a i) + h * (pv (T.map Prod.fst) h -
          ∑ j ∈ Finset.range T.length, a (i + 1 + j) * h ^ j) := by ring
    rw [e2]
    have h1 := abs_add_le ((t.1 : ℝ) - a i) (h * (pv (T.map Prod.fst) h -
      ∑ j ∈ Finset.range T.length, a (i + 1 + j) * h ^ j))
    rw [abs_mul] at h1
    have h2 := mul_le_mul hh ih (abs_nonneg _) ((abs_nonneg h).trans hh)
    have h3 : |(t.1 : ℝ) - a i| ≤ t.2 := by rw [abs_sub_comm]; exact hT.1
    linarith

/-! ## The check -/

theorem inv_sqrt_pi_le : 1 / √Real.pi ≤ 5643 / 10000 := by
  have hp := Real.pi_gt_d4
  have h1 : (10000 / 5643 : ℝ) ≤ √Real.pi := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; norm_num at hp ⊢; linarith
  rw [div_le_iff₀ (Real.sqrt_pos.2 Real.pi_pos)]
  calc (1 : ℝ) = 5643 / 10000 * (10000 / 5643) := by norm_num
    _ ≤ _ := by gcongr

/-- **The bound on a cell**: `|P(h) - erfcx (c + h)|` for `|h| ≤ r < c`: `P` minus the centres of
the coefficients bounded on `m` pieces of `[-r, r]` (`Mathri.Real.pbnd`), the coefficients' radii,
and the remainder. -/
def erfcxChk (c r : ℚ) (P : List ℚ) (n N k m : ℕ) : ℚ :=
  let T := erfcxTay c n N k
  pbnd (padd P (psmul (-1) (T.map Prod.fst))) (-r) (2 * r / m) m + tayErr r T +
    (r / (c - r)) ^ (N + 1) * (5643 / 10000) / (c - r)

theorem abs_sub_erfcx_le_chk {c r : ℚ} (hcr : 0 < c - r) {P : List ℚ} {n N k m : ℕ} (hN : 0 < N)
    (hm : 0 < m) {h : ℝ} (hh : |h| ≤ r) : |pv P h - erfcx (c + h)| ≤ erfcxChk c r P n N k m := by
  have hr : (0 : ℝ) ≤ r := (abs_nonneg h).trans hh
  have hr' : (0 : ℚ) ≤ r := by exact_mod_cast hr
  have hc : (0 : ℚ) < c := by linarith
  have hcr' : (0 : ℝ) < (c : ℝ) - r := by exact_mod_cast hcr
  set T := erfcxTay c n N k with hTd
  have hT := erfcxTay_ok hc n N k
  have hd := abs_pv_sub_sum_le_tayErr hh _ 0 hT
  rw [← hTd, length_erfcxTay c n hN k] at hd
  simp only [zero_add] at hd
  set D := padd P (psmul (-1) (T.map Prod.fst)) with hD
  have hpb : |pv D h| ≤ pbnd D (-r) (2 * r / m) m := by
    have hw : (0 : ℚ) ≤ 2 * r / m := by positivity
    refine abs_pv_le_pbnd _ hw m (-r) ?_ ?_
    · push_cast; linarith only [neg_abs_le h, hh]
    · have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      push_cast; field_simp; linarith only [le_abs_self h, hh]
  have hDv : pv D h = pv P h - pv (T.map Prod.fst) h := by
    simp only [hD, pv_padd, pv_psmul]; push_cast; ring
  have hrem := abs_erfcx_sub_taylor (c := c) (r := r) hcr' hh (N + 1)
  simp only [erfcxChk, ← hTd, ← hD]; push_cast
  have e : ((r : ℝ) / (c - r)) ^ (N + 1) * (5643 / 10000) / (c - r) =
      5643 / 10000 * (r ^ (N + 1) / (c - r) ^ (N + 1 + 1)) := by
    rw [div_pow]; field_simp; ring
  rw [e]
  have h5 : 1 / √Real.pi * ((r : ℝ) ^ (N + 1) / (c - r) ^ (N + 1 + 1)) ≤
      5643 / 10000 * (r ^ (N + 1) / (c - r) ^ (N + 1 + 1)) :=
    mul_le_mul_of_nonneg_right inv_sqrt_pi_le (by positivity)
  set S := ∑ j ∈ Finset.range (N + 1), erfcxA c j * h ^ j
  have e3 : pv P h - erfcx (c + h) =
      pv D h + (pv (T.map Prod.fst) h - S) - (erfcx (c + h) - S) := by rw [hDv]; ring
  rw [e3]
  have t1 := abs_sub (pv D h + (pv (T.map Prod.fst) h - S)) (erfcx (c + h) - S)
  have t2 := abs_add_le (pv D h) (pv (T.map Prod.fst) h - S)
  linarith

end Mathri.Real
