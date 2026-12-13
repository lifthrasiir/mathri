/-
What a passing `Mathri.LaneGeo.checkT` says about real numbers: the lanes of a block enclose
`2^P·tanh z / 2^(E - 150)`.

* `powRows_inv`: the rows of `powRows` enclose `2^P·(w^k - 1)^n`.
* `iter_fl_le`, `le_iter_cl`, `pcoef_enc`: the scalars of the rows and of `tview`.
-/
module

public import Mathri.F32.LaneTanh
import Mathri.F32.HypPt
public import Mathri.F32.ExpEncReal
public import Mathri.F32.ScalePt

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics.Packed
open Mathri.LaneGeo

/-! ## Packed rows -/

section Packed

variable {W : ℕ}

theorem row_const (hW : 1 ≤ W) {c : ℕ} (hc : c < 2 ^ W) (n : ℕ) :
    Row W n (fun _ => c) (ones W n * c) := by
  refine ⟨?_, fun k hk => by rw [lane_const hW hc, ite_pos' hk]⟩
  have h1 := ones_mul W n
  have : ones W n * c ≤ ones W n * (2 ^ W - 1) := Nat.mul_le_mul_left _ (by omega)
  have := Nat.two_pow_pos (W * n)
  omega

private theorem row_zero (n : ℕ) : Row W n (fun _ => 0) 0 :=
  ⟨Nat.two_pow_pos _, fun k _ => lane_zero' k⟩

theorem row_rsum (hW : 1 ≤ W) {n T : ℕ} {F : ℕ → ℕ} {f : ℕ → ℕ → ℕ} :
    ∀ K : ℕ, K * 2 ^ T ≤ 2 ^ W → (∀ i < K, Row W n (f i) (F i)) →
      (∀ i < K, ∀ k < n, f i k < 2 ^ T) →
      Row W n (fun k => rsum (fun i => f i k) K) (rsum F K) ∧
        ∀ k < n, rsum (fun i => f i k) K ≤ K * 2 ^ T
  | 0, _, _, _ => ⟨⟨Nat.two_pow_pos _, fun k _ => by simp [rsum]⟩,
      fun k _ => by simp [rsum]⟩
  | K + 1, hK, hF, hb => by
    have hK' : K * 2 ^ T ≤ 2 ^ W := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ K)) hK
    obtain ⟨r, rb⟩ := row_rsum hW K hK' (fun i hi => hF i (by omega)) (fun i hi => hb i (by omega))
    rw [Nat.succ_mul] at hK
    have hlt : ∀ k < n, rsum (fun i => f i k) K + f K k < 2 ^ W := fun k hk => by
      have := rb k hk; have := hb K (by omega) k hk; omega
    refine ⟨row_add hW r (hF K (by omega)) hlt, fun k hk => ?_⟩
    have := rb k hk; have := hb K (by omega) k hk
    show rsum (fun i => f i k) K + f K k ≤ (K + 1) * 2 ^ T
    rw [Nat.succ_mul]; omega

theorem row_lane {n u : ℕ} (hu : u < 2 ^ (W * n)) : Row W n (fun k => lane W k u) u :=
  ⟨hu, fun _ _ => rfl⟩

end Packed

/-! ## Scalars -/

private theorem iter_fl_le {P c : ℕ} {C : ℝ} (hC : 0 ≤ C) (hc : (c : ℝ) ≤ 2 ^ P * C) :
    ∀ (m x : ℕ) (X : ℝ), 0 ≤ X → (x : ℝ) ≤ 2 ^ P * X →
      (iter (fl P) c m x : ℝ) ≤ 2 ^ P * (X * C ^ m)
  | 0, x, X, _, hx => by simpa [iter] using hx
  | m + 1, x, X, hX, hx => by
    have h := iter_fl_le hC hc m _ (X * C) (mul_nonneg hX hC) (fl_le_mul hX hx hc)
    simp only [iter]
    calc _ ≤ _ := h
      _ = _ := by ring

private theorem le_iter_cl {P c : ℕ} {C : ℝ} (hC : 0 ≤ C) (hc : 2 ^ P * C ≤ (c : ℝ)) :
    ∀ (m x : ℕ) (X : ℝ), 2 ^ P * X ≤ (x : ℝ) →
      2 ^ P * (X * C ^ m) ≤ (iter (cl P) c m x : ℝ)
  | 0, x, X, hx => by simpa [iter] using hx
  | m + 1, x, X, hx => by
    have h := le_iter_cl hC hc m _ (X * C) (mul_le_cl hC hx hc)
    simp only [iter]
    calc _ = _ := by ring
      _ ≤ _ := h

private theorem iter_mono {P : ℕ} {c d : ℕ} (hcd : c ≤ d) :
    ∀ (m x y : ℕ), x ≤ y → iter (fl P) c m x ≤ iter (cl P) d m y
  | 0, x, y, h => h
  | m + 1, x, y, h => by
    simp only [iter]
    refine iter_mono hcd m _ _ ?_
    have h1 : fl P x c ≤ fl P y d := by
      unfold fl; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_right (Nat.mul_le_mul h hcd)
    have h2 : fl P y d ≤ cl P y d := by
      unfold fl cl; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_right (Nat.le_add_right _ _)
    omega

/-- The coefficients of the rows: `2^P·C(n,k)·ρ^k·(ρ - 1)^(n-k)`. -/
private theorem pcoef_enc {P rl rh : ℕ} {ρ : ℝ} (h1 : 2 ^ P ≤ rl) (hl : (rl : ℝ) ≤ 2 ^ P * ρ)
    (hh : 2 ^ P * ρ ≤ (rh : ℝ)) (n k : ℕ) :
    (pcoef (fl P) P rl n k : ℝ) ≤ 2 ^ P * ((n.choose k : ℝ) * ρ ^ k * (ρ - 1) ^ (n - k)) ∧
      2 ^ P * ((n.choose k : ℝ) * ρ ^ k * (ρ - 1) ^ (n - k)) ≤ (pcoef (cl P) P rh n k : ℝ) := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have h1' : (2 : ℝ) ^ P ≤ rl := by exact_mod_cast h1
  have hρ1 : 1 ≤ ρ := by
    by_contra h; rw [not_le] at h
    have : 2 ^ P * ρ < 2 ^ P * 1 := mul_lt_mul_of_pos_left h hP
    linarith only [this, h1', hl]
  have hρ0 : 0 ≤ ρ := by linarith only [hρ1]
  have hδ0 : 0 ≤ ρ - 1 := by linarith only [hρ1]
  have hp2 : (pow2 P : ℕ) = 2 ^ P := pow2_eq P
  have dl : ((rl - pow2 P : ℕ) : ℝ) ≤ 2 ^ P * (ρ - 1) := by
    rw [hp2, Nat.cast_sub h1]; push_cast; linarith only [hl]
  have dh : 2 ^ P * (ρ - 1) ≤ ((rh - pow2 P : ℕ) : ℝ) := by
    have h1'' : 2 ^ P ≤ rh := by
      have : (2 : ℝ) ^ P ≤ rh := by nlinarith only [hρ1, hh, hP]
      exact_mod_cast this
    rw [hp2, Nat.cast_sub h1'']; push_cast; linarith only [hh]
  have c0 : ((n.choose k * pow2 P : ℕ) : ℝ) = 2 ^ P * (n.choose k : ℝ) := by
    rw [hp2]; push_cast; ring
  unfold pcoef
  constructor
  · have a := iter_fl_le hρ0 hl k (n.choose k * pow2 P) (n.choose k) (Nat.cast_nonneg _) c0.le
    have b := iter_fl_le hδ0 dl (n - k) _ _ (by positivity) a
    calc _ ≤ _ := b
      _ = _ := by ring
  · have a := le_iter_cl hρ0 hh k (n.choose k * pow2 P) (n.choose k) c0.ge
    have b := le_iter_cl hδ0 dh (n - k) _ _ a
    calc _ = _ := by ring
      _ ≤ _ := b

private theorem pcoef_le {P rl rh : ℕ} (hr : rl ≤ rh) (n k : ℕ) :
    pcoef (fl P) P rl n k ≤ pcoef (cl P) P rh n k :=
  iter_mono (Nat.sub_le_sub_right hr _) _ _ _ (iter_mono hr _ _ _ le_rfl)

/-! ## The rows of the powers -/

theorem getD_zipWith {f : ℕ → ℕ → ℕ} {l1 l2 : List ℕ} {i : ℕ} (h1 : i < l1.length)
    (h2 : i < l2.length) : (List.zipWith f l1 l2).getD i 0 = f (l1.getD i 0) (l2.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, h1, h2]

theorem getD_map_range {g : ℕ → ℕ} {D i : ℕ} (h : i < D) :
    ((List.range D).map g).getD i 0 = g i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem all_getD {p : ℕ → Bool} {l : List ℕ} (h : l.all p = true) {i : ℕ} (hi : i < l.length) :
    p (l.getD i 0) = true := by
  have := List.all_eq_true.1 h _ (List.getElem_mem hi)
  simpa [List.getD_eq_getElem?_getD, hi] using this

theorem rsum_eq (f : ℕ → ℕ) : ∀ K, rsum f K = ∑ i ∈ Finset.range K, f i
  | 0 => rfl
  | K + 1 => by rw [rsum, rsum_eq f K, Finset.sum_range_succ]

/-- The rows `los, his` of `m` lanes enclose `2^P·(w^k - 1)^(i+1)`, `i < D`, below `2^B`. -/
def PowInv (W P B D : ℕ) (w : ℝ) (m : ℕ) (los his : List ℕ) : Prop :=
  los.length = D ∧ his.length = D ∧ ∀ i < D,
    los.getD i 0 < 2 ^ (W * m) ∧ his.getD i 0 < 2 ^ (W * m) ∧ ∀ k < m,
      lane W k (los.getD i 0) < 2 ^ B ∧ lane W k (his.getD i 0) < 2 ^ B ∧
      (lane W k (los.getD i 0) : ℝ) ≤ 2 ^ P * (w ^ k - 1) ^ (i + 1) ∧
      2 ^ P * (w ^ k - 1) ^ (i + 1) ≤ lane W k (his.getD i 0)

/-- The rows `los, his` of `m` lanes, `D` of each, have their lanes below `2^B`. -/
def RowsLt (W B D m : ℕ) (los his : List ℕ) : Prop :=
  ∀ i < D, los.getD i 0 < 2 ^ (W * m) ∧ his.getD i 0 < 2 ^ (W * m) ∧ ∀ k < m,
    lane W k (los.getD i 0) < 2 ^ B ∧ lane W k (his.getD i 0) < 2 ^ B

private theorem PowInv.lt {W P B D : ℕ} {w : ℝ} {m : ℕ} {los his : List ℕ}
    (h : PowInv W P B D w m los his) : RowsLt W B D m los his := fun i hi =>
  ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1, fun k hk => ⟨((h.2.2 i hi).2.2 k hk).1,
    ((h.2.2 i hi).2.2 k hk).2.1⟩⟩

/-- `(X·ρ + ρ - 1)^n` by the binomial theorem, its terms as the rows add them. -/
private theorem binom_rows (X ρ : ℝ) (n : ℕ) :
    (X * ρ + (ρ - 1)) ^ n = (n.choose 0 : ℝ) * ρ ^ 0 * (ρ - 1) ^ (n - 0) +
      ∑ t ∈ Finset.range n, X ^ (t + 1) * ((n.choose (t + 1) : ℝ) * ρ ^ (t + 1) * (ρ - 1) ^ (n - (t + 1))) := by
  rw [add_pow, Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_pow]; ring

/-- The upper half of a row of powers: its lanes and their enclosure. -/
private theorem upRow_spec {W P B Q D m : ℕ} (hW1 : 1 ≤ W) (hBQ : B + Q + 9 ≤ W) (hPB : P + 1 ≤ B)
    (hD : D ≤ 200) {w : ℝ} (hw : 1 ≤ w) {los his : List ℕ} (hI : PowInv W P B D w m los his)
    {rl rh : ℕ} (h1 : 2 ^ P ≤ rl) (hl : (rl : ℝ) ≤ 2 ^ P * w ^ m) (hh : 2 ^ P * w ^ m ≤ (rh : ℝ))
    (hcq : ∀ i < D, ∀ k < i + 2, pcoef (cl P) P rh (i + 1) k < 2 ^ Q) {n : ℕ} (hn1 : 1 ≤ n)
    (hnD : n ≤ D) :
    upRow W P m (fl P) (rowFl W P m) los rl n < 2 ^ (W * m) ∧
      upRow W P m (cl P) (rowCl W P m) his rh n < 2 ^ (W * m) ∧
      ∀ k < m, (lane W k (upRow W P m (fl P) (rowFl W P m) los rl n) : ℝ) ≤
          2 ^ P * (w ^ (k + m) - 1) ^ n ∧
        2 ^ P * (w ^ (k + m) - 1) ^ n ≤ lane W k (upRow W P m (cl P) (rowCl W P m) his rh n) := by
  obtain ⟨hll, hhl, hI⟩ := hI
  set ρ := w ^ m with hρdef
  have hrlh : rl ≤ rh := by exact_mod_cast hl.trans hh
  have hQ : ∀ k ≤ n, pcoef (cl P) P rh n k < 2 ^ Q := fun k hk => by
    have := hcq (n - 1) (by omega) k (by omega); rwa [Nat.sub_add_cancel hn1] at this
  have hQl : ∀ k ≤ n, pcoef (fl P) P rl n k < 2 ^ Q := fun k hk =>
    lt_of_le_of_lt (pcoef_le hrlh n k) (hQ k hk)
  have hPW : P ≤ W := by omega
  have hBQW : 2 ^ (B + Q) * 2 ^ 9 ≤ 2 ^ W := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hBQ' : ∀ {x c : ℕ}, x < 2 ^ B → c < 2 ^ Q → x * c < 2 ^ (B + Q) := fun hx hc => by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul'' hx hc
  have hfl_lt : ∀ {x c : ℕ}, x < 2 ^ B → c < 2 ^ Q → fl P x c < 2 ^ (B + Q) := fun hx hc => by
    unfold fl; rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (hBQ' hx hc)
  have hcl_lt : ∀ {x c : ℕ}, x < 2 ^ B → c < 2 ^ Q → cl P x c < 2 ^ (B + Q) := @fun x c hx hc => by
    unfold cl; rw [Nat.shiftRight_eq_div_pow, pow2_eq]
    have h0 := hBQ' hx hc
    have h3 : x * c + (2 ^ P - 1) < (x * c + 1) * 2 ^ P := by
      rw [Nat.add_mul, one_mul]
      have := Nat.le_mul_of_pos_right (x * c) (Nat.two_pow_pos P)
      have := Nat.one_le_two_pow (n := P)
      omega
    have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 h3
    omega
  -- the terms of the lower and upper rows
  have hrow : ∀ t < n, Row W m (fun k => lane W k (los.getD t 0)) (los.getD t 0) ∧
      Row W m (fun k => lane W k (his.getD t 0)) (his.getD t 0) := fun t ht =>
    ⟨row_lane (hI t (by omega)).1, row_lane (hI t (by omega)).2.1⟩
  have hmulW : ∀ {x c : ℕ}, x < 2 ^ B → c < 2 ^ Q → x * c + (2 ^ P - 1) < 2 ^ W := fun hx hc => by
    have := hBQ' hx hc
    have hP2 : 2 ^ P ≤ 2 ^ (B + Q) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have tl : ∀ t < n, Row W m (fun k => fl P (lane W k (los.getD t 0)) (pcoef (fl P) P rl n (t + 1)))
      (rowFl W P m (los.getD t 0) (pcoef (fl P) P rl n (t + 1))) := fun t ht =>
    row_fl hW1 hPW (hrow t ht).1 fun k hk => by
      have := hmulW ((hI t (by omega)).2.2 k hk).1 (hQl (t + 1) (by omega)); omega
  have th : ∀ t < n, Row W m (fun k => cl P (lane W k (his.getD t 0)) (pcoef (cl P) P rh n (t + 1)))
      (rowCl W P m (his.getD t 0) (pcoef (cl P) P rh n (t + 1))) := fun t ht =>
    row_cl hW1 hPW (hrow t ht).2 fun k hk =>
      hmulW ((hI t (by omega)).2.2 k hk).2.1 (hQ (t + 1) (by omega))
  have hnT : n * 2 ^ (B + Q) ≤ 2 ^ W := by
    have : n * 2 ^ (B + Q) ≤ 2 ^ 9 * 2 ^ (B + Q) := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨sl, slb⟩ := row_rsum hW1 n hnT tl fun t ht k hk =>
    hfl_lt ((hI t (by omega)).2.2 k hk).1 (hQl (t + 1) (by omega))
  obtain ⟨sh, shb⟩ := row_rsum hW1 n hnT th fun t ht k hk =>
    hcl_lt ((hI t (by omega)).2.2 k hk).2.1 (hQ (t + 1) (by omega))
  have hQW : 2 ^ Q < 2 ^ W := Nat.pow_lt_pow_right (by decide) (by omega)
  have c0l := row_const hW1 (lt_trans (hQl 0 (by omega)) hQW) m
  have c0h := row_const hW1 (lt_trans (hQ 0 (by omega)) hQW) m
  have hsum : ∀ {a s : ℕ}, a < 2 ^ Q → s ≤ n * 2 ^ (B + Q) → a + s < 2 ^ W := fun ha hs => by
    have hQ2 : 2 ^ Q ≤ 2 ^ (B + Q) := Nat.pow_le_pow_right (by decide) (by omega)
    have : n * 2 ^ (B + Q) ≤ 200 * 2 ^ (B + Q) := Nat.mul_le_mul_right _ (by omega)
    omega
  have rl' := row_add hW1 c0l sl fun k hk => hsum (hQl 0 (by omega)) (slb k hk)
  have rh' := row_add hW1 c0h sh fun k hk => hsum (hQ 0 (by omega)) (shb k hk)
  refine ⟨rl'.1, rh'.1, fun k hk => ?_⟩
  unfold upRow
  rw [rl'.2 k hk, rh'.2 k hk]
  dsimp only
  -- the real enclosure
  have hρ1 : 1 ≤ ρ := one_le_pow₀ hw
  have hX0 : 0 ≤ w ^ k - 1 := by linarith only [one_le_pow₀ (n := k) hw]
  have ew : w ^ (k + m) - 1 = (w ^ k - 1) * ρ + (ρ - 1) := by rw [hρdef, pow_add]; ring
  have hc := pcoef_enc h1 hl hh
  rw [ew, binom_rows]
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  rw [mul_add, Finset.mul_sum]
  push_cast [rsum_eq]
  constructor
  · refine add_le_add (hc n 0).1 (Finset.sum_le_sum fun t ht => ?_)
    have ht' := Finset.mem_range.1 ht
    exact fl_le_mul (pow_nonneg hX0 _) ((hI t (by omega)).2.2 k hk).2.2.1 (hc n (t + 1)).1
  · refine add_le_add (hc n 0).2 (Finset.sum_le_sum fun t ht => ?_)
    have ht' := Finset.mem_range.1 ht
    have hc0 : 0 ≤ (n.choose (t + 1) : ℝ) * ρ ^ (t + 1) * (ρ - 1) ^ (n - (t + 1)) := by
      have : 0 ≤ ρ - 1 := by linarith only [hρ1]
      positivity
    exact mul_le_cl hc0 ((hI t (by omega)).2.2 k hk).2.2.2 (hc n (t + 1)).2

private theorem powRows_false (W P B Q D : ℕ) : ∀ (cs : List (ℕ × ℕ)) (m : ℕ) (los his : List ℕ),
    (powRows W P B Q D cs m los his false).2.2 = false
  | (rl, rh) :: cs, m, los, his => by simp [powRows, powRows_false W P B Q D cs]
  | [], _, _, _ => by simp [powRows]

/-- **The rows of `powRows`**: from `m` lanes, with `cs` enclosing `2^P·w^(m·2^i)`. -/
private theorem powRows_inv {W P B Q D : ℕ} (hW1 : 1 ≤ W) (hBQ : B + Q + 9 ≤ W) (hPB : P + 1 ≤ B)
    (hD : D ≤ 200) {w : ℝ} (hw : 1 ≤ w) :
    ∀ (cs : List (ℕ × ℕ)) (m : ℕ) (los his : List ℕ) (ok : Bool),
      (∀ i < cs.length, ((cs.getD i (0, 0)).1 : ℝ) ≤ 2 ^ P * w ^ (m * 2 ^ i) ∧
        2 ^ P * w ^ (m * 2 ^ i) ≤ (cs.getD i (0, 0)).2) →
      PowInv W P B D w m los his → (powRows W P B Q D cs m los his ok).2.2 = true →
      PowInv W P B D w (m * 2 ^ cs.length) (powRows W P B Q D cs m los his ok).1
        (powRows W P B Q D cs m los his ok).2.1
  | [], m, los, his, ok, _, hI, _ => by simpa [powRows] using hI
  | (rl, rh) :: cs, m, los, his, ok, hcs, hI, h => by
    simp only [powRows] at h ⊢
    cases ok
    · simp only [Bool.false_and] at h; rw [powRows_false] at h; exact absurd h (by decide)
    have hok : (Nat.ble (pow2 P) rl && ((List.range D).map fun i =>
          upRow W P m (fl P) (rowFl W P m) los rl (i + 1)).all (small W B m) &&
        ((List.range D).map fun i => upRow W P m (cl P) (rowCl W P m) his rh (i + 1)).all
          (small W B m) &&
        (List.range D).all fun i => (List.range (i + 2)).all fun k =>
          Nat.blt (pcoef (cl P) P rh (i + 1) k) (pow2 Q)) = true := by
      by_contra hne
      rw [Bool.not_eq_true] at hne
      rw [Bool.true_and, hne, powRows_false] at h
      exact absurd h (by decide)
    rw [Bool.true_and] at h
    simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range, Nat.blt_eq,
      pow2_eq] at hok
    obtain ⟨⟨⟨h1, hsl⟩, hsh⟩, hcq⟩ := hok
    have hc0 := hcs 0 (by simp)
    simp only [List.getD_cons_zero, pow_zero, Nat.mul_one] at hc0
    have hcq' : ∀ i < D, ∀ k < i + 2, pcoef (cl P) P rh (i + 1) k < 2 ^ Q := fun i hi k hk =>
      hcq i hi k hk
    obtain ⟨hll, hhl, hI'⟩ := hI
    have hIx : PowInv W P B D w m los his := ⟨hll, hhl, hI'⟩
    have IH := powRows_inv hW1 hBQ hPB hD hw cs (2 * m)
      (List.zipWith (fun a u => a + (u <<< (W * m))) los
        ((List.range D).map fun i => upRow W P m (fl P) (rowFl W P m) los rl (i + 1)))
      (List.zipWith (fun a u => a + (u <<< (W * m))) his
        ((List.range D).map fun i => upRow W P m (cl P) (rowCl W P m) his rh (i + 1))) _ (fun i hi => by
        have := hcs (i + 1) (by simp; omega)
        simp only [List.getD_cons_succ] at this
        rw [show 2 * m * 2 ^ i = m * 2 ^ (i + 1) by rw [pow_succ]; ring]; exact this)
      ⟨by simp [hll], by simp [hhl], fun i hi => ?_⟩ h
    · rw [show m * 2 ^ (List.length ((rl, rh) :: cs)) = 2 * m * 2 ^ cs.length by
        simp [pow_succ]; ring]
      exact IH
    · -- the doubled rows
      have hsp := upRow_spec hW1 hBQ hPB hD hw hIx h1 hc0.1 hc0.2 hcq' (n := i + 1) (by omega)
        (by omega)
      have hl1 : i < los.length := by omega
      have hl2 : i < ((List.range D).map fun i => upRow W P m (fl P) (rowFl W P m) los rl (i + 1)).length := by simp; omega
      have hh1 : i < his.length := by omega
      have hh2 : i < ((List.range D).map fun i => upRow W P m (cl P) (rowCl W P m) his rh (i + 1)).length := by simp; omega
      rw [getD_zipWith hl1 hl2, getD_zipWith hh1 hh2, getD_map_range hi, getD_map_range hi]
      obtain ⟨a1, a2, a3⟩ := hI' i hi
      have sl := small_sound hW1 (by omega) (hsl _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
      have sh := small_sound hW1 (by omega) (hsh _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
      refine ⟨append_lt a1 hsp.1, append_lt a2 hsp.2.1, fun k hk => ?_⟩
      rw [lane_append a1, lane_append a2]
      by_cases hkm : k < m
      · simp only [hkm, ↓reduceIte]; exact a3 k hkm
      · simp only [hkm, ↓reduceIte]
        have hk' : k - m < m := by omega
        obtain ⟨e1, e2⟩ := hsp.2.2 (k - m) hk'
        rw [Nat.sub_add_cancel (by omega)] at e1 e2
        exact ⟨sl _ hk', sh _ hk', e1, e2⟩

/-! ## A block -/

section Block

variable {W : ℕ}

/-- `parSum`'s lanes: the sum of the terms of parity `par`, with `op` on the lanes. -/
def parLane (D par : ℕ) (op : ℕ → ℕ → ℕ) (W : ℕ) (rs cf : List ℕ) (k : ℕ) : ℕ :=
  rsum (fun i => if i % 2 = par then op (lane W k (rs.getD i 0)) (cf.getD i 0) else 0) D

private theorem fl_le_prod (P a c : ℕ) : fl P a c ≤ a * c := by
  unfold fl; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _

private theorem cl_le_prod (P a c : ℕ) : cl P a c ≤ a * c := by
  unfold cl; rw [Nat.shiftRight_eq_div_pow, pow2_eq]
  have h3 : a * c + (2 ^ P - 1) < (a * c + 1) * 2 ^ P := by
    rw [Nat.add_mul, one_mul]
    have := Nat.le_mul_of_pos_right (a * c) (Nat.two_pow_pos P)
    have := Nat.one_le_two_pow (n := P)
    omega
  have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 h3
  omega

private theorem getD_lt_of_all {l : List ℕ} {b : ℕ} (hb : 0 < b) (h : l.all (Nat.blt · b) = true)
    (i : ℕ) : l.getD i 0 < b := by
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge i l.length with hi | hi
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]
    have := List.all_eq_true.1 h _ (List.getElem_mem hi)
    simpa using this
  · rw [List.getElem?_eq_none hi]; exact hb

private theorem parSum_row (hW : 1 ≤ W) {P Q D m par : ℕ} (hW9 : P + 1 + Q + 9 ≤ W) (hD : D ≤ 200)
    {rs cf : List ℕ} (hrs : ∀ i < D, rs.getD i 0 < 2 ^ (W * m))
    (hrb : ∀ i < D, ∀ k < m, lane W k (rs.getD i 0) < 2 ^ (P + 1))
    (has : ∀ i, cf.getD i 0 < 2 ^ Q) (lo : Bool) :
    Row W m (parLane D par (if lo then fl P else cl P) W rs cf)
        (parSum D par (if lo then rowFl W P m else rowCl W P m) rs cf) ∧
      ∀ k < m, parLane D par (if lo then fl P else cl P) W rs cf k ≤ D * 2 ^ (P + 1 + Q) := by
  set T := P + 1 + Q
  have hT : ∀ {x c : ℕ}, x < 2 ^ (P + 1) → c < 2 ^ Q → x * c < 2 ^ T := fun hx hc => by
    show _ < 2 ^ (P + 1 + Q)
    rw [Nat.pow_add 2 (P + 1)]; exact Nat.mul_lt_mul'' hx hc
  have hT9 : 2 ^ T * 2 ^ 9 ≤ 2 ^ W := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hPT : 2 ^ P ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) (by omega)
  have hDT : D * 2 ^ T ≤ 2 ^ W := by
    have : D * 2 ^ T ≤ 2 ^ 9 * 2 ^ T := Nat.mul_le_mul_right _ (by omega)
    omega
  have hPW : P ≤ W := by omega
  unfold parSum parLane
  refine row_rsum hW D hDT (fun i hi => ?_) (fun i hi k hk => ?_)
  · by_cases hp : i % 2 = par
    · simp only [hp, ↓reduceIte]
      cases lo
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact row_cl hW hPW (row_lane (hrs i hi)) fun k hk => by
          have := hT (hrb i hi k hk) (has i); omega
      · simp only [↓reduceIte]
        exact row_fl hW hPW (row_lane (hrs i hi)) fun k hk => by
          have := hT (hrb i hi k hk) (has i); omega
    · simp only [hp, ↓reduceIte]; exact row_zero m
  · split
    · cases lo
      · exact lt_of_le_of_lt (cl_le_prod _ _ _) (hT (hrb i hi k hk) (has i))
      · exact lt_of_le_of_lt (fl_le_prod _ _ _) (hT (hrb i hi k hk) (has i))
    · exact Nat.two_pow_pos _

/-- The facts of `cfgOK`. -/
theorem cfgOK_facts {C : TCfg} (h : cfgOK C = true) :
    26 ≤ C.P ∧ C.P + 1 + C.Q + 9 ≤ C.W ∧ 2 * (C.P + 2) + 1 ≤ C.W ∧ C.P ≤ C.Q ∧ C.M ≤ C.P + 2 ∧
      C.K < 2 ^ (C.P + 2) ∧ C.E ≤ 150 ∧ 1 ≤ C.D ∧ C.D ≤ 200 := by
  simp only [cfgOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, pow2_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- The facts of `viewOK`. -/
private theorem viewOK_facts {C : TCfg} {m : ℕ} {los his : List ℕ} {v : TView}
    (h : viewOK C m los his v = true) :
    2 ^ (C.P - 2) + v.eps ≤ v.tLo ∧ v.tLo ≤ v.tHi ∧ v.tHi + v.eps < 2 ^ C.Q ∧
      v.aLo.all (Nat.blt · (2 ^ C.Q)) = true ∧ v.aHi.all (Nat.blt · (2 ^ C.Q)) = true ∧
      small C.W (C.P - 2) m (parSum C.D 1 (rowCl C.W C.P m) his v.aHi) = true ∧
      small C.W (C.P - 2) m (parSum C.D 1 (rowFl C.W C.P m) los v.aLo) = true := by
  simp only [viewOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, pow2_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **The lanes of a block**: the rows `blockLo`, `blockHi` hold the constant plus the terms of odd
powers minus those of even powers, with nothing cut by the subtraction. -/
theorem block_rows {C : TCfg} (hc : cfgOK C = true) {m : ℕ} {los his : List ℕ}
    (hI : RowsLt C.W (C.P + 1) C.D m los his) {v : TView}
    (hv : viewOK C m los his v = true) :
    Row C.W m (fun k => (v.tLo - v.eps + parLane C.D 0 (fl C.P) C.W los v.aLo k) -
        parLane C.D 1 (cl C.P) C.W his v.aHi k) (blockLo C m los his v) ∧
      Row C.W m (fun k => (v.tHi + v.eps + parLane C.D 0 (cl C.P) C.W his v.aHi k) -
        parLane C.D 1 (fl C.P) C.W los v.aLo k) (blockHi C m los his v) ∧
      ∀ k < m, parLane C.D 1 (cl C.P) C.W his v.aHi k < 2 ^ (C.P - 2) ∧
        parLane C.D 1 (fl C.P) C.W los v.aLo k < 2 ^ (C.P - 2) ∧
        2 ^ (C.P - 2) + v.eps ≤ v.tLo ∧ v.tLo ≤ v.tHi := by
  obtain ⟨hP, hW9, hW2, hPQ, -, -, -, -, hD⟩ := cfgOK_facts hc
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := viewOK_facts hv
  have hW : 1 ≤ C.W := by omega
  have ha1 := getD_lt_of_all (Nat.two_pow_pos _) f4
  have ha2 := getD_lt_of_all (Nat.two_pow_pos _) f5
  have pl := parSum_row hW hW9 hD (par := 0) (fun i hi => (hI i hi).1)
    (fun i hi k hk => ((hI i hi).2.2 k hk).1) ha1 true
  have ph := parSum_row hW hW9 hD (par := 0) (fun i hi => (hI i hi).2.1)
    (fun i hi k hk => ((hI i hi).2.2 k hk).2) ha2 false
  have nl := parSum_row hW hW9 hD (par := 1) (fun i hi => (hI i hi).1)
    (fun i hi k hk => ((hI i hi).2.2 k hk).1) ha1 true
  have nh := parSum_row hW hW9 hD (par := 1) (fun i hi => (hI i hi).2.1)
    (fun i hi k hk => ((hI i hi).2.2 k hk).2) ha2 false
  simp only [↓reduceIte, Bool.false_eq_true] at pl ph nl nh
  have hnh : ∀ k < m, parLane C.D 1 (cl C.P) C.W his v.aHi k < 2 ^ (C.P - 2) := fun k hk => by
    have := small_sound hW (by omega) f6 k hk; rwa [nh.1.2 k hk] at this
  have hnl : ∀ k < m, parLane C.D 1 (fl C.P) C.W los v.aLo k < 2 ^ (C.P - 2) := fun k hk => by
    have := small_sound hW (by omega) f7 k hk; rwa [nl.1.2 k hk] at this
  have hQW : 2 ^ C.Q * 2 ^ (C.P + 10) ≤ 2 ^ C.W := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hTQ : C.D * 2 ^ (C.P + 1 + C.Q) ≤ 2 ^ C.Q * 2 ^ (C.P + 9) := by
    have : C.D * 2 ^ (C.P + 1 + C.Q) ≤ 2 ^ 8 * 2 ^ (C.P + 1 + C.Q) := Nat.mul_le_mul_right _ (by omega)
    have e : 2 ^ 8 * 2 ^ (C.P + 1 + C.Q) = 2 ^ C.Q * 2 ^ (C.P + 9) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    omega
  have hP9 : 2 ^ C.Q ≤ 2 ^ C.Q * 2 ^ (C.P + 9) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have h10 : 2 ^ C.Q * 2 ^ (C.P + 10) = 2 * (2 ^ C.Q * 2 ^ (C.P + 9)) := by
    rw [show C.P + 10 = C.P + 9 + 1 by omega, pow_succ]; ring
  have cl0 := row_const hW (c := v.tLo - v.eps) (by omega) m
  have ch0 := row_const hW (c := v.tHi + v.eps) (by omega) m
  have rl := row_add hW cl0 pl.1 fun k hk => by have := pl.2 k hk; omega
  have rh := row_add hW ch0 ph.1 fun k hk => by have := ph.2 k hk; omega
  refine ⟨row_sub hW rl nh.1 fun k hk => ?_, row_sub hW rh nl.1 fun k hk => ?_,
    fun k hk => ⟨hnh k hk, hnl k hk, f1, f2⟩⟩
  · have := hnh k hk; omega
  · have := hnl k hk; omega

/-- **A passing block**, lane by lane. -/
theorem blockT_sound {C : TCfg} (hc : cfgOK C = true) {m : ℕ} {los his : List ℕ}
    (hI : RowsLt C.W (C.P + 1) C.D m los his) {ks : List ℕ} {v : TView}
    (h : blockT C m los his ks v = true) {j : ℕ} (hj : j < m) (hks : j ∉ ks) :
    viewOK C m los his v = true ∧
    LaneOK C.pt C.P C.E (lane C.W j (blockLo C m los his v)) (lane C.W j (blockHi C m los his v))
      (cl C.M (lane C.W j (blockHi C m los his v)) C.K) := by
  obtain ⟨hP, hW9, hW1, -, hMB, hK, -, -, -⟩ := cfgOK_facts hc
  simp only [blockT, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hv, hsl⟩, hsh⟩, hge1⟩, hs1⟩, hs0⟩, hs2⟩ := h
  obtain ⟨bl, bh, -⟩ := block_rows hc hI hv
  have hW : 1 ≤ C.W := by omega
  set lo := blockLo C m los his v
  set hi := blockHi C m los his v
  have rlo : Row C.W m (fun k => lane C.W k lo) lo := row_lane bl.1
  have rhi : Row C.W m (fun k => lane C.W k hi) hi := row_lane bh.1
  set B := C.P + 2
  have hlo' : ∀ k < m, lane C.W k lo < 2 ^ B := fun k hk => small_sound hW (by omega) hsl k hk
  have hhi' : ∀ k < m, lane C.W k hi < 2 ^ B := fun k hk => small_sound hW (by omega) hsh k hk
  have hBB : 2 ^ B * 2 ^ B * 2 ≤ 2 ^ C.W := by
    rw [← Nat.pow_add, ← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hMB' : 2 ^ C.M ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hMB
  have rm := row_cl hW (P := C.M) (by omega) rhi (c := C.K) fun k hk => by
    show lane C.W k hi * C.K + (2 ^ C.M - 1) < 2 ^ C.W
    have h1 := Nat.mul_lt_mul'' (hhi' k hk) hK
    have h4 : 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  have sep := fun {s : ℕ} (hs : s ≤ C.P + 1) (hr' : sepRow C.W C.pt s m _ _ _ ks = true) =>
    sepRow_sound hW (by omega) (B := B) (by omega) (by omega) (by omega) rlo rhi rm hlo' hhi' hr'
      hj hks
  have hge := allGe_sound hW (B := C.P - 1) (by omega) rlo
    (fun k hk => by have := hlo' k hk; rwa [show C.P - 1 + 3 = B + 0 by omega]) hge1
  refine ⟨hv, hge j hj, hhi' j hj, fun _ => sep (gridS_le _ _ _ (by decide) hP) hs1, fun h0 => ?_,
    fun h2 => ?_⟩
  · rcases hs0 with h | h
    · have := allGe_sound hW (B := C.P) (by omega) rlo
        (fun k hk => lt_of_lt_of_le (hlo' k hk) (Nat.pow_le_pow_right (by decide) (by omega)))
        h j hj
      omega
    · exact sep (gridS_le _ _ _ (by decide) hP) h
  · rcases hs2 with h | h
    · have := small_sound hW (by omega) h j hj; omega
    · exact sep (gridS_le _ _ _ (by decide) hP) h

private theorem chainT_succ (P : ℕ) (r : ℕ × ℕ) (b : ℕ) (e : ℕ × ℕ) :
    chainT P r (b + 1) e = chainT P r b (stepT P r e) := rfl

private theorem chainT_add (P : ℕ) (r : ℕ × ℕ) :
    ∀ b i e, chainT P r i (chainT P r b e) = chainT P r (b + i) e
  | 0, i, e => by simp [chainT]
  | b + 1, i, e => by
    rw [show b + 1 + i = b + i + 1 by omega]; exact chainT_add P r b i _

private theorem blocksT_spec {C : TCfg} (hc : cfgOK C = true) {m : ℕ} {los his : List ℕ} {w : ℝ}
    (hI : PowInv C.W C.P (C.P + 1) C.D w m los his) {r : ℕ × ℕ} {exc : List (ℕ × ℕ)} :
    ∀ (k b : ℕ) (e : ℕ × ℕ), blocksT C m los his r exc k b e = true →
      ∀ i < k, ∀ j < m, j ∉ excAt exc (b + i) →
        viewOK C m los his (tviewOf C r.2 (chainT C.P r i e)) = true ∧
        LaneOK C.pt C.P C.E
          (lane C.W j (blockLo C m los his (tviewOf C r.2 (chainT C.P r i e))))
          (lane C.W j (blockHi C m los his (tviewOf C r.2 (chainT C.P r i e))))
          (cl C.M (lane C.W j (blockHi C m los his (tviewOf C r.2 (chainT C.P r i e)))) C.K)
  | 0, _, _, _, i, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, b, e, h, i, hi, j, hj, hexc => by
    simp only [blocksT, Bool.and_eq_true] at h
    cases i with
    | succ i =>
      have := blocksT_spec hc hI k (b + 1) _ h.2 i (by omega) j hj
        (by rwa [show b + 1 + i = b + (i + 1) by omega])
      simpa only [chainT_succ] using this
    | zero =>
      simp only [chainT, Nat.add_zero] at hexc ⊢
      exact blockT_sound hc hI.lt h.1 hj hexc

/-- What `tRows` holds, for `w` with `cs` enclosing `2^P·w^(2^i)`. -/
private theorem tRows_inv {C : TCfg} (hc : cfgOK C = true) {cs : List (ℕ × ℕ)} {w : ℝ} (hw : 1 ≤ w)
    (hcs : ∀ i < cs.length, ((cs.getD i (0, 0)).1 : ℝ) ≤ 2 ^ C.P * w ^ (2 ^ i) ∧
      2 ^ C.P * w ^ (2 ^ i) ≤ (cs.getD i (0, 0)).2) (h : (tRows C cs).2.2 = true) :
    PowInv C.W C.P (C.P + 1) C.D w (2 ^ cs.length) (tRows C cs).1 (tRows C cs).2.1 := by
  obtain ⟨hP, hW9, hW1, -, -, -, -, -, hD⟩ := cfgOK_facts hc
  have := powRows_inv (W := C.W) (P := C.P) (B := C.P + 1) (Q := C.Q) (D := C.D) (by omega)
    (by omega) le_rfl hD hw cs 1 (List.replicate C.D 0) (List.replicate C.D 0) true
    (fun i hi => by rw [Nat.one_mul]; exact hcs i hi)
    ⟨by simp, by simp, fun i hi => ?_⟩ h
  · rwa [Nat.one_mul] at this
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some]
    refine ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    simp

/-- **A passing check of `tanh`**, lane by lane. -/
private theorem checkT_sound {C : TCfg} {cs : List (ℕ × ℕ)} {e0 r : ℕ × ℕ} {exc : List (ℕ × ℕ)}
    {b0 nb : ℕ} (h : checkT C cs e0 r exc b0 nb = true) {w : ℝ} (hw : 1 ≤ w)
    (hcs : ∀ i < cs.length, ((cs.getD i (0, 0)).1 : ℝ) ≤ 2 ^ C.P * w ^ (2 ^ i) ∧
      2 ^ C.P * w ^ (2 ^ i) ≤ (cs.getD i (0, 0)).2) :
    ∀ i < nb, ∀ j < 2 ^ cs.length, j ∉ excAt exc (b0 + i) →
      viewOK C (2 ^ cs.length) (tRows C cs).1 (tRows C cs).2.1
        (tviewOf C r.2 (chainT C.P r (b0 + i) e0)) = true ∧
      LaneOK C.pt C.P C.E
        (lane C.W j (blockLo C (2 ^ cs.length) (tRows C cs).1 (tRows C cs).2.1
          (tviewOf C r.2 (chainT C.P r (b0 + i) e0))))
        (lane C.W j (blockHi C (2 ^ cs.length) (tRows C cs).1 (tRows C cs).2.1
          (tviewOf C r.2 (chainT C.P r (b0 + i) e0))))
        (cl C.M (lane C.W j (blockHi C (2 ^ cs.length) (tRows C cs).1 (tRows C cs).2.1
          (tviewOf C r.2 (chainT C.P r (b0 + i) e0)))) C.K) := by
  simp only [checkT, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hr, hc⟩, -⟩, hb⟩ := h
  intro i hi j hj hexc
  have hI := tRows_inv hc hw hcs hr
  rw [pow2_eq] at hb
  have := blocksT_spec hc hI nb b0 _ hb i hi j hj hexc
  rwa [chainT_add] at this

end Block

/-! ## The scalars of a block -/

theorem cast_sub_le {a b : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : (a : ℝ) - b ≤ x) : ((a - b : ℕ) : ℝ) ≤ x := by
  rcases le_total b a with hle | hle
  · rw [Nat.cast_sub hle]; exact h
  · rw [Nat.sub_eq_zero_of_le hle]; simpa using hx

/-- **The scalars of a block** enclose `S·(1 - 2p)`, `S·2p·q^(i+1)` and `S·2p·(q·d)^(D+1)`, with
`p = 1/(1 + E)`, `q = 1 - p`, `S = 2^sh`, from enclosures of `E ≥ 1` and of `d ≥ 0`. -/
private theorem tview_enc {P D sh eLo eHi dHi : ℕ} {E d : ℝ} (hE : 1 ≤ E) (hd : 0 ≤ d)
    (hel : (eLo : ℝ) ≤ 2 ^ P * E) (heh : 2 ^ P * E ≤ (eHi : ℝ)) (hdh : 2 ^ P * d ≤ (dHi : ℝ)) :
    let v := tview P D sh eLo eHi dHi
    let p := 1 / (1 + E)
    ((v.tLo : ℝ) ≤ 2 ^ P * (2 ^ sh * (1 - 2 * p)) ∧ 2 ^ P * (2 ^ sh * (1 - 2 * p)) ≤ v.tHi) ∧
      (∀ i < D, (v.aLo.getD i 0 : ℝ) ≤ 2 ^ P * (2 ^ sh * (2 * p) * (1 - p) ^ (i + 1)) ∧
        2 ^ P * (2 ^ sh * (2 * p) * (1 - p) ^ (i + 1)) ≤ v.aHi.getD i 0) ∧
      2 ^ P * (2 ^ sh * (2 * p) * (1 - p) ^ (D + 1) * d ^ (D + 1)) ≤ v.eps := by
  intro v p
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hE0 : (0 : ℝ) < 1 + E := by linarith only [hE]
  have hp0 : 0 < p := by positivity
  have hp2 : p ≤ 1 / 2 := by
    show 1 / (1 + E) ≤ 1 / 2
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hE])
  have hq0 : 0 ≤ 1 - p := by linarith only [hp2]
  have hS : (0 : ℝ) < 2 ^ sh := by positivity
  have e2P : ((pow2 (2 * P) : ℕ) : ℝ) = 2 ^ P * 2 ^ P := by rw [pow2_eq]; push_cast; ring
  have eP : ((pow2 P : ℕ) : ℝ) = 2 ^ P := by rw [pow2_eq]; push_cast; ring
  have eS : ((pow2 sh : ℕ) : ℝ) = 2 ^ sh := by rw [pow2_eq]; push_cast; ring
  have hpE : 2 ^ P * p * (2 ^ P + 2 ^ P * E) = 2 ^ P * 2 ^ P := by
    show 2 ^ P * (1 / (1 + E)) * (2 ^ P + 2 ^ P * E) = 2 ^ P * 2 ^ P
    field_simp
  -- `p`
  set pLo := pow2 (2 * P) / (pow2 P + eHi)
  set pHi := (pow2 (2 * P) + (pow2 P + eLo) - 1) / (pow2 P + eLo)
  have hpl : (pLo : ℝ) ≤ 2 ^ P * p := by
    have hd0 : (0 : ℝ) < 2 ^ P + eHi := by positivity
    have h1 : (pLo : ℝ) * ((pow2 P + eHi : ℕ) : ℝ) ≤ ((pow2 (2 * P) : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self _ _
    push_cast at h1
    rw [eP, e2P] at h1
    have h2 : 2 ^ P * p * (2 ^ P + 2 ^ P * E) ≤ 2 ^ P * p * (2 ^ P + eHi) :=
      mul_le_mul_of_nonneg_left (by linarith only [heh]) (by positivity)
    nlinarith only [h1, h2, hpE, hd0]
  have hph : 2 ^ P * p ≤ (pHi : ℝ) := by
    have hd0 : 0 < pow2 P + eLo := by rw [pow2_eq]; have := Nat.two_pow_pos P; omega
    have h1 : pow2 (2 * P) ≤ pHi * (pow2 P + eLo) := by
      have := Nat.lt_div_mul_add (a := pow2 (2 * P) + (pow2 P + eLo) - 1) hd0
      have hm := Nat.div_mul_le_self (pow2 (2 * P) + (pow2 P + eLo) - 1) (pow2 P + eLo)
      have : pow2 (2 * P) + (pow2 P + eLo) - 1 < pHi * (pow2 P + eLo) + (pow2 P + eLo) := by
        simpa [pHi, Nat.mul_comm] using this
      omega
    have h1' : ((pow2 (2 * P) : ℕ) : ℝ) ≤ (pHi : ℝ) * ((pow2 P : ℕ) + eLo) := by exact_mod_cast h1
    rw [eP, e2P] at h1'
    have h2 : 2 ^ P * p * (2 ^ P + eLo) ≤ 2 ^ P * p * (2 ^ P + 2 ^ P * E) :=
      mul_le_mul_of_nonneg_left (by linarith only [hel]) (by positivity)
    have hd0' : (0 : ℝ) < 2 ^ P + eLo := by positivity
    nlinarith only [h1', h2, hpE, hd0']
  -- `q`
  have hql : ((pow2 P - pHi : ℕ) : ℝ) ≤ 2 ^ P * (1 - p) :=
    cast_sub_le (by positivity) (by rw [eP]; linarith only [hph])
  have hqh : 2 ^ P * (1 - p) ≤ ((pow2 P - pLo : ℕ) : ℝ) := by
    refine le_trans ?_ (cast_sub_ge _ _); rw [eP]; linarith only [hpl]
  refine ⟨⟨?_, ?_⟩, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · show (((pow2 P - 2 * pHi) * pow2 sh : ℕ) : ℝ) ≤ _
    have : ((pow2 P - 2 * pHi : ℕ) : ℝ) ≤ 2 ^ P * (1 - 2 * p) :=
      cast_sub_le (by nlinarith only [hp2, hP]) (by rw [eP]; push_cast; linarith only [hph])
    rw [Nat.cast_mul, eS]
    calc _ ≤ 2 ^ P * (1 - 2 * p) * 2 ^ sh := mul_le_mul_of_nonneg_right this hS.le
      _ = _ := by ring
  · show _ ≤ (((pow2 P - 2 * pLo) * pow2 sh : ℕ) : ℝ)
    have : 2 ^ P * (1 - 2 * p) ≤ ((pow2 P - 2 * pLo : ℕ) : ℝ) := by
      refine le_trans ?_ (cast_sub_ge _ _); rw [eP]; push_cast; linarith only [hpl]
    rw [Nat.cast_mul, eS]
    calc _ = 2 ^ P * (1 - 2 * p) * 2 ^ sh := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hS.le
  · show (((List.range D).map fun n => iter (fl P) (pow2 P - pHi) (n + 1) (2 * pLo * pow2 sh)).getD i 0 : ℝ) ≤ _
    rw [getD_map_range hi]
    have h0 : ((2 * pLo * pow2 sh : ℕ) : ℝ) ≤ 2 ^ P * (2 ^ sh * (2 * p)) := by
      rw [Nat.cast_mul, Nat.cast_mul, eS]; push_cast
      calc _ ≤ 2 * (2 ^ P * p) * 2 ^ sh := by gcongr
        _ = _ := by ring
    exact iter_fl_le hq0 hql (i + 1) _ _ (by positivity) h0
  · show _ ≤ (((List.range D).map fun n => iter (cl P) (pow2 P - pLo) (n + 1) (2 * pHi * pow2 sh)).getD i 0 : ℝ)
    rw [getD_map_range hi]
    have h0 : 2 ^ P * (2 ^ sh * (2 * p)) ≤ ((2 * pHi * pow2 sh : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, eS]; push_cast
      calc _ = 2 * (2 ^ P * p) * 2 ^ sh := by ring
        _ ≤ _ := by gcongr
    exact le_iter_cl hq0 hqh (i + 1) _ _ h0
  · show _ ≤ (iter (cl P) dHi (D + 1) (iter (cl P) (pow2 P - pLo) (D + 1) (2 * pHi * pow2 sh)) : ℝ)
    have h0 : 2 ^ P * (2 ^ sh * (2 * p)) ≤ ((2 * pHi * pow2 sh : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, eS]; push_cast
      calc _ = 2 * (2 ^ P * p) * 2 ^ sh := by ring
        _ ≤ _ := by gcongr
    exact le_iter_cl hd hdh (D + 1) _ _ (le_iter_cl hq0 hqh (D + 1) _ _ h0)

/-! ## The series of `tanh` -/

/-- `(-1)^i·a` by the parity of `i`. -/
private theorem neg_one_pow_split (i : ℕ) (a : ℝ) :
    (-1) ^ i * a = (if i % 2 = 0 then a else 0) - (if i % 2 = 1 then a else 0) := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [h]; simp only [↓reduceIte, zero_ne_one, sub_zero]
    rw [(Nat.even_iff.2 h).neg_one_pow, one_mul]
  · rw [h]; simp only [one_ne_zero, ↓reduceIte, zero_sub]
    rw [(Nat.odd_iff.2 h).neg_one_pow]; ring

/-- `1/(1 + x)` as `D + 1` terms of the geometric series and a remainder. -/
private theorem inv_one_add_geom {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 / (1 + x) = ∑ i ∈ Finset.range n, (-x) ^ i + (-x) ^ n / (1 + x) := by
  have h1 : (1 : ℝ) + x ≠ 0 := by linarith only [hx]
  have hne : -x - 1 ≠ 0 := by linarith only [hx]
  rw [geom_sum_eq (by linarith only [hx] : -x ≠ 1)]
  field_simp
  ring

/-- **`tanh(c + u)` as a series** in `X = e^(2u) - 1`, with `E = e^(2c)`, `p = 1/(1 + E)`. -/
private theorem tanh_ser {c u : ℝ} (hu : 0 ≤ u) (D : ℕ) :
    ∃ r : ℝ, |r| ≤ 2 * (1 / (1 + Real.exp (2 * c))) * (1 - 1 / (1 + Real.exp (2 * c))) ^ (D + 1) *
        (Real.exp (2 * u) - 1) ^ (D + 1) ∧
      Real.tanh (c + u) = (1 - 2 * (1 / (1 + Real.exp (2 * c)))) +
        ∑ i ∈ Finset.range D, (if i % 2 = 0 then 2 * (1 / (1 + Real.exp (2 * c))) *
          (1 - 1 / (1 + Real.exp (2 * c))) ^ (i + 1) * (Real.exp (2 * u) - 1) ^ (i + 1) else 0) -
        ∑ i ∈ Finset.range D, (if i % 2 = 1 then 2 * (1 / (1 + Real.exp (2 * c))) *
          (1 - 1 / (1 + Real.exp (2 * c))) ^ (i + 1) * (Real.exp (2 * u) - 1) ^ (i + 1) else 0) +
        r := by
  set E := Real.exp (2 * c) with hEdef
  set X := Real.exp (2 * u) - 1 with hXdef
  set p := 1 / (1 + E) with hpdef
  have hE : 0 < E := Real.exp_pos _
  have hX : 0 ≤ X := by
    have := Real.one_le_exp (by linarith only [hu] : (0 : ℝ) ≤ 2 * u); linarith only [this]
  have hE1 : (0 : ℝ) < 1 + E := by linarith only [hE]
  have hq0 : 0 ≤ 1 - p := by
    have : p ≤ 1 := by rw [hpdef, div_le_one hE1]; linarith only [hE]
    linarith only [this]
  set x := (1 - p) * X with hxdef
  have hx0 : 0 ≤ x := mul_nonneg hq0 hX
  have hx1 : (0 : ℝ) < 1 + x := by linarith only [hx0]
  refine ⟨-(2 * p) * ((-x) ^ (D + 1) / (1 + x)), ?_, ?_⟩
  · rw [abs_mul, abs_neg, abs_div, abs_pow, abs_neg, abs_of_nonneg hx0, abs_of_pos hx1,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * p)]
    have : x ^ (D + 1) / (1 + x) ≤ x ^ (D + 1) :=
      div_le_self (pow_nonneg hx0 _) (by linarith only [hx0])
    calc 2 * p * (x ^ (D + 1) / (1 + x)) ≤ 2 * p * x ^ (D + 1) := by gcongr
      _ = _ := by rw [hxdef, mul_pow]; ring
  · -- `tanh y = 1 - 2/(1 + e^(2y))` and `1 + e^(2(c+u)) = (1 + E)(1 + x)`
    have ht : Real.tanh (c + u) = 1 - 2 * p * (1 / (1 + x)) := by
      have hZ : Real.exp (2 * (c + u)) = E * (1 + X) := by
        rw [hEdef, hXdef, mul_add, Real.exp_add]; ring
      have h1x : 1 + Real.exp (2 * (c + u)) = (1 + E) * (1 + x) := by
        rw [hZ, hxdef, hpdef]; field_simp; ring
      set t := Real.exp (c + u) with htdef
      have ht0 : 0 < t := Real.exp_pos _
      have hsq : Real.exp (2 * (c + u)) = t ^ 2 := by
        rw [htdef, ← Real.exp_nat_mul]; push_cast; ring_nf
      have key : (1 + E) * (1 + x) = 1 + t ^ 2 := by rw [← h1x, hsq]
      have e2 : 2 * p * (1 / (1 + x)) = 2 / (1 + t ^ 2) := by
        rw [← key, hpdef]; field_simp
      rw [e2, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, ← htdef]
      field_simp
      ring
    rw [ht, inv_one_add_geom hx0 (D + 1), Finset.sum_range_succ', pow_zero]
    have hs : ∀ i ∈ Finset.range D, -(2 * p) * (-x) ^ (i + 1) =
        (if i % 2 = 0 then 2 * p * (1 - p) ^ (i + 1) * X ^ (i + 1) else 0) -
          (if i % 2 = 1 then 2 * p * (1 - p) ^ (i + 1) * X ^ (i + 1) else 0) := fun i _ => by
      rw [← neg_one_pow_split, hxdef, neg_pow, mul_pow, pow_succ (-1 : ℝ) i]; ring
    have e : 1 - 2 * p * (∑ i ∈ Finset.range D, (-x) ^ (i + 1) + 1 + (-x) ^ (D + 1) / (1 + x)) =
        (1 - 2 * p) + ∑ i ∈ Finset.range D, -(2 * p) * (-x) ^ (i + 1) +
          -(2 * p) * ((-x) ^ (D + 1) / (1 + x)) := by
      rw [← Finset.mul_sum]; ring
    rw [e, Finset.sum_congr rfl hs, Finset.sum_sub_distrib]
    ring

/-! ## The lanes of a region -/

/-- The constants of a region of `tanh` over `z = z0 + J·h`: `cs` encloses `2^P·w^(2^i)`,
`w = e^(2h)`, `e0` encloses `2^P·e^(2·z0)` and `r` encloses `2^P·w^(2^L)`. -/
structure ConstEncT (P : ℕ) (cs : List (ℕ × ℕ)) (e0 r : ℕ × ℕ) (z0 h : ℝ) : Prop where
  z0_nn : 0 ≤ z0
  h_nn : 0 ≤ h
  csE : ∀ i < cs.length, ((cs.getD i (0, 0)).1 : ℝ) ≤ 2 ^ P * Real.exp (2 * h) ^ (2 ^ i) ∧
    2 ^ P * Real.exp (2 * h) ^ (2 ^ i) ≤ (cs.getD i (0, 0)).2
  e0l : (e0.1 : ℝ) ≤ 2 ^ P * Real.exp (2 * z0)
  e0h : 2 ^ P * Real.exp (2 * z0) ≤ e0.2
  rl : (r.1 : ℝ) ≤ 2 ^ P * Real.exp (2 * h) ^ (2 ^ cs.length)
  rh : 2 ^ P * Real.exp (2 * h) ^ (2 ^ cs.length) ≤ r.2

/-- The enclosure of block `b`'s `E = e^(2·z0)·R^b`. -/
private theorem chainT_enc {P : ℕ} {r : ℕ × ℕ} {R : ℝ} (hR : 0 ≤ R) (hrl : (r.1 : ℝ) ≤ 2 ^ P * R)
    (hrh : 2 ^ P * R ≤ r.2) :
    ∀ (b : ℕ) (e : ℕ × ℕ) (X : ℝ), 0 ≤ X → (e.1 : ℝ) ≤ 2 ^ P * X → 2 ^ P * X ≤ e.2 →
      ((chainT P r b e).1 : ℝ) ≤ 2 ^ P * (X * R ^ b) ∧ 2 ^ P * (X * R ^ b) ≤ (chainT P r b e).2
  | 0, e, X, _, hl, hh => by simpa [chainT] using ⟨hl, hh⟩
  | b + 1, e, X, hX, hl, hh => by
    have := chainT_enc hR hrl hrh b (stepT P r e) (X * R) (mul_nonneg hX hR)
      (fl_le_mul hX hl hrl) (mul_le_cl hR hh hrh)
    rw [chainT_succ]
    rw [show X * R ^ (b + 1) = X * R * R ^ b by ring]
    exact this

theorem two_pow_sub_eq {E : ℕ} (hE : E ≤ 150) :
    (2 : ℝ) ^ (150 - E) = 1 / 2 ^ ((E : ℤ) - 150) := by
  rw [← zpow_natCast, one_div, ← zpow_neg]
  congr 1; push_cast [Nat.cast_sub hE]; ring

/-- **The lanes of block `b` enclose `2^P·tanh z / 2^(E-150)`**, `z = z0 + (b·2^L + j)·h`. -/
private theorem laneT_enc {C : TCfg} (hc : cfgOK C = true) {cs : List (ℕ × ℕ)} {e0 r : ℕ × ℕ}
    {z0 h : ℝ} (hk : ConstEncT C.P cs e0 r z0 h) (hrows : (tRows C cs).2.2 = true) (b : ℕ)
    {j : ℕ} (hj : j < 2 ^ cs.length)
    (hv : viewOK C (2 ^ cs.length) (tRows C cs).1 (tRows C cs).2.1
      (tviewOf C r.2 (chainT C.P r b e0)) = true) :
    (lane C.W j (blockLo C (2 ^ cs.length) (tRows C cs).1 (tRows C cs).2.1
        (tviewOf C r.2 (chainT C.P r b e0))) : ℝ) ≤
        2 ^ C.P * (Real.tanh (z0 + (b * 2 ^ cs.length + j) * h) / 2 ^ ((C.E : ℤ) - 150)) ∧
      2 ^ C.P * (Real.tanh (z0 + (b * 2 ^ cs.length + j) * h) / 2 ^ ((C.E : ℤ) - 150)) ≤
        lane C.W j (blockHi C (2 ^ cs.length) (tRows C cs).1 (tRows C cs).2.1
          (tviewOf C r.2 (chainT C.P r b e0))) := by
  obtain ⟨-, -, -, -, -, -, hE150, -, -⟩ := cfgOK_facts hc
  set L := cs.length
  set w := Real.exp (2 * h) with hwdef
  have hw : 1 ≤ w := Real.one_le_exp (by linarith only [hk.h_nn])
  have hI := tRows_inv hc hw hk.csE hrows
  set R := w ^ (2 ^ L) with hRdef
  have hR1 : 1 ≤ R := one_le_pow₀ hw
  have hE := chainT_enc (by linarith only [hR1]) hk.rl hk.rh b e0 _ (Real.exp_pos _).le hk.e0l hk.e0h
  set c := z0 + b * 2 ^ L * h with hcdef
  have hEc : Real.exp (2 * z0) * R ^ b = Real.exp (2 * c) := by
    rw [hRdef, hwdef, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [hEc] at hE
  have hE1 : 1 ≤ Real.exp (2 * c) := Real.one_le_exp (by
    have := hk.z0_nn; have := hk.h_nn; positivity)
  set d := R - 1
  have hd : 0 ≤ d := by linarith only [hR1]
  have hdh : 2 ^ C.P * d ≤ ((r.2 - pow2 C.P : ℕ) : ℝ) := by
    refine le_trans ?_ (cast_sub_ge _ _); rw [pow2_eq]; push_cast; linarith only [hk.rh]
  set v := tviewOf C r.2 (chainT C.P r b e0) with hvdef
  have hV := tview_enc (D := C.D) (sh := 150 - C.E) hE1 hd hE.1 hE.2 hdh
  simp only at hV
  obtain ⟨⟨ht1, ht2⟩, ha, heps⟩ := hV
  -- the series
  obtain ⟨rr, hrr, hser⟩ := tanh_ser (c := c) (u := j * h) (by have := hk.h_nn; positivity) C.D
  have hz : z0 + (b * 2 ^ L + j) * h = c + j * h := by rw [hcdef]; ring
  rw [hz, hser]
  set p := 1 / (1 + Real.exp (2 * c))
  set X := Real.exp (2 * (j * h)) - 1 with hXdef
  have hXw : X = w ^ j - 1 := by rw [hXdef, hwdef, ← Real.exp_nat_mul]; congr 2; ring
  have hX0 : 0 ≤ X := by rw [hXw]; linarith only [one_le_pow₀ (n := j) hw]
  have hXd : X ≤ d := by
    rw [hXw]; show w ^ j - 1 ≤ w ^ 2 ^ L - 1
    have := pow_le_pow_right₀ hw hj.le; linarith only [this]
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ 1 - p := by
    have : p ≤ 1 := by
      show 1 / (1 + Real.exp (2 * c)) ≤ 1
      rw [div_le_one (by positivity)]; linarith only [Real.exp_pos (2 * c)]
    linarith only [this]
  have hrr' : |rr| ≤ 2 * p * (1 - p) ^ (C.D + 1) * d ^ (C.D + 1) :=
    hrr.trans (by gcongr)
  -- the block's lanes
  obtain ⟨bl, bh, hf⟩ := block_rows hc hI.lt hv
  obtain ⟨hnh, hnl, hte, htt⟩ := hf j hj
  rw [bl.2 j hj, bh.2 j hj]
  have hS : (2 : ℝ) ^ (150 - C.E) = 1 / 2 ^ ((C.E : ℤ) - 150) := two_pow_sub_eq hE150
  set S : ℝ := 2 ^ (150 - C.E)
  have hS0 : 0 < S := by positivity
  have eV : ∀ V : ℝ, 2 ^ C.P * (V / 2 ^ ((C.E : ℤ) - 150)) = 2 ^ C.P * (S * V) := fun V => by
    rw [hS]; ring
  rw [eV]
  obtain ⟨-, -, hI⟩ := hI
  -- the terms, lane by lane
  set A : ℕ → ℝ := fun i => 2 * p * (1 - p) ^ (i + 1)
  have tl : ∀ i < C.D, (fl C.P (lane C.W j ((tRows C cs).1.getD i 0)) (v.aLo.getD i 0) : ℝ) ≤
      2 ^ C.P * (S * (A i * X ^ (i + 1))) := fun i hi => by
    have h1 := ((hI i hi).2.2 j hj).2.2.1
    rw [← hXw] at h1
    have := fl_le_mul (pow_nonneg hX0 _) h1 (ha i hi).1
    calc _ ≤ _ := this
      _ = _ := by simp only [A]; ring
  have th : ∀ i < C.D, 2 ^ C.P * (S * (A i * X ^ (i + 1))) ≤
      (cl C.P (lane C.W j ((tRows C cs).2.1.getD i 0)) (v.aHi.getD i 0) : ℝ) := fun i hi => by
    have h1 := ((hI i hi).2.2 j hj).2.2.2
    rw [← hXw] at h1
    have hA : 0 ≤ 2 ^ (150 - C.E) * (2 * p) * (1 - p) ^ (i + 1) := by positivity
    have := mul_le_cl hA h1 (ha i hi).2
    calc _ = _ := by simp only [A, S]; ring
      _ ≤ _ := this
  have cast_par : ∀ (par : ℕ) (op : ℕ → ℕ → ℕ) (rs cf : List ℕ),
      ((parLane C.D par op C.W rs cf j : ℕ) : ℝ) = ∑ i ∈ Finset.range C.D,
        (if i % 2 = par then (op (lane C.W j (rs.getD i 0)) (cf.getD i 0) : ℝ) else 0) :=
    fun par op rs cf => by
      unfold parLane; rw [rsum_eq]; push_cast; rfl
  set Se := ∑ i ∈ Finset.range C.D, (if i % 2 = 0 then A i * X ^ (i + 1) else 0)
  set So := ∑ i ∈ Finset.range C.D, (if i % 2 = 1 then A i * X ^ (i + 1) else 0)
  have hsum : ∀ (par : ℕ) (f : ℕ → ℝ) (g : ℕ → ℝ), (∀ i < C.D, f i ≤ g i) →
      ∑ i ∈ Finset.range C.D, (if i % 2 = par then f i else 0) ≤
        ∑ i ∈ Finset.range C.D, (if i % 2 = par then g i else 0) := fun par f g hfg =>
    Finset.sum_le_sum fun i hi => by
      split
      · exact hfg i (Finset.mem_range.1 hi)
      · exact le_rfl
  have hPe : ∀ par : ℕ, ∑ i ∈ Finset.range C.D,
      (if i % 2 = par then 2 ^ C.P * (S * (A i * X ^ (i + 1))) else 0) =
      2 ^ C.P * (S * ∑ i ∈ Finset.range C.D, (if i % 2 = par then A i * X ^ (i + 1) else 0)) :=
    fun par => by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by split <;> ring
  have pl := hsum 0 _ _ tl
  have ph := hsum 0 _ _ th
  have nl := hsum 1 _ _ tl
  have nh := hsum 1 _ _ th
  rw [hPe] at pl ph nl nh
  have hrlo : -(2 * p * (1 - p) ^ (C.D + 1) * d ^ (C.D + 1)) ≤ rr := by
    have := neg_abs_le rr; linarith only [this, hrr']
  have hrhi : rr ≤ 2 * p * (1 - p) ^ (C.D + 1) * d ^ (C.D + 1) := le_trans (le_abs_self rr) hrr'
  have hT : (1 - 2 * p) = 1 - 2 * (1 / (1 + Real.exp (2 * c))) := rfl
  constructor
  · rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega), cast_par, cast_par]
    have hepsS : 2 ^ C.P * (S * (2 * p * (1 - p) ^ (C.D + 1) * d ^ (C.D + 1))) ≤ v.eps := by
      calc _ = _ := by ring
        _ ≤ _ := heps
    have hTS : (v.tLo : ℝ) ≤ 2 ^ C.P * (S * (1 - 2 * p)) := by
      calc _ ≤ _ := ht1
        _ = _ := by ring
    have : 2 ^ C.P * (S * (2 * p * (1 - p) ^ (C.D + 1) * d ^ (C.D + 1))) + 2 ^ C.P * (S * rr) ≥ 0 := by
      rw [← mul_add, ← mul_add]; have : 0 ≤ 2 * p * (1 - p) ^ (C.D + 1) * d ^ (C.D + 1) + rr := by
        linarith only [hrlo]
      positivity
    have e : 2 ^ C.P * (S * ((1 - 2 * p) + Se - So + rr)) = 2 ^ C.P * (S * (1 - 2 * p)) +
        2 ^ C.P * (S * Se) - 2 ^ C.P * (S * So) + 2 ^ C.P * (S * rr) := by ring
    rw [e]
    linarith only [hepsS, hTS, this, pl, nh]
  · rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, cast_par, cast_par]
    have hepsS : 2 ^ C.P * (S * (2 * p * (1 - p) ^ (C.D + 1) * d ^ (C.D + 1))) ≤ v.eps := by
      calc _ = _ := by ring
        _ ≤ _ := heps
    have hTS : 2 ^ C.P * (S * (1 - 2 * p)) ≤ v.tHi := by
      calc _ = _ := by ring
        _ ≤ _ := ht2
    have : 2 ^ C.P * (S * rr) ≤ 2 ^ C.P * (S * (2 * p * (1 - p) ^ (C.D + 1) * d ^ (C.D + 1))) := by
      gcongr
    have e : 2 ^ C.P * (S * ((1 - 2 * p) + Se - So + rr)) = 2 ^ C.P * (S * (1 - 2 * p)) +
        2 ^ C.P * (S * Se) - 2 ^ C.P * (S * So) + 2 ^ C.P * (S * rr) := by ring
    rw [e]
    linarith only [hepsS, hTS, this, ph, nl]

/-! ## Regions -/

private theorem checkT_facts {C : TCfg} {cs : List (ℕ × ℕ)} {e0 r : ℕ × ℕ} {exc : List (ℕ × ℕ)}
    {b0 nb : ℕ} (h : checkT C cs e0 r exc b0 nb = true) :
    (tRows C cs).2.2 = true ∧ cfgOK C = true := by
  simp only [checkT, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

/-- One lane checked alone. -/
private theorem laneT_sound {C : TCfg} {K M L : ℕ} {rows : List ℕ × List ℕ × Bool} {e0 r : ℕ × ℕ} {j : ℕ}
    (h : laneT C K M L rows e0 r j = true) :
    viewOK C (2 ^ L) rows.1 rows.2.1 (tviewOf C r.2 (chainT C.P r (j / 2 ^ L) e0)) = true ∧
    LaneOK C.pt C.P C.E
      (lane C.W (j % 2 ^ L) (blockLo C (2 ^ L) rows.1 rows.2.1 (tviewOf C r.2 (chainT C.P r (j / 2 ^ L) e0))))
      (lane C.W (j % 2 ^ L) (blockHi C (2 ^ L) rows.1 rows.2.1 (tviewOf C r.2 (chainT C.P r (j / 2 ^ L) e0))))
      (cl M (lane C.W (j % 2 ^ L) (blockHi C (2 ^ L) rows.1 rows.2.1
        (tviewOf C r.2 (chainT C.P r (j / 2 ^ L) e0)))) K) := by
  simp only [laneT, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq,
    pow2_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hv, -⟩, -⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨hv, h1, h2, fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · rcases h3 with h | h
    · omega
    · exact h
  · rcases h4 with h | h
    · omega
    · exact h
  · rcases h5 with h | h
    · omega
    · exact h

/-- The lanes of a region: every lane of a block it checks, or that it excepts, passes. -/
private theorem RegionT.lane_ok {R : RegionT} (h : R.OK) (hp : R.parts ≠ []) {z0 h' : ℝ}
    (hk : ConstEncT R.C.P R.cs R.e0 R.r z0 h') {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.cs.length) (hJh : J ∉ R.hard) :
    ∃ K M : ℕ, (R.C.K = K ∧ R.C.M = M ∨ R.Kx = K ∧ R.Mx = M) ∧
      viewOK R.C (2 ^ R.cs.length) (tRows R.C R.cs).1 (tRows R.C R.cs).2.1
        (tviewOf R.C R.r.2 (chainT R.C.P R.r (J / 2 ^ R.cs.length) R.e0)) = true ∧
      LaneOK R.C.pt R.C.P R.C.E
        (lane R.C.W (J % 2 ^ R.cs.length) (blockLo R.C (2 ^ R.cs.length) (tRows R.C R.cs).1
          (tRows R.C R.cs).2.1 (tviewOf R.C R.r.2 (chainT R.C.P R.r (J / 2 ^ R.cs.length) R.e0))))
        (lane R.C.W (J % 2 ^ R.cs.length) (blockHi R.C (2 ^ R.cs.length) (tRows R.C R.cs).1
          (tRows R.C R.cs).2.1 (tviewOf R.C R.r.2 (chainT R.C.P R.r (J / 2 ^ R.cs.length) R.e0))))
        (cl M (lane R.C.W (J % 2 ^ R.cs.length) (blockHi R.C (2 ^ R.cs.length) (tRows R.C R.cs).1
          (tRows R.C R.cs).2.1 (tviewOf R.C R.r.2 (chainT R.C.P R.r (J / 2 ^ R.cs.length) R.e0))))
          K) := by
  set L := R.cs.length
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hp
  obtain ⟨hrows, hc⟩ := checkT_facts (h.parts p0 hp0)
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases hexc : (J / 2 ^ L, J % 2 ^ L) ∈ R.exc
  · have hx := h.exc
    simp only [RegionT.excOK, Bool.and_eq_true] at hx
    have hx := List.all_eq_true.1 hx.2 _ hexc
    rw [show J / 2 ^ L * 2 ^ R.cs.length + J % 2 ^ L = J from Nat.div_add_mod' J _] at hx
    simp only [Bool.or_eq_true, List.contains_iff_mem, hJh, false_or] at hx
    exact ⟨R.Kx, R.Mx, Or.inr ⟨rfl, rfl⟩, laneT_sound hx⟩
  · have hblk : J / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hcov := h.cover
    unfold RegionT.covers at hcov
    simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq,
      Nat.blt_eq] at hcov
    obtain ⟨p, hp, hp1, hp2⟩ := hcov _ hblk
    have hw : 1 ≤ Real.exp (2 * h') := Real.one_le_exp (by linarith only [hk.h_nn])
    have hok := checkT_sound (h.parts p hp) hw hk.csE (J / 2 ^ L - p.1) (by omega) (J % 2 ^ L) hj
      (by rw [Nat.add_sub_cancel' hp1, mem_excAt]; exact hexc)
    rw [Nat.add_sub_cancel' hp1] at hok
    exact ⟨R.C.K, R.C.M, Or.inl ⟨rfl, rfl⟩, hok⟩

/-- Lane `J` of a region, as block and lane: `z = z0 + J·h`. -/
private theorem RegionT.enc {R : RegionT} (h : R.OK) (hp : R.parts ≠ []) {z0 h' : ℝ}
    (hk : ConstEncT R.C.P R.cs R.e0 R.r z0 h') (J : ℕ)
    (hv : viewOK R.C (2 ^ R.cs.length) (tRows R.C R.cs).1 (tRows R.C R.cs).2.1
      (tviewOf R.C R.r.2 (chainT R.C.P R.r (J / 2 ^ R.cs.length) R.e0)) = true) :
    (lane R.C.W (J % 2 ^ R.cs.length) (blockLo R.C (2 ^ R.cs.length) (tRows R.C R.cs).1
        (tRows R.C R.cs).2.1 (tviewOf R.C R.r.2 (chainT R.C.P R.r (J / 2 ^ R.cs.length) R.e0))) : ℝ) ≤
        2 ^ R.C.P * (Real.tanh (z0 + J * h') / 2 ^ ((R.C.E : ℤ) - 150)) ∧
      2 ^ R.C.P * (Real.tanh (z0 + J * h') / 2 ^ ((R.C.E : ℤ) - 150)) ≤
        lane R.C.W (J % 2 ^ R.cs.length) (blockHi R.C (2 ^ R.cs.length) (tRows R.C R.cs).1
          (tRows R.C R.cs).2.1 (tviewOf R.C R.r.2 (chainT R.C.P R.r (J / 2 ^ R.cs.length) R.e0))) := by
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hp
  obtain ⟨hrows, hc⟩ := checkT_facts (h.parts p0 hp0)
  have e := laneT_enc hc hk hrows (J / 2 ^ R.cs.length) (Nat.mod_lt J (Nat.two_pow_pos _)) hv
  have hJ : ((J / 2 ^ R.cs.length : ℕ) : ℝ) * 2 ^ R.cs.length + ((J % 2 ^ R.cs.length : ℕ) : ℝ) = J := by
    have := Nat.div_add_mod' J (2 ^ R.cs.length)
    exact_mod_cast this
  rwa [hJ] at e

private theorem RegionT.P26 {R : RegionT} (h : R.OK) (hp : R.parts ≠ []) : 26 ≤ R.C.P := by
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hp
  exact (cfgOK_facts (checkT_facts (h.parts p0 hp0)).2).1

/-- **A lane of a region decides its input** `tanh z`, `z = z0 + J·h`, for a margin below both
the check's and the excepted lanes'. -/
theorem RegionT.good {R : RegionT} (h : R.OK) (hpt : R.C.pt = false) (hp : R.parts ≠ [])
    {z0 h' : ℝ} (hk : ConstEncT R.C.P R.cs R.e0 R.r z0 h') {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.cs.length) (hJh : J ∉ R.hard) {b : ℝ} (hb0 : 0 ≤ b)
    (hbK : b ≤ R.C.K / 2 ^ R.C.M * Real.tanh (z0 + J * h'))
    (hbKx : b ≤ R.Kx / 2 ^ R.Mx * Real.tanh (z0 + J * h'))
    (hbV : b ≤ Real.tanh (z0 + J * h') / 2 ^ 30) :
    Model.roundAt fmt (Real.tanh (z0 + J * h') - b) =
      Model.roundAt fmt (Real.tanh (z0 + J * h') + b) := by
  obtain ⟨K, M, hKM, hv, hok⟩ := RegionT.lane_ok h hp hk hJ hJh
  obtain ⟨e1, e2⟩ := RegionT.enc h hp hk J hv
  rw [hpt] at hok
  refine good_of_laneH hok (RegionT.P26 h hp) (fun _ => e1) e2 hb0 ?_ hbV
  rcases hKM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hbK
  · exact hbKx

/-- **A hard case of a region**, from its lane checked with no margin: `RN(tanh z) = N·2^ulp`. -/
theorem RegionT.round {R : RegionT} (h : R.OK) (hp : R.parts ≠ []) {z0 h' : ℝ}
    (hk : ConstEncT R.C.P R.cs R.e0 R.r z0 h') {J dd N : ℕ} (hh : R.hardOK J dd N = true) :
    Model.roundAt fmt (Real.tanh (z0 + J * h')) = N * 2 ^ ulpE ((R.C.E : ℤ) - 151 + dd) := by
  have hP := RegionT.P26 h hp
  simp only [RegionT.hardOK, hardT, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq,
    beq_iff_eq] at hh
  obtain ⟨-, ⟨⟨⟨⟨⟨⟨⟨⟨hv, -⟩, -⟩, hd1⟩, hd2⟩, hlo⟩, hhi⟩, hsep⟩, hN⟩⟩ := hh
  obtain ⟨e1, e2⟩ := RegionT.enc h hp hk J hv
  set V := Real.tanh (z0 + J * h')
  set E := R.C.E
  rw [pow2_eq] at hlo hhi
  have h1 : (2 : ℝ) ^ (R.C.P + dd - 1) ≤ 2 ^ R.C.P * (V / 2 ^ ((E : ℤ) - 150)) :=
    le_trans (by exact_mod_cast hlo) e1
  have h2 : 2 ^ R.C.P * (V / 2 ^ ((E : ℤ) - 150)) < 2 ^ (R.C.P + dd) :=
    lt_of_le_of_lt e2 (by exact_mod_cast hhi)
  obtain ⟨b1, b2⟩ := binade_of dd h1 h2 (by omega)
  have hn := near_of_sep hP (gridS_pos hP) hsep e1 e2 le_rfl (by simp) V (Or.inl (by ring))
  rw [hN] at hn
  set KB : ℤ := (E : ℤ) - 151 + dd
  set U := ulpE KB with hU
  have hmul := roundAt_mul_ulp (z := V) (KB := KB)
    (by have := two_zpow_pos' KB
        have e1 : (2 : ℝ) ^ (KB + 1) = 2 * 2 ^ KB := by rw [zpow_add_one₀ (by norm_num)]; ring
        have e2 : (2 : ℝ) ^ (KB + 2) = 4 * 2 ^ KB := by
          rw [show KB + 2 = KB + 1 + 1 by ring, zpow_add_one₀ (by norm_num), e1]; ring
        rw [e2]; rw [e1] at b2; linarith only [b2, this])
    (Or.inl b1)
  have hpos := two_zpow_pos' U
  have hg : OnGrid (((N : ℤ) : ℝ) * 2 ^ U) := by
    apply onGrid_of_int_le _ _ _ (by rw [hU]; unfold ulpE; omega)
    have hz := (abs_lt.1 hn).1
    have hV2 : V < 2 ^ 24 * 2 ^ U := by
      have : (2 : ℝ) ^ (KB + 1) ≤ 2 ^ (((24 : ℕ) : ℤ) + U) :=
        zpow_le_zpow_right₀ (by norm_num) (by rw [hU]; unfold ulpE; omega)
      rw [zpow_add₀ two_ne_zero ((24 : ℕ) : ℤ) U, zpow_natCast] at this
      exact lt_of_lt_of_le b2 this
    have : (N : ℝ) * 2 ^ U < (2 ^ 24 + 1) * 2 ^ U := by linarith only [hz, hV2, hpos]
    have h3 : (N : ℝ) < 2 ^ 24 + 1 := lt_of_mul_lt_mul_right this hpos.le
    have h4 : N < 2 ^ 24 + 1 := by exact_mod_cast h3
    rw [Int.abs_natCast]; omega
  have := roundAt_eq_of_near hmul hg (by push_cast; simpa using hn)
  simpa using this

/-- **A lane of a region of points** outside its hard lanes has no binary32 number within
`m ≤ min(K/2^M, Kx/2^Mx)·tanh z`. -/
theorem RegionT.far {R : RegionT} (h : R.OK) (hpt : R.C.pt = true) (hp : R.parts ≠ [])
    {z0 h' : ℝ} (hk : ConstEncT R.C.P R.cs R.e0 R.r z0 h') {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.cs.length) (hJh : J ∉ R.hard) {m : ℝ}
    (hm : m ≤ R.C.K / 2 ^ R.C.M * Real.tanh (z0 + J * h'))
    (hmx : m ≤ R.Kx / 2 ^ R.Mx * Real.tanh (z0 + J * h'))
    {n : ℕ} {e : ℤ} (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |(n : ℝ) * 2 ^ e - Real.tanh (z0 + J * h')| ≤ m) : False := by
  obtain ⟨K, M, hKM, hv, hok⟩ := RegionT.lane_ok h hp hk hJ hJh
  obtain ⟨e1, e2⟩ := RegionT.enc h hp hk J hv
  rw [hpt] at hok
  have hm' : m ≤ K / 2 ^ M * Real.tanh (z0 + J * h') := by
    rcases hKM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hm
    · exact hmx
  exact far_of_lane hok (RegionT.P26 h hp) e1 e2 (margin_le hm' e2) he hn hx

/-- **An excepted lane of a region of points**, checked by `nearT`: the only binary32 number within
its margin is `N·2^ulpE(KB)`, `KB = E - 151 + dd`, normal unless `E + dd < 25`. -/
theorem RegionT.near {R : RegionT} (h : R.OK) (hp : R.parts ≠ []) {z0 h' : ℝ}
    (hk : ConstEncT R.C.P R.cs R.e0 R.r z0 h') {J dd N : ℕ} (hh : R.nearOK J dd N = true) {m : ℝ}
    (hm : m ≤ R.C.K / 2 ^ R.C.M * Real.tanh (z0 + J * h'))
    {n : ℕ} {e : ℤ} (he : -149 ≤ e) (hn : n < 2 ^ 24)
    (hx : |(n : ℝ) * 2 ^ e - Real.tanh (z0 + J * h')| ≤ m) :
    (n : ℝ) * 2 ^ e = N * 2 ^ ulpE ((R.C.E : ℤ) - 151 + dd) ∧ N < 2 ^ 24 ∧
      (R.C.E + dd < 25 ∨ 2 ^ 23 ≤ N) := by
  have hP := RegionT.P26 h hp
  unfold RegionT.nearOK nearT at hh
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, pow2_eq] at hh
  obtain ⟨-, ⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, -⟩, -⟩, -⟩, hlo⟩, hhi⟩, hN1⟩, hN2⟩, hk1⟩, hk2⟩⟩ := hh
  simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at hN1
  obtain ⟨e1, e2⟩ := RegionT.enc h hp hk J hv
  exact ⟨near_of_enc hP e1 e2 (margin_le hm e2) hlo hhi hk1 hk2 he hn hx, hN2, hN1⟩

/-- The constants of a region from their checks (`Mathri.F32.expOK`): `cs` and `r` of `e^(2h·2^i)`
and `e^(2h·2^L)`, `2h = 2^(k-35)`, and `e0` of `e^(2·z0)`, `2·z0 = n0·2^-48`. -/
theorem constEncT_of {P k n0 : ℕ} {cs : List (ℕ × ℕ)} {e0 r : ℕ × ℕ}
    (hcs : expListOK P (2 ^ (k + 13)) (cs.map Prod.fst) (cs.map Prod.snd) = true)
    (hr : expOK P false (2 ^ (k + 13) * 2 ^ cs.length) 0 0 r.1 r.2 = true)
    (he : expOK P false n0 0 0 e0.1 e0.2 = true) :
    ConstEncT P cs e0 r ((n0 : ℝ) / 2 ^ 48 / 2) (2 ^ k / 2 ^ 36) := by
  obtain ⟨hl, hc⟩ := expListOK_sound _ _ _ hcs
  have hr := expOK_sound hr
  have he := expOK_sound he
  have e13 : ((2 ^ (k + 13) : ℕ) : ℝ) / 2 ^ 48 = 2 * (2 ^ k / 2 ^ 36) := by
    push_cast; rw [pow_add]; field_simp
  have er : Real.exp (expArg false (2 ^ (k + 13) * 2 ^ cs.length)) =
      Real.exp (2 * (2 ^ k / 2 ^ 36)) ^ 2 ^ cs.length := by
    rw [← Real.exp_nat_mul]; congr 1
    unfold expArg; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [Nat.cast_mul, mul_div_right_comm, e13]; push_cast; ring
  have ee : Real.exp (expArg false n0) = Real.exp (2 * ((n0 : ℝ) / 2 ^ 48 / 2)) := by
    unfold expArg; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; ring_nf
  simp only [pow_zero, mul_one, div_one] at hr he
  rw [er] at hr
  rw [ee] at he
  rw [e13] at hc
  simp only [List.length_map] at hl hc
  refine ⟨by positivity, by positivity, fun i hi => ?_, he.1, he.2, hr.1, hr.2⟩
  have hg : cs.getD i (0, 0) = cs[i] := by simp [List.getD_eq_getElem?_getD, hi]
  have := hc i (by simpa using hi) (by simpa using hi)
  simp only [List.getElem_map] at this
  rw [hg]
  exact this

theorem tanh_pos_of_pos {v : ℝ} (hv : 0 < v) : 0 < Real.tanh v := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 hv) (Real.cosh_pos v)

theorem tanh_nonneg_of_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ Real.tanh v := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.2 hv) (Real.cosh_pos v).le

end Mathri.F32
