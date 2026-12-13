/-
The rows of a tile of the binary32 `tan` TMD proof (`Mathri.LaneGeo.tfRows`): over the lanes
`k = a + b·A` of a shape, the rows from below and above enclose `2^P·w_k^n`, `n = 1 … Dn`, with
`w_k = (a·δ1 + b·δ2)·2^gU`, and the rows from below miss by less than `2^bw` (`tfRowsLo_spec`).

* `tfRowsA_inv`: the rows over `a < A`, from the exact rows of `a^n` (`jRows`) scaled by `α^n`.
* `tfUp_lo`, `tfUp_hi`: the upper half of a doubling, `w ↦ w + c`, by the binomial theorem.
* `tfDbl_inv`: the doublings along `b`.
-/
module

public import Mathri.Tan.F32.CR.TMDPoint
public import Mathri.F32.TanhReal

@[expose] public section

namespace Mathri.F32

open Mathri.LaneGeo FloatLib.Numerics.Packed

section Rows

variable {W : ℕ}

theorem row_mulc (hW : 1 ≤ W) {n u c : ℕ} {f : ℕ → ℕ} (hu : Row W n f u)
    (hc : ∀ k < n, f k * c < 2 ^ W) : Row W n (fun k => f k * c) (u * c) := by
  have hl := lane_mul_lt hu hc
  refine ⟨?_, fun k hk => by rw [lane_mul c hl, hu.2 k hk]⟩
  have hle : u * c ≤ mask W n W := le_of_lane_le hW fun j => by
    rw [lane_mul c hl, lane_mask hW le_rfl, lane_row' hu]
    split
    · have := hc j ‹_›; omega
    · simp
  exact lt_of_le_of_lt hle (mask_lt le_rfl)

theorem row_shr (hW : 1 ≤ W) {n u s : ℕ} {f : ℕ → ℕ} (hs : s ≤ W) (hu : Row W n f u) :
    Row W n (fun k => f k >>> s) ((u >>> s) &&& mask W n (W - s)) :=
  ⟨lt_of_le_of_lt Nat.and_le_right (mask_lt (Nat.sub_le W s)), fun k hk => by
    rw [lane_shr_mask hW hs, ite_pos' hk, hu.2 k hk]⟩

private theorem row_mod {m n u : ℕ} {f : ℕ → ℕ} (hu : Row W m f u) (hn : n ≤ m) :
    Row W n f (u % 2 ^ (W * n)) := by
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), fun k hk => ?_⟩
  rw [← hu.2 k (by omega), lane_eq, lane_eq]
  rw [show 2 ^ (W * n) = 2 ^ (W * k) * 2 ^ (W * (n - k)) by
    rw [← Nat.pow_add]; congr 1; rw [← Nat.mul_add]; congr 1; omega]
  rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact Nat.pow_dvd_pow 2 (by
    have : 1 ≤ n - k := by omega
    calc W = W * 1 := (Nat.mul_one W).symm
      _ ≤ W * (n - k) := Nat.mul_le_mul_left W this)

end Rows

/-- The rows `los, his` of `m` lanes enclose `2^P·w_k^(i+1)`, `i < D`, their lanes below
`2^(P+1)`. -/
def TfInv (W P D m : ℕ) (w : ℕ → ℝ) (los his : List ℕ) : Prop :=
  los.length = D ∧ his.length = D ∧ ∀ i < D,
    los.getD i 0 < 2 ^ (W * m) ∧ his.getD i 0 < 2 ^ (W * m) ∧ ∀ k < m,
      lane W k (los.getD i 0) < 2 ^ (P + 1) ∧ lane W k (his.getD i 0) < 2 ^ (P + 1) ∧
      (lane W k (los.getD i 0) : ℝ) ≤ 2 ^ P * w k ^ (i + 1) ∧
      2 ^ P * w k ^ (i + 1) ≤ lane W k (his.getD i 0)

private theorem le_two_pow_clog2 (A : ℕ) : A ≤ 2 ^ clog2 A := by
  unfold clog2
  split
  · rename_i h; interval_cases A <;> simp
  · rename_i h
    have := Nat.lt_log2_self (n := A - 1)
    omega

/-- `2^P·(k·d/2^sh)^n` from below and above, as `tfRowsA` rounds its scalars. -/
private theorem rowsA_real {P KA sh n k dl dh : ℕ} {u : ℝ} (hl : (dl : ℝ) / 2 ^ sh ≤ u)
    (hh : u ≤ (dh : ℝ) / 2 ^ sh) :
    (fl KA (k ^ n) (dl ^ n * 2 ^ (P + KA) / 2 ^ (n * sh)) : ℝ) ≤ 2 ^ P * (k * u) ^ n ∧
      2 ^ P * (k * u) ^ n ≤ (cl KA (k ^ n) (cdiv (dh ^ n * 2 ^ (P + KA)) (2 ^ (n * sh))) : ℝ) := by
  have hs : (0 : ℝ) < 2 ^ sh := by positivity
  have hK : (0 : ℝ) < 2 ^ KA := by positivity
  have hu0 : 0 ≤ u := le_trans (by positivity) hl
  have e : ∀ d : ℕ, ((d ^ n * 2 ^ (P + KA) : ℕ) : ℝ) / ((2 ^ (n * sh) : ℕ) : ℝ) =
      2 ^ KA * (2 ^ P * ((d : ℝ) / 2 ^ sh) ^ n) := fun d => by
    push_cast; rw [pow_mul', div_pow, pow_add]; field_simp
  constructor
  · refine (fl_le KA _ _).trans ?_
    rw [div_le_iff₀ hK]
    have h1 : ((dl ^ n * 2 ^ (P + KA) / 2 ^ (n * sh) : ℕ) : ℝ) ≤ 2 ^ KA * (2 ^ P * u ^ n) := by
      refine (Nat.cast_div_le).trans ?_
      rw [e]; gcongr
    calc ((k ^ n : ℕ) : ℝ) * ((dl ^ n * 2 ^ (P + KA) / 2 ^ (n * sh) : ℕ) : ℝ)
        ≤ (k : ℝ) ^ n * (2 ^ KA * (2 ^ P * u ^ n)) := by
          push_cast; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 ^ P * (k * u) ^ n * 2 ^ KA := by ring
  · refine le_trans ?_ (le_cl KA _ _)
    rw [le_div_iff₀ hK]
    have h1 : 2 ^ KA * (2 ^ P * u ^ n) ≤ ((cdiv (dh ^ n * 2 ^ (P + KA)) (2 ^ (n * sh)) : ℕ) : ℝ) := by
      refine le_trans ?_ (le_cdiv_real _ _ (Nat.two_pow_pos _))
      rw [e]; gcongr
    calc 2 ^ P * (k * u) ^ n * 2 ^ KA = (k : ℝ) ^ n * (2 ^ KA * (2 ^ P * u ^ n)) := by ring
      _ ≤ _ := by push_cast; exact mul_le_mul_of_nonneg_left h1 (by positivity)

private theorem div_le_cdiv (a b : ℕ) : a / b ≤ cdiv a b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · unfold cdiv; exact Nat.div_le_div_right (by omega)

/-- The rows over `a < A` from the exact rows of `a^n`, in the general form of `tfRowsA`. -/
private theorem rowsA_inv {W P KA D A L GX dl dh : ℕ} {u : ℝ} (hW : P + 2 ≤ W) (hKA : KA + 1 ≤ W)
    (hD1 : 1 ≤ D) (hD : D ≤ 16) (hAL : A ≤ 2 ^ L)
    (hB : 2 ^ D * (2 ^ L) ^ D * 2 ^ 5 ≤ 2 ^ W)
    (hc : ∀ i < D, (A - 1) ^ (i + 1) * cdiv (dh ^ (i + 1) * 2 ^ (P + KA)) (2 ^ ((i + 1) * GX)) <
      2 ^ (W - 1))
    (hd : dl ≤ dh) (hl : (dl : ℝ) / 2 ^ GX ≤ u) (hh : u ≤ (dh : ℝ) / 2 ^ GX)
    (hs1 : ((List.range D).map fun i => rowFl W KA A ((jRows W D L 1 (List.replicate D 0)).getD i 0 %
      2 ^ (W * A)) (dl ^ (i + 1) * 2 ^ (P + KA) / 2 ^ ((i + 1) * GX))).all (small W (P + 1) A) = true)
    (hs2 : ((List.range D).map fun i => rowCl W KA A ((jRows W D L 1 (List.replicate D 0)).getD i 0 %
      2 ^ (W * A)) (cdiv (dh ^ (i + 1) * 2 ^ (P + KA)) (2 ^ ((i + 1) * GX)))).all
        (small W (P + 1) A) = true) :
    TfInv W P D A (fun k => k * u)
      ((List.range D).map fun i => rowFl W KA A ((jRows W D L 1 (List.replicate D 0)).getD i 0 %
        2 ^ (W * A)) (dl ^ (i + 1) * 2 ^ (P + KA) / 2 ^ ((i + 1) * GX)))
      ((List.range D).map fun i => rowCl W KA A ((jRows W D L 1 (List.replicate D 0)).getD i 0 %
        2 ^ (W * A)) (cdiv (dh ^ (i + 1) * 2 ^ (P + KA)) (2 ^ ((i + 1) * GX)))) := by
  have hW1 : 1 ≤ W := by omega
  have h0 : JInv W D 1 (List.replicate D 0) := ⟨by simp, fun i hi => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some]
    refine ⟨Nat.two_pow_pos _, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    simp⟩
  have hJ := jRows_inv hW1 hD1 hD L 1 _ le_rfl h0 (by rw [one_mul]; exact hB)
  rw [one_mul] at hJ
  have hWm : 2 ^ (W - 1) * 2 = 2 ^ W := by rw [← pow_succ]; congr 1; omega
  have hKAW : 2 ^ KA ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨by simp, by simp, fun i hi => ?_⟩
  have hr : Row W A (fun j => j ^ (i + 1)) ((jRows W D L 1 (List.replicate D 0)).getD i 0 %
      2 ^ (W * A)) := row_mod (hJ.2 i hi) hAL
  have hkc : ∀ k < A, k ^ (i + 1) * cdiv (dh ^ (i + 1) * 2 ^ (P + KA)) (2 ^ ((i + 1) * GX)) <
      2 ^ (W - 1) := fun k hk =>
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)) (hc i hi)
  have hcc : dl ^ (i + 1) * 2 ^ (P + KA) / 2 ^ ((i + 1) * GX) ≤
      cdiv (dh ^ (i + 1) * 2 ^ (P + KA)) (2 ^ ((i + 1) * GX)) :=
    le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd _)))
      (div_le_cdiv _ _)
  have rl := row_fl hW1 (c := dl ^ (i + 1) * 2 ^ (P + KA) / 2 ^ ((i + 1) * GX))
      (by omega : KA ≤ W) hr fun k hk => by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ hcc) (lt_of_lt_of_le (hkc k hk) ?_)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have rh := row_cl hW1 (c := cdiv (dh ^ (i + 1) * 2 ^ (P + KA)) (2 ^ ((i + 1) * GX)))
      (by omega : KA ≤ W) hr fun k hk => by
    have := hkc k hk; have := Nat.one_le_two_pow (n := KA); omega
  rw [getD_map_range hi]
  rw [getD_map_range hi] at *
  have sl := small_sound hW1 (by omega : P + 1 ≤ W) (all_getD hs1 (i := i) (by simpa using hi))
  have sh := small_sound hW1 (by omega : P + 1 ≤ W) (all_getD hs2 (i := i) (by simpa using hi))
  rw [getD_map_range hi] at sl sh
  refine ⟨rl.1, rh.1, fun k hk => ⟨sl k hk, sh k hk, ?_, ?_⟩⟩
  · rw [rl.2 k hk]; exact (rowsA_real (k := k) hl hh).1
  · rw [rh.2 k hk]; exact (rowsA_real (k := k) hl hh).2

/-! ## Doublings -/

/-- `tfCoef` at any `P`. -/
def coefG (P dl n i e : ℕ) (up : Bool) : ℕ :=
  if up then cdiv (n.choose i * dl ^ (n - i) * 2 ^ P) (2 ^ (e * (n - i)))
  else n.choose i * dl ^ (n - i) * 2 ^ P / 2 ^ (e * (n - i))

/-- `tfUp` at any `W`, `P`. -/
def upG (W P m : ℕ) (rs : List ℕ) (dl e n : ℕ) (up : Bool) : ℕ :=
  ones W m * coefG P dl n 0 e up +
    (((rsum (fun i => rs.getD i 0 * coefG P dl n (i + 1) e up) n +
      (if up then ones W m * (2 ^ P - 1) else 0)) >>> P) &&& mask W m (W - P))

private theorem tfCoef_eq : tfCoef = fun dl n i e up => coefG tfP dl n i e up := rfl

private theorem tfUp_eq : tfUp = upG tfW tfP := rfl

private theorem coefG_mono {P dl dh n i e : ℕ} (hd : dl ≤ dh) :
    coefG P dl n i e false ≤ coefG P dh n i e true := by
  unfold coefG
  exact le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left hd _)))) (div_le_cdiv _ _)

private theorem coefG_lo {P dl n i e : ℕ} {c : ℝ} (hc : (dl : ℝ) / 2 ^ e ≤ c) :
    (coefG P dl n i e false : ℝ) ≤ 2 ^ P * ((n.choose i : ℝ) * c ^ (n - i)) := by
  unfold coefG
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine (Nat.cast_div_le).trans ?_
  have h0 : (0 : ℝ) ≤ dl / 2 ^ e := by positivity
  have : ((n.choose i * dl ^ (n - i) * 2 ^ P : ℕ) : ℝ) / ((2 ^ (e * (n - i)) : ℕ) : ℝ) =
      2 ^ P * ((n.choose i : ℝ) * ((dl : ℝ) / 2 ^ e) ^ (n - i)) := by
    push_cast; rw [pow_mul, div_pow]; field_simp
  rw [this]; gcongr

private theorem coefG_hi {P dh n i e : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ (dh : ℝ) / 2 ^ e) :
    2 ^ P * ((n.choose i : ℝ) * c ^ (n - i)) ≤ (coefG P dh n i e true : ℝ) := by
  unfold coefG
  simp only [↓reduceIte]
  refine le_trans ?_ (le_cdiv_real _ _ (Nat.two_pow_pos _))
  have : ((n.choose i * dh ^ (n - i) * 2 ^ P : ℕ) : ℝ) / ((2 ^ (e * (n - i)) : ℕ) : ℝ) =
      2 ^ P * ((n.choose i : ℝ) * ((dh : ℝ) / 2 ^ e) ^ (n - i)) := by
    push_cast; rw [pow_mul, div_pow]; field_simp
  rw [this]; gcongr

/-- `(w + c)^n` by the binomial theorem, as `upG` adds its terms. -/
private theorem binom_upR (w c : ℝ) (n : ℕ) :
    (w + c) ^ n = (n.choose 0 : ℝ) * c ^ (n - 0) +
      ∑ i ∈ Finset.range n, w ^ (i + 1) * ((n.choose (i + 1) : ℝ) * c ^ (n - (i + 1))) := by
  rw [add_pow, Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- A lane of the upper half from below. -/
private theorem up_lo {P n e dl : ℕ} {w c : ℝ} (hw : 0 ≤ w) (hc : (dl : ℝ) / 2 ^ e ≤ c) (L : ℕ → ℕ)
    (hL : ∀ i < n, (L i : ℝ) ≤ 2 ^ P * w ^ (i + 1)) :
    ((coefG P dl n 0 e false + rsum (fun i => L i * coefG P dl n (i + 1) e false) n / 2 ^ P : ℕ) : ℝ)
      ≤ 2 ^ P * (w + c) ^ n := by
  have hc0 : 0 ≤ c := le_trans (by positivity) hc
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  push_cast
  have h1 : ((rsum (fun i => L i * coefG P dl n (i + 1) e false) n / 2 ^ P : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range n, 2 ^ P * (w ^ (i + 1) * ((n.choose (i + 1) : ℝ) * c ^ (n - (i + 1)))) := by
    refine (Nat.cast_div_le).trans ?_
    rw [rsum_eq, div_le_iff₀ (by positivity), Finset.sum_mul]
    push_cast
    refine Finset.sum_le_sum fun i hi => ?_
    have a := hL i (Finset.mem_range.1 hi)
    have b := coefG_lo (P := P) (n := n) (i := i + 1) hc
    calc (L i : ℝ) * coefG P dl n (i + 1) e false
        ≤ (2 ^ P * w ^ (i + 1)) * (2 ^ P * ((n.choose (i + 1) : ℝ) * c ^ (n - (i + 1)))) :=
          mul_le_mul a b (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have h0 := coefG_lo (P := P) (n := n) (i := 0) hc
  rw [binom_upR, mul_add, Finset.mul_sum]
  linarith only [h0, h1]

/-- A lane of the upper half from above. -/
private theorem up_hi {P n e dh : ℕ} {w c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ (dh : ℝ) / 2 ^ e)
    (H : ℕ → ℕ) (hH : ∀ i < n, 2 ^ P * w ^ (i + 1) ≤ (H i : ℝ)) :
    2 ^ P * (w + c) ^ n ≤ ((coefG P dh n 0 e true +
      (rsum (fun i => H i * coefG P dh n (i + 1) e true) n + (2 ^ P - 1)) / 2 ^ P : ℕ) : ℝ) := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  push_cast
  have h1 : ∑ i ∈ Finset.range n, 2 ^ P * (w ^ (i + 1) * ((n.choose (i + 1) : ℝ) * c ^ (n - (i + 1))))
      ≤ (((rsum (fun i => H i * coefG P dh n (i + 1) e true) n + (2 ^ P - 1)) / 2 ^ P : ℕ) : ℝ) := by
    have e1 := le_cdiv_real (rsum (fun i => H i * coefG P dh n (i + 1) e true) n) (2 ^ P)
      (Nat.two_pow_pos _)
    unfold cdiv at e1
    refine le_trans ?_ (le_trans e1 (le_of_eq (by
      have := Nat.one_le_two_pow (n := P); norm_cast; congr 1; omega)))
    rw [rsum_eq, le_div_iff₀ (by positivity), Finset.sum_mul]
    push_cast
    refine Finset.sum_le_sum fun i hi => ?_
    have a := hH i (Finset.mem_range.1 hi)
    have b := coefG_hi (P := P) (n := n) (i := i + 1) hc0 hc
    calc 2 ^ P * (w ^ (i + 1) * ((n.choose (i + 1) : ℝ) * c ^ (n - (i + 1)))) * 2 ^ P
        = (2 ^ P * w ^ (i + 1)) * (2 ^ P * ((n.choose (i + 1) : ℝ) * c ^ (n - (i + 1)))) := by ring
      _ ≤ (H i : ℝ) * coefG P dh n (i + 1) e true :=
          mul_le_mul a b (by positivity) (Nat.cast_nonneg _)
  have h0 := coefG_hi (P := P) (n := n) (i := 0) hc0 hc
  rw [binom_upR, mul_add, Finset.mul_sum]
  linarith only [h0, h1]

private theorem ones_mul_ite (W m a : ℕ) (up : Bool) :
    (if up then ones W m * a else 0) = ones W m * (if up then a else 0) := by
  cases up <;> simp

/-- The lanes of `upG`, when nothing carries. -/
private theorem upG_row {W P m n e dl : ℕ} {rs : List ℕ} {up : Bool} (hW : 2 * P + 21 ≤ W) (hn : n ≤ 16)
    (hrs : ∀ i < n, rs.getD i 0 < 2 ^ (W * m) ∧ ∀ k < m, lane W k (rs.getD i 0) < 2 ^ (P + 1))
    (hc : ∀ j ≤ n, coefG P dl n j e up < 2 ^ (P + 15)) :
    Row W m (fun k => coefG P dl n 0 e up +
      (rsum (fun i => lane W k (rs.getD i 0) * coefG P dl n (i + 1) e up) n +
        (if up then 2 ^ P - 1 else 0)) / 2 ^ P) (upG W P m rs dl e n up) := by
  have hW1 : 1 ≤ W := by omega
  have hPT : 2 ^ (P + 1) * 2 ^ (P + 15) = 2 ^ (2 * P + 16) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hT4 : 16 * 2 ^ (2 * P + 16) * 2 ^ 1 ≤ 2 ^ W := by
    rw [show 16 = 2 ^ 4 by rfl, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hnT : n * 2 ^ (2 * P + 16) ≤ 16 * 2 ^ (2 * P + 16) := Nat.mul_le_mul_right _ hn
  have hPT' : 2 ^ (P + 15) ≤ 2 ^ (2 * P + 16) := Nat.pow_le_pow_right (by decide) (by omega)
  have hP' : 2 ^ P ≤ 2 ^ (2 * P + 16) := Nat.pow_le_pow_right (by decide) (by omega)
  have hP0 := Nat.two_pow_pos P
  have hterm : ∀ i < n, ∀ k < m, lane W k (rs.getD i 0) * coefG P dl n (i + 1) e up <
      2 ^ (2 * P + 16) := fun i hi k hk => by
    rw [← hPT]
    exact Nat.mul_lt_mul'' ((hrs i hi).2 k hk) (hc (i + 1) (by omega))
  have hrows : ∀ i < n, Row W m (fun k => lane W k (rs.getD i 0) * coefG P dl n (i + 1) e up)
      (rs.getD i 0 * coefG P dl n (i + 1) e up) := fun i hi =>
    row_mulc hW1 (row_lane (hrs i hi).1) fun k hk => by have := hterm i hi k hk; omega
  have hsum := row_rsum hW1 (T := 2 * P + 16) n (by omega) hrows hterm
  have hcst : (if up then 2 ^ P - 1 else 0) < 2 ^ W := by split <;> omega
  have hc2 := row_const hW1 hcst m
  have hX := row_add hW1 hsum.1 hc2 fun k hk => by
    have := hsum.2 k hk; have : (if up then 2 ^ P - 1 else 0) ≤ 2 ^ P := by split <;> omega
    omega
  have hS := row_shr hW1 (by omega : P ≤ W) hX
  have h0 : coefG P dl n 0 e up < 2 ^ W := by have := hc 0 (by omega); omega
  have hA := row_add hW1 (row_const hW1 h0 m) hS fun k hk => by
    have := hsum.2 k hk; have : (if up then 2 ^ P - 1 else 0) ≤ 2 ^ P := by split <;> omega
    have := hc 0 (by omega)
    have : (rsum (fun i => lane W k (rs.getD i 0) * coefG P dl n (i + 1) e up) n +
        (if up then 2 ^ P - 1 else 0)) >>> P ≤ rsum (fun i => lane W k (rs.getD i 0) *
          coefG P dl n (i + 1) e up) n + (if up then 2 ^ P - 1 else 0) := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
    omega
  unfold upG
  rw [ones_mul_ite]
  refine ⟨hA.1, fun k hk => ?_⟩
  rw [hA.2 k hk]
  simp only [Nat.shiftRight_eq_div_pow]

/-- One doubling: the upper half adds `c` to `w`. -/
private theorem dbl_step {W P D m e dl dh : ℕ} {w : ℕ → ℝ} {c : ℝ} {los his : List ℕ}
    (hW : 2 * P + 21 ≤ W) (hD : D ≤ 16) (hI : TfInv W P D m w los his) (hw : ∀ k, 0 ≤ w k)
    (hcl : (dl : ℝ) / 2 ^ e ≤ c) (hch : c ≤ (dh : ℝ) / 2 ^ e) (hd : dl ≤ dh)
    (hc : ∀ i < D, ∀ j < i + 2, coefG P dh (i + 1) j e true < 2 ^ (P + 15))
    (hsl : ((List.range D).map fun i => upG W P m los dl e (i + 1) false).all (small W (P + 1) m) = true)
    (hsh : ((List.range D).map fun i => upG W P m his dh e (i + 1) true).all (small W (P + 1) m) = true) :
    TfInv W P D (2 * m) (fun k => if k < m then w k else w (k - m) + c)
      (List.zipWith (fun a u => a + (u <<< (W * m))) los
        ((List.range D).map fun i => upG W P m los dl e (i + 1) false))
      (List.zipWith (fun a u => a + (u <<< (W * m))) his
        ((List.range D).map fun i => upG W P m his dh e (i + 1) true)) := by
  have hW1 : 1 ≤ W := by omega
  have hc0 : 0 ≤ c := le_trans (by positivity) hcl
  obtain ⟨hl1, hl2, hI⟩ := hI
  refine ⟨by simp [hl1], by simp [hl2], fun i hi => ?_⟩
  have hlen : ∀ l : List ℕ, l.length = D → i < l.length := fun l h => h ▸ hi
  rw [getD_zipWith (hlen _ hl1) (by simpa using hi), getD_zipWith (hlen _ hl2) (by simpa using hi),
    getD_map_range hi, getD_map_range hi]
  have rl := upG_row (P := P) (m := m) (n := i + 1) (e := e) (dl := dl) (rs := los) (up := false) hW
    (by omega) (fun i' hi' => ⟨(hI i' (by omega)).1, fun k hk => ((hI i' (by omega)).2.2 k hk).1⟩)
    (fun j hj => lt_of_le_of_lt (coefG_mono hd) (hc i hi j (by omega)))
  have rh := upG_row (P := P) (m := m) (n := i + 1) (e := e) (dl := dh) (rs := his) (up := true) hW
    (by omega) (fun i' hi' => ⟨(hI i' (by omega)).2.1, fun k hk => ((hI i' (by omega)).2.2 k hk).2.1⟩)
    (fun j hj => hc i hi j (by omega))
  have sl := small_sound hW1 (by omega : P + 1 ≤ W) (all_getD hsl (i := i) (by simpa using hi))
  have sh := small_sound hW1 (by omega : P + 1 ≤ W) (all_getD hsh (i := i) (by simpa using hi))
  rw [getD_map_range hi] at sl sh
  have al := row_append (row_lane (hI i hi).1) rl
  have ah := row_append (row_lane (hI i hi).2.1) rh
  refine ⟨al.1, ah.1, fun k hk => ?_⟩
  rw [al.2 k hk, ah.2 k hk]
  by_cases hkm : k < m
  · simp only [hkm, ↓reduceIte]
    exact (hI i hi).2.2 k hkm
  · simp only [hkm, ↓reduceIte]
    have hk' : k - m < m := by omega
    have s1 := sl _ hk'
    have s2 := sh _ hk'
    rw [rl.2 _ hk'] at s1
    rw [rh.2 _ hk'] at s2
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at s1 s2 ⊢
    refine ⟨s1, s2, ?_, ?_⟩
    · exact up_lo (hw _) hcl _ fun i' hi' => ((hI i' (by omega)).2.2 _ hk').2.2.1
    · exact up_hi hc0 hch _ fun i' hi' => ((hI i' (by omega)).2.2 _ hk').2.2.2

private theorem TfInv.congr {W P D m : ℕ} {w w' : ℕ → ℝ} {los his : List ℕ} (h : TfInv W P D m w los his)
    (hw : ∀ k < m, w k = w' k) : TfInv W P D m w' los his :=
  ⟨h.1, h.2.1, fun i hi => ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1, fun k hk => by
    rw [← hw k hk]; exact (h.2.2 i hi).2.2 k hk⟩⟩

/-- The value of lane `k = a + b·A` of a shape: `a·u1 + b·u2`. -/
def tfw (A : ℕ) (u1 u2 : ℝ) (k : ℕ) : ℝ := (k % A : ℕ) * u1 + (k / A : ℕ) * u2

private theorem tfw_up {A lv k : ℕ} (hA : 0 < A) (u1 u2 : ℝ) (hk : A * 2 ^ lv ≤ k) :
    tfw A u1 u2 (k - A * 2 ^ lv) + 2 ^ lv * u2 = tfw A u1 u2 k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + A * 2 ^ lv := ⟨k - A * 2 ^ lv, by omega⟩
  unfold tfw
  rw [Nat.add_sub_cancel, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hA]
  push_cast; ring

theorem tfw_nonneg {A : ℕ} {u1 u2 : ℝ} (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (k : ℕ) : 0 ≤ tfw A u1 u2 k := by
  unfold tfw; positivity

theorem all_range {D : ℕ} {p : ℕ → Bool} (h : (List.range D).all p = true) {i : ℕ} (hi : i < D) :
    p i = true := List.all_eq_true.1 h i (List.mem_range.2 hi)

private theorem tfDbl_ok (s : TfShape) : ∀ (f lv m : ℕ) (los his : List ℕ) (ok : Bool),
    (tfDbl s f lv m los his ok).2.2 = true → ok = true
  | 0, _, _, _, _, _, h => h
  | f + 1, lv, m, los, his, ok, h => by
    have := tfDbl_ok s f _ _ _ _ _ h
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1

/-- The doublings of `tfDbl`. -/
private theorem tfDbl_inv (s : TfShape) {u1 u2 : ℝ} (hA : 0 < s.A) (hD : s.Dn ≤ 16)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hd : s.d2l ≤ s.d2h)
    (hc : ∀ lv < s.LB, (s.d2l : ℝ) / 2 ^ (tfGX - s.gU - lv) ≤ 2 ^ lv * u2 ∧
      2 ^ lv * u2 ≤ (s.d2h : ℝ) / 2 ^ (tfGX - s.gU - lv)) :
    ∀ (f lv m : ℕ) (los his : List ℕ) (ok : Bool), lv + f ≤ s.LB → m = s.A * 2 ^ lv →
      TfInv tfW tfP s.Dn m (tfw s.A u1 u2) los his →
      (tfDbl s f lv m los his ok).2.2 = true →
      TfInv tfW tfP s.Dn (m * 2 ^ f) (tfw s.A u1 u2) (tfDbl s f lv m los his ok).1
        (tfDbl s f lv m los his ok).2.1
  | 0, lv, m, los, his, ok, _, _, hI, _ => by simpa [tfDbl] using hI
  | f + 1, lv, m, los, his, ok, hf, hm, hI, h => by
    have hok := tfDbl_ok s f _ _ _ _ _ h
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨_, hco⟩, hsl⟩, hsh⟩ := hok
    have h2 : 2 * m = s.A * 2 ^ (lv + 1) := by rw [hm, pow_succ]; ring
    have hI' := dbl_step (c := 2 ^ lv * u2) (by decide : 2 * tfP + 21 ≤ tfW) hD hI
      (tfw_nonneg hu1 hu2) (hc lv (by omega)).1 (hc lv (by omega)).2 hd (fun i hi j hj => by
        have := all_range (all_range hco hi) hj
        simpa [tfCoef_eq] using this) hsl hsh
    have hI'' := hI'.congr fun k hk => by
      split
      · rfl
      · subst hm; exact tfw_up hA u1 u2 (by omega)
    have := tfDbl_inv s hA hD hu1 hu2 hd hc f (lv + 1) (2 * m) _ _ _ (by omega) h2 hI'' h
    rw [show m * 2 ^ (f + 1) = 2 * m * 2 ^ f by rw [pow_succ]; ring]
    exact this

/-- The rows of a shape enclose `2^P·w_k^n` over its lanes. -/
private theorem tfRows_inv (s : TfShape) {u1 u2 : ℝ} (hA : 1 ≤ s.A) (hD1 : 1 ≤ s.Dn) (hD : s.Dn ≤ 16)
    (hB : 2 ^ s.Dn * (2 ^ clog2 s.A) ^ s.Dn * 2 ^ 5 ≤ 2 ^ tfW)
    (hcA : ∀ i < s.Dn, (s.A - 1) ^ (i + 1) *
      cdiv (s.d1h ^ (i + 1) * 2 ^ (tfP + tfKA)) (2 ^ ((i + 1) * (tfGX - s.gU))) < 2 ^ (tfW - 1))
    (hd1 : s.d1l ≤ s.d1h) (hd2 : s.d2l ≤ s.d2h)
    (hu1l : (s.d1l : ℝ) / 2 ^ (tfGX - s.gU) ≤ u1) (hu1h : u1 ≤ (s.d1h : ℝ) / 2 ^ (tfGX - s.gU))
    (hu2 : 0 ≤ u2)
    (hc : ∀ lv < s.LB, (s.d2l : ℝ) / 2 ^ (tfGX - s.gU - lv) ≤ 2 ^ lv * u2 ∧
      2 ^ lv * u2 ≤ (s.d2h : ℝ) / 2 ^ (tfGX - s.gU - lv))
    (h : (tfRows s).2.2 = true) :
    TfInv tfW tfP s.Dn s.m (tfw s.A u1 u2) (tfRows s).1 (tfRows s).2.1 := by
  have hok := tfDbl_ok s _ _ _ _ _ _ h
  simp only [Bool.and_eq_true] at hok
  have hu1 : 0 ≤ u1 := le_trans (by positivity) hu1l
  have h0 := rowsA_inv (W := tfW) (P := tfP) (KA := tfKA) (A := s.A) (L := clog2 s.A)
    (GX := tfGX - s.gU) (dl := s.d1l) (dh := s.d1h) (by decide) (by decide) hD1 hD
    (le_two_pow_clog2 _) hB hcA hd1 hu1l hu1h hok.1 hok.2
  have h0' : TfInv tfW tfP s.Dn (s.A * 2 ^ 0) (tfw s.A u1 u2) (tfRowsA s).1 (tfRowsA s).2 := by
    rw [pow_zero, mul_one]
    refine h0.congr fun k hk => ?_
    unfold tfw
    rw [Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk]
    simp
  have := tfDbl_inv s hA hD hu1 hu2 hd2 hc s.LB 0 (s.A * 2 ^ 0) _ _ _ (by omega) rfl h0' (by
    rw [pow_zero, mul_one]; exact h)
  rw [pow_zero, mul_one] at this
  exact this

/-- The rows from below of `m` lanes: `2^P·w_k^(i+1)` lies in `[lane, lane + 2^bw)`. -/
def TfLo (W P D m : ℕ) (w : ℕ → ℝ) (bw : ℕ) (los : List ℕ) : Prop :=
  los.length = D ∧ ∀ i < D, los.getD i 0 < 2 ^ (W * m) ∧ ∀ k < m,
    lane W k (los.getD i 0) < 2 ^ (P + 1) ∧ (lane W k (los.getD i 0) : ℝ) ≤ 2 ^ P * w k ^ (i + 1) ∧
      2 ^ P * w k ^ (i + 1) < lane W k (los.getD i 0) + 2 ^ bw

private theorem all_zipWith {f : ℕ → ℕ → Bool} {l1 l2 : List ℕ} (h : (List.zipWith f l1 l2).all id = true)
    {i : ℕ} (h1 : i < l1.length) (h2 : i < l2.length) : f (l1.getD i 0) (l2.getD i 0) = true := by
  have := List.all_eq_true.1 h _ (List.getElem_mem (l := List.zipWith f l1 l2) (n := i)
    (by simp [h1, h2]))
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

private theorem small_sound' {W : ℕ} (hW : 1 ≤ W) {B n u : ℕ} (h : small W B n u = true) :
    ∀ k < n, lane W k u < 2 ^ B := by
  rcases le_or_gt B W with hB | hB
  · exact small_sound hW hB h
  · intro k _
    rw [lane_eq]
    exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hB.le)

private theorem TfInv.lo {W P D m bw : ℕ} {w : ℕ → ℝ} {los his : List ℕ} (hW : 1 ≤ W)
    (h : TfInv W P D m w los his)
    (hs : (List.zipWith (fun l h => small W bw m (h - l)) los his).all id = true) :
    TfLo W P D m w bw los := by
  refine ⟨h.1, fun i hi => ⟨(h.2.2 i hi).1, fun k hk => ?_⟩⟩
  have hl1 : i < los.length := h.1 ▸ hi
  have hl2 : i < his.length := h.2.1 ▸ hi
  have hsm := small_sound' hW (all_zipWith hs hl1 hl2) k hk
  obtain ⟨a, _, b, c⟩ := (h.2.2 i hi).2.2 k hk
  have hle : (lane W k (los.getD i 0) : ℝ) ≤ lane W k (his.getD i 0) := le_trans b c
  have hle' : lane W k (los.getD i 0) ≤ lane W k (his.getD i 0) := by exact_mod_cast hle
  have hr := row_sub hW (row_lane (h.2.2 i hi).2.1) (row_lane (h.2.2 i hi).1)
    (fun j _ => by
      rcases Nat.lt_or_ge j m with hj | hj
      · obtain ⟨_, _, b', c'⟩ := (h.2.2 i hi).2.2 j hj
        exact_mod_cast le_trans b' c'
      · rw [lane_eq_zero_of_lt (h.2.2 i hi).1 hj]; exact Nat.zero_le _)
  rw [hr.2 k hk] at hsm
  simp only at hsm
  refine ⟨a, b, ?_⟩
  have : (lane W k (his.getD i 0) : ℝ) < lane W k (los.getD i 0) + 2 ^ bw := by
    have : lane W k (his.getD i 0) < lane W k (los.getD i 0) + 2 ^ bw := by omega
    exact_mod_cast this
  linarith only [this, c]

/-- The rows from below of a shape. -/
theorem tfRowsLo_spec (s : TfShape) {u1 u2 : ℝ} {bw : ℕ} {los : List ℕ}
    (hA : 1 ≤ s.A) (hD1 : 1 ≤ s.Dn) (hD : s.Dn ≤ 16)
    (hB : 2 ^ s.Dn * (2 ^ clog2 s.A) ^ s.Dn * 2 ^ 5 ≤ 2 ^ tfW)
    (hcA : ∀ i < s.Dn, (s.A - 1) ^ (i + 1) *
      cdiv (s.d1h ^ (i + 1) * 2 ^ (tfP + tfKA)) (2 ^ ((i + 1) * (tfGX - s.gU))) < 2 ^ (tfW - 1))
    (hd1 : s.d1l ≤ s.d1h) (hd2 : s.d2l ≤ s.d2h)
    (hu1l : (s.d1l : ℝ) / 2 ^ (tfGX - s.gU) ≤ u1) (hu1h : u1 ≤ (s.d1h : ℝ) / 2 ^ (tfGX - s.gU))
    (hu2 : 0 ≤ u2)
    (hc : ∀ lv < s.LB, (s.d2l : ℝ) / 2 ^ (tfGX - s.gU - lv) ≤ 2 ^ lv * u2 ∧
      2 ^ lv * u2 ≤ (s.d2h : ℝ) / 2 ^ (tfGX - s.gU - lv))
    (h : tfRowsLo s bw = some los) :
    TfLo tfW tfP s.Dn s.m (tfw s.A u1 u2) bw los := by
  unfold tfRowsLo at h
  split at h
  · rename_i hc'
    simp only [Bool.and_eq_true] at hc'
    obtain rfl := Option.some.inj h
    exact (tfRows_inv s hA hD1 hD hB hcA hd1 hd2 hu1l hu1h hu2 hc hc'.1).lo (by decide) hc'.2
  · cases h

end Mathri.F32
