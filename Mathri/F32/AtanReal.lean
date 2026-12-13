/-
The soundness of `Mathri.LaneGeo.checkA` (`Mathri/F32/LaneAtan.lean`): every lane it passes
encloses `2^P·arctan x·2^sh` and keeps the margin from the grid.

* `jRows_inv`, `aRows_row`: the rows hold `j^n` exactly, and `2^P·(j/2^L)^n`.
* `aview_enc`: a block's scalars enclose the positive and negative parts of
  `2^S·atanCoef(c, n)·U^n` and bound the remainder of the series (`Mathri.Real.arctan_taylor`).
* `lane_enc`, `stepA_enc`: the lanes of a block, and the enclosure at the next block.
* `RegionA.good`, `RegionA.round`: what a passing region says about `RN(arctan x ± b)`.
-/
module

public import Mathri.F32.LaneAtan
public import Mathri.F32.TanhReal
public import Mathri.Real.AtanTaylor
public import Mathri.F32.HypReal

@[expose] public section

namespace Mathri.LaneGeo

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics.Packed

/-! ## Exact Gaussian powers -/

private theorem gpow_spec (x y : ℤ) (n : ℕ) :
    ((gpow x y n).1 : ℂ) + (gpow x y n).2 * Complex.I = ((x : ℂ) + y * Complex.I) ^ n := by
  induction n with
  | zero => simp [gpow]
  | succ n ih =>
    rw [pow_succ, ← ih]
    simp only [gpow]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

/-- `Im((Cn + i·A)^n) = A^n·Im((c + i)^n)`, `c = Cn/A`. -/
private theorem gpow_im (Cn A : ℕ) (hA : 0 < A) (n : ℕ) :
    ((gpow Cn A n).2 : ℝ) = A ^ n * (((Cn / A : ℝ) + Complex.I) ^ n).im := by
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have e : ((Cn : ℂ) + (A : ℂ) * Complex.I) = (A : ℂ) * (((Cn / A : ℝ) : ℂ) + Complex.I) := by
    push_cast; field_simp
  have := congrArg Complex.im (gpow_spec Cn A n)
  rw [Int.cast_natCast, Int.cast_natCast, e, mul_pow] at this
  rw [← Complex.ofReal_natCast A, ← Complex.ofReal_pow, Complex.im_ofReal_mul] at this
  simpa using this

/-! ## Lists -/

private theorem getD_dup : ∀ (l : List ℕ) (k : ℕ), (dup l).getD k 0 = l.getD (k / 2) 0
  | [], k => by simp [dup]
  | a :: l, 0 => by simp [dup]
  | a :: l, 1 => by simp [dup]
  | a :: l, k + 2 => by
    rw [show (k + 2) / 2 = k / 2 + 1 by omega]
    simpa [dup] using getD_dup l k

theorem getD_inter : ∀ (l m : List ℕ), l.length = m.length → ∀ k : ℕ,
    (inter l m).getD k 0 = if k % 2 = 0 then l.getD (k / 2) 0 else m.getD (k / 2) 0
  | [], [], _, k => by simp [inter]
  | a :: l, b :: m, h, 0 => by simp [inter]
  | a :: l, b :: m, h, 1 => by simp [inter]
  | a :: l, b :: m, h, k + 2 => by
    rw [show (k + 2) / 2 = k / 2 + 1 by omega, show (k + 2) % 2 = k % 2 by omega]
    have := getD_inter l m (by simpa using h) k
    simpa [inter] using this
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-! ## The rows of `j^n` -/

section Rows

variable {W : ℕ}

/-- The rows `rs` of `m` lanes hold `j^1 … j^D`. -/
def JInv (W D m : ℕ) (rs : List ℕ) : Prop :=
  rs.length = D ∧ ∀ i < D, Row W m (fun j => j ^ (i + 1)) (rs.getD i 0)

private theorem choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  rw [← Nat.sum_range_choose n]
  rcases Nat.lt_or_ge n k with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; exact Nat.zero_le _
  · exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))

/-- `(j + m)^n` by the binomial theorem, as `jUp` adds its terms. -/
private theorem binom_up (j m n : ℕ) :
    (j + m) ^ n = m ^ n + ∑ k ∈ Finset.range n, j ^ (k + 1) * (n.choose (k + 1) * m ^ (n - (k + 1))) := by
  rw [add_pow, Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_id]; ring

/-- One doubling of the rows of `j^n`. -/
private theorem jUp_row (hW : 1 ≤ W) {D m : ℕ} {rs : List ℕ} (hI : JInv W D m rs) (hm : 1 ≤ m) (hD : D ≤ 16)
    (hB : 2 ^ D * (2 * m) ^ D * 2 ^ 5 ≤ 2 ^ W) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ D) :
    Row W m (fun j => (j + m) ^ n) (jUp W m rs n) := by
  set T := W - 5
  have hX : 1 ≤ 2 ^ D * (2 * m) ^ D := Nat.mul_le_mul (Nat.one_le_two_pow) (Nat.one_le_pow _ _ (by omega))
  have h5 : 5 ≤ W := by
    have : 2 ^ 5 ≤ 2 ^ W := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hB
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 this
  have hTW : 2 ^ T * 2 ^ 5 = 2 ^ W := by rw [← Nat.pow_add]; congr 1; omega
  have hT' : 2 ^ D * (2 * m) ^ D ≤ 2 ^ T := by
    rw [← hTW] at hB; exact Nat.le_of_mul_le_mul_right hB (by positivity)
  have hm2 : m ^ n ≤ (2 * m) ^ D := le_trans (Nat.pow_le_pow_left (by omega) n)
    (Nat.pow_le_pow_right (by omega) hn)
  have hterm : ∀ k < n, ∀ j < m, j ^ (k + 1) * (n.choose (k + 1) * m ^ (n - (k + 1))) < 2 ^ T := by
    intro k hk j hj
    have h1 : j ^ (k + 1) * m ^ (n - (k + 1)) < m ^ n := by
      have : j ^ (k + 1) < m ^ (k + 1) := Nat.pow_lt_pow_left hj (by omega)
      calc j ^ (k + 1) * m ^ (n - (k + 1)) < m ^ (k + 1) * m ^ (n - (k + 1)) :=
            Nat.mul_lt_mul_of_pos_right this (Nat.pow_pos (by omega))
        _ = m ^ n := by rw [← Nat.pow_add]; congr 1; omega
    have h2 : n.choose (k + 1) ≤ 2 ^ D :=
      le_trans (choose_le_two_pow n (k + 1)) (Nat.pow_le_pow_right (by decide) hn)
    calc j ^ (k + 1) * (n.choose (k + 1) * m ^ (n - (k + 1)))
        = n.choose (k + 1) * (j ^ (k + 1) * m ^ (n - (k + 1))) := by ring
      _ ≤ 2 ^ D * (j ^ (k + 1) * m ^ (n - (k + 1))) := Nat.mul_le_mul_right _ h2
      _ < 2 ^ D * (2 * m) ^ D :=
        Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 hm2) (Nat.two_pow_pos _)
      _ ≤ 2 ^ T := hT'
  have hTle : 2 ^ T ≤ 2 ^ W := by rw [← hTW]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hrows : ∀ k < n, Row W m (fun j => fl 0 (j ^ (k + 1)) (n.choose (k + 1) * m ^ (n - (k + 1))))
      (rowFl W 0 m (rs.getD k 0) (n.choose (k + 1) * m ^ (n - (k + 1)))) := fun k hk =>
    row_fl hW (Nat.zero_le _) (hI.2 k (by omega)) fun j hj => by
      have := hterm k hk j hj; omega
  have hfl : ∀ a c : ℕ, fl 0 a c = a * c := fun a c => by simp [fl]
  have hnT : n * 2 ^ T ≤ 2 ^ 4 * 2 ^ T := Nat.mul_le_mul_right _ (by omega)
  have h16 : 2 ^ 4 * 2 ^ T + 2 ^ T ≤ 2 ^ W := by rw [← hTW]; omega
  have hsum := row_rsum hW (T := T) n (by omega) hrows
    (fun k hk j hj => by rw [hfl]; exact hterm k hk j hj)
  have hconst : m ^ n < 2 ^ T := by
    have : (2 * m) ^ D < 2 ^ D * (2 * m) ^ D := by
      have := Nat.one_lt_two_pow_iff.2 (show D ≠ 0 by omega)
      have h0 : 0 < (2 * m) ^ D := Nat.pow_pos (by omega)
      calc (2 * m) ^ D = 1 * (2 * m) ^ D := (one_mul _).symm
        _ < 2 ^ D * (2 * m) ^ D := Nat.mul_lt_mul_of_pos_right this h0
    omega
  have hc := row_const hW (c := m ^ n) (by omega) m
  have hadd := row_add hW hc hsum.1 fun j hj => by have := hsum.2 j hj; omega
  refine ⟨hadd.1, fun j hj => ?_⟩
  unfold jUp
  rw [hadd.2 j hj]
  dsimp only
  rw [binom_up, rsum_eq]
  simp only [hfl]

/-- The doublings of `jRows`. -/
theorem jRows_inv (hW : 1 ≤ W) {D : ℕ} (hD1 : 1 ≤ D) (hD : D ≤ 16) :
    ∀ (L m : ℕ) (rs : List ℕ), 1 ≤ m → JInv W D m rs →
      2 ^ D * (m * 2 ^ L) ^ D * 2 ^ 5 ≤ 2 ^ W → JInv W D (m * 2 ^ L) (jRows W D L m rs)
  | 0, m, rs, _, hI, _ => by simpa [jRows] using hI
  | L + 1, m, rs, hm, hI, hB => by
    have h2m : m * 2 ^ (L + 1) = 2 * m * 2 ^ L := by rw [pow_succ]; ring
    rw [h2m] at hB ⊢
    have hB1 : 2 ^ D * (2 * m) ^ D * 2 ^ 5 ≤ 2 ^ W :=
      le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L)) D))) hB
    refine jRows_inv hW hD1 hD L (2 * m) _ (by omega) ⟨?_, fun i hi => ?_⟩ hB
    · simp [hI.1]
    · have hlen : i < rs.length := by rw [hI.1]; exact hi
      have hlen2 : i < ((List.range D).map fun i => jUp W m rs (i + 1)).length := by simpa using hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hlen,
        List.getElem?_eq_getElem hlen2]
      simp only [Option.getD_some, List.getElem_map, List.getElem_range]
      have hr := row_append (hI.2 i hi) (jUp_row hW hI hm hD hB1 (n := i + 1) (by omega) (by omega))
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some] at hr
      refine ⟨hr.1, fun k hk => ?_⟩
      rw [hr.2 k hk]
      dsimp only
      split_ifs with h
      · rfl
      · congr 1; omega

end Rows

/-- The rows of a block: `2^P·(j/2^L)^n` at `2n - 2` and `2n - 1`, exactly. -/
private theorem aRows_row {W P L D : ℕ} (hW : P + D + 5 ≤ W) (hD1 : 1 ≤ D) (hD : D ≤ 16) (hLD : L * D ≤ P)
    {i : ℕ} (hi : i < 2 * D) :
    Row W (2 ^ L) (fun j => j ^ (i / 2 + 1) * 2 ^ (P - L * (i / 2 + 1))) ((aRows W P L D).getD i 0) := by
  have hW1 : 1 ≤ W := by omega
  have h0 : JInv W D 1 (List.replicate D 0) := ⟨by simp, fun i hi => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some]
    refine ⟨Nat.two_pow_pos _, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    simp⟩
  have hB : 2 ^ D * (1 * 2 ^ L) ^ D * 2 ^ 5 ≤ 2 ^ W := by
    rw [one_mul, ← pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hJ := jRows_inv hW1 hD1 hD L 1 _ le_rfl h0 hB
  rw [one_mul] at hJ
  unfold aRows
  rw [getD_dup]
  have hi2 : i / 2 < D := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi2, Option.map_some,
    Option.getD_some]
  refine row_fl hW1 (Nat.zero_le _) (hJ.2 _ hi2) fun j hj => ?_
  have h1 : j ^ (i / 2 + 1) < 2 ^ (L * (i / 2 + 1)) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left hj (by omega)
  have h2 : L * (i / 2 + 1) ≤ P := le_trans (Nat.mul_le_mul_left _ (by omega)) hLD
  calc j ^ (i / 2 + 1) * 2 ^ (P - L * (i / 2 + 1)) < 2 ^ (L * (i / 2 + 1)) * 2 ^ (P - L * (i / 2 + 1)) :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
    _ = 2 ^ P := by rw [← Nat.pow_add]; congr 1; omega
    _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)

/-- The value of a lane of `aRows`. -/
private theorem aRows_lane_real {P L n j : ℕ} (hn : L * n ≤ P) :
    ((j ^ n * 2 ^ (P - L * n) : ℕ) : ℝ) = 2 ^ P * ((j : ℝ) / 2 ^ L) ^ n := by
  push_cast
  rw [div_pow, ← pow_mul, show (2 : ℝ) ^ P = 2 ^ (P - L * n) * 2 ^ (L * n) by
    rw [← pow_add]; congr 1; omega]
  field_simp

/-! ## The scalars of a block -/

/-- `2^S·atanCoef(c, n)·U^n`, `c = Cn/A`, `U = Un/A`, as the quotient `aview` rounds. -/
private theorem aNum_div {S Cn A Un n : ℕ} (hA : 0 < A) (hn : 1 ≤ n) :
    ((aNum S Cn A Un n : ℤ) : ℝ) / (aDen Cn A n : ℝ) =
      2 ^ S * (Mathri.Real.atanCoef (Cn / A) n * ((Un : ℝ) / A) ^ n) := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hA0 : (A : ℝ) ≠ 0 := hA'.ne'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold aNum aDen Mathri.Real.atanCoef
  have hg := gpow_im Cn A hA n
  generalize (((((Cn : ℝ) / A : ℝ) : ℂ) + Complex.I) ^ n).im = y at hg ⊢
  rw [Int.cast_mul, Int.cast_mul, hg]
  have e1 : 1 + ((Cn : ℝ) / A) ^ 2 = ((A : ℝ) * A + Cn * Cn) / A ^ 2 := by field_simp
  push_cast
  rw [e1, div_pow, div_pow, ← pow_mul]
  have hd : (0 : ℝ) < (A : ℝ) * A + Cn * Cn := by positivity
  field_simp
  ring

private theorem toNat_real (z : ℤ) : ((z.toNat : ℕ) : ℝ) = max (z : ℝ) 0 := by
  rcases le_total 0 z with h | h
  · have e : ((z.toNat : ℕ) : ℝ) = ((z.toNat : ℤ) : ℝ) := by norm_cast
    rw [e, Int.toNat_of_nonneg h, max_eq_left (by exact_mod_cast h)]
  · rw [Int.toNat_of_nonpos h, max_eq_right (by exact_mod_cast h)]; simp

private theorem div_le_real (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le

theorem le_cdiv_real (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ (cdiv a b : ℕ) := by
  unfold cdiv
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have : a ≤ (a + b - 1) / b * b := by
    have := Nat.lt_div_mul_add (a := a + b - 1) hb
    omega
  exact_mod_cast this

/-- The coefficient of `x^n` in a block: `α_n = atanCoef(c, n)·U^n`. -/
noncomputable def alpha (Cn A Un : ℕ) (n : ℕ) : ℝ :=
  Mathri.Real.atanCoef (Cn / A) n * ((Un : ℝ) / A) ^ n

/-- The real scalar of a row of a block: the positive part of `α_n` at `2n - 2`, the negative
part at `2n - 1`. -/
noncomputable def cfA (sh Cn A Un : ℕ) (k : ℕ) : ℝ :=
  2 ^ sh * (if k % 2 = 0 then max (alpha Cn A Un (k / 2 + 1)) 0 else max (-alpha Cn A Un (k / 2 + 1)) 0)

private theorem cfA_nonneg (sh Cn A Un k : ℕ) : 0 ≤ cfA sh Cn A Un k := by
  unfold cfA; split <;> positivity

/-- **The scalars of a block** enclose the coefficients and bound the remainder. -/
private theorem aview_enc {D P sh Cn A Un tLo tHi : ℕ} (hA : 0 < A) {k : ℕ} (hk : k < 2 * D) :
    let v := aview D (P + sh) Cn A Un tLo tHi
    (v.aLo.getD k 0 : ℝ) ≤ 2 ^ P * cfA sh Cn A Un k ∧ 2 ^ P * cfA sh Cn A Un k ≤ v.aHi.getD k 0 := by
  intro v
  have hk2 : k / 2 < D := by omega
  have hden : 0 < aDen Cn A (k / 2 + 1) := by
    unfold aDen; exact Nat.mul_pos (by omega) (Nat.pow_pos (by nlinarith))
  have hden' : (0 : ℝ) < aDen Cn A (k / 2 + 1) := by exact_mod_cast hden
  have hq := aNum_div (S := P + sh) (Cn := Cn) (Un := Un) hA (n := k / 2 + 1) (by omega)
  have hlen : ∀ f g : ℕ → ℕ, ((List.range D).map f).length = ((List.range D).map g).length := by simp
  have hmap : ∀ f : ℕ → ℕ, ((List.range D).map f).getD (k / 2) 0 = f (k / 2) := fun f => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk2, Option.map_some,
      Option.getD_some]
  simp only [v, aview]
  rw [getD_inter _ _ (hlen _ _), getD_inter _ _ (hlen _ _), hmap, hmap, hmap, hmap]
  unfold cfA
  have e2 : (2 : ℝ) ^ (P + sh) = 2 ^ P * 2 ^ sh := by rw [pow_add]
  have hmax : ∀ a : ℝ, max (2 ^ (P + sh) * a) 0 = 2 ^ P * (2 ^ sh * max a 0) := fun a => by
    rw [e2]
    rcases le_total 0 a with h | h
    · rw [max_eq_left h, max_eq_left (by positivity)]; ring
    · rw [max_eq_right h, max_eq_right (by
        have : (0 : ℝ) ≤ 2 ^ P * 2 ^ sh := by positivity
        nlinarith only [this, h])]; ring
  split
  · -- the positive part
    have hpos : ((aNum (P + sh) Cn A Un (k / 2 + 1)).toNat : ℝ) / aDen Cn A (k / 2 + 1) =
        2 ^ P * (2 ^ sh * max (alpha Cn A Un (k / 2 + 1)) 0) := by
      rw [toNat_real, ← max_div_div_right hden'.le, zero_div, hq, ← alpha, hmax]
    rw [← hpos]
    exact ⟨div_le_real _ _, le_cdiv_real _ _ hden⟩
  · have hneg : ((-aNum (P + sh) Cn A Un (k / 2 + 1)).toNat : ℝ) / aDen Cn A (k / 2 + 1) =
        2 ^ P * (2 ^ sh * max (-alpha Cn A Un (k / 2 + 1)) 0) := by
      rw [toNat_real, ← max_div_div_right hden'.le, zero_div, Int.cast_neg, neg_div, hq, ← alpha,
        ← hmax, mul_neg]
    rw [← hneg]
    exact ⟨div_le_real _ _, le_cdiv_real _ _ hden⟩

/-- The bound on the remainder: `2^P·2^sh·2·ρ²^H ≤ eps`, `ρ² = U²/(1 + c²)`. -/
private theorem aview_eps {D P sh Cn A Un tLo tHi : ℕ} (hA : 0 < A) :
    2 ^ P * (2 ^ sh * (2 * (((Un : ℝ) / A) ^ 2 / (1 + ((Cn : ℝ) / A) ^ 2)) ^ ((D + 1) / 2))) ≤
      ((aview D (P + sh) Cn A Un tLo tHi).eps : ℝ) := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hd : 0 < A * A + Cn * Cn := by nlinarith
  simp only [aview]
  refine le_trans (le_of_eq ?_) (le_cdiv_real _ _ (Nat.pow_pos hd))
  push_cast
  have e1 : ((Un : ℝ) / A) ^ 2 / (1 + ((Cn : ℝ) / A) ^ 2) = (Un : ℝ) ^ 2 / ((A : ℝ) * A + Cn * Cn) := by
    field_simp
  rw [e1, div_pow, pow_mul, pow_succ, pow_add]
  ring

/-! ## The series in a block -/

/-- A sum over `2D` indices, by pairs. -/
theorem sum_pairs (f : ℕ → ℝ) : ∀ D : ℕ,
    ∑ k ∈ Finset.range (2 * D), f k = ∑ i ∈ Finset.range D, (f (2 * i) + f (2 * i + 1))
  | 0 => by simp
  | D + 1 => by
    rw [show 2 * (D + 1) = 2 * D + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, sum_pairs f D]
    ring

/-- **`arctan(c + x·U)` as the block's sum**, `x = j/2^L ∈ [0, 1]`, with the parts of each `α_n`
on their own rows. -/
private theorem atan_block {Cn A Un D : ℕ} (hA : 0 < A) (hconv : 4 * Un * Un ≤ A * A + Cn * Cn) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (sh : ℕ) :
    ∃ r : ℝ, |r| ≤ 2 ^ sh * (2 * (((Un : ℝ) / A) ^ 2 / (1 + ((Cn : ℝ) / A) ^ 2)) ^ ((D + 1) / 2)) ∧
      2 ^ sh * Real.arctan (Cn / A + x * (Un / A)) = 2 ^ sh * Real.arctan (Cn / A) +
        ∑ k ∈ Finset.range (2 * D), (if k % 2 = 0 then cfA sh Cn A Un k * x ^ (k / 2 + 1) else 0) -
        ∑ k ∈ Finset.range (2 * D), (if k % 2 = 1 then cfA sh Cn A Un k * x ^ (k / 2 + 1) else 0) +
        r := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  set c : ℝ := Cn / A
  set U : ℝ := Un / A
  have hc : 0 ≤ c := by positivity
  have hU : 0 ≤ U := by positivity
  have hU2 : U ^ 2 ≤ (1 + c ^ 2) / 4 := by
    have h : (4 * Un * Un : ℝ) ≤ A * A + Cn * Cn := by exact_mod_cast hconv
    have e1 : U ^ 2 = (Un : ℝ) ^ 2 / A ^ 2 := by simp only [U, div_pow]
    have e2 : (1 + c ^ 2) / 4 = ((A : ℝ) * A + Cn * Cn) / (4 * A ^ 2) := by
      simp only [c]; field_simp
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [h, hA']
  set u := x * U
  have hu : 0 ≤ u := mul_nonneg hx0 hU
  have huU : u ≤ U := by simp only [u]; nlinarith only [hx1, hU]
  have hu2 : u ^ 2 ≤ (1 + c ^ 2) / 4 := le_trans (pow_le_pow_left₀ hu huU 2) hU2
  have ht := Mathri.Real.arctan_taylor hc hu hu2 D
  set R := Real.arctan (c + u) - Real.arctan c - ∑ n ∈ Finset.range (D + 1), Mathri.Real.atanCoef c n * u ^ n
  refine ⟨2 ^ sh * R, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by positivity)]
    have hs : 0 < 1 + c ^ 2 := by positivity
    have : (u ^ 2 / (1 + c ^ 2)) ^ ((D + 1) / 2) ≤ (U ^ 2 / (1 + c ^ 2)) ^ ((D + 1) / 2) := by
      gcongr
    have : |R| ≤ 2 * (U ^ 2 / (1 + c ^ 2)) ^ ((D + 1) / 2) := by linarith only [ht, this]
    gcongr
  · have hsum : ∑ n ∈ Finset.range (D + 1), Mathri.Real.atanCoef c n * u ^ n =
        ∑ i ∈ Finset.range D, alpha Cn A Un (i + 1) * x ^ (i + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Mathri.Real.atanCoef, Nat.cast_zero, zero_mul, div_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [alpha, Mathri.Real.atanCoef, u, mul_pow]
      ring
    have hsplit : ∀ a : ℝ, a = max a 0 - max (-a) 0 := fun a => by
      rcases le_total 0 a with h | h
      · rw [max_eq_left h, max_eq_right (by linarith only [h])]; ring
      · rw [max_eq_right h, max_eq_left (by linarith only [h])]; ring
    have he : ∑ k ∈ Finset.range (2 * D), (if k % 2 = 0 then cfA sh Cn A Un k * x ^ (k / 2 + 1) else 0) -
        ∑ k ∈ Finset.range (2 * D), (if k % 2 = 1 then cfA sh Cn A Un k * x ^ (k / 2 + 1) else 0) =
        2 ^ sh * ∑ i ∈ Finset.range D, alpha Cn A Un (i + 1) * x ^ (i + 1) := by
      rw [sum_pairs, sum_pairs, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have m0 : (2 * i) % 2 = 0 := by omega
      have m1 : (2 * i + 1) % 2 = 1 := by omega
      have d0 : (2 * i) / 2 = i := by omega
      have d1 : (2 * i + 1) / 2 = i := by omega
      simp only [m0, m1, d0, d1, cfA, ↓reduceIte, zero_ne_one, one_ne_zero, add_zero, zero_add]
      linear_combination (-(2 ^ sh * x ^ (i + 1))) * hsplit (alpha Cn A Un (i + 1))
    rw [add_sub_assoc, he]
    simp only [R]
    rw [← hsum]
    ring


/-! ## The lanes of a block -/

private theorem cast_ite_zero (c : Prop) [Decidable c] (a : ℕ) :
    (((if c then a else 0 : ℕ)) : ℝ) = if c then (a : ℝ) else 0 := by split <;> simp

/-- **The lanes of a block**, for any rows and scalars: if the rows hold `2^P·X_i` and the scalars
enclose `2^P·Cf_i`, `2^P·T` and bound `2^P·|r|`, the lanes enclose `2^P·V`,
`V = T + Σ_even Cf_i·X_i - Σ_odd Cf_i·X_i + r`. -/
theorem lane_enc_gen {C : TCfg} (hc : cfgOK C = true) {m : ℕ} {rows : List ℕ}
    (hI : RowsLt C.W (C.P + 1) C.D m rows rows) {v : TView} (hv : viewOK C m rows rows v = true)
    {j : ℕ} (hj : j < m) {X Cf : ℕ → ℝ} (hX0 : ∀ i, 0 ≤ X i) (hCf0 : ∀ i, 0 ≤ Cf i)
    (hX : ∀ i < C.D, (lane C.W j (rows.getD i 0) : ℝ) = 2 ^ C.P * X i)
    (hCf : ∀ i < C.D, (v.aLo.getD i 0 : ℝ) ≤ 2 ^ C.P * Cf i ∧ 2 ^ C.P * Cf i ≤ v.aHi.getD i 0)
    {T Er rr : ℝ} (hT1 : (v.tLo : ℝ) ≤ 2 ^ C.P * T) (hT2 : 2 ^ C.P * T ≤ v.tHi)
    (hE : 2 ^ C.P * Er ≤ v.eps) (hrr : |rr| ≤ Er) :
    (lane C.W j (blockLo C m rows rows v) : ℝ) ≤
        2 ^ C.P * (T + ∑ i ∈ Finset.range C.D, (if i % 2 = 0 then Cf i * X i else 0) -
          ∑ i ∈ Finset.range C.D, (if i % 2 = 1 then Cf i * X i else 0) + rr) ∧
      2 ^ C.P * (T + ∑ i ∈ Finset.range C.D, (if i % 2 = 0 then Cf i * X i else 0) -
          ∑ i ∈ Finset.range C.D, (if i % 2 = 1 then Cf i * X i else 0) + rr) ≤
        lane C.W j (blockHi C m rows rows v) := by
  obtain ⟨bl, bh, hf⟩ := block_rows hc hI hv
  obtain ⟨hnh, hnl, hte, htt⟩ := hf j hj
  rw [bl.2 j hj, bh.2 j hj]
  have tl : ∀ i < C.D, (fl C.P (lane C.W j (rows.getD i 0)) (v.aLo.getD i 0) : ℝ) ≤
      2 ^ C.P * (Cf i * X i) := fun i hi => by
    have := fl_le_mul (hX0 i) (le_of_eq (hX i hi)) (hCf i hi).1
    calc _ ≤ _ := this
      _ = _ := by ring
  have th : ∀ i < C.D, 2 ^ C.P * (Cf i * X i) ≤
      (cl C.P (lane C.W j (rows.getD i 0)) (v.aHi.getD i 0) : ℝ) := fun i hi => by
    have := mul_le_cl (hCf0 i) (le_of_eq (hX i hi).symm) (hCf i hi).2
    calc _ = _ := by ring
      _ ≤ _ := this
  have cast_par : ∀ (par : ℕ) (op : ℕ → ℕ → ℕ) (rs cf : List ℕ),
      ((parLane C.D par op C.W rs cf j : ℕ) : ℝ) = ∑ i ∈ Finset.range C.D,
        (if i % 2 = par then (op (lane C.W j (rs.getD i 0)) (cf.getD i 0) : ℝ) else 0) :=
    fun par op rs cf => by
      unfold parLane; rw [rsum_eq]; push_cast; rfl
  have hsum : ∀ (par : ℕ) (f : ℕ → ℝ) (g : ℕ → ℝ), (∀ i < C.D, f i ≤ g i) →
      ∑ i ∈ Finset.range C.D, (if i % 2 = par then f i else 0) ≤
        ∑ i ∈ Finset.range C.D, (if i % 2 = par then g i else 0) := fun par f g hfg =>
    Finset.sum_le_sum fun i hi => by
      split
      · exact hfg i (Finset.mem_range.1 hi)
      · exact le_rfl
  have hPe : ∀ par : ℕ, ∑ i ∈ Finset.range C.D,
      (if i % 2 = par then 2 ^ C.P * (Cf i * X i) else 0) =
      2 ^ C.P * ∑ i ∈ Finset.range C.D, (if i % 2 = par then Cf i * X i else 0) :=
    fun par => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by split <;> ring
  have pl := hsum 0 _ _ tl
  have ph := hsum 0 _ _ th
  have nl := hsum 1 _ _ tl
  have nh := hsum 1 _ _ th
  rw [hPe] at pl ph nl nh
  obtain ⟨r1, r2⟩ := abs_le.1 hrr
  have hP : (0 : ℝ) < 2 ^ C.P := by positivity
  have hEr : 2 ^ C.P * (-Er) ≤ 2 ^ C.P * rr := mul_le_mul_of_nonneg_left r1 hP.le
  have hEr' : 2 ^ C.P * rr ≤ 2 ^ C.P * Er := mul_le_mul_of_nonneg_left r2 hP.le
  constructor
  · rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega), cast_par, cast_par]
    nlinarith only [hE, hT1, pl, nh, hEr]
  · rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, cast_par, cast_par]
    nlinarith only [hE, hT2, ph, nl, hEr']

/-- **The enclosure at the next block**: the same scalars at `X_i = 1`. -/
theorem stepA_enc {P K : ℕ} {v : TView} {Cf : ℕ → ℝ}
    (hCf : ∀ i < K, (v.aLo.getD i 0 : ℝ) ≤ 2 ^ P * Cf i ∧ 2 ^ P * Cf i ≤ v.aHi.getD i 0)
    {T Er rr : ℝ} (hT1 : (v.tLo : ℝ) ≤ 2 ^ P * T) (hT2 : 2 ^ P * T ≤ v.tHi)
    (hE : 2 ^ P * Er ≤ v.eps) (hrr : |rr| ≤ Er)
    (hV : 0 ≤ T + ∑ i ∈ Finset.range K, (if i % 2 = 0 then Cf i else 0) -
          ∑ i ∈ Finset.range K, (if i % 2 = 1 then Cf i else 0) + rr) :
    ((stepA K v).1 : ℝ) ≤
        2 ^ P * (T + ∑ i ∈ Finset.range K, (if i % 2 = 0 then Cf i else 0) -
          ∑ i ∈ Finset.range K, (if i % 2 = 1 then Cf i else 0) + rr) ∧
      2 ^ P * (T + ∑ i ∈ Finset.range K, (if i % 2 = 0 then Cf i else 0) -
          ∑ i ∈ Finset.range K, (if i % 2 = 1 then Cf i else 0) + rr) ≤ (stepA K v).2 := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have cast_sp : ∀ (par : ℕ) (l : List ℕ), ((sumPar K par l : ℕ) : ℝ) =
      ∑ i ∈ Finset.range K, (if i % 2 = par then (l.getD i 0 : ℝ) else 0) := fun par l => by
    unfold sumPar; rw [rsum_eq, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => cast_ite_zero _ _
  have hsum : ∀ (par : ℕ) (f g : ℕ → ℝ), (∀ i < K, f i ≤ g i) →
      ∑ i ∈ Finset.range K, (if i % 2 = par then f i else 0) ≤
        ∑ i ∈ Finset.range K, (if i % 2 = par then g i else 0) := fun par f g hfg =>
    Finset.sum_le_sum fun i hi => by
      split
      · exact hfg i (Finset.mem_range.1 hi)
      · exact le_rfl
  have hPe : ∀ par : ℕ, ∑ i ∈ Finset.range K, (if i % 2 = par then 2 ^ P * Cf i else 0) =
      2 ^ P * ∑ i ∈ Finset.range K, (if i % 2 = par then Cf i else 0) := fun par => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split <;> ring
  have pl := hsum 0 _ _ fun i hi => (hCf i hi).1
  have ph := hsum 0 _ _ fun i hi => (hCf i hi).2
  have nl := hsum 1 _ _ fun i hi => (hCf i hi).1
  have nh := hsum 1 _ _ fun i hi => (hCf i hi).2
  rw [hPe] at pl ph nl nh
  obtain ⟨r1, r2⟩ := abs_le.1 hrr
  have hEr : 2 ^ P * (-Er) ≤ 2 ^ P * rr := mul_le_mul_of_nonneg_left r1 hP.le
  have hEr' : 2 ^ P * rr ≤ 2 ^ P * Er := mul_le_mul_of_nonneg_left r2 hP.le
  have hV' : 0 ≤ 2 ^ P * (T + ∑ i ∈ Finset.range K, (if i % 2 = 0 then Cf i else 0) -
          ∑ i ∈ Finset.range K, (if i % 2 = 1 then Cf i else 0) + rr) := mul_nonneg hP.le hV
  constructor
  · refine cast_sub_le hV' ?_
    push_cast
    rw [cast_sp, cast_sp]
    nlinarith only [hE, hT1, pl, nh, hEr]
  · refine le_trans ?_ (cast_sub_ge _ _)
    push_cast
    rw [cast_sp, cast_sp]
    nlinarith only [hE, hT2, ph, nl, hEr']

/-! ## The blocks of `arctan` -/

/-- The facts of `acfgOK`. -/
private theorem acfgOK_facts {C : TCfg} {G : ACfg} (h : acfgOK C G = true) :
    cfgOK C = true ∧ C.D = 2 * G.Dn ∧ G.L * G.Dn ≤ C.P ∧ 1 ≤ G.Dn ∧ G.Dn ≤ 16 ∧ G.L ≤ 20 ∧
      1 ≤ G.A ∧ 4 * G.Un * G.Un ≤ G.A * G.A + G.Cn0 * G.Cn0 := by
  simp only [acfgOK, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- `x` at the start of block `b`: `(Cn0 + b·Un)/A`. -/
noncomputable def xb (G : ACfg) (b : ℕ) : ℝ := ((G.Cn0 + b * G.Un : ℕ) : ℝ) / G.A

/-- `t` encloses `2^P·2^sh·arctan` at the start of block `b`, `sh = 150 - E`. -/
def TEnc (C : TCfg) (G : ACfg) (b : ℕ) (t : ℕ × ℕ) : Prop :=
  (t.1 : ℝ) ≤ 2 ^ C.P * (2 ^ (150 - C.E) * Real.arctan (xb G b)) ∧
    2 ^ C.P * (2 ^ (150 - C.E) * Real.arctan (xb G b)) ≤ t.2

private theorem conv_at {G : ACfg} (h : 4 * G.Un * G.Un ≤ G.A * G.A + G.Cn0 * G.Cn0) (b : ℕ) :
    4 * G.Un * G.Un ≤ G.A * G.A + (G.Cn0 + b * G.Un) * (G.Cn0 + b * G.Un) :=
  le_trans h (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _)

/-- The rows of a region's blocks, as `lane_enc_gen` takes them. -/
theorem aRows_facts {C : TCfg} {G : ACfg} (h : acfgOK C G = true) :
    RowsLt C.W (C.P + 1) C.D (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn) ∧
      ∀ i < C.D, ∀ j < 2 ^ G.L, (lane C.W j ((aRows C.W C.P G.L G.Dn).getD i 0) : ℝ) =
        2 ^ C.P * ((j : ℝ) / 2 ^ G.L) ^ (i / 2 + 1) := by
  obtain ⟨hc, hD, hLD, hD1, hD16, -, -, -⟩ := acfgOK_facts h
  obtain ⟨hP, hW9, -, hPQ, -⟩ := cfgOK_facts hc
  have hW : C.P + G.Dn + 5 ≤ C.W := by omega
  have hrow : ∀ i < C.D, Row C.W (2 ^ G.L)
      (fun j => j ^ (i / 2 + 1) * 2 ^ (C.P - G.L * (i / 2 + 1))) ((aRows C.W C.P G.L G.Dn).getD i 0) :=
    fun i hi => aRows_row (i := i) hW hD1 hD16 hLD (by omega)
  have hle : ∀ i < C.D, G.L * (i / 2 + 1) ≤ C.P := fun i hi =>
    le_trans (Nat.mul_le_mul_left _ (by omega)) hLD
  refine ⟨fun i hi => ⟨(hrow i hi).1, (hrow i hi).1, fun k hk => ?_⟩, fun i hi j hj => ?_⟩
  · rw [(hrow i hi).2 k hk]
    dsimp only
    have h1 : k ^ (i / 2 + 1) < 2 ^ (G.L * (i / 2 + 1)) := by
      rw [pow_mul]; exact Nat.pow_lt_pow_left hk (by omega)
    have : k ^ (i / 2 + 1) * 2 ^ (C.P - G.L * (i / 2 + 1)) < 2 ^ C.P := by
      calc _ < 2 ^ (G.L * (i / 2 + 1)) * 2 ^ (C.P - G.L * (i / 2 + 1)) :=
            Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
        _ = 2 ^ C.P := by rw [← Nat.pow_add]; congr 1; have := hle i hi; omega
    have : 2 ^ C.P < 2 ^ (C.P + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact ⟨by omega, by omega⟩
  · rw [(hrow i hi).2 j hj]
    exact aRows_lane_real (hle i hi)

/-- **The lanes of block `b`** enclose `2^P·2^sh·arctan x`, `x = xb b + (j/2^L)·Un/A`. -/
private theorem lane_atan {C : TCfg} {G : ACfg} (h : acfgOK C G = true) {b : ℕ} {t : ℕ × ℕ}
    (ht : TEnc C G b t)
    (hv : viewOK C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn) (aviewAt C G b t) = true)
    {j : ℕ} (hj : j < 2 ^ G.L) :
    (lane C.W j (blockLo C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn)
        (aviewAt C G b t)) : ℝ) ≤
        2 ^ C.P * (2 ^ (150 - C.E) * Real.arctan (xb G b + (j / 2 ^ G.L) * (G.Un / G.A))) ∧
      2 ^ C.P * (2 ^ (150 - C.E) * Real.arctan (xb G b + (j / 2 ^ G.L) * (G.Un / G.A))) ≤
        lane C.W j (blockHi C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn)
          (aviewAt C G b t)) := by
  obtain ⟨hc, hD, -, -, -, -, hA, hconv⟩ := acfgOK_facts h
  obtain ⟨hR, hX⟩ := aRows_facts h
  set sh := 150 - C.E
  set Cn := G.Cn0 + b * G.Un
  have hx0 : (0 : ℝ) ≤ j / 2 ^ G.L := by positivity
  have hx1 : (j : ℝ) / 2 ^ G.L ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hj.le
  obtain ⟨r, hr, hser⟩ := atan_block (D := G.Dn) hA (conv_at hconv b) hx0 hx1 sh
  have hxb : xb G b = (Cn : ℝ) / G.A := rfl
  rw [hxb, hser]
  have e := lane_enc_gen hc hR hv hj (X := fun k => ((j : ℝ) / 2 ^ G.L) ^ (k / 2 + 1))
    (Cf := cfA sh Cn G.A G.Un) (fun i => by positivity) (cfA_nonneg sh Cn G.A G.Un)
    (fun i hi => hX i hi j hj)
    (fun i hi => aview_enc (D := G.Dn) (P := C.P) hA (by omega))
    (T := 2 ^ sh * Real.arctan (Cn / G.A)) ht.1 ht.2 (aview_eps hA) hr
  rw [hD] at e
  simpa only [mul_comm (cfA _ _ _ _ _)] using e

/-- **The enclosure at the next block.** -/
private theorem stepA_atan {C : TCfg} {G : ACfg} (h : acfgOK C G = true) {b : ℕ} {t : ℕ × ℕ}
    (ht : TEnc C G b t) : TEnc C G (b + 1) (stepA C.D (aviewAt C G b t)) := by
  obtain ⟨hc, hD, -, -, -, -, hA, hconv⟩ := acfgOK_facts h
  set sh := 150 - C.E
  set Cn := G.Cn0 + b * G.Un
  obtain ⟨r, hr, hser⟩ := atan_block (D := G.Dn) hA (conv_at hconv b) zero_le_one le_rfl sh
  have hA' : (0 : ℝ) < G.A := by exact_mod_cast hA
  have hxb : xb G (b + 1) = (Cn : ℝ) / G.A + 1 * (G.Un / G.A) := by
    simp only [xb, Cn]; push_cast; field_simp; ring
  have hmain := stepA_enc (P := C.P) (K := C.D) (Cf := cfA sh Cn G.A G.Un)
    (fun i hi => aview_enc (D := G.Dn) (P := C.P) hA (by omega))
    (T := 2 ^ sh * Real.arctan (Cn / G.A)) ht.1 ht.2 (aview_eps hA) hr
  simp only [one_pow, mul_one] at hser
  rw [hD] at hmain
  have hV : 0 ≤ 2 ^ sh * Real.arctan (Cn / G.A + 1 * (G.Un / G.A)) := by
    have : 0 ≤ (Cn : ℝ) / G.A + 1 * (G.Un / G.A) := by positivity
    have := Real.arctan_nonneg.2 this
    positivity
  rw [hser] at hV
  obtain ⟨m1, m2⟩ := hmain hV
  unfold TEnc
  rw [hxb, hser, hD]
  exact ⟨m1, m2⟩


/-! ## Chains of blocks -/

private theorem chainA_enc {C : TCfg} {G : ACfg} (h : acfgOK C G = true) :
    ∀ (i b : ℕ) (t : ℕ × ℕ), TEnc C G b t → TEnc C G (b + i) (chainA C G i b t)
  | 0, b, t, ht => by simpa [chainA] using ht
  | i + 1, b, t, ht => by
    have := chainA_enc h i (b + 1) _ (stepA_atan h ht)
    rwa [show b + 1 + i = b + (i + 1) by ring] at this

/-- **Passing blocks**: every lane they check passes, and their end lies in `tEnd`. -/
private theorem blocksA_spec {C : TCfg} {G : ACfg} (h : acfgOK C G = true) {exc : List (ℕ × ℕ)}
    {tEnd : ℕ × ℕ} :
    ∀ (k b : ℕ) (t : ℕ × ℕ), blocksA C G (aRows C.W C.P G.L G.Dn) exc tEnd k b t = true →
      TEnc C G b t →
      (∀ i < k, ∀ j < 2 ^ G.L, j ∉ excAt exc (b + i) →
        viewOK C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn)
          (aviewAt C G (b + i) (chainA C G i b t)) = true ∧
        LaneOK C.pt C.P C.E
          (lane C.W j (blockLo C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn)
            (aviewAt C G (b + i) (chainA C G i b t))))
          (lane C.W j (blockHi C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn)
            (aviewAt C G (b + i) (chainA C G i b t))))
          (cl C.M (lane C.W j (blockHi C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn)
            (aviewAt C G (b + i) (chainA C G i b t)))) C.K)) ∧
      TEnc C G (b + k) tEnd
  | 0, b, t, hb, ht => by
    simp only [blocksA, Bool.and_eq_true, Nat.ble_eq] at hb
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
    have h1 : (tEnd.1 : ℝ) ≤ t.1 := by exact_mod_cast hb.1
    have h2 : (t.2 : ℝ) ≤ tEnd.2 := by exact_mod_cast hb.2
    simp only [Nat.add_zero]
    exact ⟨h1.trans ht.1, ht.2.trans h2⟩
  | k + 1, b, t, hb, ht => by
    simp only [blocksA, Bool.and_eq_true] at hb
    obtain ⟨hblk, hrest⟩ := hb
    obtain ⟨hl, hend⟩ := blocksA_spec h k (b + 1) _ hrest (stepA_atan h ht)
    refine ⟨fun i hi j hj hexc => ?_, by rwa [show b + 1 + k = b + (k + 1) by ring] at hend⟩
    cases i with
    | zero =>
      simp only [Nat.add_zero] at hexc ⊢
      exact blockT_sound (acfgOK_facts h).1 (aRows_facts h).1 hblk hj hexc
    | succ i =>
      have := hl i (by omega) j hj (by rwa [show b + 1 + i = b + (i + 1) by ring])
      rwa [show b + 1 + i = b + (i + 1) by ring] at this

/-! ## Regions -/

private theorem checkA_facts {C : TCfg} {G : ACfg} {exc : List (ℕ × ℕ)} {b0 nb : ℕ} {t0 tEnd : ℕ × ℕ}
    (h : checkA C G exc b0 nb t0 tEnd = true) :
    acfgOK C G = true ∧ blocksA C G (aRows C.W C.P G.L G.Dn) exc tEnd nb b0 t0 = true := by
  simpa [checkA] using h

/-- The parts of a region follow each other. -/
private theorem RegionA.cover_facts {R : RegionA} (h : R.covers = true) :
    0 < R.parts.length ∧ (R.parts.getD 0 (0, 0, (0, 0))).1 = 0 ∧
      ∀ i < R.parts.length,
        (i + 1 < R.parts.length → (R.parts.getD (i + 1) (0, 0, (0, 0))).1 =
          (R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1) ∧
        (¬ i + 1 < R.parts.length →
          (R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1 = R.nb) := by
  simp only [RegionA.covers, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨Nat.pos_of_ne_zero h1, h2, fun i hi => ⟨fun hn => ?_, fun hn => ?_⟩⟩
  · have := h3 i hi; simpa [hn] using this
  · have := h3 i hi; simpa [hn] using this

private theorem RegionA.acfg {R : RegionA} (h : R.OK) : acfgOK R.C R.G = true :=
  (checkA_facts (h.parts 0 (RegionA.cover_facts h.cover).1)).1

private theorem RegionA.P26 {R : RegionA} (h : R.OK) : 26 ≤ R.C.P :=
  (cfgOK_facts (acfgOK_facts (RegionA.acfg h)).1).1

/-- The enclosure at the start of every part, and at the end. -/
private theorem RegionA.part_enc {R : RegionA} (h : R.OK)
    (h0 : TEnc R.C R.G 0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) :
    ∀ i < R.parts.length, TEnc R.C R.G (R.parts.getD i (0, 0, (0, 0))).1 (R.parts.getD i (0, 0, (0, 0))).2.2 ∧
      TEnc R.C R.G ((R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1) (R.target i) := by
  obtain ⟨hlen, hz, hnext⟩ := RegionA.cover_facts h.cover
  have hA := RegionA.acfg h
  have step : ∀ i < R.parts.length,
      TEnc R.C R.G (R.parts.getD i (0, 0, (0, 0))).1 (R.parts.getD i (0, 0, (0, 0))).2.2 →
      TEnc R.C R.G ((R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1)
        (R.target i) := fun i hi ht =>
    (blocksA_spec hA _ _ _ (checkA_facts (h.parts i hi)).2 ht).2
  intro i hi
  induction i with
  | zero =>
    have h0' : TEnc R.C R.G (R.parts.getD 0 (0, 0, (0, 0))).1 (R.parts.getD 0 (0, 0, (0, 0))).2.2 := by
      rw [hz]; exact h0
    exact ⟨h0', step 0 hi h0'⟩
  | succ i ih =>
    obtain ⟨-, hend⟩ := ih (by omega)
    have hb := (hnext i (by omega)).1 hi
    have ht : R.target i = (R.parts.getD (i + 1) (0, 0, (0, 0))).2.2 := by
      unfold RegionA.target; simp only [hi, ↓reduceIte]
    rw [ht, ← hb] at hend
    exact ⟨hend, step (i + 1) hi hend⟩

/-- **The end of a region**: `tEnd` encloses `arctan` at block `nb`. -/
theorem RegionA.end_enc {R : RegionA} (h : R.OK)
    (h0 : TEnc R.C R.G 0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) : TEnc R.C R.G R.nb R.tEnd := by
  obtain ⟨hlen, -, hnext⟩ := RegionA.cover_facts h.cover
  have hl : R.parts.length - 1 < R.parts.length := by omega
  have := (RegionA.part_enc h h0 _ hl).2
  have hn : ¬ R.parts.length - 1 + 1 < R.parts.length := by omega
  rw [(hnext _ hl).2 hn] at this
  have ht : R.target (R.parts.length - 1) = R.tEnd := by
    unfold RegionA.target; simp only [hn, ↓reduceIte]
  rwa [ht] at this

/-- Every block below `nb` is in a part. -/
private theorem RegionA.exists_part {R : RegionA} (h : R.covers = true) {b : ℕ} (hb : b < R.nb) :
    ∃ i < R.parts.length, (R.parts.getD i (0, 0, (0, 0))).1 ≤ b ∧
      b < (R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1 := by
  obtain ⟨hlen, hz, hnext⟩ := RegionA.cover_facts h
  have key : ∀ d i, i + d + 1 = R.parts.length → (R.parts.getD i (0, 0, (0, 0))).1 ≤ b →
      ∃ i < R.parts.length, (R.parts.getD i (0, 0, (0, 0))).1 ≤ b ∧
        b < (R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1 := by
    intro d
    induction d with
    | zero =>
      intro i hi hs
      refine ⟨i, by omega, hs, ?_⟩
      rw [(hnext i (by omega)).2 (by omega)]; exact hb
    | succ d ih =>
      intro i hi hs
      by_cases hlt : b < (R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1
      · exact ⟨i, by omega, hs, hlt⟩
      · exact ih (i + 1) (by omega) (by rw [(hnext i (by omega)).1 (by omega)]; omega)
  exact key (R.parts.length - 1) 0 (by omega) (by rw [hz]; exact Nat.zero_le _)

/-- The enclosure `tAt` of block `b`, from the part that holds it. -/
private theorem RegionA.tAt_spec {R : RegionA} (h : R.OK) {b : ℕ} (hb : b < R.nb) :
    ∃ i < R.parts.length, (R.parts.getD i (0, 0, (0, 0))).1 ≤ b ∧
      b < (R.parts.getD i (0, 0, (0, 0))).1 + (R.parts.getD i (0, 0, (0, 0))).2.1 ∧
      R.tAt b = chainA R.C R.G (b - (R.parts.getD i (0, 0, (0, 0))).1)
        (R.parts.getD i (0, 0, (0, 0))).1 (R.parts.getD i (0, 0, (0, 0))).2.2 := by
  set f := fun p : ℕ × ℕ × (ℕ × ℕ) => Nat.ble p.1 b && Nat.blt b (p.1 + p.2.1)
  obtain ⟨i0, hi0, h1, h2⟩ := RegionA.exists_part h.cover hb
  have hne : R.parts.find? f ≠ none := by
    rw [ne_eq, List.find?_eq_none]
    intro hall
    have hg : R.parts.getD i0 (0, 0, (0, 0)) = R.parts[i0] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0, Option.getD_some]
    have := hall (R.parts.getD i0 (0, 0, (0, 0))) (by rw [hg]; exact List.getElem_mem hi0)
    simp only [f, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
    exact this ⟨h1, h2⟩
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hne
  have hpf : f p = true := List.find?_some hp
  have hpm : p ∈ R.parts := List.mem_of_find?_eq_some hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpm
  have hgd : R.parts.getD i (0, 0, (0, 0)) = R.parts[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [f, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hpf
  refine ⟨i, hi, by rw [hgd]; exact hpf.1, by rw [hgd]; exact hpf.2, ?_⟩
  unfold RegionA.tAt
  rw [hp, hgd]

/-- One lane checked alone. -/
private theorem laneA_sound {C : TCfg} {G : ACfg} {K M b : ℕ} {t : ℕ × ℕ} {j : ℕ}
    (h : laneA C G K M b t j = true) :
    viewOK C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn) (aviewAt C G b t) = true ∧
    LaneOK C.pt C.P C.E
      (lane C.W j (blockLo C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn) (aviewAt C G b t)))
      (lane C.W j (blockHi C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn) (aviewAt C G b t)))
      (cl M (lane C.W j (blockHi C (2 ^ G.L) (aRows C.W C.P G.L G.Dn) (aRows C.W C.P G.L G.Dn)
        (aviewAt C G b t))) K) := by
  simp only [laneA, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq,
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
private theorem RegionA.lane_ok {R : RegionA} (h : R.OK)
    (h0 : TEnc R.C R.G 0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.G.L) (hJh : J ∉ R.hard) :
    ∃ K M : ℕ, (R.C.K = K ∧ R.C.M = M ∨ R.Kx = K ∧ R.Mx = M) ∧
      viewOK R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn) (aRows R.C.W R.C.P R.G.L R.G.Dn)
        (aviewAt R.C R.G (J / 2 ^ R.G.L) (R.tAt (J / 2 ^ R.G.L))) = true ∧
      LaneOK R.C.pt R.C.P R.C.E
        (lane R.C.W (J % 2 ^ R.G.L) (blockLo R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn)
          (aRows R.C.W R.C.P R.G.L R.G.Dn) (aviewAt R.C R.G (J / 2 ^ R.G.L) (R.tAt (J / 2 ^ R.G.L)))))
        (lane R.C.W (J % 2 ^ R.G.L) (blockHi R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn)
          (aRows R.C.W R.C.P R.G.L R.G.Dn) (aviewAt R.C R.G (J / 2 ^ R.G.L) (R.tAt (J / 2 ^ R.G.L)))))
        (cl M (lane R.C.W (J % 2 ^ R.G.L) (blockHi R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn)
          (aRows R.C.W R.C.P R.G.L R.G.Dn) (aviewAt R.C R.G (J / 2 ^ R.G.L) (R.tAt (J / 2 ^ R.G.L)))))
          K) := by
  set L := R.G.L
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases hexc : (J / 2 ^ L, J % 2 ^ L) ∈ R.exc
  · have hx := List.all_eq_true.1 h.exc _ hexc
    rw [show J / 2 ^ L * 2 ^ R.G.L + J % 2 ^ L = J from Nat.div_add_mod' J _] at hx
    simp only [Bool.or_eq_true, List.contains_iff_mem, hJh, false_or] at hx
    exact ⟨R.Kx, R.Mx, Or.inr ⟨rfl, rfl⟩, laneA_sound hx⟩
  · have hblk : J / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    obtain ⟨i, hi, hs1, hs2, htAt⟩ := RegionA.tAt_spec h hblk
    have hA := RegionA.acfg h
    have hpart := RegionA.part_enc h h0 i hi
    have hok := (blocksA_spec hA _ _ _ (checkA_facts (h.parts i hi)).2 hpart.1).1
      (J / 2 ^ L - (R.parts.getD i (0, 0, (0, 0))).1) (by omega) (J % 2 ^ L) hj
      (by rw [Nat.add_sub_cancel' hs1, mem_excAt]; exact hexc)
    rw [Nat.add_sub_cancel' hs1, ← htAt] at hok
    exact ⟨R.C.K, R.C.M, Or.inl ⟨rfl, rfl⟩, hok⟩

/-- The enclosure of the lane `J` of a region: `x = Cn0/A + J·Un/(A·2^L)`. -/
private theorem RegionA.enc {R : RegionA} (h : R.OK)
    (h0 : TEnc R.C R.G 0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) {J : ℕ} (hJ : J < R.nb * 2 ^ R.G.L)
    (hv : viewOK R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn) (aRows R.C.W R.C.P R.G.L R.G.Dn)
        (aviewAt R.C R.G (J / 2 ^ R.G.L) (R.tAt (J / 2 ^ R.G.L))) = true) :
    (lane R.C.W (J % 2 ^ R.G.L) (blockLo R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn)
        (aRows R.C.W R.C.P R.G.L R.G.Dn) (aviewAt R.C R.G (J / 2 ^ R.G.L) (R.tAt (J / 2 ^ R.G.L)))) : ℝ) ≤
        2 ^ R.C.P * (Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L))) /
          2 ^ ((R.C.E : ℤ) - 150)) ∧
      2 ^ R.C.P * (Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L))) /
          2 ^ ((R.C.E : ℤ) - 150)) ≤
        lane R.C.W (J % 2 ^ R.G.L) (blockHi R.C (2 ^ R.G.L) (aRows R.C.W R.C.P R.G.L R.G.Dn)
          (aRows R.C.W R.C.P R.G.L R.G.Dn) (aviewAt R.C R.G (J / 2 ^ R.G.L) (R.tAt (J / 2 ^ R.G.L)))) := by
  set L := R.G.L
  have hA := RegionA.acfg h
  obtain ⟨hc, -, -, -, -, -, hA1, -⟩ := acfgOK_facts hA
  obtain ⟨-, -, -, -, -, -, hE150, -, -⟩ := cfgOK_facts hc
  have hblk : J / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  obtain ⟨i, hi, hs1, hs2, htAt⟩ := RegionA.tAt_spec h hblk
  have ht : TEnc R.C R.G (J / 2 ^ L) (R.tAt (J / 2 ^ L)) := by
    have := chainA_enc hA (J / 2 ^ L - (R.parts.getD i (0, 0, (0, 0))).1) _ _
      (RegionA.part_enc h h0 i hi).1
    rwa [Nat.add_sub_cancel' hs1, ← htAt] at this
  have e := lane_atan hA ht hv (Nat.mod_lt J (Nat.two_pow_pos L))
  have hA' : (0 : ℝ) < R.G.A := by exact_mod_cast hA1
  have hx : xb R.G (J / 2 ^ L) + ((J % 2 ^ L : ℕ) / 2 ^ L : ℝ) * (R.G.Un / R.G.A) =
      R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ L)) := by
    have hJ' : ((J / 2 ^ L : ℕ) : ℝ) * 2 ^ L + ((J % 2 ^ L : ℕ) : ℝ) = J := by
      have := Nat.div_add_mod' J (2 ^ L); exact_mod_cast this
    unfold xb
    rw [← hJ']
    push_cast
    field_simp
    ring
  rw [hx] at e
  have hS : (2 : ℝ) ^ (150 - R.C.E) = 1 / 2 ^ ((R.C.E : ℤ) - 150) := two_pow_sub_eq hE150
  have eV : ∀ V : ℝ, 2 ^ R.C.P * (V / 2 ^ ((R.C.E : ℤ) - 150)) = 2 ^ R.C.P * (2 ^ (150 - R.C.E) * V) :=
    fun V => by rw [hS]; ring
  rw [eV]
  exact e

/-- **A lane of a region decides its input** `arctan x`, `x = Cn0/A + J·h`, for a margin below
both the check's and the excepted lanes'. -/
theorem RegionA.good {R : RegionA} (h : R.OK) (hpt : R.C.pt = false)
    (h0 : TEnc R.C R.G 0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.G.L) (hJh : J ∉ R.hard) {b : ℝ} (hb0 : 0 ≤ b)
    (hbK : b ≤ R.C.K / 2 ^ R.C.M * Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L))))
    (hbKx : b ≤ R.Kx / 2 ^ R.Mx * Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L))))
    (hbV : b ≤ Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L))) / 2 ^ 30) :
    Model.roundAt fmt (Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L))) - b) =
      Model.roundAt fmt (Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L))) + b) := by
  obtain ⟨K, M, hKM, hv, hok⟩ := RegionA.lane_ok h h0 hJ hJh
  obtain ⟨e1, e2⟩ := RegionA.enc h h0 hJ hv
  rw [hpt] at hok
  refine good_of_laneH hok (RegionA.P26 h) (fun _ => e1) e2 hb0 ?_ hbV
  rcases hKM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hbK
  · exact hbKx

/-- **A hard case of a region**, from its lane checked with no margin: `RN(arctan x) = N·2^ulp`. -/
theorem RegionA.round {R : RegionA} (h : R.OK)
    (h0 : TEnc R.C R.G 0 (R.parts.getD 0 (0, 0, (0, 0))).2.2) {J dd N : ℕ}
    (hJ : J < R.nb * 2 ^ R.G.L) (hh : R.hardOK J dd N = true) :
    Model.roundAt fmt (Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L)))) =
      N * 2 ^ ulpE ((R.C.E : ℤ) - 151 + dd) := by
  have hP := RegionA.P26 h
  simp only [RegionA.hardOK, hardA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq,
    beq_iff_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv, -⟩, -⟩, hd1⟩, hd2⟩, hlo⟩, hhi⟩, hsep⟩, hN⟩ := hh
  obtain ⟨e1, e2⟩ := RegionA.enc h h0 hJ hv
  set V := Real.arctan (R.G.Cn0 / R.G.A + J * (R.G.Un / (R.G.A * 2 ^ R.G.L)))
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


end Mathri.LaneGeo
