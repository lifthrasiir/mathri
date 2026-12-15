/-
The block of a tile of the binary32 `tan` TMD proof (`Mathri.LaneGeo.tfBlock`): its lanes, from the
rows from below and the bound `2^bw` on their error, enclose `2^P·σ·tan(c + w·U)`, and a passing
block separates them from the grid (`tfBlock_sound`, `tf_lane_real`).
-/
module

public import Mathri.Tan.F32.CR.TMDRows

@[expose] public section

namespace Mathri.F32

open Mathri.LaneGeo FloatLib.Numerics.Packed

section Block

variable {W : ℕ}

/-- `tfLo` at any `W`, `P`. -/
def loG (W P m D : ℕ) (los : List ℕ) (v : TView) : ℕ :=
  ((rsum (fun i => los.getD i 0 * v.aLo.getD (2 * i) 0) D >>> P) &&& mask W m (W - P)) +
    ones W m * (v.tLo - v.eps)

private theorem tfLo_eq : tfLo = loG tfW tfP := rfl

/-- The lanes of `loG`, when nothing carries. -/
private theorem loG_row {P Q m D : ℕ} {los : List ℕ} {v : TView} (hW : P + Q + 7 ≤ W) (hD : D ≤ 16)
    (hrs : ∀ i < D, los.getD i 0 < 2 ^ (W * m) ∧ ∀ k < m, lane W k (los.getD i 0) < 2 ^ (P + 1))
    (ha : ∀ i < D, v.aLo.getD (2 * i) 0 < 2 ^ Q) (ht : v.tLo < 2 ^ Q) :
    Row W m (fun k => rsum (fun i => lane W k (los.getD i 0) * v.aLo.getD (2 * i) 0) D / 2 ^ P +
      (v.tLo - v.eps)) (loG W P m D los v) ∧
    ∀ k < m, rsum (fun i => lane W k (los.getD i 0) * v.aLo.getD (2 * i) 0) D / 2 ^ P +
      (v.tLo - v.eps) < 2 ^ (Q + 7) := by
  have hW1 : 1 ≤ W := by omega
  have hPT : 2 ^ (P + 1) * 2 ^ Q = 2 ^ (P + Q + 1) := by rw [← Nat.pow_add]; congr 1; omega
  have hT4 : 16 * 2 ^ (P + Q + 1) * 2 ^ 1 ≤ 2 ^ W := by
    rw [show 16 = 2 ^ 4 by rfl, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hnT : D * 2 ^ (P + Q + 1) ≤ 16 * 2 ^ (P + Q + 1) := Nat.mul_le_mul_right _ hD
  have hQW : 2 ^ (Q + 7) ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
  have hterm : ∀ i < D, ∀ k < m, lane W k (los.getD i 0) * v.aLo.getD (2 * i) 0 <
      2 ^ (P + Q + 1) := fun i hi k hk => by
    rw [← hPT]; exact Nat.mul_lt_mul'' ((hrs i hi).2 k hk) (ha i hi)
  have hrows : ∀ i < D, Row W m (fun k => lane W k (los.getD i 0) * v.aLo.getD (2 * i) 0)
      (los.getD i 0 * v.aLo.getD (2 * i) 0) := fun i hi =>
    row_mulc hW1 (row_lane (hrs i hi).1) fun k hk => by have := hterm i hi k hk; omega
  have hsum := row_rsum hW1 (T := P + Q + 1) D (by omega) hrows hterm
  have hS := row_shr hW1 (by omega : P ≤ W) hsum.1
  have hdiv : ∀ k < m, rsum (fun i => lane W k (los.getD i 0) * v.aLo.getD (2 * i) 0) D / 2 ^ P <
      2 ^ (Q + 6) := fun k hk => by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    have := hsum.2 k hk
    have e : 2 ^ (Q + 6) * 2 ^ P = 32 * 2 ^ (P + Q + 1) := by
      rw [← Nat.pow_add, show Q + 6 + P = 5 + (P + Q + 1) by omega, Nat.pow_add]
    have := Nat.two_pow_pos (P + Q + 1)
    omega
  have hQ6 : 2 ^ (Q + 7) = 2 ^ (Q + 6) * 2 := by rw [← pow_succ]
  have hQ5 : 2 ^ Q ≤ 2 ^ (Q + 6) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : v.tLo - v.eps < 2 ^ W := by omega
  have hA := row_add hW1 hS (row_const hW1 hc m) fun k hk => by
    have := hdiv k hk; simp only [Nat.shiftRight_eq_div_pow]; omega
  refine ⟨⟨hA.1, fun k hk => ?_⟩, fun k hk => by have := hdiv k hk; omega⟩
  unfold loG
  rw [hA.2 k hk]
  simp only [Nat.shiftRight_eq_div_pow]

end Block

/-- `LaneOK` against the grid `tfGs cell`: the midpoints of the binary32 grid, or the points of
the 25-bit grid. -/
structure TfLaneOK (cell : Bool) (E lo hi mg : ℕ) : Prop where
  lo_ge : 2 ^ (tfP - 1) ≤ lo
  hi_lt : hi < 2 ^ (tfP + 2)
  sep1 : lo < 2 ^ (tfP + 1) → SepG cell (tfGs cell E 1) lo hi mg
  sep0 : lo < 2 ^ tfP → SepG cell (tfGs cell E 0) lo hi mg
  sep2 : 2 ^ (tfP + 1) ≤ hi → SepG cell (tfGs cell E 2) lo hi mg

theorem TfLaneOK.laneOK {E lo hi mg : ℕ} (h : TfLaneOK false E lo hi mg) :
    LaneOK false tfP E lo hi mg :=
  ⟨h.lo_ge, h.hi_lt, h.sep1, h.sep0, h.sep2⟩

theorem tfGs_le (cell : Bool) (E dd : ℕ) : tfGs cell E dd ≤ gridS tfP E dd := by
  unfold tfGs; split <;> omega

/-- **A passing block**, lane by lane: its scalars are ordered, and lane `j` is separated from
the grid `tfGs cell` of each binade it meets. -/
theorem tfBlock_soundG {C : TCfg} (hK : C.K < 2 ^ (tfP + 2)) (hM : C.M ≤ tfP + 2) {m Dn bw : ℕ}
    {los ks : List ℕ} {v : TView} {cell : Bool} (hD : Dn ≤ 16)
    (hrs : ∀ i < Dn, los.getD i 0 < 2 ^ (tfW * m) ∧ ∀ k < m, lane tfW k (los.getD i 0) < 2 ^ (tfP + 1))
    (h : tfBlock C m Dn bw los ks v cell = true) {j : ℕ} (hj : j < m) (hks : j ∉ ks) :
    v.eps ≤ v.tLo ∧ v.tLo ≤ v.tHi ∧ (∀ i < Dn, v.aLo.getD (2 * i) 0 ≤ v.aHi.getD (2 * i) 0) ∧
    TfLaneOK cell C.E
      (rsum (fun i => lane tfW j (los.getD i 0) * v.aLo.getD (2 * i) 0) Dn / 2 ^ tfP + (v.tLo - v.eps))
      (rsum (fun i => lane tfW j (los.getD i 0) * v.aLo.getD (2 * i) 0) Dn / 2 ^ tfP + (v.tLo - v.eps) +
        tfCw Dn bw v)
      (cdiv (2 ^ (tfP + 2) * C.K) (2 ^ C.M)) := by
  simp only [tfBlock, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨he, htt⟩, htQ⟩, hcw⟩, ha⟩, hsh⟩, hge1⟩, hs1⟩, hs0⟩, hs2⟩ := h
  have hW : 1 ≤ tfW := by decide
  have hav : ∀ i < Dn, v.aLo.getD (2 * i) 0 ≤ v.aHi.getD (2 * i) 0 ∧ v.aHi.getD (2 * i) 0 < 2 ^ tfQ :=
    fun i hi => by
      have := all_range ha hi
      simpa only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] using this
  obtain ⟨rl, -⟩ := loG_row (W := tfW) (P := tfP) (Q := tfQ) (m := m) (los := los) (v := v)
    (by decide) hD hrs (fun i hi => lt_of_le_of_lt (hav i hi).1 (hav i hi).2) (by omega)
  rw [← tfLo_eq] at rl
  set lo := tfLo m Dn los v
  set f := fun k => rsum (fun i => lane tfW k (los.getD i 0) * v.aLo.getD (2 * i) 0) Dn / 2 ^ tfP +
    (v.tLo - v.eps)
  have hB2 : 2 ^ (tfP + 2) * 2 ≤ 2 ^ tfW := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by decide)
  have hcw' : tfCw Dn bw v < 2 ^ tfW := by omega
  have hf : ∀ k < m, f k < 2 ^ (tfQ + 7) := fun k hk => by
    obtain ⟨-, b⟩ := loG_row (W := tfW) (P := tfP) (Q := tfQ) (m := m) (los := los) (v := v)
      (by decide) hD hrs (fun i hi => lt_of_le_of_lt (hav i hi).1 (hav i hi).2) (by omega)
    exact b k hk
  have hQW : 2 ^ (tfQ + 7) + 2 ^ (tfP + 2) ≤ 2 ^ tfW := by
    have a : 2 ^ (tfQ + 7) * 2 ≤ 2 ^ tfW := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by decide)
    have b : 2 ^ (tfP + 2) ≤ 2 ^ (tfQ + 7) := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  have rh := row_add hW rl (row_const hW hcw' m) fun k hk => by have := hf k hk; omega
  have hmg : cdiv (2 ^ (tfP + 2) * C.K) (2 ^ C.M) < 2 ^ tfW := by
    have a : cdiv (2 ^ (tfP + 2) * C.K) (2 ^ C.M) ≤ 2 ^ (tfP + 2) * C.K + (2 ^ C.M - 1) := by
      unfold cdiv; exact le_trans (Nat.div_le_self _ _) (by omega)
    have b : 2 ^ (tfP + 2) * (C.K + 1) ≤ 2 ^ (tfP + 2) * 2 ^ (tfP + 2) :=
      Nat.mul_le_mul_left _ hK
    have c : 2 ^ (tfP + 2) * 2 ^ (tfP + 2) ≤ 2 ^ tfW := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)
    have d : 2 ^ C.M ≤ 2 ^ (tfP + 2) := Nat.pow_le_pow_right (by decide) hM
    rw [Nat.mul_add, Nat.mul_one] at b
    omega
  set B := tfP + 2
  have hhi' : ∀ k < m, f k + tfCw Dn bw v < 2 ^ B := fun k hk => by
    have := small_sound hW (by decide) hsh k hk; rwa [rh.2 k hk] at this
  have hlo' : ∀ k < m, f k < 2 ^ B := fun k hk => by have := hhi' k hk; omega
  have rm := row_const hW hmg m
  have sep := fun {s : ℕ} (hs : s ≤ tfP + 1) (hr' : sepRow tfW cell s m _ _ _ ks = true) =>
    sepRow_sound hW (le_trans hs (by decide)) (B := B) (by omega) (by decide) (by decide) rl rh rm
      hlo' hhi' hr' hj hks
  have hP : 26 ≤ tfP := by decide
  have hge := allGe_sound hW (B := tfP - 1) (by decide) rl
    (fun k hk => by have := hlo' k hk; rwa [show tfP - 1 + 3 = B + 0 by decide]) hge1
  refine ⟨he, htt, fun i hi => (hav i hi).1, hge j hj, hhi' j hj,
    fun _ => sep ((tfGs_le _ _ _).trans (gridS_le _ _ _ (by decide) hP)) hs1, fun h0 => ?_, fun h2 => ?_⟩
  · rcases hs0 with h | h
    · have := allGe_sound hW (B := tfP) (by decide) rl
        (fun k hk => lt_of_lt_of_le (hlo' k hk) (Nat.pow_le_pow_right (by decide) (by decide)))
        h j hj
      exact absurd h0 (not_lt.2 this)
    · exact sep ((tfGs_le _ _ _).trans (gridS_le _ _ _ (by decide) hP)) h
  · rcases hs2 with h | h
    · have := small_sound hW (by decide) h j hj; rw [rh.2 j hj] at this
      exact absurd h2 (not_le.2 this)
    · exact sep ((tfGs_le _ _ _).trans (gridS_le _ _ _ (by decide) hP)) h

/-- `tfBlock_soundG` against the midpoints of the binary32 grid. -/
theorem tfBlock_sound {C : TCfg} (hK : C.K < 2 ^ (tfP + 2)) (hM : C.M ≤ tfP + 2) {m Dn bw : ℕ}
    {los ks : List ℕ} {v : TView} (hD : Dn ≤ 16)
    (hrs : ∀ i < Dn, los.getD i 0 < 2 ^ (tfW * m) ∧ ∀ k < m, lane tfW k (los.getD i 0) < 2 ^ (tfP + 1))
    (h : tfBlock C m Dn bw los ks v = true) {j : ℕ} (hj : j < m) (hks : j ∉ ks) :
    v.eps ≤ v.tLo ∧ v.tLo ≤ v.tHi ∧ (∀ i < Dn, v.aLo.getD (2 * i) 0 ≤ v.aHi.getD (2 * i) 0) ∧
    LaneOK false tfP C.E
      (rsum (fun i => lane tfW j (los.getD i 0) * v.aLo.getD (2 * i) 0) Dn / 2 ^ tfP + (v.tLo - v.eps))
      (rsum (fun i => lane tfW j (los.getD i 0) * v.aLo.getD (2 * i) 0) Dn / 2 ^ tfP + (v.tLo - v.eps) +
        tfCw Dn bw v)
      (cdiv (2 ^ (tfP + 2) * C.K) (2 ^ C.M)) := by
  obtain ⟨a, b, c, d⟩ := tfBlock_soundG hK hM hD hrs h hj hks
  exact ⟨a, b, c, d.laneOK⟩

private theorem div_add_one_real (A B : ℕ) (hB : 0 < B) : (A : ℝ) / B ≤ ((A / B : ℕ) : ℝ) + 1 := by
  have h1 := Nat.div_add_mod A B
  have h2 := Nat.mod_lt A hB
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [div_le_iff₀ hB']
  have : (A : ℝ) = B * ((A / B : ℕ) : ℝ) + ((A % B : ℕ) : ℝ) := by exact_mod_cast h1.symm
  have h3 : ((A % B : ℕ) : ℝ) ≤ B := by exact_mod_cast h2.le
  nlinarith only [this, h3]

/-- **The real enclosure of a lane of a block**: `lo ≤ 2^P·(T + Σ cf_i·x^(i+1) + r) ≤ lo + cw`. -/
theorem tf_lane_real {P D bw : ℕ} {L aL aH : ℕ → ℕ} {tLo tHi eps : ℕ} {x T rr : ℝ} {cf : ℕ → ℝ}
    (hcf : ∀ i, 0 ≤ cf i)
    (hL : ∀ i < D, (L i : ℝ) ≤ 2 ^ P * x ^ (i + 1) ∧ 2 ^ P * x ^ (i + 1) < L i + 2 ^ bw ∧
      L i < 2 ^ (P + 1))
    (ha : ∀ i < D, (aL i : ℝ) ≤ 2 ^ P * cf i ∧ 2 ^ P * cf i ≤ aH i ∧ aL i ≤ aH i)
    (hT1 : (tLo : ℝ) ≤ 2 ^ P * T) (hT2 : 2 ^ P * T ≤ tHi) (he : eps ≤ tLo) (htt : tLo ≤ tHi)
    (hr : 2 ^ P * |rr| ≤ eps) :
    ((rsum (fun i => L i * aL i) D / 2 ^ P + (tLo - eps) : ℕ) : ℝ) ≤
        2 ^ P * (T + ∑ i ∈ Finset.range D, cf i * x ^ (i + 1) + rr) ∧
      2 ^ P * (T + ∑ i ∈ Finset.range D, cf i * x ^ (i + 1) + rr) ≤
        ((rsum (fun i => L i * aL i) D / 2 ^ P + (tLo - eps) +
          ((tHi + eps) - (tLo - eps) + 1 +
            rsum (fun i => cdiv (2 ^ bw * aH i + 2 ^ (P + 1) * (aH i - aL i)) (2 ^ P)) D) : ℕ) : ℝ) := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hPn : 0 < 2 ^ P := Nat.two_pow_pos P
  obtain ⟨r1, r2⟩ := abs_le.1 (le_refl |rr|)
  have hrr : 2 ^ P * (-|rr|) ≤ 2 ^ P * rr := mul_le_mul_of_nonneg_left (neg_abs_le rr) hP.le
  have hrr' : 2 ^ P * rr ≤ 2 ^ P * |rr| := mul_le_mul_of_nonneg_left (le_abs_self rr) hP.le
  have hx : ∀ i < D, 0 ≤ 2 ^ P * x ^ (i + 1) := fun i hi =>
    le_trans (Nat.cast_nonneg _) (hL i hi).1
  set A := rsum (fun i => L i * aL i) D
  have hA : (A : ℝ) = ∑ i ∈ Finset.range D, (L i : ℝ) * aL i := by
    simp only [A]; rw [rsum_eq]; push_cast; rfl
  have hS : 2 ^ P * ∑ i ∈ Finset.range D, cf i * x ^ (i + 1) =
      (∑ i ∈ Finset.range D, (2 ^ P * cf i) * (2 ^ P * x ^ (i + 1))) / 2 ^ P := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  have hsub : ((tLo - eps : ℕ) : ℝ) = tLo - eps := by rw [Nat.cast_sub he]
  constructor
  · -- from below
    have h1 : ((A / 2 ^ P : ℕ) : ℝ) ≤ 2 ^ P * ∑ i ∈ Finset.range D, cf i * x ^ (i + 1) := by
      refine le_trans Nat.cast_div_le ?_
      have hA' : ((A : ℕ) : ℝ) / ((2 ^ P : ℕ) : ℝ) = (A : ℝ) / 2 ^ P := by push_cast; rfl
      rw [hA', hS, hA]
      apply div_le_div_of_nonneg_right _ hP.le
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [mul_comm (2 ^ P * cf i)]
      exact mul_le_mul (hL i hi').1 (ha i hi').1 (Nat.cast_nonneg _) (hx i hi')
    push_cast
    rw [hsub]
    nlinarith only [h1, hT1, hr, hrr]
  · -- from above
    have hterm : ∀ i < D, (2 ^ P * cf i) * (2 ^ P * x ^ (i + 1)) ≤
        (L i : ℝ) * aL i + (2 ^ bw * aH i + 2 ^ (P + 1) * (aH i - aL i) : ℕ) := fun i hi => by
      obtain ⟨l1, l2, l3⟩ := hL i hi
      obtain ⟨a1, a2, a3⟩ := ha i hi
      have hn : L i * aH i + 2 ^ bw * aH i ≤ L i * aL i + (2 ^ bw * aH i + 2 ^ (P + 1) * (aH i - aL i)) := by
        have : L i * (aH i - aL i) ≤ 2 ^ (P + 1) * (aH i - aL i) := Nat.mul_le_mul_right _ l3.le
        have e : L i * aH i = L i * aL i + L i * (aH i - aL i) := by
          rw [← Nat.mul_add, Nat.add_sub_cancel' a3]
        omega
      have hn' : ((L i * aH i + 2 ^ bw * aH i : ℕ) : ℝ) ≤
          ((L i * aL i + (2 ^ bw * aH i + 2 ^ (P + 1) * (aH i - aL i)) : ℕ) : ℝ) := by exact_mod_cast hn
      push_cast at hn' ⊢
      have hc0 : 0 ≤ 2 ^ P * cf i := by have := hcf i; positivity
      calc (2 ^ P * cf i) * (2 ^ P * x ^ (i + 1)) ≤ (aH i : ℝ) * (L i + 2 ^ bw) :=
            mul_le_mul a2 l2.le (hx i hi) (Nat.cast_nonneg _)
        _ = (L i : ℝ) * aH i + 2 ^ bw * aH i := by ring
        _ ≤ _ := by
          rw [Nat.cast_sub a3] at hn' ⊢
          linarith only [hn']
    set c := fun i => 2 ^ bw * aH i + 2 ^ (P + 1) * (aH i - aL i)
    have hcd : ∀ i, ((c i : ℕ) : ℝ) / 2 ^ P ≤ (cdiv (c i) (2 ^ P) : ℕ) := fun i => by
      have := le_cdiv_real (c i) (2 ^ P) hPn; push_cast at this; exact this
    have h1 : 2 ^ P * ∑ i ∈ Finset.range D, cf i * x ^ (i + 1) ≤
        ((A / 2 ^ P : ℕ) : ℝ) + 1 + ∑ i ∈ Finset.range D, ((cdiv (c i) (2 ^ P) : ℕ) : ℝ) := by
      rw [hS]
      have hsum : ∑ i ∈ Finset.range D, (2 ^ P * cf i) * (2 ^ P * x ^ (i + 1)) ≤
          (A : ℝ) + ∑ i ∈ Finset.range D, ((c i : ℕ) : ℝ) := by
        have := Finset.sum_le_sum fun i (hi : i ∈ Finset.range D) => hterm i (Finset.mem_range.1 hi)
        rw [Finset.sum_add_distrib, ← hA] at this
        exact this
      have hdiv := (div_le_iff₀ hP).1 (by
        have := div_add_one_real A (2 ^ P) hPn; push_cast at this; exact this)
      have hcs := Finset.sum_le_sum fun i (_ : i ∈ Finset.range D) => hcd i
      rw [← Finset.sum_div, div_le_iff₀ hP] at hcs
      rw [div_le_iff₀ hP, add_mul]
      linarith only [hsum, hdiv, hcs]
    have hcw : ((tHi + eps - (tLo - eps) : ℕ) : ℝ) = tHi + eps - (tLo - eps) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, hsub]
    push_cast
    rw [hcw, hsub, rsum_eq]
    push_cast
    nlinarith only [h1, hT2, hr, hrr']

end Mathri.F32
