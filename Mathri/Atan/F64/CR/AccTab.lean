/-
The checks behind the obligations of the binary64 `atan`/`asin`/`acos` accurate path's data
(`Mathri.Atan.ArcAccInst`): Boolean checkers over windows of the tables (`arcWin`), on naturals for the
seeds, `Q` and the coefficients, and against FloatLib's rational enclosures of the arctangent and of
`π/4` for `T` and `PI2`, which the kernel evaluates; `ArcAccInst.of_checks` turns them into the
obligations.
-/
module

public import Mathri.Atan.F64.CR.AccInst
public import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open FloatLib.Numerics

/-- `f (s + k) L[k]` for every entry `L[k]` of `L`. -/
def arcAllL (f : ℕ → ℕ → Bool) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: L, s => f s a && arcAllL f L (s + 1)

private theorem arcAllL_of {f : ℕ → ℕ → Bool} :
    ∀ {L : List ℕ} {s : ℕ}, arcAllL f L s = true → ∀ k, k < L.length → f (s + k) (L.getD k 0) = true
  | [], _, _, k, hk => absurd hk (by simp)
  | a :: L, s, h, k, hk => by
    simp only [arcAllL, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have := arcAllL_of h.2 k (by simpa using hk)
      rwa [show s + 1 + k = s + (k + 1) by omega] at this
      
/-- The window `L[s], …, L[s + n - 1]` lies in `L` and passes `f` (with the index). -/
def arcWin (f : ℕ → ℕ → Bool) (L : List ℕ) (s n : ℕ) : Bool :=
  decide (s + n ≤ L.length) && arcAllL f ((L.drop s).take n) s

/-- `f k L[k]` for `s ≤ k < s + n`. -/
def arcHolds (f : ℕ → ℕ → Bool) (L : List ℕ) (s n : ℕ) : Prop :=
  ∀ k, s ≤ k → k < s + n → f k (L.getD k 0) = true

theorem arcWin_holds {f : ℕ → ℕ → Bool} {L : List ℕ} {s n : ℕ} (h : arcWin f L s n = true) :
    arcHolds f L s n := by
  intro k h0 h1
  simp only [arcWin, Bool.and_eq_true, decide_eq_true_eq] at h
  have := arcAllL_of h.2 (k - s) (by simp; omega)
  rw [show s + (k - s) = k by omega, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
    List.getElem?_drop, show s + (k - s) = k by omega,
    ← List.getD_eq_getElem?_getD] at this
  exact this

/-- Two adjacent ranges make one. -/
theorem arcHolds_append {f : ℕ → ℕ → Bool} {L : List ℕ} {s m t n k : ℕ} (h1 : arcHolds f L s m)
    (h2 : arcHolds f L t n) (ht : s + m = t := by decide) (hk : m + n = k := by decide) :
    arcHolds f L s k := by
  intro i h0 h3
  by_cases c : i < s + m
  · exact h1 i h0 c
  · exact h2 i (by omega) (by omega)

/-- The seed `SD[i]` of `1/√z` within `1/950` of `2^12/√z` at both ends of its interval. -/
def arcSdOK (i s : ℕ) : Bool :=
  decide (949 ^ 2 * 2 ^ 34 ≤ s ^ 2 * i * 950 ^ 2) &&
    decide (s ^ 2 * (i + 1) * 950 ^ 2 ≤ 951 ^ 2 * 2 ^ 34)

/-- The seed `RD[i]` of `1/z` within `1/500` of `2^12/z` at both ends of its interval. -/
def arcRdOK (i r : ℕ) : Bool :=
  decide (499 * 2 ^ 22 ≤ r * i * 500) && decide (r * (i + 1) * 500 ≤ 501 * 2 ^ 22)

/-- `Q[t] = ⌊2^24/(t + 1025)⌋`. -/
def arcQOK (t q : ℕ) : Bool :=
  decide (q * (t + 1025) ≤ 2 ^ 24) && decide (2 ^ 24 < (q + 1) * (t + 1025))

/-- `C[n]` within `1/2` of `2^190/(2n + 1)`. -/
def arcCoefOK (n c : ℕ) : Bool :=
  decide (2 ^ 191 ≤ 2 * c * (2 * n + 1) + (2 * n + 1)) &&
    decide (2 * c * (2 * n + 1) ≤ 2 ^ 191 + (2 * n + 1))

/-- `T[j]` within `1` of both ends of the enclosure of `arctan(j/128)·2^190` of degree `d`. -/
def arcTabOK (d j t : ℕ) : Bool :=
  let E := Enclosure.atan ((j : ℚ) / 128) d
  decide (|(t : ℚ) - E.lo * 2 ^ 190| ≤ 1) && decide (|(t : ℚ) - E.hi * 2 ^ 190| ≤ 1)

/-- `PI2` within `1` of both ends of the enclosure of `(π/2)·2^190` of degree `d`. -/
def arcPiOK (d : ℕ) (PI2 : ℕ) : Bool :=
  let E := Enclosure.piQuarter d
  decide (|(PI2 : ℚ) - 2 * E.lo * 2 ^ 190| ≤ 1) && decide (|(PI2 : ℚ) - 2 * E.hi * 2 ^ 190| ≤ 1)

private theorem arc_close_of_encl {v lo hi a : ℝ} (hl : lo ≤ a) (hh : a ≤ hi) (h1 : |v - lo| ≤ 1)
    (h2 : |v - hi| ≤ 1) : |v - a| ≤ 1 := by
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [hl, hh, h1.1, h1.2, h2.1, h2.2]

private theorem arcSdOK_real {SD : List ℕ} {i : ℕ} (h : arcSdOK i (SD.getD i 0) = true) :
    (1 - 1 / 950 : ℝ) ^ 2 * 2 ^ 24 ≤ (SD.getD i 0 : ℝ) ^ 2 * (i / 1024) ∧
    (SD.getD i 0 : ℝ) ^ 2 * ((i + 1) / 1024) ≤ (1 + 1 / 950 : ℝ) ^ 2 * 2 ^ 24 := by
  simp only [arcSdOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (949 ^ 2 * 2 ^ 34 : ℝ) ≤ (SD.getD i 0 : ℝ) ^ 2 * i * 950 ^ 2 := by exact_mod_cast h1
  have h2' : (SD.getD i 0 : ℝ) ^ 2 * (i + 1) * 950 ^ 2 ≤ 951 ^ 2 * 2 ^ 34 := by exact_mod_cast h2
  constructor <;> linarith only [h1', h2']

private theorem arcRdOK_real {RD : List ℕ} {i : ℕ} (h : arcRdOK i (RD.getD i 0) = true) :
    (1 - 1 / 500 : ℝ) * 2 ^ 12 ≤ (RD.getD i 0 : ℝ) * (i / 1024) ∧
    (RD.getD i 0 : ℝ) * ((i + 1) / 1024) ≤ (1 + 1 / 500 : ℝ) * 2 ^ 12 := by
  simp only [arcRdOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (499 * 2 ^ 22 : ℝ) ≤ (RD.getD i 0 : ℝ) * i * 500 := by exact_mod_cast h1
  have h2' : (RD.getD i 0 : ℝ) * (i + 1) * 500 ≤ 501 * 2 ^ 22 := by exact_mod_cast h2
  constructor <;> linarith only [h1', h2']

private theorem arcCoefOK_real {C : List ℕ} {n : ℕ} (h : arcCoefOK n (C.getD n 0) = true) :
    |(C.getD n 0 : ℝ) - 2 ^ 190 / (2 * n + 1)| ≤ 1 / 2 := by
  simp only [arcCoefOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (2 ^ 191 : ℝ) ≤ 2 * (C.getD n 0 : ℝ) * (2 * n + 1) + (2 * n + 1) := by
    exact_mod_cast h1
  have h2' : 2 * (C.getD n 0 : ℝ) * (2 * n + 1) ≤ (2 ^ 191 : ℝ) + (2 * n + 1) := by
    exact_mod_cast h2
  generalize (C.getD n 0 : ℝ) = c at h1' h2' ⊢
  generalize hk' : (2 * n + 1 : ℝ) = k at h1' h2' ⊢
  have hk : 0 < k := by rw [← hk']; positivity
  have l : 2 ^ 190 / k ≤ c + 1 / 2 := by rw [div_le_iff₀ hk]; linarith only [h1']
  have u : c - 1 / 2 ≤ 2 ^ 190 / k := by rw [le_div_iff₀ hk]; linarith only [h2']
  rw [abs_le]
  constructor <;> linarith only [l, u]

private theorem arcTabOK_real {d : ℕ} {T : List ℕ} {j : ℕ} (h : arcTabOK d j (T.getD j 0) = true) :
    |(T.getD j 0 : ℝ) - Real.arctan (j / 128) * 2 ^ 190| ≤ 1 := by
  simp only [arcTabOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨c1, c2⟩ := Enclosure.contains_atan ((j : ℚ) / 128) d
  have h1' : |((T.getD j 0 : ℚ) : ℝ) - (((Enclosure.atan ((j : ℚ) / 128) d).lo * 2 ^ 190 : ℚ) : ℝ)|
      ≤ 1 := by exact_mod_cast h1
  have h2' : |((T.getD j 0 : ℚ) : ℝ) - (((Enclosure.atan ((j : ℚ) / 128) d).hi * 2 ^ 190 : ℚ) : ℝ)|
      ≤ 1 := by exact_mod_cast h2
  push_cast at h1' h2' c1 c2
  have hF : (0 : ℝ) ≤ 2 ^ 190 := by positivity
  exact arc_close_of_encl (mul_le_mul_of_nonneg_right c1 hF) (mul_le_mul_of_nonneg_right c2 hF)
    h1' h2'

private theorem arcPiOK_real {d PI2 : ℕ} (h : arcPiOK d PI2 = true) :
    |(PI2 : ℝ) - Real.pi / 2 * 2 ^ 190| ≤ 1 := by
  simp only [arcPiOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨c1, c2⟩ := Enclosure.contains_piQuarter d
  have h1' : |((PI2 : ℚ) : ℝ) - ((2 * (Enclosure.piQuarter d).lo * 2 ^ 190 : ℚ) : ℝ)| ≤ 1 := by
    exact_mod_cast h1
  have h2' : |((PI2 : ℚ) : ℝ) - ((2 * (Enclosure.piQuarter d).hi * 2 ^ 190 : ℚ) : ℝ)| ≤ 1 := by
    exact_mod_cast h2
  push_cast at h1' h2'
  have e : Real.pi / 2 * 2 ^ 190 = 2 * (Real.pi / 4) * 2 ^ 190 := by ring
  have hF : (0 : ℝ) ≤ 2 * 2 ^ 190 := by positivity
  rw [e]
  refine arc_close_of_encl ?_ ?_ h1' h2'
  · linarith only [mul_le_mul_of_nonneg_left c1 hF]
  · linarith only [mul_le_mul_of_nonneg_left c2 hF]

/-- The obligations from the kernel's checks. -/
theorem ArcAccInst.of_checks {D : ArcAccData} {d : ℕ}
    (hlen : (D.SD.length == 1024 && D.RD.length == 1024 && D.Q.length == 1024 &&
      D.T.length == 256 && D.C.length == 11) = true)
    (hsd : arcWin arcSdOK D.SD 256 768 = true) (hrd : arcWin arcRdOK D.RD 256 768 = true)
    (hq : arcWin arcQOK D.Q 0 1024 = true) (ht : arcHolds (arcTabOK d) D.T 0 129)
    (hc : arcWin arcCoefOK D.C 0 11 = true) (hc1 : D.C.getD 0 0 = 2 ^ 190)
    (hpi : arcPiOK d D.PI2 = true) : ArcAccInst D := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hlen
  obtain ⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩ := hlen
  refine ⟨l1, l2, l3, l4, l5, fun i h0 h1 => arcSdOK_real (arcWin_holds hsd i h0 (by omega)),
    fun i h0 h1 => arcRdOK_real (arcWin_holds hrd i h0 (by omega)), fun t h => ?_,
    fun j h => arcTabOK_real (ht j (Nat.zero_le j) (by omega)),
    fun n h => arcCoefOK_real (arcWin_holds hc n (Nat.zero_le n) (by omega)), hc1,
    arcPiOK_real hpi⟩
  have := arcWin_holds hq t (Nat.zero_le t) (by omega)
  simpa only [arcQOK, Bool.and_eq_true, decide_eq_true_eq] using this

end Mathri.Atan
