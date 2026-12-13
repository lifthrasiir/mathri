/-
The table of the correctly rounded `sinf` and its per-entry budget.

Entry `i` holds `sn ≈ c0·sin(iπ/128)` and `cs ≈ s0·(π/128)·cos(iπ/128)`. By symmetry every entry is
`±` an entry `j ≤ 64` (`crRefl`), and every `sin`, `cos` at `iπ/128` is `±sin(j'π/128)` with
`j' ≤ 64`. So rational enclosures of `sin(jπ/128)`, `j = 0..64` (proved by `interval`) and one
Boolean check (`CRTab.ok`, decided by the kernel) give, for every entry: the relative errors of
`sn` and `cs` (`εt`), and the per-entry inequality of `crK_rel` that turns the kernel's error into
`G·|sin x|`.
-/
module

public import Mathri.Sin.F32.CR.Kernel
public import Mathri.Real.PiBounds
public import Mathri.Real.SinTaylor

@[expose] public section

namespace Mathri.Sin

open Mathri.F64

/-- `i` reflected into `0..64`, and the signs: `sin(iπ/128) = σ·sin(jπ/128)`,
`cos(iπ/128) = τ·cos(jπ/128)`. -/
def crRefl (i : ℕ) : ℕ × ℤ × ℤ :=
  if i ≤ 64 then (i, 1, 1) else if i ≤ 128 then (128 - i, 1, -1)
  else if i ≤ 192 then (i - 128, -1, -1) else (256 - i, -1, 1)

theorem crRefl_spec {i : ℕ} (hi : i < 256) :
    (crRefl i).1 ≤ 64 ∧
      Real.sin (i * Real.pi / 128) = (crRefl i).2.1 * Real.sin ((crRefl i).1 * Real.pi / 128) ∧
      Real.cos (i * Real.pi / 128) = (crRefl i).2.2 * Real.cos ((crRefl i).1 * Real.pi / 128) := by
  unfold crRefl
  split_ifs with h1 h2 h3
  · simp [h1]
  · refine ⟨by omega, ?_, ?_⟩
    · push_cast [Nat.cast_sub (by omega : i ≤ 128)]
      rw [show (128 - (i : ℝ)) * Real.pi / 128 = Real.pi - i * Real.pi / 128 by ring, Real.sin_pi_sub]
      ring
    · push_cast [Nat.cast_sub (by omega : i ≤ 128)]
      rw [show (128 - (i : ℝ)) * Real.pi / 128 = Real.pi - i * Real.pi / 128 by ring, Real.cos_pi_sub]
      ring
  · refine ⟨by omega, ?_, ?_⟩
    · push_cast [Nat.cast_sub (by omega : 128 ≤ i)]
      rw [show (i : ℝ) * Real.pi / 128 = ((i : ℝ) - 128) * Real.pi / 128 + Real.pi by ring,
        Real.sin_add_pi]
      ring
    · push_cast [Nat.cast_sub (by omega : 128 ≤ i)]
      rw [show (i : ℝ) * Real.pi / 128 = ((i : ℝ) - 128) * Real.pi / 128 + Real.pi by ring,
        Real.cos_add_pi]
      ring
  · refine ⟨by omega, ?_, ?_⟩
    · push_cast [Nat.cast_sub (by omega : i ≤ 256)]
      rw [show (i : ℝ) * Real.pi / 128 = -((256 - (i : ℝ)) * Real.pi / 128) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_neg]
      ring
    · push_cast [Nat.cast_sub (by omega : i ≤ 256)]
      rw [show (i : ℝ) * Real.pi / 128 = -((256 - (i : ℝ)) * Real.pi / 128) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg]
      ring

/-- `cos(jπ/128) = sin((64-j)π/128)`. -/
theorem cos_refl {j : ℕ} (hj : j ≤ 64) :
    Real.cos (j * Real.pi / 128) = Real.sin (((64 - j : ℕ) : ℝ) * Real.pi / 128) := by
  push_cast [Nat.cast_sub hj]
  rw [show (64 - (j : ℝ)) * Real.pi / 128 = Real.pi / 2 - j * Real.pi / 128 by ring, Real.sin_pi_div_two_sub]

/-- The data of a table. -/
structure CRTab where
  /-- The values of the entries. -/
  snQ : List ℚ
  csQ : List ℚ
  /-- Enclosures of `sin(jπ/128)`, `j = 0..64`. -/
  sLo : List ℚ
  sHi : List ℚ
  c0 : ℚ
  s0 : ℚ
  εt : ℚ
  εc : ℚ
  εs : ℚ
  /-- The per-entry budget `G` (the kernel's relative error is `u + G`). -/
  G : ℚ

/-- `π/128` from below and above. -/
def kLo : ℚ := Mathri.Real.piLo96 / 128
def kHi : ℚ := Mathri.Real.piHi96 / 128
/-- The bound of `|θ| = |k·T|`, `|T| ≤ 1/2 + 2^-20`. -/
def θmQ : ℚ := kHi * (1 / 2 + 1 / 2 ^ 20)
def cmQ : ℚ := 1 - θmQ ^ 2 / 2
def smQ : ℚ := 1 - θmQ ^ 2 / 6
def crUQ : ℚ := 1 / 2 ^ 53

def CRTab.Ka (P : CRTab) : ℚ :=
  crUQ * (1 + 1 / 64) * P.c0 * (1 + P.εt) + (1 + crUQ) * (P.εt * (1 + P.εc) + P.εc)
def CRTab.Kb (P : CRTab) : ℚ :=
  crUQ * (2 + 1 / 64) * P.s0 * (1 + P.εt) + (1 + crUQ) * (P.εt * (1 + P.εs) + P.εs)
def CRTab.Kc (P : CRTab) : ℚ := crUQ * (P.Kb + 2)

/-- The kernel's error at the exact argument within `max (|sn - q·lo|) (|sn - q·hi|)`. -/
def encOK (v lo hi E : ℚ) : Bool := decide (|v - lo| ≤ E) && decide (|v - hi| ≤ E)

def CRTab.ok (P : CRTab) : Bool :=
  decide (P.snQ.length = 256) && decide (P.csQ.length = 256) && decide (P.sLo.length = 65) &&
  decide (P.sHi.length = 65) && decide (0 < P.c0) && decide (0 < P.s0) && decide (0 ≤ P.εt) &&
  decide (0 ≤ P.εc) && decide (0 ≤ P.εs) && decide (0 ≤ P.G) && decide (P.Kb ≤ 1) &&
  -- symmetry
  (List.range 256).all (fun i =>
    decide (P.snQ.getD i 0 = (crRefl i).2.1 * P.snQ.getD (crRefl i).1 0) &&
    decide (P.csQ.getD i 0 = (crRefl i).2.2 * P.csQ.getD (crRefl i).1 0)) &&
  decide (P.snQ.getD 0 0 = 0) && decide (P.csQ.getD 64 0 = 0) &&
  -- the entries j = 1..64 of sn, 0..63 of cs
  (List.range 64).all (fun j =>
    decide (0 < P.sLo.getD (j + 1) 0) && decide (P.sLo.getD (j + 1) 0 ≤ P.sHi.getD (j + 1) 0) &&
    encOK (P.snQ.getD (j + 1) 0) (P.c0 * P.sLo.getD (j + 1) 0) (P.c0 * P.sHi.getD (j + 1) 0)
      (P.εt * P.c0 * P.sLo.getD (j + 1) 0) &&
    encOK (P.csQ.getD j 0) (P.s0 * kLo * P.sLo.getD (64 - j) 0) (P.s0 * kHi * P.sHi.getD (64 - j) 0)
      (P.εt * P.s0 * kLo * P.sLo.getD (64 - j) 0) &&
    -- the per-entry budget (`crK_rel`)
    decide (P.Ka * P.sHi.getD (j + 1) 0 + (P.Kb + P.G) * P.sHi.getD (63 - j) 0 * θmQ +
      P.Kc * θmQ ≤ P.G * cmQ * P.sLo.getD (j + 1) 0)) &&
  decide (P.Ka ≤ P.G * cmQ) && decide (P.Kb + P.Kc ≤ P.G * smQ) &&
  decide (P.sHi.getD 64 0 ≤ 1 + 1 / 2 ^ 80) && decide (0 ≤ cmQ) && decide (0 ≤ smQ) &&
  decide (θmQ ≤ 1) && decide (P.c0 * (1 + P.εt) ≤ 1) && decide (P.s0 * kHi * (1 + P.εt) ≤ 1 / 32)

theorem enc_between {v y lo hi E : ℝ} (h1 : lo ≤ y) (h2 : y ≤ hi) (hlo : |v - lo| ≤ E)
    (hhi : |v - hi| ≤ E) : |v - y| ≤ E := by
  rw [abs_le] at *; constructor <;> linarith

theorem encOK_spec {v lo hi E : ℚ} (h : encOK v lo hi E = true) :
    |(v : ℝ) - lo| ≤ E ∧ |(v : ℝ) - hi| ≤ E := by
  simp only [encOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private theorem kLo_le : ((kLo : ℚ) : ℝ) ≤ Real.pi / 128 := by
  have := Mathri.Real.piLo96_le; unfold kLo; push_cast; linarith
theorem le_kHi : Real.pi / 128 ≤ ((kHi : ℚ) : ℝ) := by
  have := Mathri.Real.le_piHi96; unfold kHi; push_cast; linarith

/-- What the table promises at every entry. -/
theorem crTab_spec {P : CRTab} (hok : P.ok = true)
    (hencl : ∀ j < 65, ((P.sLo.getD j 0 : ℚ) : ℝ) ≤ Real.sin (j * Real.pi / 128) ∧
      Real.sin (j * Real.pi / 128) ≤ ((P.sHi.getD j 0 : ℚ) : ℝ))
    {i : ℕ} (hi : i < 256) :
    |((P.snQ.getD i 0 : ℚ) : ℝ) - P.c0 * Real.sin (i * Real.pi / 128)| ≤
        P.εt * P.c0 * |Real.sin (i * Real.pi / 128)| ∧
      |((P.csQ.getD i 0 : ℚ) : ℝ) - P.s0 * (Real.pi / 128) * Real.cos (i * Real.pi / 128)| ≤
        P.εt * P.s0 * (Real.pi / 128) * |Real.cos (i * Real.pi / 128)| ∧
      ∀ θ : ℝ, |θ| ≤ θmQ → (P.Ka : ℝ) * |Real.sin (i * Real.pi / 128)| +
        P.Kb * (|Real.cos (i * Real.pi / 128)| * |θ|) + P.Kc * |θ| ≤
          P.G * |Real.sin (i * Real.pi / 128 + θ)| := by
  simp only [CRTab.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    and_assoc] at hok
  obtain ⟨-, -, -, -, hc0, hs0, hεt, hεc, hεs, hG, hKb1, hsym, hsn0, hcs64, hjs, hKa, hKbc, -, hcm,
    hsm, hθm1, -, -⟩ := hok
  obtain ⟨hj64, hsinr, hcosr⟩ := crRefl_spec hi
  obtain ⟨hsnσ, hcsτ⟩ := hsym i hi
  have hσ : (crRefl i).2.1 = 1 ∨ (crRefl i).2.1 = -1 := by
    unfold crRefl; split_ifs <;> simp
  have hτ : (crRefl i).2.2 = 1 ∨ (crRefl i).2.2 = -1 := by
    unfold crRefl; split_ifs <;> simp
  generalize (crRefl i).1 = j at hj64 hsinr hcosr hsnσ hcsτ
  generalize (crRefl i).2.1 = σ at hσ hsinr hsnσ
  generalize (crRefl i).2.2 = τ at hτ hcosr hcsτ
  have hσa : |(σ : ℝ)| = 1 := by rcases hσ with h | h <;> simp [h]
  have hτa : |(τ : ℝ)| = 1 := by rcases hτ with h | h <;> simp [h]
  have hsnR : ((P.snQ.getD i 0 : ℚ) : ℝ) = σ * P.snQ.getD j 0 := by exact_mod_cast hsnσ
  have hcsR : ((P.csQ.getD i 0 : ℚ) : ℝ) = τ * P.csQ.getD j 0 := by exact_mod_cast hcsτ
  have hC := cos_refl hj64
  set A := Real.sin (j * Real.pi / 128) with hA
  set C := Real.cos (j * Real.pi / 128) with hCd
  have hSa : |Real.sin (i * Real.pi / 128)| = |A| := by rw [hsinr, abs_mul, hσa, one_mul]
  have hCa : |Real.cos (i * Real.pi / 128)| = |C| := by rw [hcosr, abs_mul, hτa, one_mul]
  have hk0 : (0 : ℝ) < Real.pi / 128 := by positivity
  have hc0R : (0 : ℝ) < P.c0 := by exact_mod_cast hc0
  have hs0R : (0 : ℝ) < P.s0 := by exact_mod_cast hs0
  have hεtR : (0 : ℝ) ≤ P.εt := by exact_mod_cast hεt
  refine ⟨?_, ?_, ?_⟩
  · -- the sine entry
    rw [hSa, hsnR, hsinr, show (σ : ℝ) * P.snQ.getD j 0 - P.c0 * (σ * A) =
      σ * (P.snQ.getD j 0 - P.c0 * A) by ring, abs_mul, hσa, one_mul]
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      have : A = 0 := by rw [hA]; simp
      rw [this, hsn0]; simp
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hj := hjs j' (by omega)
      obtain ⟨hL0, -, hsn, -, -⟩ := hj
      obtain ⟨h1, h2⟩ := encOK_spec hsn
      obtain ⟨e1, e2⟩ := hencl (j' + 1) (by omega)
      push_cast at h1 h2 ⊢
      have hL0R : (0 : ℝ) < P.sLo.getD (j' + 1) 0 := by exact_mod_cast hL0
      have hApos : 0 < A := lt_of_lt_of_le hL0R e1
      rw [abs_of_pos hApos]
      have := enc_between (mul_le_mul_of_nonneg_left e1 hc0R.le)
        (mul_le_mul_of_nonneg_left e2 hc0R.le) h1 h2
      refine this.trans ?_
      have : (P.εt : ℝ) * P.c0 * P.sLo.getD (j' + 1) 0 ≤ P.εt * P.c0 * A :=
        mul_le_mul_of_nonneg_left e1 (by positivity)
      exact this
  · -- the cosine entry
    rw [hCa, hcsR, hcosr, show (τ : ℝ) * P.csQ.getD j 0 - P.s0 * (Real.pi / 128) * (τ * C) =
      τ * (P.csQ.getD j 0 - P.s0 * (Real.pi / 128) * C) by ring, abs_mul, hτa, one_mul]
    rcases Nat.lt_or_ge j 64 with hlt | hge
    · have hj := hjs j hlt
      obtain ⟨-, -, -, hcs, -⟩ := hj
      obtain ⟨h1, h2⟩ := encOK_spec hcs
      obtain ⟨e1, e2⟩ := hencl (64 - j) (by omega)
      have hL0 := (hjs (63 - j) (by omega)).1
      rw [show 63 - j + 1 = 64 - j by omega] at hL0
      push_cast at h1 h2 ⊢
      rw [hC]
      have hL0R : (0 : ℝ) < P.sLo.getD (64 - j) 0 := by exact_mod_cast hL0
      have hCpos : 0 < Real.sin (((64 - j : ℕ) : ℝ) * Real.pi / 128) := lt_of_lt_of_le hL0R e1
      rw [abs_of_pos hCpos]
      have hkl := kLo_le
      have hkh := le_kHi
      have hkl0 : (0 : ℝ) ≤ kLo := by unfold kLo Mathri.Real.piLo96; norm_num
      have lo : (P.s0 : ℝ) * kLo * P.sLo.getD (64 - j) 0 ≤
          P.s0 * (Real.pi / 128) * Real.sin (((64 - j : ℕ) : ℝ) * Real.pi / 128) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hkl hs0R.le) e1 hL0R.le (by positivity)
      have hi' : P.s0 * (Real.pi / 128) * Real.sin (((64 - j : ℕ) : ℝ) * Real.pi / 128) ≤
          (P.s0 : ℝ) * kHi * P.sHi.getD (64 - j) 0 := by
        have hkh0 : (0 : ℝ) ≤ kHi := by unfold kHi Mathri.Real.piHi96; norm_num
        apply mul_le_mul (mul_le_mul_of_nonneg_left hkh hs0R.le) e2 hCpos.le (by positivity)
      refine (enc_between lo hi' h1 h2).trans ?_
      have : (P.εt : ℝ) * P.s0 * kLo * P.sLo.getD (64 - j) 0 ≤
          P.εt * P.s0 * (Real.pi / 128) * Real.sin (((64 - j : ℕ) : ℝ) * Real.pi / 128) := by
        rw [mul_assoc (P.εt * P.s0 : ℝ), mul_assoc (P.εt * P.s0 : ℝ)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hkl e1 hL0R.le hk0.le) (by positivity)
      exact this
    · have hj : j = 64 := by omega
      subst hj
      have : C = 0 := by rw [hC]; simp
      rw [this, hcs64]; simp
  · -- the budget
    intro θ hθ
    have hθm0 : (0 : ℝ) ≤ θmQ := (abs_nonneg θ).trans hθ
    have hθ1 : |θ| ≤ 1 := hθ.trans (by exact_mod_cast hθm1)
    have hθ2 : θ ^ 2 ≤ (θmQ : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
    have hcmθ : ((cmQ : ℚ) : ℝ) ≤ Real.cos θ := by
      have := Real.one_sub_sq_div_two_le_cos (x := θ)
      unfold cmQ; push_cast; linarith
    have hsmθ : ((smQ : ℚ) : ℝ) * |θ| ≤ |Real.sin θ| := by
      have h := Mathri.Real.abs_sin_ge θ
      have ht2 : θ ^ 2 ≤ 1 := by
        rw [← sq_abs]; calc |θ| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hθ1 2
          _ = 1 := by norm_num
      have h4 : 0 ≤ (θ ^ 2) ^ 2 / 120 - (θ ^ 2) ^ 3 / 5040 := by
        have : (θ ^ 2) ^ 3 ≤ (θ ^ 2) ^ 2 := by
          rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) ht2
        have : 0 ≤ (θ ^ 2) ^ 2 := by positivity
        linarith
      have : (smQ : ℝ) ≤ 1 - θ ^ 2 / 6 + (θ ^ 2) ^ 2 / 120 - (θ ^ 2) ^ 3 / 5040 := by
        unfold smQ; push_cast; linarith
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left this (abs_nonneg θ)).trans h
    have hKaR : (0 : ℝ) ≤ P.Ka := by
      have : 0 ≤ P.Ka := by unfold CRTab.Ka crUQ; positivity
      exact_mod_cast this
    have hKbR : (0 : ℝ) ≤ P.Kb := by
      have : 0 ≤ P.Kb := by unfold CRTab.Kb crUQ; positivity
      exact_mod_cast this
    have hKcR : (0 : ℝ) ≤ P.Kc := by
      have : 0 ≤ P.Kb := by exact_mod_cast hKbR
      have : 0 ≤ P.Kc := by unfold CRTab.Kc crUQ; positivity
      exact_mod_cast this
    rw [hSa, hCa]
    rw [show Real.sin (i * Real.pi / 128 + θ) = Real.sin (i * Real.pi / 128 + θ) from rfl]
    -- `crK_rel` at the reflected entry, then back: `|sin(a + θ)|` is not reflected, so apply it to
    -- `a = iπ/128` with the facts transported
    have key := crK_rel (a := i * Real.pi / 128) (θm := θmQ) (cm := cmQ) (sm := smQ)
      (Ka := P.Ka) (Kb := P.Kb) (Kc := P.Kc) (G := P.G)
      (Alo := P.sLo.getD j 0) (Aup := P.sHi.getD j 0) (Cup := P.sHi.getD (64 - j) 0)
      hθ hcmθ hsmθ hKaR hKbR hKcR (by exact_mod_cast hG) ?_
    · rw [hSa, hCa] at key; exact key
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · left
      subst h0
      refine ⟨by rw [hsinr, hA]; simp, by rw [hCa, hCd]; simp, ?_⟩
      exact_mod_cast hKbc
    · right
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨hL0, -, -, -, hbud⟩ := hjs j' (by omega)
      obtain ⟨e1, e2⟩ := hencl (j' + 1) (by omega)
      obtain ⟨-, f2⟩ := hencl (64 - (j' + 1)) (by omega)
      have hL0R : (0 : ℝ) < P.sLo.getD (j' + 1) 0 := by exact_mod_cast hL0
      have hApos : 0 < A := lt_of_lt_of_le hL0R e1
      have hCnn : 0 ≤ C := by
        rw [hC]
        apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        have : ((64 - (j' + 1) : ℕ) : ℝ) ≤ 128 := by exact_mod_cast (by omega : 64 - (j' + 1) ≤ 128)
        have := Real.pi_pos
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      rw [show 63 - j' = 64 - (j' + 1) by omega] at hbud
      refine ⟨?_, ?_, ?_, by exact_mod_cast hKa, by exact_mod_cast hbud⟩
      · rw [hSa, abs_of_pos hApos]; exact e1
      · rw [hSa, abs_of_pos hApos]; exact e2
      · rw [hCa, abs_of_nonneg hCnn, hC]; exact f2

/-- The scalar facts of a checked table. -/
theorem crTab_scalars {P : CRTab} (hok : P.ok = true) :
    0 < P.c0 ∧ 0 < P.s0 ∧ 0 ≤ P.εt ∧ 0 ≤ P.εc ∧ 0 ≤ P.εs ∧ 0 ≤ P.G ∧ P.Kb ≤ 1 ∧
      P.c0 * (1 + P.εt) ≤ 1 ∧ P.s0 * kHi * (1 + P.εt) ≤ 1 / 32 := by
  simp only [CRTab.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    and_assoc] at hok
  obtain ⟨-, -, -, -, hc0, hs0, hεt, hεc, hεs, hG, hKb1, -, -, -, -, -, -, -, -, -, -, h1, h2⟩ := hok
  exact ⟨hc0, hs0, hεt, hεc, hεs, hG, hKb1, h1, h2⟩

end Mathri.Sin
