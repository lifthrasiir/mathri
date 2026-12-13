/-
The table of the faithful binary64 `sin` (`Sin.F64.TableData`), checked for the correctly rounded fast
path: each double-double `sh + sl`, `ch + cl` is within `2^-100` (relative for the sine, absolute
for the cosine) of `sin`, `cos` at `iπ/128`.

The faithful check `D1Tab.ok` compares the table with 80-bit enclosures (`Sin.TableEncl`), which
certify only `2^-60`; here the reference is the accurate path's table `c64T` (`2^224·sin(jπ/128)`
within 2 units, `c64T_spec`), so the check `d1TabCR` is plain rational arithmetic. The symmetry of
the table (`d1Sym`) is the faithful check's.
-/
module

public import Mathri.Sin.F64.CR.AccKernel
public import Mathri.Sin.F64.Table
public import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats

/-- The accuracy of the table for the correctly rounded fast path. -/
def d1εcr : ℚ := 1 / 2 ^ 100

/-- The sines `j + 1 = 1..64` and the cosines `j = 0..63` against `t / 2^224`. -/
def d1TabCR (qs : List ℚ) (t : List ℕ) : Bool :=
  (List.range 64).all fun j =>
    decide (|qs.getD (4 * (j + 1)) 0 + qs.getD (4 * (j + 1) + 1) 0 -
        (t.getD (j + 1) 0 : ℚ) / 2 ^ 224| + 2 / 2 ^ 224 ≤
      d1εcr * ((t.getD (j + 1) 0 : ℚ) / 2 ^ 224 - 2 / 2 ^ 224)) &&
    decide (|qs.getD (4 * j + 2) 0 + qs.getD (4 * j + 3) 0 - (t.getD (64 - j) 0 : ℚ) / 2 ^ 224| +
      2 / 2 ^ 224 ≤ d1εcr)

set_option maxRecDepth 100000 in
theorem d1TabCR_ok : d1TabCR Mathri.Sin.F64.TableData.T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true := by
  decide +kernel

set_option maxRecDepth 10000 in
/-- **The entries, to `2^-100`.** -/
theorem D1Tab.entriesCR {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {i : ℕ} (hi : i < 256) :
    |T.v (4 * i) + T.v (4 * i + 1) - Real.sin (i * Real.pi / 128)| ≤
        1 / 2 ^ 100 * |Real.sin (i * Real.pi / 128)| ∧
      |T.v (4 * i + 2) + T.v (4 * i + 3) - Real.cos (i * Real.pi / 128)| ≤ 1 / 2 ^ 100 := by
  simp only [D1Tab.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    and_assoc] at hok
  obtain ⟨-, hl2, -, hsym, hq0, hq1, hq258, hq259, -⟩ := hok
  simp only [d1TabCR, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcr
  obtain ⟨hj64, hsinr, hcosr⟩ := crRefl_spec hi
  have htake : ∀ n, n < 260 → (T.qs.take 260).getD n 0 = T.qs.getD n 0 := by
    intro n hn
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega),
      List.getElem_take]
  obtain ⟨e0, e1, e2, e3⟩ := d1Sym_spec hsym i (by omega)
  simp only [zero_add] at e0 e1 e2 e3
  rw [htake _ (by omega)] at e0 e1 e2 e3
  have hσ : (crRefl i).2.1 = 1 ∨ (crRefl i).2.1 = -1 := by unfold crRefl; split_ifs <;> simp
  have hτ : (crRefl i).2.2 = 1 ∨ (crRefl i).2.2 = -1 := by unfold crRefl; split_ifs <;> simp
  generalize (crRefl i).1 = j at hj64 hsinr hcosr e0 e1 e2 e3
  generalize (crRefl i).2.1 = σ at hσ hsinr e0 e1
  generalize (crRefl i).2.2 = τ at hτ hcosr e2 e3
  have hσa : |(σ : ℝ)| = 1 := by rcases hσ with h | h <;> simp [h]
  have hτa : |(τ : ℝ)| = 1 := by rcases hτ with h | h <;> simp [h]
  have cast : ∀ {a b : ℚ} {z : ℤ}, a = z * b → (a : ℝ) = (z : ℝ) * (b : ℝ) := by
    intro a b z h; rw [h]; push_cast; ring
  unfold D1Tab.v
  rw [cast e0, cast e1, cast e2, cast e3, hsinr, hcosr]
  have hεr : ((d1εcr : ℚ) : ℝ) = 1 / 2 ^ 100 := by unfold d1εcr; norm_num
  constructor
  · -- the sine at `j ≤ 64`
    rw [show (σ : ℝ) * (T.qs.getD (4 * j) 0 : ℚ) + σ * (T.qs.getD (4 * j + 1) 0 : ℚ) -
        σ * Real.sin (j * Real.pi / 128) = σ * ((T.qs.getD (4 * j) 0 : ℚ) +
          (T.qs.getD (4 * j + 1) 0 : ℚ) - Real.sin (j * Real.pi / 128)) by ring,
      abs_mul, abs_mul, hσa, one_mul, one_mul]
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      simp only [Nat.mul_zero, zero_add, CharP.cast_eq_zero, zero_mul, zero_div, Real.sin_zero]
      rw [hq0, hq1]; simp
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨h1, -⟩ := hcr j' (by omega)
    obtain ⟨-, ht⟩ := c64T_spec (i := j' + 1) (by omega)
    have h1R := (Rat.cast_le (K := ℝ)).2 h1
    push_cast [hεr] at h1R
    generalize ((T.qs.getD (4 * (j' + 1)) 0 : ℚ) : ℝ) = A at h1R ⊢
    generalize ((T.qs.getD (4 * (j' + 1) + 1) 0 : ℚ) : ℝ) = B at h1R ⊢
    generalize Real.sin (((j' + 1 : ℕ) : ℝ) * Real.pi / 128) = s at ht ⊢
    generalize ((Mathri.Sin.F64.CR.AccTableData.c64T.getD (j' + 1) 0 : ℕ) : ℝ) = n at h1R ht
    have hs : n / 2 ^ 224 - 2 / 2 ^ 224 ≤ |s| := by
      have := abs_sub_abs_le_abs_sub (n / 2 ^ 224) s; have := le_abs_self (n / 2 ^ 224); linarith
    have := abs_sub_le (A + B) (n / 2 ^ 224) s
    have := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 100)
    linarith
  · -- the cosine at `j ≤ 64`
    rw [show (τ : ℝ) * (T.qs.getD (4 * j + 2) 0 : ℚ) + τ * (T.qs.getD (4 * j + 3) 0 : ℚ) -
        τ * Real.cos (j * Real.pi / 128) = τ * ((T.qs.getD (4 * j + 2) 0 : ℚ) +
          (T.qs.getD (4 * j + 3) 0 : ℚ) - Real.cos (j * Real.pi / 128)) by ring,
      abs_mul, hτa, one_mul, cos_refl hj64]
    rcases Nat.lt_or_ge j 64 with hlt | hge
    · obtain ⟨-, h2⟩ := hcr j hlt
      obtain ⟨-, ht⟩ := c64T_spec (i := 64 - j) (by omega)
      have h2R := (Rat.cast_le (K := ℝ)).2 h2
      push_cast [hεr] at h2R
      generalize ((T.qs.getD (4 * j + 2) 0 : ℚ) : ℝ) = A at h2R ⊢
      generalize ((T.qs.getD (4 * j + 3) 0 : ℚ) : ℝ) = B at h2R ⊢
      generalize Real.sin (((64 - j : ℕ) : ℝ) * Real.pi / 128) = c at ht ⊢
      generalize ((Mathri.Sin.F64.CR.AccTableData.c64T.getD (64 - j) 0 : ℕ) : ℝ) = n at h2R ht
      have := abs_sub_le (A + B) (n / 2 ^ 224) c
      linarith
    · have hj : j = 64 := by omega
      subst hj
      rw [hq258, hq259]
      simp

end Mathri.Sin
