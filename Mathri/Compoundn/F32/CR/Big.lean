/-
`compoundnf` for `x ≥ 2^53`, where `1 + x` is not a binary64 but `n ∈ {2, -1, -2}` (other `n`
saturate). With `X = x` (binary64) and `P = 1 + x`, an odd integer:

    a = X·X  (n = 2),  1/X  (n = -1),  1/(X·X)  (n = -2)      within `2^-50` of `v = P^n`
    b = a rounded to 25 bits on its word (`cmR25`)              a point of the 25-bit grid
    up = (v > b), decided exactly:
      n = 2:   b ≤ X·X                                          (`X·X` exact, `2x + 1 < 2^(2e)`)
      n = -1:  b < 1 - b·X                                      (`b·X` exact, Sterbenz)
      n = -2:  2T < (1 - Th·X) - Tl·X,  T = b·X = Th + Tl     (every step exact)
    z = b·(1 ± 2^-27)

`v` and `z` then lie strictly inside one cell of the 25-bit grid (`cm_cell_of`), which decides
every rounding of `v` (`Mathri.Cbrt.F32.CellOf`). No axiom: `v` is never a point of the grid.
-/
module

public import Mathri.Cbrt.F32.CellOf
public import Mathri.F64.Split
public import Mathri.F64.Cvt
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F32.Bits
import Mathri.F32.CellReal

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Rounding to 25 bits on the word -/

/-- `a` rounded to 25 bits: its word plus `2^27` (modulo `2^64`), the low `28` bits cleared. -/
def cmR25 (a : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits ((ExecFloat.Binary.toNatBits a + 2 ^ 27) % 2 ^ 64 / 2 ^ 28 * 2 ^ 28)

/-- **`cmR25`** of a positive normal `a` is a point `q·2^j` of the 25-bit grid within half its
spacing of `a`, a quarter below a power of two. -/
theorem cmR25_spec {a : Binary64} (ha : Fin64 a) (h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val a)
    (h1 : val a ≤ 2 ^ 1000) :
    Fin64 (cmR25 a) ∧ ∃ (q : ℕ) (j : ℤ), 2 ^ 24 ≤ q ∧ q < 2 ^ 25 ∧ -1100 ≤ j ∧ j ≤ 1000 ∧
      val (cmR25 a) = q * 2 ^ j ∧ |val a - val (cmR25 a)| ≤ 2 ^ (j - 1) ∧
      (q = 2 ^ 24 → val (cmR25 a) - val a ≤ 2 ^ (j - 2)) := by
  set w := ExecFloat.Binary.toNatBits a with hw
  have hwl := toNatBits_lt64 a
  have hfw := (fin_iff_word64 a).1 ha
  -- the sign and the exponent field
  have hE0 : w / 2 ^ 52 % 2048 ≠ 0 := by
    intro h
    have hv := val_of_word_sub a h
    rw [← hw] at hv
    have hf : ((w % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 52 := by exact_mod_cast Nat.mod_lt _ (by positivity)
    have : val a < 2 ^ (-1000 : ℤ) := by
      rw [hv]
      calc (if w / 2 ^ 63 = 1 then -1 else 1) * ((w % 2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)
          ≤ ((w % 2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
            gcongr; split_ifs <;> norm_num
        _ < 2 ^ 52 * (2 : ℝ) ^ (-1074 : ℤ) := by gcongr
        _ ≤ 2 ^ (-1000 : ℤ) := by norm_num
    linarith only [this, h0]
  have hv := val_of_word a ha hE0
  rw [← hw] at hv
  have hs : w / 2 ^ 63 ≠ 1 := by
    intro h
    rw [ite_eq_left h] at hv
    have : val a < 0 := by
      rw [hv, neg_one_mul, neg_mul, neg_lt_zero]; positivity
    linarith only [this, h0, show (0 : ℝ) < 2 ^ (-1000 : ℤ) by positivity]
  rw [ite_eq_right hs] at hv
  set E := w / 2 ^ 52 % 2048 with hE
  set f := w % 2 ^ 52 with hf
  have hwE : w = E * 2 ^ 52 + f := by omega
  have hE1 : E ≤ 2046 := by omega
  -- `E ≤ 2023`: `a ≤ 2^1000`
  have hE2 : E ≤ 2075 - 1 := by omega
  have hEb : E < 2046 := by
    by_contra hc
    have hc' : (2045 : ℤ) ≤ (E : ℤ) - 1 := by omega
    have : (2 : ℝ) ^ 1001 ≤ val a := by
      rw [hv, one_mul]
      calc (2 : ℝ) ^ 1001 ≤ 2 ^ 52 * (2 : ℝ) ^ ((2046 : ℤ) - 1075) := by norm_num
        _ ≤ ((2 ^ 52 + f : ℕ) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 1075) := by
          gcongr
          · push_cast; linarith only [show (0 : ℝ) ≤ f by positivity]
          · norm_num
          · omega
    linarith only [this, h1, show (2 : ℝ) ^ 1000 < 2 ^ 1001 by norm_num]
  set F := (f + 2 ^ 27) / 2 ^ 28 with hF
  have hw' : (w + 2 ^ 27) / 2 ^ 28 * 2 ^ 28 = E * 2 ^ 52 + F * 2 ^ 28 := by omega
  have hFl : F ≤ 2 ^ 24 := by omega
  have hw'' : (w + 2 ^ 27) % 2 ^ 64 = w + 2 ^ 27 := Nat.mod_eq_of_lt (by omega)
  unfold cmR25
  rw [← hw, hw'', hw']
  have hE0' : 0 < E := Nat.pos_of_ne_zero hE0
  rcases Nat.lt_or_ge F (2 ^ 24) with hF24 | hF24
  · -- no carry: `b = (2^24 + F)·2^(E - 1047)`
    obtain ⟨fb, vb⟩ := val_ofNatBits_normal false E (F * 2 ^ 28) hE0' (by omega) (by omega)
    simp only [Bool.false_eq_true, ite_false, zero_add, one_mul] at fb vb
    refine ⟨fb, 2 ^ 24 + F, (E : ℤ) - 1047, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [vb, show (E : ℤ) - 1075 = ((E : ℤ) - 1047) - 28 by ring, zpow_sub₀ (by norm_num)]
      push_cast; field_simp; ring
    · have n1 : F * 2 ^ 28 ≤ f + 2 ^ 27 := by omega
      have n2 : f + 2 ^ 27 < F * 2 ^ 28 + 2 ^ 28 := by omega
      have r1 : (F : ℝ) * 2 ^ 28 ≤ f + 2 ^ 27 := by exact_mod_cast n1
      have r2 : (f : ℝ) + 2 ^ 27 < F * 2 ^ 28 + 2 ^ 28 := by exact_mod_cast n2
      have hd' : |((f : ℝ) - F * 2 ^ 28)| ≤ 2 ^ 27 := by
        rw [abs_le]; constructor <;> linarith only [r1, r2]
      have e : val a - val (ExecFloat.Binary.ofNatBits (E * 2 ^ 52 + F * 2 ^ 28) : Binary64) =
          ((f : ℝ) - F * 2 ^ 28) * 2 ^ ((E : ℤ) - 1075) := by
        rw [hv, vb]; push_cast; ring
      have e2 : (2 : ℝ) ^ ((E : ℤ) - 1047 - 1) = 2 ^ 27 * 2 ^ ((E : ℤ) - 1075) := by
        rw [show (E : ℤ) - 1047 - 1 = 27 + ((E : ℤ) - 1075) by ring, zpow_add₀ (by norm_num)]
        norm_num
      rw [e, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _), e2]
      exact mul_le_mul_of_nonneg_right hd' (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
    · intro hq
      have hF0 : F = 0 := by omega
      have hf27 : f < 2 ^ 27 := by omega
      rw [hv, vb, hF0]
      have : (0 : ℝ) ≤ ((2 ^ 52 + f : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) -
          ((2 ^ 52 + 0 * 2 ^ 28 : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
        rw [← sub_mul]; apply mul_nonneg _ (zpow_pos (by norm_num) _).le
        push_cast; linarith only [show (0 : ℝ) ≤ f by positivity]
      have : (0 : ℝ) < 2 ^ ((E : ℤ) - 1047 - 2) := zpow_pos (by norm_num) _
      linarith
  · -- carry: `b = 2^(E - 1022) = 2^24·2^(E - 1046)`
    have hF' : F = 2 ^ 24 := by omega
    have e : E * 2 ^ 52 + F * 2 ^ 28 = (E + 1) * 2 ^ 52 := by rw [hF']; ring
    rw [e]
    obtain ⟨fb, vb⟩ := val_ofNatBits_normal false (E + 1) 0 (by omega) (by omega) (by norm_num)
    simp only [Bool.false_eq_true, ite_false, zero_add, one_mul, add_zero] at fb vb
    have hf2 : 2 ^ 52 - 2 ^ 27 ≤ f := by omega
    have hdiff : val (ExecFloat.Binary.ofNatBits ((E + 1) * 2 ^ 52) : Binary64) - val a =
        ((2 ^ 52 : ℝ) - f) * 2 ^ ((E : ℤ) - 1075) := by
      rw [vb, hv]; push_cast
      rw [show ((E : ℤ) + 1 - 1075) = ((E : ℤ) - 1075) + 1 by ring, zpow_add_one₀ (by norm_num)]
      ring
    have hd0 : (0 : ℝ) ≤ (2 ^ 52 : ℝ) - f := by
      have : (f : ℝ) < 2 ^ 52 := by exact_mod_cast Nat.mod_lt _ (by positivity)
      linarith only [this]
    have hd1 : (2 ^ 52 : ℝ) - f ≤ 2 ^ 27 := by
      have : ((2 ^ 52 - 2 ^ 27 : ℕ) : ℝ) ≤ f := by exact_mod_cast hf2
      push_cast at this; linarith only [this]
    have hq2 : ((2 ^ 52 : ℝ) - f) * 2 ^ ((E : ℤ) - 1075) ≤ 2 ^ ((E : ℤ) - 1046 - 2) := by
      rw [show (E : ℤ) - 1046 - 2 = ((E : ℤ) - 1075) + 27 by ring, zpow_add₀ (by norm_num),
        mul_comm ((2 : ℝ) ^ ((E : ℤ) - 1075))]
      gcongr
      linarith only [hd1]
    have hz : (0 : ℝ) ≤ ((2 ^ 52 : ℝ) - f) * 2 ^ ((E : ℤ) - 1075) :=
      mul_nonneg hd0 (zpow_pos (by norm_num) _).le
    refine ⟨fb, 16777216, (E : ℤ) - 1046, by norm_num, by norm_num, by omega, by omega, ?_, ?_,
      ?_⟩
    · rw [vb, show ((E + 1 : ℕ) : ℤ) - 1075 = ((E : ℤ) - 1046) - 28 by push_cast; ring,
        zpow_sub₀ (by norm_num)]
      norm_num
      ring
    · rw [abs_sub_comm, abs_of_nonneg (by rw [hdiff]; exact hz), hdiff]
      have : (2 : ℝ) ^ ((E : ℤ) - 1046 - 2) ≤ 2 ^ ((E : ℤ) - 1046 - 1) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith only [hq2, this]
    · intro _; rw [hdiff]; exact hq2

/-! ## The cell of `v` -/

/-- A cell `(N·2^K, (N+1)·2^K)` of the finer grid lies in one cell of the 25-bit grid. -/
theorem cm_fineCell {Nf : ℕ} {Kf : ℤ} (hN : Nf < 2 ^ 25)
    (h : (2 ^ 24 ≤ Nf ∧ -150 ≤ Kf) ∨ Kf ≤ -150) :
    ∃ n, F32.g25 n ≤ Nf * 2 ^ Kf ∧ ((Nf : ℝ) + 1) * 2 ^ Kf ≤ F32.g25 (n + 1) := by
  rcases h with ⟨h1, h2⟩ | h
  · obtain ⟨a, b⟩ := F32.g25_cellIdx h2 hN (Or.inr h1)
    exact ⟨_, a.le, b.ge⟩
  · obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = -150 - Kf := ⟨(-150 - Kf).toNat, by omega⟩
    set N := Nf / 2 ^ s with hNd
    have hN' : N < 2 ^ 25 := lt_of_le_of_lt (Nat.div_le_self _ _) hN
    obtain ⟨a, b⟩ := F32.g25_cellIdx (K := -150) le_rfl hN' (Or.inl rfl)
    have hk : (2 : ℝ) ^ (-150 : ℤ) = 2 ^ s * 2 ^ Kf := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
    have n1 : N * 2 ^ s ≤ Nf := Nat.div_mul_le_self _ _
    have n2 : Nf + 1 ≤ (N + 1) * 2 ^ s := by
      have := Nat.div_add_mod Nf (2 ^ s)
      have := Nat.mod_lt Nf (show 0 < 2 ^ s by positivity)
      rw [← hNd] at *; nlinarith
    have r1 : (N : ℝ) * 2 ^ s ≤ Nf := by exact_mod_cast n1
    have r2 : (Nf : ℝ) + 1 ≤ ((N : ℝ) + 1) * 2 ^ s := by exact_mod_cast n2
    have hK : (0 : ℝ) < 2 ^ Kf := zpow_pos (by norm_num) _
    refine ⟨F32.cellIdx (-150) N, ?_, ?_⟩
    · rw [a, hk, ← mul_assoc]; exact mul_le_mul_of_nonneg_right r1 hK.le
    · rw [b, hk, ← mul_assoc]; exact mul_le_mul_of_nonneg_right r2 hK.le

/-- **The cell**: `b = q·2^j` the 25-bit rounding of `a`, `v` within `2^(j-4)` of `a` on the side
`up` of `b`, and `z = b·(1 ± 2^-27)` on the same side: `v` and `z` share a cell. -/
theorem cm_cellOf {v : ℝ} {a b z : Binary64} {q : ℕ} {j : ℤ} (hq1 : 2 ^ 24 ≤ q) (hq2 : q < 2 ^ 25)
    (hbv : val b = q * 2 ^ j) (hab : |val a - val b| ≤ 2 ^ (j - 1))
    (hab2 : q = 2 ^ 24 → val b - val a ≤ 2 ^ (j - 2)) (hva : |v - val a| ≤ 2 ^ (j - 4))
    (hfz : Fin64 z)
    (hz : (val z = val b * (1 + 1 / 2 ^ 27) ∧ val b < v) ∨
      (val z = val b * (1 - 1 / 2 ^ 27) ∧ v < val b))
    (hmax : val b + 2 ^ (j - 2) ≤ Mathri.F32.maxR) : Mathri.Cbrt.F32.CellOf v z := by
  have p1 : (2 : ℝ) ^ (j - 1) = 2 ^ j / 2 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have p2 : (2 : ℝ) ^ (j - 2) = 2 ^ j / 4 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have p4 : (2 : ℝ) ^ (j - 4) = 2 ^ j / 16 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  set P := (2 : ℝ) ^ j with hP
  have hP0 : 0 < P := zpow_pos (by norm_num) _
  rw [p1] at hab; rw [p2] at hab2 hmax; rw [p4] at hva
  have hq1r : (2 ^ 24 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq2r : (q : ℝ) < 2 ^ 25 := by exact_mod_cast hq2
  have hb0 : 0 < val b := by rw [hbv]; positivity
  have hbq : val b / 2 ^ 27 < P / 4 := by
    rw [hbv, div_lt_iff₀ (by norm_num)]; nlinarith only [hq2r, hP0]
  obtain ⟨hab1, hab1'⟩ := abs_le.1 hab
  obtain ⟨hva1, hva2⟩ := abs_le.1 hva
  have hbP : (2 ^ 24 : ℝ) * P ≤ val b := by rw [hbv]; exact mul_le_mul_of_nonneg_right hq1r hP0.le
  have hz0 : 0 < val z := by
    rcases hz with ⟨hz, -⟩ | ⟨hz, -⟩ <;> rw [hz] <;> nlinarith only [hb0]
  have hv0 : 0 < v := by
    rcases hz with ⟨-, h⟩ | ⟨-, -⟩
    · linarith only [h, hb0]
    · linarith only [hva1, hab1, hbP, hP0]
  have hcase : ∀ {j' : ℤ}, (2 ^ 24 ≤ q ∧ -150 ≤ j') ∨ j' ≤ -150 := by
    intro j'
    rcases le_or_gt (-150) j' with h | h
    · exact Or.inl ⟨hq1, h⟩
    · exact Or.inr h.le
  -- the cell
  obtain ⟨lo, hi, ⟨n, hn1, hn2⟩, hz1, hz2, hv1, hv2⟩ : ∃ lo hi : ℝ,
      (∃ n, F32.g25 n ≤ lo ∧ hi ≤ F32.g25 (n + 1)) ∧
      lo < val z ∧ val z < hi ∧ lo < v ∧ v < hi := by
    have hb2 : val b / 2 ^ 27 > 0 := by positivity
    rcases hz with ⟨hz, hup⟩ | ⟨hz, hdn⟩
    · refine ⟨q * P, ((q : ℝ) + 1) * P, cm_fineCell hq2 hcase, ?_, ?_, ?_, ?_⟩
      · rw [hz, ← hbv]; linarith only [hb2]
      · rw [hz, add_mul, ← hbv]; linarith only [hbq, hP0]
      · rw [← hbv]; exact hup
      · rw [add_mul, ← hbv]; linarith only [hva2, hab1', hP0]
    · rcases Nat.lt_or_ge (2 ^ 24) q with hq | hq
      · have hc := cm_fineCell (Nf := q - 1) (Kf := j) (by omega)
          (by rcases le_or_gt (-150) j with h | h
              · exact Or.inl ⟨by omega, h⟩
              · exact Or.inr h.le)
        have e1 : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [e1, sub_add_cancel] at hc
        refine ⟨((q : ℝ) - 1) * P, q * P, hc, ?_, ?_, ?_, ?_⟩
        · rw [hz, sub_mul, one_mul, ← hbv]; linarith only [hbq, hP0]
        · rw [hz, ← hbv]; linarith only [hb2]
        · rw [sub_mul, one_mul, ← hbv]; linarith only [hva1, hab1, hP0]
        · rw [← hbv]; exact hdn
      · have hq' : q = 2 ^ 24 := by omega
        have hc := cm_fineCell (Nf := 2 ^ 25 - 1) (Kf := j - 1) (by norm_num)
          (by rcases le_or_gt (-149) j with h | h
              · exact Or.inl ⟨by norm_num, by omega⟩
              · exact Or.inr (by omega))
        have e2 : (2 : ℝ) ^ (j - 1) = P / 2 := p1
        have hb3 := hab2 hq'
        have hbq' : val b = 2 ^ 24 * P := by rw [hbv, hq']; norm_num
        rw [e2] at hc
        refine ⟨((2 ^ 25 - 1 : ℕ) : ℝ) * (P / 2), ((2 ^ 25 - 1 : ℕ) + 1) * (P / 2), hc, ?_, ?_, ?_,
          ?_⟩
        · rw [hz]; norm_num; rw [hbq']; nlinarith only [hP0]
        · rw [hz]; norm_num; rw [hbq']; nlinarith only [hP0]
        · norm_num; rw [hbq'] at hb3; nlinarith only [hva1, hb3, hP0]
        · norm_num; linarith only [hdn, hbq']
  refine ⟨hfz, hz0.ne', ⟨fun h => absurd h (not_lt.2 hz0.le), fun h => absurd h (not_lt.2 hv0.le)⟩,
    ?_, n, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_pos hz0]
    rcases hz with ⟨hz, -⟩ | ⟨hz, -⟩ <;> rw [hz] <;> nlinarith only [hbq, hmax, hb0]
  · rw [abs_of_pos hz0]; linarith only [hn1, hz1]
  · rw [abs_of_pos hz0]; linarith only [hn2, hz2]
  · rw [abs_of_pos hv0]; linarith only [hn1, hv1]
  · rw [abs_of_pos hv0]; linarith only [hn2, hv2]

/-! ## The output -/

/-- `1 + 2^-27` and `1 - 2^-27`. -/
def wUp27 : Nat := 0x3ff0000002000000
def wDn27 : Nat := 0x3feffffffc000000

theorem wUp27_spec : Fin64 (f64w wUp27) ∧ val (f64w wUp27) = 1 + 1 / 2 ^ 27 := by
  obtain ⟨f, v⟩ := of_decodes (w := wUp27) (q := 134217729 / 134217728) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem wDn27_spec : Fin64 (f64w wDn27) ∧ val (f64w wDn27) = 1 - 1 / 2 ^ 27 := by
  obtain ⟨f, v⟩ := of_decodes (w := wDn27) (q := 134217727 / 134217728) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- **The output**: `a` within `2^-40` of `v`, and `up` the side of `b = cmR25 a` where `v` lies:
`v` and `b·(1 ± 2^-27)` share a cell. -/
theorem cm_cell_of {v : ℝ} {a : Binary64} (ha : Fin64 a) (ha0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val a)
    (ha1 : val a ≤ 2 ^ 128 - 2 ^ 105 + 2 ^ 81) (hva : |v - val a| ≤ val a / 2 ^ 40) (up : Bool)
    (hup : up = true → val (cmR25 a) < v) (hdn : up = false → v < val (cmR25 a)) :
    Mathri.Cbrt.F32.CellOf v (cmR25 a * f64w (if up then wUp27 else wDn27)) := by
  obtain ⟨fb, q, j, hq1, hq2, hj1, hj2, hbv, hab, hab2⟩ :=
    cmR25_spec ha ha0 (by linarith only [ha1, show (2 : ℝ) ^ 128 + 2 ^ 81 ≤ 2 ^ 1000 by norm_num])
  have hP0 : (0 : ℝ) < 2 ^ j := zpow_pos (by norm_num) _
  have p1 : (2 : ℝ) ^ (j - 1) = 2 ^ j / 2 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have p2 : (2 : ℝ) ^ (j - 2) = 2 ^ j / 4 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have p4 : (2 : ℝ) ^ (j - 4) = 2 ^ j / 16 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have hq1r : (2 ^ 24 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq2r : (q : ℝ) < 2 ^ 25 := by exact_mod_cast hq2
  have hbP : (2 ^ 24 : ℝ) * 2 ^ j ≤ val (cmR25 a) := by
    rw [hbv]; exact mul_le_mul_of_nonneg_right hq1r hP0.le
  have hbP2 : val (cmR25 a) < 2 ^ 25 * 2 ^ j := by
    rw [hbv]; exact mul_lt_mul_of_pos_right hq2r hP0
  rw [p1] at hab
  have hab' := abs_le.1 hab
  have haP : val a < 2 ^ 26 * 2 ^ j := by linarith only [hab'.2, hbP2, hP0]
  -- `j ≤ 103`
  have hj103 : j ≤ 103 := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (104 : ℤ) ≤ 2 ^ j := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h4 : (2 ^ 24 - 1 / 2 : ℝ) * 2 ^ (104 : ℤ) ≤ (2 ^ 24 - 1 / 2) * 2 ^ j :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h5 : (2 ^ 24 - 1 / 2 : ℝ) * 2 ^ j ≤ val a := by linarith only [hbP, hab'.1]
    norm_num at h4
    linarith only [h4, h5, ha1]
  have hjlo : -1025 ≤ j := by
    by_contra hc
    have h1 : (2 : ℝ) ^ j ≤ 2 ^ (-1026 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ 26 * 2 ^ (-1026 : ℤ) = 2 ^ (-1000 : ℤ) := by norm_num
    nlinarith only [h1, h2, haP, ha0]
  have hjP : (2 : ℝ) ^ j ≤ 2 ^ (103 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hj103
  -- `z` is exact
  have hz : ∀ (c : Binary64) (k : ℤ), Fin64 c → val c = 1 + k / 2 ^ 27 → (k = 1 ∨ k = -1) →
      Fin64 (cmR25 a * c) ∧ val (cmR25 a * c) = val (cmR25 a) * (1 + k / 2 ^ 27) := by
    intro c k fc vc hk
    have hk1 : |(k : ℝ)| ≤ 1 := by rcases hk with rfl | rfl <;> norm_num
    have hg : OnGrid (val (cmR25 a) * val c) := by
      have e : val (cmR25 a) * val c = (((q : ℤ) * (2 ^ 27 + k) : ℤ) : ℝ) * 2 ^ (j - 27) := by
        rw [hbv, vc, zpow_sub₀ (by norm_num)]; push_cast; field_simp; norm_num
      rw [e]
      refine onGrid_of_int _ _ ?_ (by omega)
      have hq' : (q : ℤ) < 2 ^ 25 := by exact_mod_cast hq2
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ q)]
      rcases hk with rfl | rfl <;> norm_num <;> nlinarith only [hq']
    have hf := mul_fin fb fc (by
      rw [vc, abs_mul, abs_of_pos (by linarith only [hbP, hP0] : (0 : ℝ) < val (cmR25 a))]
      have : |1 + (k : ℝ) / 2 ^ 27| ≤ 2 := by
        rw [abs_le] at hk1 ⊢; constructor <;> nlinarith only [hk1]
      calc val (cmR25 a) * |1 + (k : ℝ) / 2 ^ 27| ≤ 2 ^ 25 * 2 ^ (103 : ℤ) * 2 := by
            gcongr
            · linarith only [hbP2, hjP,
                show (2 : ℝ) ^ 25 * 2 ^ j ≤ 2 ^ 25 * 2 ^ (103 : ℤ) by gcongr]
        _ ≤ 2 ^ (1023 : ℤ) := by norm_num)
    exact ⟨hf, by rw [mul_exact hf hg, vc]⟩
  have hva' : |v - val a| ≤ 2 ^ (j - 4) := by
    rw [p4]; linarith only [hva, haP, hP0]
  have hmax : val (cmR25 a) + 2 ^ (j - 2) ≤ Mathri.F32.maxR := by
    rw [p2, Mathri.F32.maxR, Mathri.F32.posMax_eq]
    norm_num at hjP ⊢
    linarith only [hab'.1, hjP, ha1]
  cases up
  · obtain ⟨fz, vz⟩ := hz (f64w wDn27) (-1) wDn27_spec.1 (by rw [wDn27_spec.2]; norm_num)
      (Or.inr rfl)
    refine cm_cellOf hq1 hq2 hbv (by rw [p1]; exact hab) hab2 hva' fz (Or.inr ⟨?_, hdn rfl⟩) hmax
    rw [ite_eq_right Bool.false_ne_true, vz]; norm_num
  · obtain ⟨fz, vz⟩ := hz (f64w wUp27) 1 wUp27_spec.1 (by rw [wUp27_spec.2]; norm_num)
      (Or.inl rfl)
    refine cm_cellOf hq1 hq2 hbv (by rw [p1]; exact hab) hab2 hva' fz (Or.inl ⟨?_, hup rfl⟩) hmax
    rw [ite_eq_left rfl, vz]; norm_num

/-! ## The model -/

/-- `a ≈ (1 + x)^n` from `X = x`. -/
def cmBigA (n : ℤ) (X : Binary64) : Binary64 :=
  if n = 2 then X * X else if n = -1 then f64w wOne64 / X else f64w wOne64 / (X * X)

/-- The exact test `b < (1 + x)^n`, with `T = b·X`. -/
def cmBigUp (n : ℤ) (X b : Binary64) : Bool :=
  if n = 2 then !decide (X * X < b)
  else if n = -1 then decide (b < f64w wOne64 - b * X)
  else decide (b * X + b * X <
    f64w wOne64 - NoFma.hi (b * X) 27 * X - (b * X - NoFma.hi (b * X) 27) * X)

/-- `compoundnf(x, n)` for `x ≥ 2^53`, before the binary32 rounding. -/
def cmBig (n : ℤ) (x : Binary32) : Binary64 :=
  cmR25 (cmBigA n (extF x)) *
    f64w (if cmBigUp n (extF x) (cmR25 (cmBigA n (extF x))) then wUp27 else wDn27)

/-! ## The arms -/

/-- `x = m·2^e` with a 24-bit `m`. -/
theorem cm_decomp {x : Binary32} (hx : F32.Fin32 x) (h53 : (2 : ℝ) ^ 53 ≤ F32.val x) :
    ∃ (m : ℕ) (e : ℤ), 2 ^ 23 ≤ m ∧ m < 2 ^ 24 ∧ 30 ≤ e ∧ e ≤ 105 ∧ F32.val x = m * 2 ^ e := by
  set w := ExecFloat.Binary.toNatBits x with hw
  have hE0 : w / 2 ^ 23 % 256 ≠ 0 := by
    intro h
    have hv := F32.val_of_word_sub x h
    rw [← hw] at hv
    have hf : ((w % 2 ^ 23 : ℕ) : ℝ) < 2 ^ 23 := by exact_mod_cast Nat.mod_lt _ (by positivity)
    have : F32.val x < 2 ^ 53 := by
      rw [hv]
      calc (if w / 2 ^ 31 = 1 then -1 else 1) * ((w % 2 ^ 23 : ℕ) : ℝ) * (2 : ℝ) ^ (-149 : ℤ)
          ≤ ((w % 2 ^ 23 : ℕ) : ℝ) * (2 : ℝ) ^ (-149 : ℤ) := by
            gcongr; split_ifs <;> norm_num
        _ < 2 ^ 23 * (2 : ℝ) ^ (-149 : ℤ) := by gcongr
        _ ≤ 2 ^ 53 := by norm_num
    linarith only [this, h53]
  have hv := F32.val_of_word x hx hE0
  rw [← hw] at hv
  have hs : w / 2 ^ 31 ≠ 1 := by
    intro h
    rw [ite_eq_left h] at hv
    have : F32.val x < 0 := by rw [hv, neg_one_mul, neg_mul, neg_lt_zero]; positivity
    linarith only [this, h53, show (0 : ℝ) < 2 ^ 53 by positivity]
  rw [ite_eq_right hs, one_mul] at hv
  set E := w / 2 ^ 23 % 256
  set f := w % 2 ^ 23
  have hf : f < 2 ^ 23 := Nat.mod_lt _ (by positivity)
  have hE : E < 256 := Nat.mod_lt _ (by positivity)
  have hm1 : ((2 ^ 23 + f : ℕ) : ℝ) < 2 ^ 24 := by
    exact_mod_cast (show 2 ^ 23 + f < 2 ^ 24 by omega)
  refine ⟨2 ^ 23 + f, (E : ℤ) - 150, by omega, by omega, ?_, by omega, hv⟩
  by_contra hc
  have h1 : (2 : ℝ) ^ ((E : ℤ) - 150) ≤ 2 ^ (29 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2 : F32.val x < 2 ^ 24 * 2 ^ (29 : ℤ) := by
    rw [hv]
    calc ((2 ^ 23 + f : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 150) < 2 ^ 24 * 2 ^ ((E : ℤ) - 150) :=
          mul_lt_mul_of_pos_right hm1 (zpow_pos (by norm_num) _)
      _ ≤ 2 ^ 24 * 2 ^ (29 : ℤ) := by gcongr
  norm_num at h2
  linarith only [h2, h53]

end Mathri.Compoundn
