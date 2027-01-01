/-
The mantissa test of `CR/Mant.lean` for every rounding mode: whether `p + t` and `y` lie in one open cell of
the 54-bit grid (`Mathri.F64.g54`), and so round alike in every mode, read off the word of the correction `t`
and a lower bound of it (`mant_cellsM`).

With `2^E ≤ p` the binary64 values and midpoints near `p` lie at `p + N·2^(E-54)`, `N` an integer. Here `|t|`
may reach `2^(E-49)`, twice the bound in round-to-nearest, so these points are multiples of a 16th of `t`'s
binade, whose words end in 48 zeros: the test is

    (bits(t) + 1024) mod 2^48 ≥ 2048

It does not see that `t` is near `0`, where `p` itself may lie between `p + t` and `y`. In round-to-nearest that
is harmless; here `|t| ≥ 2^(E-97)` is asked for.
-/
module

public import Mathri.F64.Cell
import Mathri.F64.CellRound
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The test on the word of the correction. -/
def mantOkM (t : Binary64) : Prop :=
  2048 ≤ (ExecFloat.Binary.toNatBits t + 1024) % 2 ^ 48

/-- An interval `(n·2^F, (n + 1)·2^F)`, `n ≥ 2^53`, is in a cell. -/
private theorem cell_of_int : ∀ (n : ℕ) (F : ℤ), 2 ^ 53 ≤ n → -1075 ≤ F →
    ∃ c : ℕ, g54 c ≤ (n : ℝ) * 2 ^ F ∧ ((n : ℝ) + 1) * 2 ^ F ≤ g54 (c + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hn hF
    rcases Nat.lt_or_ge n (2 ^ 54) with h | h
    · obtain ⟨K, hK⟩ : ∃ K : ℕ, (K : ℤ) = F + 1076 := ⟨(F + 1076).toNat, by omega⟩
      have e : (K : ℤ) - 1076 = F := by omega
      have a := g54_pt (K := K) (b := n) (by omega) hn h.le
      have b := g54_pt (K := K) (b := n + 1) (by omega) (by omega) (by omega)
      rw [e] at a b
      refine ⟨K * 2 ^ 53 + (n - 2 ^ 53), a.le, ?_⟩
      rw [show K * 2 ^ 53 + (n - 2 ^ 53) + 1 = K * 2 ^ 53 + (n + 1 - 2 ^ 53) by omega, b]
      push_cast; exact le_rfl
    · obtain ⟨c, h1, h2⟩ := ih (n / 2) (by omega) (F + 1) (by omega) (by omega)
      have hp := two_zpow_pos F
      rw [zpow_add_one₀ (by norm_num)] at h1 h2
      have l : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast (by omega : n / 2 * 2 ≤ n)
      have r : (n : ℝ) + 1 ≤ (((n / 2 : ℕ) : ℝ) + 1) * 2 := by
        exact_mod_cast (by omega : n + 1 ≤ (n / 2 + 1) * 2)
      have l' := mul_le_mul_of_nonneg_right l hp.le
      have r' := mul_le_mul_of_nonneg_right r hp.le
      exact ⟨c, by linarith only [h1, l'], by linarith only [h2, r']⟩

/-- **The word of a tested correction**: `|t|` is `2^(e-38)` away from the multiples of `2^e`, a 16th of its
binade. -/
private theorem mant_cellM {t : Binary64} (ft : Fin64 t) (hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val t|)
    (ok : mantOkM t) : ∃ (e : ℤ) (j : ℕ), (2 : ℝ) ^ (e + 4) ≤ |val t| ∧ |val t| < 2 ^ (e + 5) ∧
      (j : ℝ) * 2 ^ e + 2 ^ (e - 38) ≤ |val t| ∧ |val t| ≤ ((j : ℝ) + 1) * 2 ^ e - 2 ^ (e - 38) := by
  have hw : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits t % 2 ^ 63 := by
    by_contra h
    exact absurd (abs_val_lt_of_word (x := t) (by omega)) (not_lt.2 hn)
  obtain ⟨-, h2, -⟩ := word_cmp ft hw
  have hv := h2 rfl
  unfold mantOkM at ok
  generalize ExecFloat.Binary.toNatBits t = W at ok hw hv
  have ok' : 1024 ≤ W % 2 ^ 63 % 2 ^ 48 ∧ W % 2 ^ 63 % 2 ^ 48 + 1024 ≤ 2 ^ 48 := by omega
  generalize W % 2 ^ 63 = w at ok' hw hv
  obtain ⟨b1, b2⟩ := wordAbs_bounds w
  rw [← hv] at b1 b2
  refine ⟨((w / 2 ^ 52 : ℕ) : ℤ) - 1027, 16 + w % 2 ^ 52 / 2 ^ 48, ?_, ?_, ?_, ?_⟩
  · rwa [show ((w / 2 ^ 52 : ℕ) : ℤ) - 1027 + 4 = ((w / 2 ^ 52 : ℕ) : ℤ) - 1023 by ring]
  · rwa [show ((w / 2 ^ 52 : ℕ) : ℤ) - 1027 + 5 = ((w / 2 ^ 52 : ℕ) : ℤ) - 1022 by ring]
  all_goals
    rw [hv]; unfold wordAbs
    have e1 : (2 : ℝ) ^ (((w / 2 ^ 52 : ℕ) : ℤ) - 1027) =
        2 ^ 48 * 2 ^ (((w / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    have e2 : (2 : ℝ) ^ (((w / 2 ^ 52 : ℕ) : ℤ) - 1027 - 38) =
        2 ^ 10 * 2 ^ (((w / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    rw [e1, e2]
    have hq := two_zpow_pos (((w / 2 ^ 52 : ℕ) : ℤ) - 1075)
    generalize (2 : ℝ) ^ (((w / 2 ^ 52 : ℕ) : ℤ) - 1075) = q at hq
  · have hN : (16 + w % 2 ^ 52 / 2 ^ 48) * 2 ^ 48 + 2 ^ 10 ≤ 2 ^ 52 + w % 2 ^ 52 := by omega
    have hR : (((16 + w % 2 ^ 52 / 2 ^ 48 : ℕ) : ℝ) * 2 ^ 48 + 2 ^ 10) ≤
        ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) := by exact_mod_cast hN
    have := mul_le_mul_of_nonneg_right hR hq.le
    linarith only [this]
  · have hN : 2 ^ 52 + w % 2 ^ 52 + 2 ^ 10 ≤ (16 + w % 2 ^ 52 / 2 ^ 48 + 1) * 2 ^ 48 := by omega
    have hR : ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) + 2 ^ 10 ≤
        (((16 + w % 2 ^ 52 / 2 ^ 48 : ℕ) : ℝ) + 1) * 2 ^ 48 := by exact_mod_cast hN
    have := mul_le_mul_of_nonneg_right hR hq.le
    linarith only [this]

/-- No multiple of `Q` lies within `D` of `T`, if none does of `|T|`. -/
private theorem far_of_cell {T Q D : ℝ} {j : ℕ} (hQ : 0 < Q) (h1 : (j : ℝ) * Q + D ≤ |T|)
    (h2 : |T| ≤ ((j : ℝ) + 1) * Q - D) (L : ℤ) : D ≤ |(L : ℝ) * Q - T| := by
  have h3 := abs_abs_sub_abs_le_abs_sub ((L : ℝ) * Q) T
  refine le_trans ?_ h3
  rw [abs_mul, abs_of_pos hQ, ← Int.cast_abs]
  rcases le_or_gt |L| (j : ℤ) with h | h
  · have : ((|L| : ℤ) : ℝ) ≤ j := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right this hQ.le
    exact le_trans (by linarith only [this, h1]) (neg_le_abs _)
  · have : (j : ℝ) + 1 ≤ ((|L| : ℤ) : ℝ) := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right this hQ.le
    exact le_trans (by linarith only [this, h2]) (le_abs_self _)

/-- **The mantissa test in every mode.** A correction `τ` of `p ≥ 2^E`, between `2^(E-97)` and `2^(E-49)`, whose sum
with `p` is within `2^(E-98)` of `y`, and a tested `t = 2^k·τ`: `p + τ` and `y` are in one open cell, `p + τ` not next
to its ends. -/
theorem mant_cellsM {p y τ : ℝ} {t : Binary64} {E k : ℤ} (hE : -900 ≤ E) (hk0 : 0 ≤ k) (hp : OnGrid p)
    (h1 : (2 : ℝ) ^ E ≤ p) (ft : Fin64 t) (hτ : val t = 2 ^ k * τ) (ht : |τ| < 2 ^ (E - 49))
    (ht0 : (2 : ℝ) ^ (E - 97) ≤ |τ|) (hy : |p + τ - y| < 2 ^ (E - 98)) (ok : mantOkM t) :
    ∃ c : ℕ, g54 c + 2 ^ (-998 : ℤ) ≤ p + τ ∧ p + τ + 2 ^ (-998 : ℤ) ≤ g54 (c + 1) ∧ g54 c < y ∧ y < g54 (c + 1) := by
  have hq := two_zpow_pos (E - 54)
  have hd := two_zpow_pos (E - 98)
  have d998 : (2 : ℝ) ^ (-998 : ℤ) ≤ 2 ^ (E - 98) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have e97 : (2 : ℝ) ^ (E - 97) = 2 * 2 ^ (E - 98) := by
    rw [show E - 97 = E - 98 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  -- no multiple of `2^(E-54)` is within `2^(E-98)` of `t`
  have far : ∀ L : ℤ, 2 ^ (E - 98) ≤ |(L : ℝ) * 2 ^ (E - 54) - τ| := by
    rcases lt_or_ge |τ| (2 ^ (E - 55)) with hs | hs
    · intro L
      refine far_of_cell (j := 0) hq ?_ ?_ L
      · push_cast; rw [zero_mul, zero_add]; linarith only [ht0, e97, hd]
      · have e55 : (2 : ℝ) ^ (E - 54) = 2 * 2 ^ (E - 55) := by
          rw [show E - 54 = E - 55 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
        have e98 : (2 : ℝ) ^ (E - 98) ≤ 2 ^ (E - 55) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        push_cast; linarith only [hs, e55, e98]
    · have hkp := two_zpow_pos k
      have hv : |val t| = 2 ^ k * |τ| := by rw [hτ, abs_mul, abs_of_pos hkp]
      obtain ⟨e', j, c1, c2, c3, c4⟩ := mant_cellM ft (by
        rw [hv]
        have := mul_le_mul (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) hk0) hs (two_zpow_pos _).le hkp.le
        rw [one_mul] at this
        exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans this) ok
      obtain ⟨e, rfl⟩ : ∃ e, e' = k + e := ⟨e' - k, by ring⟩
      have sc : ∀ d : ℤ, (2 : ℝ) ^ (k + e + d) = 2 ^ k * 2 ^ (e + d) := fun d => by
        rw [add_assoc, zpow_add₀ (by norm_num)]
      rw [hv, sc] at c1 c2
      rw [hv, show k + e - 38 = k + e + -38 by ring, sc, zpow_add₀ (by norm_num) k e] at c3 c4
      replace c1 := le_of_mul_le_mul_left c1 hkp
      replace c2 := lt_of_mul_lt_mul_left c2 hkp.le
      replace c3 : (j : ℝ) * 2 ^ e + 2 ^ (e - 38) ≤ |τ| :=
        le_of_mul_le_mul_left (le_trans (le_of_eq (by rw [sub_eq_add_neg]; ring)) c3) hkp
      replace c4 : |τ| ≤ ((j : ℝ) + 1) * 2 ^ e - 2 ^ (e - 38) :=
        le_of_mul_le_mul_left (c4.trans (le_of_eq (by rw [sub_eq_add_neg e]; ring))) hkp
      have he1 : e + 4 < E - 49 := (zpow_lt_zpow_iff_right₀ (by norm_num)).1 (c1.trans_lt ht)
      have he2 : E - 55 < e + 5 := (zpow_lt_zpow_iff_right₀ (by norm_num)).1 (hs.trans_lt c2)
      obtain ⟨K, hK⟩ : ∃ K : ℕ, E - 54 = e + K := ⟨(E - 54 - e).toNat, by omega⟩
      intro L
      have := far_of_cell (two_zpow_pos e) c3 c4 (L * 2 ^ K)
      rw [show ((L * 2 ^ K : ℤ) : ℝ) * 2 ^ e = (L : ℝ) * 2 ^ (E - 54) by
        rw [hK, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring] at this
      exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans this
  obtain ⟨P, hP⟩ := exists_int_of_le hp E (by rwa [abs_of_pos ((two_zpow_pos E).trans_le h1)])
  have hP' : p = ((4 * P : ℤ) : ℝ) * 2 ^ (E - 54) := by
    rw [hP, show E - 52 = E - 54 + 2 by ring, zpow_add₀ (by norm_num)]; push_cast; norm_num; ring
  have e0 : (2 : ℝ) ^ E = 2 ^ 54 * 2 ^ (E - 54) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have e49 : (2 : ℝ) ^ (E - 49) = 32 * 2 ^ (E - 54) := by
    rw [show E - 49 = E - 54 + 5 by ring, zpow_add₀ (by norm_num)]; norm_num; ring
  have ht' := abs_lt.1 ht
  have hy' := abs_lt.1 hy
  generalize hqd : (2 : ℝ) ^ (E - 54) = q at *
  generalize (2 : ℝ) ^ (E - 98) = d at *
  have hz : ((2 ^ 53 : ℤ) : ℝ) ≤ (p + τ) / q := by
    rw [le_div_iff₀ hq]; push_cast; rw [e0] at h1; norm_num at h1 ⊢; linarith only [h1, ht'.1, e49, hq]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = ⌊(p + τ) / q⌋ :=
    ⟨⌊(p + τ) / q⌋.toNat, Int.toNat_of_nonneg ((by norm_num : (0 : ℤ) ≤ 2 ^ 53).trans (Int.le_floor.2 hz))⟩
  have hn53 : 2 ^ 53 ≤ n := by have := Int.le_floor.2 hz; rw [← hn] at this; exact_mod_cast this
  have n1 : (n : ℝ) * q ≤ p + τ := by
    have := Int.floor_le ((p + τ) / q)
    rwa [← hn, Int.cast_natCast, le_div_iff₀ hq] at this
  have n2 : p + τ < ((n : ℝ) + 1) * q := by
    have := Int.lt_floor_add_one ((p + τ) / q)
    rwa [← hn, Int.cast_natCast, div_lt_iff₀ hq] at this
  have f1 := far (n - 4 * P)
  have f2 := far (n + 1 - 4 * P)
  rw [show (((n : ℤ) - 4 * P : ℤ) : ℝ) * q - τ = -(p + τ - n * q) by rw [hP']; push_cast; ring, abs_neg,
    abs_of_nonneg (by linarith only [n1])] at f1
  rw [show (((n : ℤ) + 1 - 4 * P : ℤ) : ℝ) * q - τ = ((n : ℝ) + 1) * q - (p + τ) by
    rw [hP']; push_cast; ring, abs_of_pos (by linarith only [n2])] at f2
  obtain ⟨c, c1, c2⟩ := cell_of_int n (E - 54) hn53 (by omega)
  rw [hqd] at c1 c2
  exact ⟨c, by linarith only [c1, f1, d998], by linarith only [c2, f2, d998],
    by linarith only [c1, f1, hy'.2], by linarith only [c2, f2, hy'.1]⟩

end Mathri.Rsqrt.F64
