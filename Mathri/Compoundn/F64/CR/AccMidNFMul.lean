/-
**Dekker's product by a small integer is exact** (`dkP_int`): `dkP a b RN(ab) = ab - RN(ab)` for
an integer `a`, `0 < |a| ≤ 2^13`, and any `|b| < 2^11`, however small. `dkP_spec` asks
`|b| ≥ 2^-484`; here `a`'s low half is zero, and the other partial products are integer multiples
of `b`'s unit, so none underflows. `compoundn`'s FMA-free mid path multiplies `n` by a `log2` as
small as the smallest subnormal.
-/
module

public import Mathri.F64.TwoProd
import all Mathri.F64.TwoProd
import Mathri.F64.Dekker
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- The halves of a finite `|b| < 2^11` as integers on `b`'s unit, subnormals included. -/
private theorem dkH_rep {b : Binary64} (fb : Fin64 b) (hb : |val b| < 2 ^ (11 : ℤ)) :
    ∃ M K E : ℤ, val b = (M : ℝ) * 2 ^ E ∧ Fin64 (dkH b) ∧
      val (dkH b) = (K : ℝ) * 2 ^ (E + 27) ∧ |M| < 2 ^ 53 ∧ |M - 2 ^ 27 * K| ≤ 2 ^ 26 ∧
      |K| ≤ 2 ^ 26 ∧ -1074 ≤ E ∧ E ≤ 0 := by
  have fh : Fin64 (dkH b) := (dkH_le fb (j := 11) (by norm_num) (by norm_num) hb).1
  set w := ExecFloat.Binary.toNatBits b with hwdef
  have hw64 : w < 2 ^ 64 := toNatBits_lt64 b
  set m := w % 2 ^ 63 with hm
  have hm1 : m < 1034 * 2 ^ 52 := by
    by_contra h
    push Not at h
    have h2 := word_cmp fb (c := 1034 * 2 ^ 52) (by norm_num)
    have e : wordAbs (1034 * 2 ^ 52) = 2 ^ (11 : ℤ) := by unfold wordAbs; norm_num
    rw [e, ← hwdef, ← hm] at h2
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact absurd (h2.2.2 h) (not_lt.2 hb.le)
    · exact absurd (h2.2.1 h.symm) hb.ne
  have ht := dkH_word b (by rw [← hwdef, ← hm]; omega)
  rw [← hwdef, ← hm] at ht
  set m' := (m + 2 ^ 26) / 2 ^ 27 * 2 ^ 27 with hm'
  have hm'1 : m' < 2 ^ 63 := by omega
  have q1 : (w / 2 ^ 63 * 2 ^ 63 + m') / 2 ^ 63 = w / 2 ^ 63 := by omega
  have q2 : (w / 2 ^ 63 * 2 ^ 63 + m') % 2 ^ 63 = m' := by omega
  set σ : ℤ := if w / 2 ^ 63 = 1 then -1 else 1 with hσ
  have hσ' : ((if w / 2 ^ 63 = 1 then -1 else 1 : ℝ)) = (σ : ℝ) := by
    rw [hσ]; split_ifs <;> simp
  have hσa : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  have close : ∀ M0 K0 : ℕ, ∀ E : ℤ, val b = (σ : ℝ) * (M0 : ℝ) * 2 ^ E →
      val (dkH b) = (σ : ℝ) * (K0 : ℝ) * 2 ^ (E + 27) → M0 < 2 ^ 53 →
      M0 ≤ 2 ^ 27 * K0 + 2 ^ 26 → 2 ^ 27 * K0 ≤ M0 + 2 ^ 26 → K0 ≤ 2 ^ 26 → -1074 ≤ E →
      E ≤ 0 → ∃ M K E : ℤ, val b = (M : ℝ) * 2 ^ E ∧ Fin64 (dkH b) ∧
        val (dkH b) = (K : ℝ) * 2 ^ (E + 27) ∧ |M| < 2 ^ 53 ∧ |M - 2 ^ 27 * K| ≤ 2 ^ 26 ∧
        |K| ≤ 2 ^ 26 ∧ -1074 ≤ E ∧ E ≤ 0 := by
    intro M0 K0 E v vh h1 h2 h3 h4 h5 h6
    refine ⟨σ * M0, σ * K0, E, by rw [v]; push_cast; ring, fh, by rw [vh]; push_cast; ring,
      ?_, ?_, ?_, h5, h6⟩
    · rw [abs_mul, hσa, one_mul, Nat.abs_cast]; omega
    · rw [show σ * (M0 : ℤ) - 2 ^ 27 * (σ * K0) = σ * (M0 - 2 ^ 27 * K0) by ring, abs_mul, hσa,
        one_mul, abs_le]
      constructor <;> omega
    · rw [abs_mul, hσa, one_mul, Nat.abs_cast]; omega
  rcases Nat.lt_or_ge m (2 ^ 52) with hs | hn
  · have v : val b = (σ : ℝ) * (m : ℝ) * 2 ^ (-1074 : ℤ) := by
      have h := val_of_word_sub b (by rw [← hwdef]; omega)
      rwa [← hwdef, hσ', show w % 2 ^ 52 = m by omega] at h
    have em : m' = (m + 2 ^ 26) / 2 ^ 27 * 2 ^ 27 := hm'
    have vh : val (dkH b) = (σ : ℝ) * (m' : ℝ) * 2 ^ (-1074 : ℤ) := by
      rcases Nat.lt_or_ge m' (2 ^ 52) with h | h
      · have h' := val_of_word_sub (dkH b) (by rw [ht]; omega)
        rwa [ht, q1, hσ', show (w / 2 ^ 63 * 2 ^ 63 + m') % 2 ^ 52 = m' by omega] at h'
      · have e52 : m' = 2 ^ 52 := by omega
        have h' := val_of_word (dkH b) fh (by rw [ht]; omega)
        rw [ht, q1, hσ', show (w / 2 ^ 63 * 2 ^ 63 + m') % 2 ^ 52 = 0 by omega,
          show (w / 2 ^ 63 * 2 ^ 63 + m') / 2 ^ 52 % 2048 = 1 by omega] at h'
        rw [h', e52]; push_cast; ring
    refine close m ((m + 2 ^ 26) / 2 ^ 27) (-1074) v ?_ (by omega) (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num)
    have c : (m' : ℝ) = (((m + 2 ^ 26) / 2 ^ 27 : ℕ) : ℝ) * 2 ^ 27 := by
      rw [em, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [vh, c, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_ofNat]; ring
  · set M0 : ℕ := 2 ^ 52 + m % 2 ^ 52 with hM0
    set K0 : ℕ := (M0 + 2 ^ 26) / 2 ^ 27 with hK0
    set e : ℕ := m / 2 ^ 52 with he
    have he1 : 1 ≤ e := by omega
    have he2 : e ≤ 1033 := by omega
    have v : val b = (σ : ℝ) * (M0 : ℝ) * 2 ^ ((e : ℤ) - 1075) := by
      have h := val_of_word b fb (by rw [← hwdef]; omega)
      rwa [← hwdef, hσ', show w % 2 ^ 52 = m % 2 ^ 52 by omega,
        show w / 2 ^ 52 % 2048 = e by omega] at h
    have vh : val (dkH b) = (σ : ℝ) * ((2 ^ 52 + m' % 2 ^ 52 : ℕ) : ℝ) *
        2 ^ (((m' / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
      have h := val_of_word (dkH b) fh (by rw [ht]; omega)
      rwa [ht, q1, hσ', show (w / 2 ^ 63 * 2 ^ 63 + m') % 2 ^ 52 = m' % 2 ^ 52 by omega,
        show (w / 2 ^ 63 * 2 ^ 63 + m') / 2 ^ 52 % 2048 = m' / 2 ^ 52 by omega] at h
    refine close M0 K0 ((e : ℤ) - 1075) v ?_ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    rcases (show (m' / 2 ^ 52 = e ∧ 2 ^ 52 + m' % 2 ^ 52 = K0 * 2 ^ 27) ∨
        (m' / 2 ^ 52 = e + 1 ∧ m' % 2 ^ 52 = 0 ∧ K0 = 2 ^ 26) by omega)
      with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
    · rw [vh, e1, e2, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, zpow_ofNat]
      ring
    · rw [vh, e1, e2, e3, show (((e + 1 : ℕ)) : ℤ) - 1075 = (e : ℤ) - 1075 + 1 by
        push_cast; ring, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0),
        zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0) _ 27, zpow_one, zpow_ofNat, Nat.add_zero,
        Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      ring

set_option maxRecDepth 8000 in
/-- The high half of a small integer is the integer. -/
private theorem dkH_int {a : Binary64} (fa : Fin64 a) {n : ℤ} (ha : val a = n) (hn0 : n ≠ 0)
    (hn : |n| ≤ 2 ^ 13) : Fin64 (dkH a) ∧ val (dkH a) = n := by
  have h1 : (1 : ℝ) ≤ |val a| := by
    rw [ha, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
  have h13 : |val a| ≤ 2 ^ 13 := by rw [ha, ← Int.cast_abs]; exact_mod_cast hn
  obtain ⟨M, K, E, hv, fh, vh, hM, -, hMK, -, -, -⟩ := dkH_valS fa
    (le_trans (by norm_num) h1) (le_trans h13 (by norm_num))
  have hE : E ≤ -39 := by
    by_contra h
    have h2 : (2 : ℝ) ^ (-38 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ 52 ≤ |(M : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hM
    have h4 := mul_le_mul h3 h2 (by positivity) (abs_nonneg _)
    rw [hv, abs_mul, abs_of_pos (two_zpow_pos E)] at h13
    have h5 : (2 : ℝ) ^ 13 < 2 ^ 52 * 2 ^ (-38 : ℤ) := by norm_num
    linarith only [h4, h5, h13]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, E = -((k : ℤ) + 27) := ⟨(-E - 27).toNat, by omega⟩
  have hMn : M = 2 ^ 27 * (n * 2 ^ k) := by
    have e : (M : ℝ) = ((2 ^ 27 * (n * 2 ^ k) : ℤ) : ℝ) := by
      have h := hv
      rw [ha, hk, zpow_neg] at h
      have p : (2 : ℝ) ^ ((k : ℤ) + 27) = 2 ^ k * 2 ^ 27 := by
        rw [show (k : ℤ) + 27 = ((k + 27 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_add]
      rw [p] at h
      push_cast
      rw [h]; field_simp; norm_num
    exact_mod_cast e
  have hK : K = n * 2 ^ k := by
    rw [hMn] at hMK
    generalize n * 2 ^ k = z at hMK ⊢
    rw [abs_le] at hMK; omega
  refine ⟨fh, ?_⟩
  rw [vh, hK, hk, show -((k : ℤ) + 27) + 27 = -(k : ℤ) by ring, zpow_neg, zpow_natCast]
  push_cast
  field_simp

set_option maxRecDepth 8000 in
/-- **Dekker's product by a small integer** is exact. -/
theorem dkP_int {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {n : ℤ} (ha : val a = n)
    (hn0 : n ≠ 0) (hn : |n| ≤ 2 ^ 13) (hb : |val b| < 2 ^ (11 : ℤ)) :
    Fin64 (a * b) ∧ Fin64 (dkP a b (a * b)) ∧
      val (dkP a b (a * b)) = val a * val b - val (a * b) := by
  obtain ⟨M, K, E, hv, fhb, vhb, hM, hL, hK, hE1, hE2⟩ := dkH_rep fb hb
  obtain ⟨fha, vha⟩ := dkH_int fa ha hn0 hn
  set L : ℤ := M - 2 ^ 27 * K with hLd
  have hML : M = 2 ^ 27 * K + L := by rw [hLd]; ring
  have hab : val a * val b = ((n * M : ℤ) : ℝ) * 2 ^ E := by
    rw [ha, hv]; push_cast; ring
  have hnM : |n * M| ≤ 2 ^ 66 := by
    rw [abs_mul]; exact (mul_le_mul hn hM.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hnK : |n * K| ≤ 2 ^ 39 := by
    rw [abs_mul]; exact (mul_le_mul hn hK (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hnL : |n * L| ≤ 2 ^ 39 := by
    rw [abs_mul]; exact (mul_le_mul hn hL (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hE0 : (0 : ℝ) < 2 ^ E := two_zpow_pos E
  have hab1 : |val a * val b| ≤ 2 ^ 66 := by
    rw [hab, abs_mul, abs_of_pos hE0]
    have h1 : |((n * M : ℤ) : ℝ)| ≤ 2 ^ 66 := by rw [← Int.cast_abs]; exact_mod_cast hnM
    have h2 : (2 : ℝ) ^ E ≤ 1 := by
      exact zpow_le_one_of_nonpos₀ (by norm_num) hE2
    exact (mul_le_mul h1 h2 hE0.le (by norm_num)).trans (by norm_num)
  have fp : Fin64 (a * b) := mul_fin fa fb (hab1.trans (by norm_num))
  have vp : val (a * b) = Model.roundAt fmt (val a * val b) := mul_val fp
  obtain ⟨P, hP⟩ : ∃ P : ℤ, val (a * b) = (P : ℝ) * 2 ^ E := by
    rcases lt_or_ge |n * M| (2 ^ 53) with h | h
    · exact ⟨n * M, by rw [vp, hab]; exact roundAt_of_onGrid (onGrid_of_int _ _ h hE1)⟩
    · have g : OnGrid ((2 : ℝ) ^ (E + 52)) := by
        simpa using onGrid_of_int 1 (E + 52) (by norm_num) (by omega)
      have hm : (2 : ℝ) ^ (E + 52) ≤ |val a * val b| := by
        rw [hab, abs_mul, abs_of_pos hE0, zpow_add₀ two_ne_zero, mul_comm ((2 : ℝ) ^ E)]
        refine mul_le_mul_of_nonneg_right ?_ hE0.le
        rw [← Int.cast_abs, show (2 : ℝ) ^ (52 : ℤ) = ((2 ^ 52 : ℤ) : ℝ) by norm_num]
        exact_mod_cast le_trans (by norm_num) h
      have hlow : (2 : ℝ) ^ (E + 52) ≤ |val (a * b)| := by
        rcases le_total 0 (val a * val b) with s | s
        · rw [abs_of_nonneg s] at hm
          have := Model.roundAt_mono fmt hm
          rw [roundAt_of_onGrid g, ← vp] at this
          exact this.trans (le_abs_self _)
        · rw [abs_of_nonpos s] at hm
          have hm' : val a * val b ≤ -(2 : ℝ) ^ (E + 52) := by linarith only [hm]
          have := Model.roundAt_mono fmt hm'
          rw [roundAt_of_onGrid (onGrid_neg g), ← vp] at this
          exact (by linarith only [this] : (2 : ℝ) ^ (E + 52) ≤ -val (a * b)).trans
            (neg_le_abs _)
      obtain ⟨P, hP⟩ := exists_int_of_le (onGrid_val fp) _ hlow
      rw [show E + 52 - 52 = E by ring] at hP
      exact ⟨P, hP⟩
  set d : ℤ := n * M - P with hd
  have hdb : |d| ≤ 2 ^ 14 := by
    have r := roundAt_err (val a * val b)
    rw [← vp, hP, hab, show u = 1 / 2 ^ 53 by unfold u; norm_num] at r
    have e : (P : ℝ) * 2 ^ E - ((n * M : ℤ) : ℝ) * 2 ^ E = -((d : ℝ) * 2 ^ E) := by
      rw [hd]; push_cast; ring
    rw [e, abs_neg, abs_mul, abs_mul, abs_of_pos hE0] at r
    have hη : η ≤ 2 ^ E := by
      show (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ E
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h1 : |((n * M : ℤ) : ℝ)| ≤ 2 ^ 66 := by rw [← Int.cast_abs]; exact_mod_cast hnM
    have h2 := mul_le_mul_of_nonneg_right h1 hE0.le
    have h3 : |(d : ℝ)| * 2 ^ E ≤ (2 ^ 13 + 1) * 2 ^ E := by
      generalize |((n * M : ℤ) : ℝ)| * 2 ^ E = A at r h2
      generalize |(d : ℝ)| * 2 ^ E = B at r ⊢
      refine r.trans ((add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) hη).trans
        (le_of_eq ?_))
      ring
    have h4 := le_of_mul_le_mul_right h3 hE0
    rw [← Int.cast_abs] at h4
    have : |d| ≤ 2 ^ 13 + 1 := by exact_mod_cast h4
    omega
  obtain ⟨fla, vla⟩ := sub_int fa fha 0 0 (by rw [ha, vha]; simp) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨flb, vlb⟩ := sub_int fb fhb L E (by
      rw [hv, vhb, hML, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_ofNat]; push_cast; ring)
    (hL.trans (by norm_num)) hE1 (by omega)
  obtain ⟨f1, v1⟩ := mul_int fha fhb (n * K) (E + 27) (by
      rw [vha, vhb]; push_cast; ring)
    (hnK.trans (by norm_num)) (by omega) (by omega)
  have e1 : 2 ^ 27 * (n * K) - P = d - n * L := by rw [hd, hML]; ring
  obtain ⟨f2, v2⟩ := sub_int f1 fp (d - n * L) E (by
      rw [v1, hP, ← e1, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_ofNat]; push_cast; ring)
    (by
      refine (abs_sub _ _).trans ?_
      exact (add_le_add hdb hnL).trans (by norm_num)) hE1 (by omega)
  obtain ⟨f3, v3⟩ := mul_int fha flb (n * L) E (by rw [vha, vlb]; push_cast; ring)
    (hnL.trans (by norm_num)) hE1 (by omega)
  obtain ⟨f4, v4⟩ := mul_int fla fhb 0 0 (by rw [vla]; simp) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f5, v5⟩ := add_int f3 f4 (n * L) E (by rw [v3, v4]; simp)
    (hnL.trans (by norm_num)) hE1 (by omega)
  obtain ⟨f6, v6⟩ := add_int f2 f5 d E (by rw [v2, v5]; push_cast; ring)
    (hdb.trans (by norm_num)) hE1 (by omega)
  obtain ⟨f7, v7⟩ := mul_int fla flb 0 0 (by rw [vla]; simp) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f8, v8⟩ := add_int f6 f7 d E (by rw [v6, v7]; simp)
    (hdb.trans (by norm_num)) hE1 (by omega)
  refine ⟨fp, f8, ?_⟩
  unfold dkP
  rw [v8, hab, hP, hd]
  push_cast; ring

end Mathri.Compoundn
