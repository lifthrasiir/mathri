/-
The exact square without FMA (Dekker): `a² - RN(a²)` from a split of `a` into two halves whose
products are exact.

    ah = the word of `a` rounded to its top 26 bits, ((w + 2^26) >> 27) << 27
    al = a - ah                                       exactly, at most 2^26 ulps
    e  = ((ah·ah - a·a) + (ah + ah)·al) + al·al       = a² - RN(a²), exactly (`dk_spec`)

for `2^-484 ≤ a ≤ 2^500`.

For `a = M·2^E` (`2^52 ≤ M < 2^53`), `ah = K·2^(E+27)` with `K ≤ 2^26` and `al = L·2^E` with
`|L| ≤ 2^26`; every product and sum is an integer of at most 53 bits times a power of two.
-/
module

import Mathri.F64.Scale
public import Mathri.F64.Bits

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The word of `a` rounded to its top 26 bits, to nearest. -/
def dkW (a : Binary64) : BitVec 64 :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) + 0x4000000#64) >>> 27) <<< 27

/-- The high half of `a`. -/
def dkH (a : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (dkW a).toNat

/-- `a² - RN(a²)`, without FMA. -/
def dkE (a : Binary64) : Binary64 :=
  ((dkH a * dkH a - a * a) + (dkH a + dkH a) * (a - dkH a)) + (a - dkH a) * (a - dkH a)

private theorem dkW_toNat {w : ℕ} (hw : w < 2 ^ 63) :
    (((BitVec.ofNat 64 w + 0x4000000#64) >>> 27) <<< 27).toNat = (w + 2 ^ 26) / 2 ^ 27 * 2 ^ 27 := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (0x4000000#64).toNat = 2 ^ 26 from rfl]
  omega

theorem z1 (E c : ℤ) : (2 : ℝ) ^ (E + c) = 2 ^ E * 2 ^ c := zpow_add₀ two_ne_zero _ _

private theorem z2 (E c : ℤ) : (2 : ℝ) ^ (2 * E + c) = 2 ^ E * 2 ^ E * 2 ^ c := by
  rw [zpow_add₀ two_ne_zero, two_mul, zpow_add₀ two_ne_zero]

set_option maxRecDepth 8000 in
/-- The word of a value `2^-484 ≤ a ≤ 2^500` and of its high half. -/
private theorem dkH_val {a : Binary64} (fa : Fin64 a) (ha0 : (2 : ℝ) ^ (-484 : ℤ) ≤ val a)
    (ha1 : val a ≤ 2 ^ (500 : ℤ)) :
    ∃ M K : ℕ, ∃ E : ℤ, val a = (M : ℝ) * 2 ^ E ∧ Fin64 (dkH a) ∧
      val (dkH a) = (K : ℝ) * 2 ^ (E + 27) ∧ 2 ^ 52 ≤ M ∧ M < 2 ^ 53 ∧
      K = (M + 2 ^ 26) / 2 ^ 27 ∧ -536 ≤ E ∧ E ≤ 448 := by
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a := (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans ha0
  obtain ⟨hs, h52, hv⟩ := pos_word fa hn
  set w := ExecFloat.Binary.toNatBits a with hwdef
  obtain ⟨b1, b2⟩ := wordAbs_bounds w
  rw [← hv] at b1 b2
  have hf1 : 539 ≤ w / 2 ^ 52 := by
    have := ha0.trans_lt b2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have hf2 : w / 2 ^ 52 ≤ 1523 := by
    have := b1.trans ha1
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  set w' := (w + 2 ^ 26) / 2 ^ 27 * 2 ^ 27 with hw'
  have hW : (dkW a).toNat = w' := dkW_toNat hs
  have hw'1 : w' < 2 ^ 64 := by omega
  have ht : ExecFloat.Binary.toNatBits (dkH a) = w' := by
    unfold dkH; rw [hW]
    exact ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) w'
      (by rw [show fmt.bitWidth = 64 by decide]; exact hw'1)
  have fh : Fin64 (dkH a) := by unfold Fin64; rw [fin_iff_word64, ht]; omega
  have vh := val_word fh (by rw [ht]; omega)
  rw [ht, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)] at vh
  refine ⟨2 ^ 52 + w % 2 ^ 52, (2 ^ 52 + w % 2 ^ 52 + 2 ^ 26) / 2 ^ 27, ((w / 2 ^ 52 : ℕ) : ℤ) - 1075,
    by rw [hv]; rfl, fh, ?_, by omega, by omega, rfl, by omega, by omega⟩
  rw [vh]
  unfold wordAbs
  rcases (show (w' / 2 ^ 52 = w / 2 ^ 52 ∧
        2 ^ 52 + w' % 2 ^ 52 = (2 ^ 52 + w % 2 ^ 52 + 2 ^ 26) / 2 ^ 27 * 2 ^ 27) ∨
      (w' / 2 ^ 52 = w / 2 ^ 52 + 1 ∧ w' % 2 ^ 52 = 0 ∧
        (2 ^ 52 + w % 2 ^ 52 + 2 ^ 26) / 2 ^ 27 = 2 ^ 26) by omega) with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
  · rw [e1, e2, z1]; push_cast; simp only [zpow_ofNat]; ring
  · rw [e1, e2, e3, show (((w / 2 ^ 52 + 1 : ℕ)) : ℤ) - 1075 = ((w / 2 ^ 52 : ℕ) : ℤ) - 1075 + 1 by
      push_cast; ring, z1, z1]
    push_cast; simp only [zpow_one]; ring

/-- An integer of at most 53 bits times `2^k`, `-1074 ≤ k ≤ 970`: finite and its own rounding. -/
private theorem int_ok {v : ℝ} (n k : ℤ) (hv : v = n * 2 ^ k) (hn : |n| ≤ 2 ^ 53) (hk1 : -1074 ≤ k)
    (hk2 : k ≤ 970) : |v| ≤ 2 ^ (1023 : ℤ) ∧ Model.roundAt fmt v = v := by
  subst hv
  refine ⟨?_, roundAt_of_onGrid (onGrid_of_int_le n k hn hk1)⟩
  have hn' : |(n : ℝ)| ≤ 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hn
  rw [abs_mul, abs_of_pos (two_zpow_pos k)]
  calc |(n : ℝ)| * 2 ^ k ≤ 2 ^ 53 * 2 ^ k := mul_le_mul_of_nonneg_right hn' (two_zpow_pos k).le
    _ = 2 ^ (k + 53) := by rw [z1]; simp only [zpow_ofNat]; ring
    _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem sub_int {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (n k : ℤ)
    (hv : val x - val y = n * 2 ^ k) (hn : |n| ≤ 2 ^ 53) (hk1 : -1074 ≤ k) (hk2 : k ≤ 970) :
    Fin64 (x - y) ∧ val (x - y) = n * 2 ^ k := by
  obtain ⟨b, r⟩ := int_ok n k hv hn hk1 hk2
  have f := sub_fin fx fy b
  exact ⟨f, by rw [sub_val f, r, hv]⟩

theorem add_int {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (n k : ℤ)
    (hv : val x + val y = n * 2 ^ k) (hn : |n| ≤ 2 ^ 53) (hk1 : -1074 ≤ k) (hk2 : k ≤ 970) :
    Fin64 (x + y) ∧ val (x + y) = n * 2 ^ k := by
  obtain ⟨b, r⟩ := int_ok n k hv hn hk1 hk2
  have f := add_fin fx fy b
  exact ⟨f, by rw [add_val f, r, hv]⟩

theorem mul_int {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (n k : ℤ)
    (hv : val x * val y = n * 2 ^ k) (hn : |n| ≤ 2 ^ 53) (hk1 : -1074 ≤ k) (hk2 : k ≤ 970) :
    Fin64 (x * y) ∧ val (x * y) = n * 2 ^ k := by
  obtain ⟨b, r⟩ := int_ok n k hv hn hk1 hk2
  have f := mul_fin fx fy b
  exact ⟨f, by rw [mul_val f, r, hv]⟩

/-- `|a² - RN(a²)| ≤ 2^53·2^(2E)` for `a = M·2^E`, `M < 2^53`, `2E ≥ -1072`, as an integer. -/
private theorem sq_err_int {M P : ℤ} {E : ℤ} {p : ℝ} (hM0 : 0 ≤ M) (hM : M < 2 ^ 53) (hE : -536 ≤ E)
    (hp : p = Model.roundAt fmt ((M : ℝ) * 2 ^ E * ((M : ℝ) * 2 ^ E)))
    (hP : p = P * 2 ^ (2 * E + 52)) : |M * M - P * 2 ^ 52| ≤ 2 ^ 53 := by
  have r := round_err ((M : ℝ) * 2 ^ E * ((M : ℝ) * 2 ^ E))
  rw [← hp, hP, show u = 1 / 2 ^ 53 by norm_num [u], show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl] at r
  set T := (2 : ℝ) ^ E * 2 ^ E with hT
  have hT0 : 0 < T := mul_pos (two_zpow_pos E) (two_zpow_pos E)
  have hη : (2 : ℝ) ^ (-1075 : ℤ) ≤ T / 2 ^ 3 := by
    rw [hT, ← zpow_add₀ two_ne_zero, show (2 : ℝ) ^ 3 = 2 ^ (3 : ℤ) by norm_num,
      ← zpow_sub₀ two_ne_zero]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have e1 : (P : ℝ) * 2 ^ (2 * E + 52) - (M : ℝ) * 2 ^ E * ((M : ℝ) * 2 ^ E) =
      -(((M * M - P * 2 ^ 52 : ℤ) : ℝ) * T) := by
    rw [z2, hT]; push_cast; simp only [zpow_ofNat]; ring
  have e2 : |(M : ℝ) * 2 ^ E * ((M : ℝ) * 2 ^ E)| = ((M * M : ℤ) : ℝ) * T := by
    rw [abs_of_nonneg (by positivity), hT]; push_cast; ring
  rw [e1, abs_neg, abs_mul, abs_of_pos hT0, e2] at r
  have hMM : M * M ≤ 2 ^ 106 - 2 ^ 54 + 1 := by nlinarith only [hM, hM0]
  have hMM' : ((M * M : ℤ) : ℝ) ≤ 2 ^ 106 - 2 ^ 54 + 1 := by exact_mod_cast hMM
  have h1 : ((M * M : ℤ) : ℝ) * T ≤ (2 ^ 106 - 2 ^ 54 + 1) * T :=
    mul_le_mul_of_nonneg_right hMM' hT0.le
  have h2 : |((M * M - P * 2 ^ 52 : ℤ) : ℝ)| * T < (2 ^ 53 + 1) * T := by
    generalize ((M * M : ℤ) : ℝ) * T = A at r h1
    generalize |((M * M - P * 2 ^ 52 : ℤ) : ℝ)| * T = B at r ⊢
    linarith only [r, h1, hη, hT0]
  have h3 := lt_of_mul_lt_mul_right h2 hT0.le
  rw [← Int.cast_abs] at h3
  have : |M * M - P * 2 ^ 52| < 2 ^ 53 + 1 := by exact_mod_cast h3
  omega

set_option maxRecDepth 8000 in
/-- **Dekker's square**: `dkE a = a² - RN(a²)`, exactly, for `2^-484 ≤ a ≤ 2^500`. -/
theorem dk_spec {a : Binary64} (fa : Fin64 a) (ha0 : (2 : ℝ) ^ (-484 : ℤ) ≤ val a)
    (ha1 : val a ≤ 2 ^ (500 : ℤ)) :
    Fin64 (a * a) ∧ Fin64 (dkE a) ∧ val (a * a) = Model.roundAt fmt (val a ^ 2) ∧
      val (dkE a) = val a ^ 2 - val (a * a) := by
  obtain ⟨M, K, E, hva, fh, vh, hM1, hM2, hK, hE1, hE2⟩ := dkH_val fa ha0 ha1
  -- the integers
  have hK1 : K ≤ 2 ^ 26 := by omega
  set L : ℤ := (M : ℤ) - 2 ^ 27 * K with hLdef
  have hL : |L| ≤ 2 ^ 26 := by rw [abs_le]; constructor <;> omega
  have hK1' : (K : ℤ) ≤ 2 ^ 26 := by exact_mod_cast hK1
  have hKL : |(K : ℤ) * L| ≤ 2 ^ 52 := by
    rw [abs_mul, Nat.abs_cast]
    calc (K : ℤ) * |L| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hK1' hL (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hLL : |L * L| ≤ 2 ^ 52 := by
    rw [abs_mul]
    calc |L| * |L| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hL hL (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hKK : |(K : ℤ) * K| ≤ 2 ^ 52 := by
    rw [abs_mul, Nat.abs_cast]
    calc (K : ℤ) * K ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hK1' hK1' (by positivity) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  -- `a·a = P·2^(2E+52)`
  have hsq : val a ^ 2 ≤ 2 ^ (1000 : ℤ) := by
    rw [show (1000 : ℤ) = 500 + 500 by norm_num, zpow_add₀ two_ne_zero, sq]
    exact mul_le_mul ha1 ha1 ((two_zpow_pos _).le.trans ha0) (two_zpow_pos _).le
  have fp : Fin64 (a * a) := mul_fin fa fa (by
    rw [← sq, abs_of_nonneg (sq_nonneg _)]
    exact hsq.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have vp : val (a * a) = Model.roundAt fmt (val a * val a) := mul_val fp
  have hlow : (2 : ℝ) ^ (2 * E + 104) ≤ |val (a * a)| := by
    have g : OnGrid ((2 : ℝ) ^ (2 * E + 104)) := by
      simpa using onGrid_of_int 1 (2 * E + 104) (by norm_num) (by omega)
    have hm : (2 : ℝ) ^ (2 * E + 104) ≤ val a * val a := by
      rw [hva, z2]
      have : (2 : ℝ) ^ 52 ≤ M := by exact_mod_cast hM1
      have h0 := two_zpow_pos E
      simp only [zpow_ofNat]
      have := mul_le_mul this this (by norm_num) (by positivity)
      nlinarith only [this, mul_pos h0 h0]
    have := Model.roundAt_mono fmt hm
    rw [roundAt_of_onGrid g, ← vp] at this
    exact this.trans (le_abs_self _)
  obtain ⟨P, hP⟩ := exists_int_of_le (onGrid_val fp) _ hlow
  rw [show 2 * E + 104 - 52 = 2 * E + 52 by ring] at hP
  set d : ℤ := (M : ℤ) * M - P * 2 ^ 52 with hd
  have hdb : |d| ≤ 2 ^ 53 := sq_err_int (by positivity) (by exact_mod_cast hM2) hE1
    (by rw [vp, hva, Int.cast_natCast]) hP
  have hM : (M : ℤ) = 2 ^ 27 * K + L := by rw [hLdef]; ring
  -- `al = L·2^E`
  obtain ⟨fl, vl⟩ := sub_int fa fh L E (by
      rw [hva, vh, hLdef, z1]; push_cast; simp only [zpow_ofNat]; ring)
    (hL.trans (by norm_num)) (by omega) (by omega)
  -- `ah·ah = K²·2^(2E+54)`
  obtain ⟨f1, v1⟩ := mul_int fh fh ((K : ℤ) * K) (2 * E + 54) (by
      rw [vh, z1, z2]; push_cast; simp only [zpow_ofNat]; ring)
    (hKK.trans (by norm_num)) (by omega) (by omega)
  -- `q1 = ah·ah - a·a`
  obtain ⟨f2, v2⟩ := sub_int f1 fp (4 * K * K - P) (2 * E + 52) (by
      rw [v1, hP, z2, z2]; push_cast; simp only [zpow_ofNat]; ring) (by
      have e : 2 ^ 52 * (4 * (K : ℤ) * K - P) = d - 2 ^ 28 * (K * L) - L * L := by
        rw [hd, hM]; ring
      generalize (K : ℤ) * L = x at e hKL
      generalize L * L = y at e hLL
      generalize 4 * (K : ℤ) * K - P = n at e ⊢
      rw [abs_le] at hKL hLL hdb ⊢; omega)
    (by omega) (by omega)
  -- `ah + ah`, `(ah + ah)·al`
  obtain ⟨f3, v3⟩ := add_int fh fh (2 * K) (E + 27) (by rw [vh]; push_cast; ring)
    (by rw [abs_of_nonneg (by positivity)]; omega) (by omega) (by omega)
  obtain ⟨f4, v4⟩ := mul_int f3 fl (2 * K * L) (2 * E + 27) (by
      rw [v3, vl, z1, z2]; push_cast; simp only [zpow_ofNat]; ring) (by
      rw [mul_assoc, abs_mul, abs_two]; linarith only [hKL]) (by omega) (by omega)
  -- `q2 = q1 + (ah + ah)·al`
  obtain ⟨f5, v5⟩ := add_int f2 f4 (2 ^ 25 * (4 * K * K - P) + 2 * K * L) (2 * E + 27) (by
      rw [v2, v4, z2, z2]; push_cast; simp only [zpow_ofNat]; ring) (by
      have e : 2 ^ 27 * (2 ^ 25 * (4 * (K : ℤ) * K - P) + 2 * K * L) = d - L * L := by
        rw [hd, hM]; ring
      generalize L * L = y at e hLL
      generalize 2 ^ 25 * (4 * (K : ℤ) * K - P) + 2 * K * L = n at e ⊢
      rw [abs_le] at hLL hdb ⊢; omega)
    (by omega) (by omega)
  -- `al·al`, and the sum
  obtain ⟨f6, v6⟩ := mul_int fl fl (L * L) (2 * E) (by
      rw [vl, show 2 * E = 2 * E + 0 by ring, z2]; push_cast; ring)
    (hLL.trans (by norm_num)) (by omega) (by omega)
  have e : (2 : ℤ) ^ 27 * (2 ^ 25 * (4 * (K : ℤ) * K - P) + 2 * K * L) + L * L = d := by
    rw [hd, hM]; ring
  obtain ⟨f7, v7⟩ := add_int f5 f6 d (2 * E) (by
      rw [v5, v6, ← e, z2, show 2 * E = 2 * E + 0 by ring, z2]; push_cast
      simp only [zpow_ofNat]; ring) hdb (by omega) (by omega)
  refine ⟨fp, f7, by rw [vp, sq], ?_⟩
  unfold dkE
  rw [v7, hd, hP, hva, z2, show 2 * E = 2 * E + 0 by ring, z2]
  push_cast; simp only [zpow_ofNat]; ring

end Mathri.F64
