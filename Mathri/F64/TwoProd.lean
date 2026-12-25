/-
Dekker's product without FMA: `ab - RN(ab)` from the halves of `a` and `b` (`Mathri.F64.dkH`),
whose products are exact:

    ah, bh = the words of `a`, `b` rounded to their top 26 bits
    al = a - ah,  bl = b - bh                         exactly
    e  = ((ah·bh - p) + (ah·bl + al·bh)) + al·bl      for p = RN(ab)

`e = ab - RN(ab)` exactly for `2^-484 ≤ |a|, |b| ≤ 2^500` and `|ab| ≤ 2^1000` (`dkP_spec`); with a
zero factor `e = 0` (`dkP_zero`); for small factors, `|ab| < 2^-400`, `e` is near `ab - RN(ab)`
(`dkP_small`). `dkP_near` gathers them for factors up to `2^64`. With another `c` near `ab` in the
place of `p` the program gives `RN(ab - c)` (`dkP_resid`). `dkPIR` is the program.
-/
module

public import Mathri.F64.Dekker
import Mathri.F64.Sign
public import Mathri.IR
import Mathri.F64.EFT
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- The word of a value `2^-484 ≤ |a| ≤ 2^500` and of its high half, with signs. -/
private theorem dkH_valS {a : Binary64} (fa : Fin64 a) (ha0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|)
    (ha1 : |val a| ≤ 2 ^ (500 : ℤ)) :
    ∃ M K E : ℤ, val a = (M : ℝ) * 2 ^ E ∧ Fin64 (dkH a) ∧
      val (dkH a) = (K : ℝ) * 2 ^ (E + 27) ∧ 2 ^ 52 ≤ |M| ∧ |M| < 2 ^ 53 ∧
      |M - 2 ^ 27 * K| ≤ 2 ^ 26 ∧ |K| ≤ 2 ^ 26 ∧ -536 ≤ E ∧ E ≤ 448 := by
  set w := ExecFloat.Binary.toNatBits a with hwdef
  have hw64 : w < 2 ^ 64 := toNatBits_lt64 a
  have h52 : 2 ^ 52 ≤ w % 2 ^ 63 := by
    by_contra h
    have := abs_val_lt_of_word (x := a) (by omega)
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-484 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this, ha0, h2]
  have hv := val_word fa h52
  rw [← hwdef] at hv
  set m := w % 2 ^ 63 with hm
  have habs : |val a| = wordAbs m := by
    rw [hv, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp
  obtain ⟨b1, b2⟩ := wordAbs_bounds m
  rw [← habs] at b1 b2
  have hf1 : 539 ≤ m / 2 ^ 52 := by
    have := ha0.trans_lt b2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have hf2 : m / 2 ^ 52 ≤ 1523 := by
    have := b1.trans ha1
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  set m' := (m + 2 ^ 26) / 2 ^ 27 * 2 ^ 27 with hm'
  set s : ℕ := if w < 2 ^ 63 then 0 else 2 ^ 63 with hs
  have hws : w = s + m := by rw [hs, hm]; split_ifs <;> omega
  have hW : (dkW a).toNat = s + m' := by
    unfold dkW
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (0x4000000#64).toNat = 2 ^ 26 from rfl,
      ← hwdef, hws, hm', hs]
    split_ifs <;> omega
  have ht : ExecFloat.Binary.toNatBits (dkH a) = s + m' := by
    unfold dkH; rw [hW]
    exact ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) _
      (by rw [show fmt.bitWidth = 64 by decide, hs]; split_ifs <;> omega)
  have fh : Fin64 (dkH a) := by
    unfold Fin64; rw [fin_iff_word64, ht, hs]; split_ifs <;> omega
  have vh := val_word fh (by rw [ht, hs]; split_ifs <;> omega)
  rw [ht, show (s + m') % 2 ^ 63 = m' by rw [hs]; split_ifs <;> omega] at vh
  have hsgn : (s + m' < 2 ^ 63) ↔ (w < 2 ^ 63) := by rw [hs]; split_ifs <;> omega
  set σ : ℤ := if w < 2 ^ 63 then 1 else -1 with hσ
  have hσ' : ((if w < 2 ^ 63 then 1 else -1 : ℝ)) = (σ : ℝ) := by rw [hσ]; split_ifs <;> simp
  have hσ'' : ((if s + m' < 2 ^ 63 then 1 else -1 : ℝ)) = (σ : ℝ) := by
    rw [← hσ']; exact if_congr hsgn rfl rfl
  rw [hσ'] at hv
  rw [hσ''] at vh
  have hσa : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  set M0 : ℕ := 2 ^ 52 + m % 2 ^ 52 with hM0
  set K0 : ℕ := (M0 + 2 ^ 26) / 2 ^ 27 with hK0
  refine ⟨σ * M0, σ * K0, ((m / 2 ^ 52 : ℕ) : ℤ) - 1075, ?_, fh, ?_, ?_, ?_, ?_, ?_, by omega,
    by omega⟩
  · rw [hv]; unfold wordAbs; rw [Int.cast_mul, Int.cast_natCast]; ring
  · rw [vh]
    unfold wordAbs
    rcases (show (m' / 2 ^ 52 = m / 2 ^ 52 ∧ 2 ^ 52 + m' % 2 ^ 52 = K0 * 2 ^ 27) ∨
        (m' / 2 ^ 52 = m / 2 ^ 52 + 1 ∧ m' % 2 ^ 52 = 0 ∧ K0 = 2 ^ 26) by omega)
      with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
    · rw [e1, e2, z1]; push_cast; simp only [zpow_ofNat]; ring
    · rw [e1, e2, e3, show (((m / 2 ^ 52 + 1 : ℕ)) : ℤ) - 1075 = ((m / 2 ^ 52 : ℕ) : ℤ) - 1075 + 1 by
        push_cast; ring, z1, z1]
      push_cast; simp only [zpow_one]; ring
  · rw [abs_mul, hσa, one_mul]; push_cast; rw [abs_of_nonneg (by positivity)]; omega
  · rw [abs_mul, hσa, one_mul]; push_cast; rw [abs_of_nonneg (by positivity)]; omega
  · rw [show σ * (M0 : ℤ) - 2 ^ 27 * (σ * K0) = σ * (M0 - 2 ^ 27 * K0) by ring, abs_mul, hσa,
      one_mul, abs_le]
    constructor <;> omega
  · rw [abs_mul, hσa, one_mul]; push_cast; rw [abs_of_nonneg (by positivity)]; omega

/-- Closes an equation between integers times powers of two. -/
macro "dkzc" : tactic => `(tactic| (simp only [zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; push_cast; ring_nf))

/-- `ab - RN(ab)` without FMA, for `p = RN(ab)`: Dekker's product, on the halves of `dkH`. -/
def dkP (a b p : Binary64) : Binary64 :=
  ((dkH a * dkH b - p) + (dkH a * (b - dkH b) + (a - dkH a) * dkH b)) +
    (a - dkH a) * (b - dkH b)

/-- `|N - RN(N·2^E)/2^E| ≤ 2^53` for `|N| < 2^106` and `E ≥ -1072`, with `RN(N·2^E) = P·2^(E+52)`. -/
private theorem dk_prod_err {N P E : ℤ} {p : ℝ} (hN : |N| < 2 ^ 106) (hE : -1072 ≤ E)
    (hp : p = Model.roundAt fmt ((N : ℝ) * 2 ^ E)) (hP : p = P * 2 ^ (E + 52)) :
    |N - P * 2 ^ 52| ≤ 2 ^ 53 := by
  have r := round_err ((N : ℝ) * 2 ^ E)
  rw [← hp, hP, show u = 1 / 2 ^ 53 by norm_num [u], show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl] at r
  set T := (2 : ℝ) ^ E with hT
  have hT0 : 0 < T := two_zpow_pos E
  have hη : (2 : ℝ) ^ (-1075 : ℤ) ≤ T / 2 ^ 3 := by
    rw [hT, show (2 : ℝ) ^ 3 = 2 ^ (3 : ℤ) by norm_num, ← zpow_sub₀ two_ne_zero]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have e1 : (P : ℝ) * 2 ^ (E + 52) - (N : ℝ) * T = -(((N - P * 2 ^ 52 : ℤ) : ℝ) * T) := by
    rw [z1, hT]; push_cast; simp only [zpow_ofNat]; ring
  have e2 : |(N : ℝ) * T| = |(N : ℝ)| * T := by rw [abs_mul, abs_of_pos hT0]
  rw [e1, abs_neg, abs_mul, abs_of_pos hT0, e2] at r
  have hN' : |(N : ℝ)| ≤ 2 ^ 106 - 1 := by
    rw [← Int.cast_abs]; exact_mod_cast (show |N| ≤ 2 ^ 106 - 1 by omega)
  have h1 : |(N : ℝ)| * T ≤ (2 ^ 106 - 1) * T := mul_le_mul_of_nonneg_right hN' hT0.le
  have h2 : |((N - P * 2 ^ 52 : ℤ) : ℝ)| * T < (2 ^ 53 + 1) * T := by
    generalize |(N : ℝ)| * T = A at r h1
    generalize |((N - P * 2 ^ 52 : ℤ) : ℝ)| * T = B at r ⊢
    linarith only [r, h1, hη, hT0]
  have h3 := lt_of_mul_lt_mul_right h2 hT0.le
  rw [← Int.cast_abs] at h3
  have : |N - P * 2 ^ 52| < 2 ^ 53 + 1 := by exact_mod_cast h3
  omega

set_option maxRecDepth 8000 in
/-- **Dekker's product**: `dkP a b RN(ab) = ab - RN(ab)`, exactly, for `2^-484 ≤ |a|, |b| ≤ 2^500`
with `|ab| ≤ 2^1000`. -/
theorem dkP_spec {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|) (ha1 : |val a| ≤ 2 ^ (500 : ℤ))
    (hb0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val b|) (hb1 : |val b| ≤ 2 ^ (500 : ℤ))
    (hab : |val a * val b| ≤ 2 ^ (1000 : ℤ)) :
    Fin64 (a * b) ∧ Fin64 (dkP a b (a * b)) ∧
      val (dkP a b (a * b)) = val a * val b - val (a * b) := by
  obtain ⟨Ma, Ka, Ea, hva, fha, vha, hMa1, hMa2, hLa, hKa, hEa1, hEa2⟩ := dkH_valS fa ha0 ha1
  obtain ⟨Mb, Kb, Eb, hvb, fhb, vhb, hMb1, hMb2, hLb, hKb, hEb1, hEb2⟩ := dkH_valS fb hb0 hb1
  set La : ℤ := Ma - 2 ^ 27 * Ka with hLad
  set Lb : ℤ := Mb - 2 ^ 27 * Kb with hLbd
  obtain ⟨E, hEd⟩ : ∃ E, E = Ea + Eb := ⟨_, rfl⟩
  have hab' : val a * val b = ((Ma * Mb : ℤ) : ℝ) * 2 ^ E := by
    rw [hva, hvb, hEd]; dkzc
  have hKK : |Ka * Kb| ≤ 2 ^ 52 := by
    rw [abs_mul]; calc |Ka| * |Kb| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hKa hKb (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hKL : |Ka * Lb| ≤ 2 ^ 52 := by
    rw [abs_mul]; calc |Ka| * |Lb| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hKa hLb (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hLK : |La * Kb| ≤ 2 ^ 52 := by
    rw [abs_mul]; calc |La| * |Kb| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hLa hKb (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hLL : |La * Lb| ≤ 2 ^ 52 := by
    rw [abs_mul]; calc |La| * |Lb| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hLa hLb (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hMM1 : 2 ^ 104 ≤ |Ma * Mb| := by
    rw [abs_mul]; calc (2 : ℤ) ^ 104 = 2 ^ 52 * 2 ^ 52 := by norm_num
      _ ≤ |Ma| * |Mb| := mul_le_mul hMa1 hMb1 (by norm_num) (abs_nonneg _)
  have hMM2 : |Ma * Mb| < 2 ^ 106 := by
    rw [abs_mul]
    calc |Ma| * |Mb| < 2 ^ 53 * 2 ^ 53 := mul_lt_mul'' hMa2 hMb2 (abs_nonneg _) (abs_nonneg _)
      _ = 2 ^ 106 := by norm_num
  -- `p = RN(ab) = P·2^(E+52)`
  have fp : Fin64 (a * b) := mul_fin fa fb (hab.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have vp : val (a * b) = Model.roundAt fmt (val a * val b) := mul_val fp
  have hlow : (2 : ℝ) ^ (E + 104) ≤ |val (a * b)| := by
    have g : OnGrid ((2 : ℝ) ^ (E + 104)) := by
      simpa using onGrid_of_int 1 (E + 104) (by norm_num) (by omega)
    have hm : (2 : ℝ) ^ (E + 104) ≤ |val a * val b| := by
      rw [hab', abs_mul, abs_of_pos (two_zpow_pos E), zpow_add₀ two_ne_zero, mul_comm ((2 : ℝ) ^ E)]
      apply mul_le_mul_of_nonneg_right _ (two_zpow_pos E).le
      rw [← Int.cast_abs, show (2 : ℝ) ^ (104 : ℤ) = ((2 ^ 104 : ℤ) : ℝ) by norm_num]
      exact_mod_cast hMM1
    rcases le_total 0 (val a * val b) with h | h
    · rw [abs_of_nonneg h] at hm
      have := Model.roundAt_mono fmt hm
      rw [roundAt_of_onGrid g, ← vp] at this
      exact this.trans (le_abs_self _)
    · rw [abs_of_nonpos h] at hm
      have hm' : val a * val b ≤ -(2 : ℝ) ^ (E + 104) := by linarith only [hm]
      have := Model.roundAt_mono fmt hm'
      rw [roundAt_of_onGrid (onGrid_neg g), ← vp] at this
      exact (by linarith only [this] : (2 : ℝ) ^ (E + 104) ≤ -val (a * b)).trans (neg_le_abs _)
  obtain ⟨P, hP⟩ := exists_int_of_le (onGrid_val fp) _ hlow
  rw [show E + 104 - 52 = E + 52 by ring] at hP
  set d : ℤ := Ma * Mb - P * 2 ^ 52 with hd
  have hdb : |d| ≤ 2 ^ 53 := dk_prod_err hMM2 (by omega) (by rw [vp, hab']) hP
  have hMa : Ma = 2 ^ 27 * Ka + La := by rw [hLad]; ring
  have hMb : Mb = 2 ^ 27 * Kb + Lb := by rw [hLbd]; ring
  -- `al = La·2^Ea`, `bl = Lb·2^Eb`
  obtain ⟨fla, vla⟩ := sub_int fa fha La Ea (by
      rw [hva, vha, hLad]; dkzc)
    (hLa.trans (by norm_num)) (by omega) (by omega)
  obtain ⟨flb, vlb⟩ := sub_int fb fhb Lb Eb (by
      rw [hvb, vhb, hLbd]; dkzc)
    (hLb.trans (by norm_num)) (by omega) (by omega)
  -- `ah·bh = Ka·Kb·2^(E+54)`
  obtain ⟨f1, v1⟩ := mul_int fha fhb (Ka * Kb) (E + 54) (by
      rw [vha, vhb, hEd]; dkzc)
    (hKK.trans (by norm_num)) (by omega) (by omega)
  -- `q1 = ah·bh - p`
  obtain ⟨f2, v2⟩ := sub_int f1 fp (4 * Ka * Kb - P) (E + 52) (by
      rw [v1, hP]; dkzc) (by
      have e : 2 ^ 52 * (4 * Ka * Kb - P) = d - 2 ^ 27 * (Ka * Lb) - 2 ^ 27 * (La * Kb) - La * Lb := by
        rw [hd, hMa, hMb]; ring
      generalize Ka * Lb = x at e hKL
      generalize La * Kb = x' at e hLK
      generalize La * Lb = y at e hLL
      generalize 4 * Ka * Kb - P = n at e ⊢
      rw [abs_le] at hKL hLK hLL hdb ⊢; omega)
    (by omega) (by omega)
  -- the cross products and their sum
  obtain ⟨f3, v3⟩ := mul_int fha flb (Ka * Lb) (E + 27) (by
      rw [vha, vlb, hEd]; dkzc)
    (hKL.trans (by norm_num)) (by omega) (by omega)
  obtain ⟨f4, v4⟩ := mul_int fla fhb (La * Kb) (E + 27) (by
      rw [vla, vhb, hEd]; dkzc)
    (hLK.trans (by norm_num)) (by omega) (by omega)
  obtain ⟨f5, v5⟩ := add_int f3 f4 (Ka * Lb + La * Kb) (E + 27) (by rw [v3, v4]; dkzc)
    (by rw [abs_le] at hKL hLK ⊢; constructor <;> omega) (by omega) (by omega)
  -- `q2 = q1 + (ah·bl + al·bh)`
  obtain ⟨f6, v6⟩ := add_int f2 f5 (2 ^ 25 * (4 * Ka * Kb - P) + (Ka * Lb + La * Kb)) (E + 27) (by
      rw [v2, v5]; dkzc) (by
      have e : 2 ^ 27 * (2 ^ 25 * (4 * Ka * Kb - P) + (Ka * Lb + La * Kb)) = d - La * Lb := by
        rw [hd, hMa, hMb]; ring
      generalize La * Lb = y at e hLL
      generalize 2 ^ 25 * (4 * Ka * Kb - P) + (Ka * Lb + La * Kb) = n at e ⊢
      rw [abs_le] at hLL hdb ⊢; omega)
    (by omega) (by omega)
  -- `al·bl`, and the sum
  obtain ⟨f7, v7⟩ := mul_int fla flb (La * Lb) E (by
      rw [vla, vlb, hEd]; dkzc)
    (hLL.trans (by norm_num)) (by omega) (by omega)
  have e : (2 : ℤ) ^ 27 * (2 ^ 25 * (4 * Ka * Kb - P) + (Ka * Lb + La * Kb)) + La * Lb = d := by
    rw [hd, hMa, hMb]; ring
  obtain ⟨f8, v8⟩ := add_int f6 f7 d E (by
      rw [v6, v7, ← e]; dkzc) hdb (by omega) (by omega)
  refine ⟨fp, f8, ?_⟩
  unfold dkP
  rw [v8, hd, hP, hab']
  dkzc

/-! ## The residual -/

/-- `c` near `v = M·2^E`, and the residual, in units. -/
private theorem resid_int {c : Binary64} {v : ℝ} {M E : ℤ} (fc : Fin64 c)
    (hab' : v = ((M : ℤ) : ℝ) * 2 ^ E) (hMM1 : 2 ^ 104 ≤ |M|) (hMM2 : |M| < 2 ^ 106)
    (hc : |v - val c| ≤ 1 / 2 ^ 49 * |v|) :
    ∃ P : ℤ, val c = (P : ℝ) * 2 ^ (E + 51) ∧ v - val c = ((M - P * 2 ^ 51 : ℤ) : ℝ) * 2 ^ E ∧
      |M - P * 2 ^ 51| ≤ 2 ^ 57 := by
  -- `c = P·2^(E+51)`
  have hMM1' : (2 : ℝ) ^ (E + 104) ≤ |v| := by
    rw [hab', abs_mul, abs_of_pos (two_zpow_pos E), zpow_add₀ two_ne_zero, mul_comm ((2 : ℝ) ^ E)]
    apply mul_le_mul_of_nonneg_right _ (two_zpow_pos E).le
    rw [← Int.cast_abs, show (2 : ℝ) ^ (104 : ℤ) = ((2 ^ 104 : ℤ) : ℝ) by norm_num]
    exact_mod_cast hMM1
  have hlow : (2 : ℝ) ^ (E + 103) ≤ |val c| := by
    have h1 := abs_sub_abs_le_abs_sub (v) (val c)
    have h2 : (2 : ℝ) ^ (E + 104) = 2 * 2 ^ (E + 103) := by
      rw [show E + 104 = E + 103 + 1 by ring, zpow_add_one₀ two_ne_zero]; ring
    rw [h2] at hMM1'
    linarith only [h1, hc, hMM1', two_zpow_pos (E + 103)]
  obtain ⟨P, hP⟩ := exists_int_of_le (onGrid_val fc) _ hlow
  rw [show E + 103 - 52 = E + 51 by ring] at hP
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = M - P * 2 ^ 51 := ⟨_, rfl⟩
  have hdv : v - val c = (d : ℝ) * 2 ^ E := by rw [hab', hP, hd]; dkzc
  have hdb : |d| ≤ 2 ^ 57 := by
    have h1 : |(d : ℝ)| * 2 ^ E ≤ 2 ^ 57 * 2 ^ E := by
      rw [hdv, abs_mul, abs_of_pos (two_zpow_pos E), hab', abs_mul, abs_of_pos (two_zpow_pos E)] at hc
      refine hc.trans ?_
      have h3 : |((M : ℤ) : ℝ)| ≤ 2 ^ 106 := by
        rw [← Int.cast_abs]; exact_mod_cast hMM2.le
      have h4 := mul_le_mul_of_nonneg_right h3 (two_zpow_pos E).le
      norm_num at h4 ⊢
      linarith only [h4]
    have h2 := le_of_mul_le_mul_right h1 (two_zpow_pos E)
    rw [← Int.cast_abs] at h2
    exact_mod_cast h2
  exact ⟨P, hP, hd ▸ hdv, hd ▸ hdb⟩

set_option maxRecDepth 8000 in
/-- **The residual of a product near `c`**: `dkP a b c = RN(ab - c)` for `|ab - c| ≤ 2^-49·|ab|`, all steps but
the last exact. -/
theorem dkP_resid {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (ha0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|) (ha1 : |val a| ≤ 2 ^ (500 : ℤ))
    (hb0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val b|) (hb1 : |val b| ≤ 2 ^ (500 : ℤ))
    (hc : |val a * val b - val c| ≤ 1 / 2 ^ 49 * |val a * val b|) :
    Fin64 (dkP a b c) ∧ val (dkP a b c) = Model.roundAt fmt (val a * val b - val c) := by
  obtain ⟨Ma, Ka, Ea, hva, fha, vha, hMa1, hMa2, hLa, hKa, hEa1, hEa2⟩ := dkH_valS fa ha0 ha1
  obtain ⟨Mb, Kb, Eb, hvb, fhb, vhb, hMb1, hMb2, hLb, hKb, hEb1, hEb2⟩ := dkH_valS fb hb0 hb1
  set La : ℤ := Ma - 2 ^ 27 * Ka with hLad
  set Lb : ℤ := Mb - 2 ^ 27 * Kb with hLbd
  obtain ⟨E, hEd⟩ : ∃ E, E = Ea + Eb := ⟨_, rfl⟩
  have hab' : val a * val b = ((Ma * Mb : ℤ) : ℝ) * 2 ^ E := by
    rw [hva, hvb, hEd]; dkzc
  have hKK : |Ka * Kb| ≤ 2 ^ 52 := by
    rw [abs_mul]; calc |Ka| * |Kb| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hKa hKb (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hKL : |Ka * Lb| ≤ 2 ^ 52 := by
    rw [abs_mul]; calc |Ka| * |Lb| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hKa hLb (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hLK : |La * Kb| ≤ 2 ^ 52 := by
    rw [abs_mul]; calc |La| * |Kb| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hLa hKb (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hLL : |La * Lb| ≤ 2 ^ 52 := by
    rw [abs_mul]; calc |La| * |Lb| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hLa hLb (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hMM1 : 2 ^ 104 ≤ |Ma * Mb| := by
    rw [abs_mul]; calc (2 : ℤ) ^ 104 = 2 ^ 52 * 2 ^ 52 := by norm_num
      _ ≤ |Ma| * |Mb| := mul_le_mul hMa1 hMb1 (by norm_num) (abs_nonneg _)
  have hMM2 : |Ma * Mb| < 2 ^ 106 := by
    rw [abs_mul]
    calc |Ma| * |Mb| < 2 ^ 53 * 2 ^ 53 := mul_lt_mul'' hMa2 hMb2 (abs_nonneg _) (abs_nonneg _)
      _ = 2 ^ 106 := by norm_num
  obtain ⟨P, hP, hdv, hdb⟩ := resid_int fc hab' hMM1 hMM2 hc
  set d : ℤ := Ma * Mb - P * 2 ^ 51 with hd
  have hMa : Ma = 2 ^ 27 * Ka + La := by rw [hLad]; ring
  have hMb : Mb = 2 ^ 27 * Kb + Lb := by rw [hLbd]; ring
  -- `al = La·2^Ea`, `bl = Lb·2^Eb`
  obtain ⟨fla, vla⟩ := sub_int fa fha La Ea (by
      rw [hva, vha, hLad]; dkzc)
    (hLa.trans (by norm_num)) (by omega) (by omega)
  obtain ⟨flb, vlb⟩ := sub_int fb fhb Lb Eb (by
      rw [hvb, vhb, hLbd]; dkzc)
    (hLb.trans (by norm_num)) (by omega) (by omega)
  -- `ah·bh = Ka·Kb·2^(E+54)`
  obtain ⟨f1, v1⟩ := mul_int fha fhb (Ka * Kb) (E + 54) (by
      rw [vha, vhb, hEd]; dkzc)
    (hKK.trans (by norm_num)) (by omega) (by omega)
  -- `q1 = ah·bh - p`
  obtain ⟨f2, v2⟩ := sub_int f1 fc (8 * Ka * Kb - P) (E + 51) (by
      rw [v1, hP]; dkzc) (by
      have e : 2 ^ 51 * (8 * Ka * Kb - P) = d - 2 ^ 27 * (Ka * Lb) - 2 ^ 27 * (La * Kb) - La * Lb := by
        rw [hd, hMa, hMb]; ring
      generalize Ka * Lb = x at e hKL
      generalize La * Kb = x' at e hLK
      generalize La * Lb = y at e hLL
      generalize 8 * Ka * Kb - P = n at e ⊢
      rw [abs_le] at hKL hLK hLL hdb ⊢; omega)
    (by omega) (by omega)
  -- the cross products and their sum
  obtain ⟨f3, v3⟩ := mul_int fha flb (Ka * Lb) (E + 27) (by
      rw [vha, vlb, hEd]; dkzc)
    (hKL.trans (by norm_num)) (by omega) (by omega)
  obtain ⟨f4, v4⟩ := mul_int fla fhb (La * Kb) (E + 27) (by
      rw [vla, vhb, hEd]; dkzc)
    (hLK.trans (by norm_num)) (by omega) (by omega)
  obtain ⟨f5, v5⟩ := add_int f3 f4 (Ka * Lb + La * Kb) (E + 27) (by rw [v3, v4]; dkzc)
    (by rw [abs_le] at hKL hLK ⊢; constructor <;> omega) (by omega) (by omega)
  -- `q2 = q1 + (ah·bl + al·bh)`
  obtain ⟨f6, v6⟩ := add_int f2 f5 (2 ^ 24 * (8 * Ka * Kb - P) + (Ka * Lb + La * Kb)) (E + 27) (by
      rw [v2, v5]; dkzc) (by
      have e : 2 ^ 27 * (2 ^ 24 * (8 * Ka * Kb - P) + (Ka * Lb + La * Kb)) = d - La * Lb := by
        rw [hd, hMa, hMb]; ring
      generalize La * Lb = y at e hLL
      generalize 2 ^ 24 * (8 * Ka * Kb - P) + (Ka * Lb + La * Kb) = n at e ⊢
      rw [abs_le] at hLL hdb ⊢; omega)
    (by omega) (by omega)
  -- `al·bl`, and the sum
  obtain ⟨f7, v7⟩ := mul_int fla flb (La * Lb) E (by
      rw [vla, vlb, hEd]; dkzc)
    (hLL.trans (by norm_num)) (by omega) (by omega)
  have e : (2 : ℤ) ^ 27 * (2 ^ 24 * (8 * Ka * Kb - P) + (Ka * Lb + La * Kb)) + La * Lb = d := by
    rw [hd, hMa, hMb]; ring
  have hs : val (dkH a * dkH b - c + (dkH a * (b - dkH b) + (a - dkH a) * dkH b)) +
      val ((a - dkH a) * (b - dkH b)) = val a * val b - val c := by
    rw [v6, v7, hdv, ← e]; dkzc
  have hbig : |val a * val b - val c| ≤ 2 ^ (1023 : ℤ) := by
    refine hc.trans ?_
    rw [abs_mul]
    have h1 := mul_le_mul ha1 hb1 (abs_nonneg _) (two_zpow_pos _).le
    rw [← zpow_add₀ two_ne_zero, show (500 : ℤ) + 500 = 1000 by norm_num] at h1
    have h2 : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h3 := mul_nonneg (abs_nonneg (val a)) (abs_nonneg (val b))
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at h2 ⊢
    generalize (2 : ℝ) ^ (1000 : ℤ) = T at h1 h2
    linarith only [h1, h2, h3]
  have f8 : Fin64 (dkP a b c) := add_fin f6 f7 (by rw [hs]; exact hbig)
  refine ⟨f8, ?_⟩
  rw [← hs]
  exact add_val f8

/-! ## Zero and tiny factors -/

/-- The word of the high half: the sign kept, the magnitude rounded to a multiple of `2^27`. -/
private theorem dkH_word (a : Binary64) (h : ExecFloat.Binary.toNatBits a % 2 ^ 63 < 2047 * 2 ^ 52) :
    ExecFloat.Binary.toNatBits (dkH a) = ExecFloat.Binary.toNatBits a / 2 ^ 63 * 2 ^ 63 +
      (ExecFloat.Binary.toNatBits a % 2 ^ 63 + 2 ^ 26) / 2 ^ 27 * 2 ^ 27 := by
  have hw64 : ExecFloat.Binary.toNatBits a < 2 ^ 64 := toNatBits_lt64 a
  generalize hw : ExecFloat.Binary.toNatBits a = w at h hw64
  have hW : (dkW a).toNat = w / 2 ^ 63 * 2 ^ 63 + (w % 2 ^ 63 + 2 ^ 26) / 2 ^ 27 * 2 ^ 27 := by
    unfold dkW
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (0x4000000#64).toNat = 2 ^ 26 from rfl, hw]
    omega
  unfold dkH; rw [hW]
  exact ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) _
    (by rw [show fmt.bitWidth = 64 by decide]; omega)

set_option maxRecDepth 100000 in
/-- The high half of a value below `2^j` is finite and at most `2^j`. -/
private theorem dkH_le {a : Binary64} (fa : Fin64 a) {j : ℤ} (hj1 : -1022 ≤ j) (hj2 : j ≤ 1000)
    (ha : |val a| < 2 ^ j) : Fin64 (dkH a) ∧ |val (dkH a)| ≤ 2 ^ j := by
  set w := ExecFloat.Binary.toNatBits a with hwdef
  have hw64 : w < 2 ^ 64 := toNatBits_lt64 a
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = j + 1023 := ⟨(j + 1023).toNat, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = k * 2 ^ 52 := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 2023 := by omega
  have hc52 : 2 ^ 52 ≤ c := by rw [hc]; omega
  have hc2 : c ≤ 2023 * 2 ^ 52 := by rw [hc]; omega
  have hwc : wordAbs c = 2 ^ j := by
    unfold wordAbs
    rw [show c % 2 ^ 52 = 0 by rw [hc]; simp, show c / 2 ^ 52 = k by rw [hc]; simp]
    rw [show ((k : ℕ) : ℤ) - 1075 = j - 52 by omega, zpow_sub₀ two_ne_zero]
    push_cast; field_simp; norm_num
  have hm : w % 2 ^ 63 < c := by
    by_contra h
    push Not at h
    rcases Nat.lt_or_eq_of_le h with h | h
    · have := (word_cmp fa hc52).2.2 h; rw [hwc] at this; linarith only [this, ha]
    · have := (word_cmp fa hc52).2.1 h.symm; rw [hwc] at this; linarith only [this, ha]
  have ht := dkH_word a (by rw [← hwdef]; omega)
  rw [← hwdef] at ht
  have hcm : c % 2 ^ 27 = 0 := by rw [hc]; omega
  clear hc hk ha
  have fh : Fin64 (dkH a) := by unfold Fin64; rw [fin_iff_word64, ht]; omega
  refine ⟨fh, ?_⟩
  have hm2 : ExecFloat.Binary.toNatBits (dkH a) % 2 ^ 63 ≤ c := by rw [ht]; omega
  rcases Nat.lt_or_eq_of_le hm2 with h | h
  · rw [← hwc]; exact ((word_cmp fh hc52).1 h).le
  · rw [← hwc]; exact ((word_cmp fh hc52).2.1 h).le

/-- The high half of a zero is a zero. -/
private theorem dkH_zero {a : Binary64} (fa : Fin64 a) (ha : val a = 0) : Fin64 (dkH a) ∧ val (dkH a) = 0 := by
  set w := ExecFloat.Binary.toNatBits a with hwdef
  have hw64 : w < 2 ^ 64 := toNatBits_lt64 a
  have hm : w % 2 ^ 63 = 0 := by
    by_contra h
    exact (val_word_sign a fa).2.2.1 h ha
  have hW : (dkW a).toNat = w := by
    unfold dkW
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (0x4000000#64).toNat = 2 ^ 26 from rfl,
      ← hwdef]
    omega
  have ht : ExecFloat.Binary.toNatBits (dkH a) = w := by
    unfold dkH; rw [hW]
    exact ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) _
      (by rw [show fmt.bitWidth = 64 by decide]; omega)
  have fh : Fin64 (dkH a) := by unfold Fin64; rw [fin_iff_word64, ht]; omega
  exact ⟨fh, (val_word_sign _ fh).2.2.2 (by rw [ht]; exact hm)⟩

/-- A rounded operation on bounded operands: finite, and at most twice the bound plus `η`. -/
private theorem dk_rnd_bound {z X : ℝ} (hz : |z| ≤ X) : |Model.roundAt fmt z| ≤ 2 * X + η := by
  have := round_err z
  have hu : u ≤ 1 := by norm_num [u]
  have h1 := abs_sub_abs_le_abs_sub (Model.roundAt fmt z) z
  have h2 : u * |z| ≤ X := (mul_le_of_le_one_left (abs_nonneg _) hu).trans hz
  linarith only [this, h1, h2, hz]

private theorem dk_mulB {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) {X Y : ℝ} (hx : |val x| ≤ X)
    (hy : |val y| ≤ Y) (h : X * Y ≤ 2 ^ (1000 : ℤ)) : Fin64 (x * y) ∧ |val (x * y)| ≤ 2 * (X * Y) + η := by
  have hp : |val x * val y| ≤ X * Y := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have f := mul_fin fx fy (hp.trans (h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  exact ⟨f, by rw [mul_val f]; exact dk_rnd_bound hp⟩

private theorem dk_addB {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) {X Y : ℝ} (hx : |val x| ≤ X)
    (hy : |val y| ≤ Y) (h : X + Y ≤ 2 ^ (1000 : ℤ)) : Fin64 (x + y) ∧ |val (x + y)| ≤ 2 * (X + Y) + η := by
  have hp : |val x + val y| ≤ X + Y := (abs_add_le _ _).trans (add_le_add hx hy)
  have f := add_fin fx fy (hp.trans (h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  exact ⟨f, by rw [add_val f]; exact dk_rnd_bound hp⟩

private theorem dk_subB {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) {X Y : ℝ} (hx : |val x| ≤ X)
    (hy : |val y| ≤ Y) (h : X + Y ≤ 2 ^ (1000 : ℤ)) : Fin64 (x - y) ∧ |val (x - y)| ≤ 2 * (X + Y) + η := by
  have hp : |val x - val y| ≤ X + Y := (abs_sub _ _).trans (add_le_add hx hy)
  have f := sub_fin fx fy (hp.trans (h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  exact ⟨f, by rw [sub_val f]; exact dk_rnd_bound hp⟩

/-- **Dekker's product of small factors**: for `|a| < 2^ja`, `|b| < 2^jb`, `ja + jb ≤ -400`,
`dkP a b RN(ab)` is within `2^9·2^(ja+jb) + 2^6·η` of `ab - RN(ab)`. -/
private theorem dkP_small {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {ja jb : ℤ} (hja : -1022 ≤ ja)
    (hjb : -1022 ≤ jb) (hja' : ja ≤ 100) (hjb' : jb ≤ 100) (hj : ja + jb ≤ -400)
    (ha : |val a| < 2 ^ ja) (hb : |val b| < 2 ^ jb) :
    Fin64 (a * b) ∧ Fin64 (dkP a b (a * b)) ∧
      |val (dkP a b (a * b)) - (val a * val b - val (a * b))| ≤
        2 ^ 9 * 2 ^ (ja + jb) + 2 ^ 6 * η := by
  set A : ℝ := 2 ^ ja with hA
  set B : ℝ := 2 ^ jb with hB
  have hA0 : 0 < A := two_zpow_pos _
  have hB0 : 0 < B := two_zpow_pos _
  have hAB : A * B = 2 ^ (ja + jb) := by rw [hA, hB, ← zpow_add₀ two_ne_zero]
  have hAB1 : A * B ≤ 1 := by
    rw [hAB]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hA1 : A ≤ 2 ^ (100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hja'
  have hB1 : B ≤ 2 ^ (100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hjb'
  have hηA : η ≤ A := (show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl) ▸
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hηB : η ≤ B := (show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl) ▸
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := by norm_num [η]
  have big : (2 : ℝ) ^ (100 : ℤ) * 2 ^ 10 ≤ 2 ^ (1000 : ℤ) := by norm_num
  obtain ⟨fha, vha⟩ := dkH_le fa hja (by omega) ha
  obtain ⟨fhb, vhb⟩ := dkH_le fb hjb (by omega) hb
  obtain ⟨fla, vla⟩ := dk_subB fa fha ha.le vha (by linarith only [hA1, big])
  obtain ⟨flb, vlb⟩ := dk_subB fb fhb hb.le vhb (by linarith only [hB1, big])
  have vla' : |val (a - dkH a)| ≤ 5 * A := by linarith only [vla, hηA]
  have vlb' : |val (b - dkH b)| ≤ 5 * B := by linarith only [vlb, hηB]
  have m (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hx : X ≤ 5 * A) (hy : Y ≤ 5 * B) :
      X * Y ≤ 2 ^ (1000 : ℤ) := by
    have := mul_le_mul hx hy hY (by linarith only [hA0])
    have h2 : 5 * A * (5 * B) ≤ 25 := by linarith only [hAB1]
    linarith only [this, h2, show (25 : ℝ) ≤ 2 ^ (1000 : ℤ) by norm_num]
  obtain ⟨f1, v1⟩ := dk_mulB fha fhb vha vhb (m _ _ hA0.le hB0.le (by linarith) (by linarith))
  obtain ⟨fp, vp⟩ := dk_mulB fa fb ha.le hb.le (m _ _ hA0.le hB0.le (by linarith) (by linarith))
  have hp0 : |val a * val b| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul ha.le hb.le (abs_nonneg _) hA0.le
  obtain ⟨f2, v2⟩ := dk_subB f1 fp v1 vp (by linarith only [hAB1, hη1])
  obtain ⟨f3, v3⟩ := dk_mulB fha flb vha vlb' (m _ _ hA0.le (by positivity) (by linarith) le_rfl)
  obtain ⟨f4, v4⟩ := dk_mulB fla fhb vla' vhb (m _ _ (by positivity) hB0.le le_rfl (by linarith))
  have e3 : A * (5 * B) = 5 * (A * B) := by ring
  have e4 : 5 * A * B = 5 * (A * B) := by ring
  rw [e3] at v3; rw [e4] at v4
  obtain ⟨f5, v5⟩ := dk_addB f3 f4 v3 v4 (by linarith only [hAB1, hη1])
  obtain ⟨f6, v6⟩ := dk_addB f2 f5 v2 v5 (by linarith only [hAB1, hη1])
  obtain ⟨f7, v7⟩ := dk_mulB fla flb vla' vlb' (m _ _ (by positivity) (by positivity) le_rfl le_rfl)
  have e7 : 5 * A * (5 * B) = 25 * (A * B) := by ring
  rw [e7] at v7
  obtain ⟨f8, v8⟩ := dk_addB f6 f7 v6 v7 (by linarith only [hAB1, hη1])
  refine ⟨fp, f8, ?_⟩
  unfold dkP
  rw [← hAB]
  have := abs_sub (val (((dkH a * dkH b - a * b) + (dkH a * (b - dkH b) + (a - dkH a) * dkH b)) +
    (a - dkH a) * (b - dkH b))) (val a * val b - val (a * b))
  have h2 := abs_sub (val a * val b) (val (a * b))
  have hAB' : (2 : ℝ) ^ ja * 2 ^ jb = A * B := rfl
  linarith only [this, h2, v8, hp0, vp, hη0, hAB', mul_pos hA0 hB0]

set_option maxRecDepth 8000 in
/-- **Dekker's product with a zero factor** is zero. -/
theorem dkP_zero {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| < 2 ^ (65 : ℤ))
    (hb : |val b| < 2 ^ (65 : ℤ)) (h0 : val a = 0 ∨ val b = 0) :
    Fin64 (a * b) ∧ Fin64 (dkP a b (a * b)) ∧ val (dkP a b (a * b)) = 0 ∧ val (a * b) = 0 := by
  obtain ⟨fha, vha⟩ := dkH_le fa (by norm_num) (by norm_num) ha
  obtain ⟨fhb, vhb⟩ := dkH_le fb (by norm_num) (by norm_num) hb
  have big : (2 : ℝ) ^ (65 : ℤ) * 2 ^ 10 ≤ 2 ^ (1000 : ℤ) := by norm_num
  obtain ⟨fla, vla⟩ := dk_subB fa fha ha.le vha (by linarith only [big])
  obtain ⟨flb, vlb⟩ := dk_subB fb fhb hb.le vhb (by linarith only [big])
  have hη : η ≤ 1 := by norm_num [η]
  have z0 : ∀ {x y : Binary64}, Fin64 x → Fin64 y → (val x = 0 ∨ val y = 0) →
      Fin64 (x * y) ∧ val (x * y) = 0 := fun fx fy h => by
    obtain ⟨f, v⟩ := mul_int fx fy 0 0 (by rcases h with h | h <;> simp [h]) (by norm_num)
      (by norm_num) (by norm_num)
    exact ⟨f, by rw [v]; simp⟩
  have zs : ∀ {x y : Binary64}, Fin64 x → Fin64 y → val x = 0 → val y = 0 →
      Fin64 (x - y) ∧ val (x - y) = 0 := fun fx fy hx hy => by
    obtain ⟨f, v⟩ := sub_int fx fy 0 0 (by simp [hx, hy]) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨f, by rw [v]; simp⟩
  have za : ∀ {x y : Binary64}, Fin64 x → Fin64 y → val x = 0 → val y = 0 →
      Fin64 (x + y) ∧ val (x + y) = 0 := fun fx fy hx hy => by
    obtain ⟨f, v⟩ := add_int fx fy 0 0 (by simp [hx, hy]) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨f, by rw [v]; simp⟩
  obtain ⟨fp, vp⟩ := z0 fa fb h0
  -- the products with a zero half
  rcases h0 with h0 | h0
  · obtain ⟨fz, vz⟩ := dkH_zero fa h0
    obtain ⟨-, vl0⟩ := zs fa fz h0 vz
    obtain ⟨f1, v1⟩ := z0 fha fhb (Or.inl vz)
    obtain ⟨f2, v2⟩ := zs f1 fp v1 vp
    obtain ⟨f3, v3⟩ := z0 fha flb (Or.inl vz)
    obtain ⟨f4, v4⟩ := z0 fla fhb (Or.inl vl0)
    obtain ⟨f5, v5⟩ := za f3 f4 v3 v4
    obtain ⟨f6, v6⟩ := za f2 f5 v2 v5
    obtain ⟨f7, v7⟩ := z0 fla flb (Or.inl vl0)
    obtain ⟨f8, v8⟩ := za f6 f7 v6 v7
    exact ⟨fp, f8, v8, vp⟩
  · obtain ⟨fz, vz⟩ := dkH_zero fb h0
    obtain ⟨-, vl0⟩ := zs fb fz h0 vz
    obtain ⟨f1, v1⟩ := z0 fha fhb (Or.inr vz)
    obtain ⟨f2, v2⟩ := zs f1 fp v1 vp
    obtain ⟨f3, v3⟩ := z0 fha flb (Or.inr vl0)
    obtain ⟨f4, v4⟩ := z0 fla fhb (Or.inr vz)
    obtain ⟨f5, v5⟩ := za f3 f4 v3 v4
    obtain ⟨f6, v6⟩ := za f2 f5 v2 v5
    obtain ⟨f7, v7⟩ := z0 fla flb (Or.inr vl0)
    obtain ⟨f8, v8⟩ := za f6 f7 v6 v7
    exact ⟨fp, f8, v8, vp⟩

set_option maxRecDepth 8000 in
/-- **Dekker's product for factors up to `2^64`** and a product up to `2^11`: within `2^-300` of
`ab - RN(ab)`, exactly so unless a factor is below `2^-484`. -/
theorem dkP_near {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ (64 : ℤ))
    (hb : |val b| ≤ 2 ^ (64 : ℤ)) (hab : |val a * val b| ≤ 2 ^ (11 : ℤ)) :
    Fin64 (a * b) ∧ Fin64 (dkP a b (a * b)) ∧
      |val (dkP a b (a * b)) - (val a * val b - val (a * b))| ≤ 1 / 2 ^ 300 := by
  have hη : η ≤ 1 / 2 ^ 1000 := by
    show (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 1000; norm_num
  have h64 : (2 : ℝ) ^ (64 : ℤ) < 2 ^ (65 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have small : (2 : ℝ) ^ 9 * 2 ^ ((-484 : ℤ) + 65) + 2 ^ 6 * η ≤ 1 / 2 ^ 300 := by
    have : (2 : ℝ) ^ 9 * 2 ^ ((-484 : ℤ) + 65) ≤ 1 / 2 ^ 301 := by norm_num
    linarith only [this, hη]
  by_cases ha0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|
  · by_cases hb0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val b|
    · have b500 : (2 : ℝ) ^ (64 : ℤ) ≤ 2 ^ (500 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have b1000 : (2 : ℝ) ^ (11 : ℤ) ≤ 2 ^ (1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      obtain ⟨f1, f2, v⟩ := dkP_spec fa fb ha0 (ha.trans b500) hb0 (hb.trans b500) (hab.trans b1000)
      refine ⟨f1, f2, ?_⟩
      rw [v, sub_self, abs_zero]; positivity
    · obtain ⟨f1, f2, e⟩ := dkP_small fa fb (ja := 65) (jb := -484) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (ha.trans_lt h64) (not_le.1 hb0)
      refine ⟨f1, f2, e.trans ?_⟩
      rw [add_comm (65 : ℤ)]; exact small
  · obtain ⟨f1, f2, e⟩ := dkP_small fa fb (ja := -484) (jb := 65) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (not_le.1 ha0) (hb.trans_lt h64)
    exact ⟨f1, f2, e.trans small⟩

/-! ## The program -/

/-- Dekker's product in a context `[p, b, a, …]`, for `p = RN(ab)`: `dkP a b p`. -/
def dkPIR {Γ : List Mathri.IR.Ty} : Mathri.IR.Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- ah: [ah, p, b, a]
  .note (.rem "Dekker's product without FMA: the error a*b - p of p = RN(a*b). a and b are") <|
  .note (.rem "split into 26-bit heads (ah, bh) and tails (al, bl).") <|
  .let_ "ah" (.ofBits64 (.shl (.shr (.iadd (.bits64 (v# 2)) (.word 0x4000000#64)) 27) 27))
  -- bh: [bh, ah, p, b, a]
  (.let_ "bh" (.ofBits64 (.shl (.shr (.iadd (.bits64 (v# 2)) (.word 0x4000000#64)) 27) 27))
  -- al: [al, bh, ah, p, b, a]
  (.let_ "al" (.sub64 (v# 4) (v# 1))
  -- bl: [bl, al, bh, ah, p, b, a]
  (.let_ "bl" (.sub64 (v# 4) (v# 1))
    (.add64 (.add64 (.sub64 (.mul64 (v# 3) (v# 2)) (v# 4))
        (.add64 (.mul64 (v# 3) (v# 0)) (.mul64 (v# 1) (v# 2))))
      (.mul64 (v# 1) (v# 0))))))

/-- `dkPIR` at `a`, `b`, `p`, inline. -/
def dkPCall {Γ : List Mathri.IR.Ty} (a b p : Mathri.IR.Exp Γ .f64) : Mathri.IR.Exp Γ .f64 :=
  .unpack (ts := [.f64, .f64, .f64]) (names := ["a", "b", "p"])
    (.tcons a (.tcons b (.tcons p .tnil))) dkPIR

theorem dkPCall_eval {Γ : List Mathri.IR.Ty} (a b p : Mathri.IR.Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Mathri.IR.Env Γ) :
    (dkPCall a b p).evalP pool ρ = dkP (a.evalP pool ρ) (b.evalP pool ρ) (p.evalP pool ρ) := by
  simp only [dkPCall, dkPIR, Mathri.IR.Exp.evalP, Mathri.IR.Env.pushT]
  rfl

end Mathri.F64
