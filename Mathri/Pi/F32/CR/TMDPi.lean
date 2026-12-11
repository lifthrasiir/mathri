/-
The statements of the axioms `Mathri.TMD.sinpif_tmd` and `cospif_tmd`, proved in the kernel
(`sinpif_tmd_proved`, `cospif_tmd_proved`).

Every input `a` is a hard case checked directly (`Mathri.Pi.F32.CR.PiCells`), or reduces to
`±sin(πr)`, `r ∈ (0, 1/2]` (`goodSin`), or to `cos(πa)`, `a < 1/4` (`goodCos`):

* `sinpi`: `r = a` for `a < 1/2`, `r = 1 - a` below `1`;
* `cospi`: `r = 1/2 - a` below `1/2`, `r = a - 1/2` below `1`;
* `a ≥ 1`, a multiple of `2^-23`: `sin(πa)` and `cos(πa) = sin(π(a + 1/2))` are `±sin(πr)`,
  `r = m·2^-23` (`sin_mult`).

An input outside the hard cases has a reduced argument outside the reduced hard arguments: the
words of the inputs with those arguments are listed (`dirOK`, `modeOK`), and no multiple of `2^-23`
is one (`noHit23`).

The default build keeps the axioms: the certificates take minutes of kernel time. The optional
target `MathriTMD` builds this module and checks it against the axioms.
-/
import Mathri.Pi.F32.CR.TMDPiCore
import Mathri.Pi.F32.CR.TMDPiCell
import Mathri.Log.F32.CR.TMDMid

namespace Mathri.Pi.F32.CR

open _root_.Real Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The hard cases -/

theorem lookup_mem {hard : List (ℕ × ℕ)} {w y : ℕ} (h : hard.lookup w = some y) :
    (w, y) ∈ hard := by
  induction hard with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hw : w = a
    · subst hw; simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · have : (w == a) = false := by simpa using hw
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The hard cases, each checked directly. -/
theorem hard_word {fn : PiFn} (hfn : fn = .sin ∨ fn = .cos) {hard : List (ℕ × ℕ)}
    {cells : List PCell} (hok : cells.all (hardPCellOK fn hard) = true)
    (hcov : hard.all (fun p => cells.any (·.w == p.1)) = true) (x : Binary32) {y : ℕ}
    (hl : hard.lookup (ExecFloat.Binary.toNatBits x) = some y) :
    Model.roundAt fmt (pifR fn (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  have hm := List.all_eq_true.1 hcov _ (lookup_mem hl)
  obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1 hm
  have hcw : c.w = ExecFloat.Binary.toNatBits x := by simpa using hcw
  have hx : x = ExecFloat.Binary.ofNatBits c.w := by
    rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hx]
  exact hard_pcell hfn (List.all_eq_true.1 hok c hc) (by rw [hcw]; exact hl)

/-! ## The words of reduced hard arguments -/

/-- The word of a binary32 `A·2^-k`, `2^23 ≤ A < 2^24`, normal. -/
theorem word_of_frac (x : Binary32) (hx : Fin32 x) {A k : ℕ} (hv : val x = A / 2 ^ k)
    (h1 : 2 ^ 23 ≤ A) (h2 : A < 2 ^ 24) (hk : k ≤ 149) :
    ExecFloat.Binary.toNatBits x = (150 - k) * 2 ^ 23 + (A - 2 ^ 23) := by
  have := Mathri.Log.F32.CR.word_of_val x hx (N := A) (E := 174 - k) (dd := 0)
    (by rw [hv, show ((174 - k : ℕ) : ℤ) - 151 + ((0 : ℕ) : ℤ) - 23 = -(k : ℤ) by omega, zpow_neg,
          zpow_natCast, div_eq_mul_inv])
    (by omega) h1 h2
  rw [this, show 174 - k + 0 - 24 = 150 - k by omega]

/-- Every `n·2^-s` of `L` is a binary32 input listed in `hard`. -/
def dirOK (hard L : List (ℕ × ℕ)) : Bool :=
  L.all fun p => Nat.ble (2 ^ 23) p.1 && Nat.blt p.1 (2 ^ 24) && Nat.ble p.2 149 &&
    (hard.lookup ((150 - p.2) * 2 ^ 23 + (p.1 - 2 ^ 23))).isSome

theorem dir_hit {hard L : List (ℕ × ℕ)} (h : dirOK hard L = true) (x : Binary32) (hx : Fin32 x)
    {p : ℕ × ℕ} (hp : p ∈ L) (hv : val x = p.1 / 2 ^ p.2) :
    (hard.lookup (ExecFloat.Binary.toNatBits x)).isSome = true := by
  have := List.all_eq_true.1 h p hp
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  rw [word_of_frac x hx hv h1 h2 h3]; exact h4

/-- `M·2^s` for the input `M·2^-k = C·2^-k ± n·2^-s`. -/
def modeY (k C : ℕ) (plus : Bool) (p : ℕ × ℕ) : ℕ :=
  if plus then C * 2 ^ p.2 + p.1 * 2 ^ k else C * 2 ^ p.2 - p.1 * 2 ^ k

/-- Every input `M·2^-k = C·2^-k ± n·2^-s`, `n·2^-s` of `L`, is listed in `hard`. -/
def modeOK (hard L : List (ℕ × ℕ)) (k C : ℕ) (plus : Bool) : Bool :=
  L.all fun p => modeY k C plus p % 2 ^ p.2 != 0 ||
    (hard.lookup ((150 - k) * 2 ^ 23 + (modeY k C plus p / 2 ^ p.2 - 2 ^ 23))).isSome

theorem mode_hit {hard L : List (ℕ × ℕ)} {k C : ℕ} {plus : Bool} (h : modeOK hard L k C plus = true)
    (x : Binary32) (hx : Fin32 x) {M : ℕ} (hv : val x = M / 2 ^ k) (h1 : 2 ^ 23 ≤ M)
    (h2 : M < 2 ^ 24) (hk : k ≤ 149) {p : ℕ × ℕ} (hp : p ∈ L)
    (he : (M : ℝ) / 2 ^ k = C / 2 ^ k + (if plus then 1 else -1) * (p.1 / 2 ^ p.2)) :
    (hard.lookup (ExecFloat.Binary.toNatBits x)).isSome = true := by
  have hu : (0 : ℝ) < 2 ^ k := by positivity
  have hw : (0 : ℝ) < 2 ^ p.2 := by positivity
  have hY : modeY k C plus p = M * 2 ^ p.2 := by
    cases plus
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg] at he
      rw [div_sub_div _ _ hu.ne' hw.ne', div_eq_div_iff hu.ne' (mul_pos hu hw).ne'] at he
      have e : (M : ℝ) * 2 ^ p.2 + p.1 * 2 ^ k = C * 2 ^ p.2 :=
        mul_right_cancel₀ hu.ne' (by linear_combination he)
      have e' : M * 2 ^ p.2 + p.1 * 2 ^ k = C * 2 ^ p.2 := by exact_mod_cast e
      simp only [modeY, Bool.false_eq_true, ↓reduceIte]
      generalize M * 2 ^ p.2 = a at e' ⊢
      generalize p.1 * 2 ^ k = b at e' ⊢
      generalize C * 2 ^ p.2 = c at e' ⊢
      omega
    · simp only [↓reduceIte, one_mul] at he
      rw [div_add_div _ _ hu.ne' hw.ne', div_eq_div_iff hu.ne' (mul_pos hu hw).ne'] at he
      have e : (M : ℝ) * 2 ^ p.2 = C * 2 ^ p.2 + p.1 * 2 ^ k :=
        mul_right_cancel₀ hu.ne' (by linear_combination he)
      have e' : M * 2 ^ p.2 = C * 2 ^ p.2 + p.1 * 2 ^ k := by exact_mod_cast e
      simp only [modeY, ↓reduceIte]; exact e'.symm
  have := List.all_eq_true.1 h p hp
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hY, Nat.mul_mod_left, not_true_eq_false,
    false_or, Nat.mul_div_cancel _ (Nat.two_pow_pos p.2)] at this
  rw [word_of_frac x hx hv h1 h2 hk]; exact this

/-- No multiple of `2^-23` is one of `L`. -/
def noHit23 (L : List (ℕ × ℕ)) : Bool := L.all fun p => p.1 * 2 ^ 23 % 2 ^ p.2 != 0

theorem ne_of_noHit23 {L : List (ℕ × ℕ)} (h : noHit23 L = true) {p : ℕ × ℕ} (hp : p ∈ L) (m : ℕ) :
    (m : ℝ) / 2 ^ 23 ≠ p.1 / 2 ^ p.2 := by
  intro he
  have := List.all_eq_true.1 h p hp
  simp only [bne_iff_ne, ne_eq] at this
  rw [div_eq_div_iff (by positivity) (by positivity)] at he
  have he' : m * 2 ^ p.2 = p.1 * 2 ^ 23 := by exact_mod_cast he
  exact this (by rw [← he']; exact Nat.mul_mod_left _ _)

theorem sin_dir : dirOK sinpifHard PiCells.sinHardR = true := by decide +kernel
theorem sin_mode : modeOK sinpifHard PiCells.sinHardR 24 (2 ^ 24) false = true := by decide +kernel
theorem cos_dir : dirOK cospifHard PiCells.cosHardA = true := by decide +kernel
theorem cos_mode1 : modeOK cospifHard PiCells.sinHardR 25 (2 ^ 24) false = true := by
  decide +kernel
theorem cos_mode2 : modeOK cospifHard PiCells.sinHardR 24 (2 ^ 23) true = true := by
  decide +kernel
theorem sin_hit23 : noHit23 PiCells.sinHardR = true := by decide +kernel

/-! ## Multiples of `2^-23` -/

theorem onGrid_frac {n k : ℕ} (hn : n < 2 ^ 24) (hk : k ≤ 149) : OnGrid ((n : ℝ) / 2 ^ k) := by
  refine ⟨n, -(k : ℤ), ?_, ?_, by omega⟩
  · rw [zpow_neg, zpow_natCast, div_eq_mul_inv]; push_cast; ring
  · have : (n : ℤ) < 2 ^ 24 := by exact_mod_cast hn
    rw [abs_of_nonneg (by positivity)]; exact this

/-- `sin(π·m·2^-23)`, `0 < m ≤ 2^22`. -/
theorem goodR {m : ℕ} (h0 : 0 < m) (h1 : m ≤ 2 ^ 22) : GoodV (sin (π * (m / 2 ^ 23))) := by
  have hm : (m : ℝ) ≤ 2 ^ 22 := by exact_mod_cast h1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h0
  exact goodSin (onGrid_frac (by omega) (by norm_num)) (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; linarith only [hm])
    (fun p hp => ne_of_noHit23 sin_hit23 hp m)

/-- **`sin(π·m·2^-23)`**, `m·2^-23` not an integer. -/
theorem sin_mult {m : ℕ} (hm : m % 2 ^ 23 ≠ 0) : GoodV (sin (π * (m / 2 ^ 23))) := by
  have e : π * ((m : ℝ) / 2 ^ 23) =
      π * ((m % 2 ^ 24 : ℕ) / 2 ^ 23) + (m / 2 ^ 24 : ℕ) * (2 * π) := by
    have : (m : ℝ) = (m % 2 ^ 24 : ℕ) + 2 ^ 24 * (m / 2 ^ 24 : ℕ) := by
      exact_mod_cast (Nat.mod_add_div m (2 ^ 24)).symm
    rw [this]; ring
  rw [e, sin_add_nat_mul_two_pi]
  have htm : m % 2 ^ 24 % 2 ^ 23 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by norm_num)]; exact hm
  have ht24 : m % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by norm_num)
  generalize m % 2 ^ 24 = t at htm ht24
  rcases (by omega : t ≤ 2 ^ 22 ∨ (2 ^ 22 < t ∧ t < 2 ^ 23) ∨
      (2 ^ 23 < t ∧ t ≤ 2 ^ 23 + 2 ^ 22) ∨ 2 ^ 23 + 2 ^ 22 < t) with h | h | h | h
  · exact goodR (by omega) h
  · have c : ((2 ^ 23 - t : ℕ) : ℝ) = 2 ^ 23 - t := by rw [Nat.cast_sub h.2.le]; norm_num
    rw [show π * ((t : ℝ) / 2 ^ 23) = π - π * (((2 ^ 23 - t : ℕ) : ℝ) / 2 ^ 23) by rw [c]; ring,
      sin_pi_sub]
    exact goodR (by omega) (by omega)
  · have c : ((t - 2 ^ 23 : ℕ) : ℝ) = t - 2 ^ 23 := by rw [Nat.cast_sub h.1.le]; norm_num
    rw [show π * ((t : ℝ) / 2 ^ 23) = π * (((t - 2 ^ 23 : ℕ) : ℝ) / 2 ^ 23) + π by rw [c]; ring,
      sin_add_pi]
    exact (goodR (by omega) (by omega)).neg
  · have c : ((2 ^ 24 - t : ℕ) : ℝ) = 2 ^ 24 - t := by rw [Nat.cast_sub ht24.le]; norm_num
    rw [show π * ((t : ℝ) / 2 ^ 23) = 2 * π - π * (((2 ^ 24 - t : ℕ) : ℝ) / 2 ^ 23) by
      rw [c]; ring, sin_two_pi_sub]
    exact (goodR (by omega) (by omega)).neg

/-! ## Inputs -/

/-- An input in `[2^(23-k), 2^(24-k))` is `M·2^-k`. -/
theorem mant_div {a : ℝ} (hg : OnGrid a) (k : ℕ) (h1 : (2 : ℝ) ^ ((23 : ℤ) - k) ≤ a)
    (h2 : a < 2 ^ ((23 : ℤ) - k + 1)) : ∃ M : ℕ, a = M / 2 ^ k ∧ 2 ^ 23 ≤ M ∧ M < 2 ^ 24 := by
  obtain ⟨M, hM, hM1, hM2⟩ := mant_of hg h1 h2
  refine ⟨M, ?_, hM1, hM2⟩
  rw [hM, show (23 : ℤ) - k - 23 = -(k : ℤ) by ring, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- An input `a ≥ 1` is `m·2^-23`. -/
theorem int_mult {a : ℝ} (hg : OnGrid a) (h1 : 1 ≤ a) : ∃ m : ℕ, a = m / 2 ^ 23 := by
  obtain ⟨n, hn⟩ := exists_int_of_le hg 0 (by rw [abs_of_pos (by linarith only [h1]), zpow_zero]; exact h1)
  have hp : (0 : ℝ) < 2 ^ ((0 : ℤ) - 23) := zpow_pos (by norm_num) _
  have hn0 : 0 ≤ n := by
    by_contra hc; push Not at hc
    have : (n : ℝ) * 2 ^ ((0 : ℤ) - 23) < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hc) hp
    linarith only [this, hn, h1]
  refine ⟨n.toNat, ?_⟩
  have em : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn0
  rw [hn, em, show (0 : ℤ) - 23 = -((23 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
    div_eq_mul_inv]

set_option maxRecDepth 4000 in
/-- **`sinpi`**, every input outside the hard cases. -/
theorem sinpi_good (x : Binary32) (hx : Fin32 x) (h0 : 0 < val x)
    (hs : ¬ pifSpecial .sin (val x))
    (hl : sinpifHard.lookup (ExecFloat.Binary.toNatBits x) = none) : GoodV (sin (π * val x)) := by
  have hg := onGrid_val hx
  have hnS : ¬ (sinpifHard.lookup (ExecFloat.Binary.toNatBits x)).isSome = true := by
    rw [hl]; simp
  rcases lt_or_ge (val x) (1 / 2) with h1 | h1
  · exact goodSin hg h0 h1.le (fun p hp he => hnS (dir_hit sin_dir x hx hp he))
  rcases lt_or_ge (val x) 1 with h2 | h2
  · obtain ⟨M, hM, hM1, hM2⟩ := mant_div hg 24 (by norm_num; linarith only [h1])
      (by norm_num; linarith only [h2])
    have hr0 : 0 < 2 ^ 24 - M := by omega
    have c : ((2 ^ 24 - M : ℕ) : ℝ) = 2 ^ 24 - M := by rw [Nat.cast_sub hM2.le]; norm_num
    have hr : ((2 ^ 24 - M : ℕ) : ℝ) / 2 ^ 24 = 1 - val x := by rw [c, hM]; field_simp
    have hM1' : (2 : ℝ) ^ 23 ≤ M := by exact_mod_cast hM1
    rw [show π * val x = π - π * (((2 ^ 24 - M : ℕ) : ℝ) / 2 ^ 24) by rw [hr]; ring, sin_pi_sub]
    refine goodSin (onGrid_frac (by omega) (by norm_num)) (by positivity)
      (by rw [hr, hM, div_le_iff₀ (by positivity)] at *; linarith only [hM1']) ?_
    intro p hp he
    refine hnS (mode_hit sin_mode x hx hM hM1 hM2 (by norm_num) hp ?_)
    rw [← hM, ← he, hr]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  · obtain ⟨m, hm⟩ := int_mult hg h2
    rw [hm]
    refine sin_mult fun h => hs ⟨(m / 2 ^ 23 : ℕ), ?_⟩
    have hj : m = 2 ^ 23 * (m / 2 ^ 23) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm
    have hj' : (m : ℝ) = 2 ^ 23 * ((m / 2 ^ 23 : ℕ) : ℝ) := by exact_mod_cast hj
    rw [hm, Int.cast_natCast, div_eq_iff (by positivity)]; linarith only [hj']

set_option maxRecDepth 4000 in
/-- **`cospi`**, every input outside the hard cases. -/
theorem cospi_good (x : Binary32) (hx : Fin32 x) (h0 : 0 < val x)
    (hs : ¬ pifSpecial .cos (val x))
    (hl : cospifHard.lookup (ExecFloat.Binary.toNatBits x) = none) : GoodV (cos (π * val x)) := by
  have hg := onGrid_val hx
  have hnS : ¬ (cospifHard.lookup (ExecFloat.Binary.toNatBits x)).isSome = true := by
    rw [hl]; simp
  rcases lt_or_ge (val x) (1 / 4) with h1 | h1
  · exact goodCos hg h0.le h1 (fun p hp he => hnS (dir_hit cos_dir x hx hp he))
  rcases lt_or_ge (val x) (1 / 2) with h2 | h2
  · -- `r = 1/2 - a`
    obtain ⟨M, hM, hM1, hM2⟩ := mant_div hg 25 (by norm_num; linarith only [h1])
      (by norm_num; linarith only [h2])
    have hr0 : 0 < 2 ^ 24 - M := by omega
    have c : ((2 ^ 24 - M : ℕ) : ℝ) = 2 ^ 24 - M := by rw [Nat.cast_sub hM2.le]; norm_num
    have hr : ((2 ^ 24 - M : ℕ) : ℝ) / 2 ^ 25 = 1 / 2 - val x := by rw [c, hM]; field_simp
    rw [show π * val x = π / 2 - π * (((2 ^ 24 - M : ℕ) : ℝ) / 2 ^ 25) by rw [hr]; ring,
      cos_pi_div_two_sub]
    refine goodSin (onGrid_frac (by omega) (by norm_num)) (by positivity)
      (by rw [hr]; linarith only [h1]) ?_
    intro p hp he
    refine hnS (mode_hit cos_mode1 x hx hM hM1 hM2 (by norm_num) hp ?_)
    rw [← hM, ← he, hr]; norm_num
  rcases lt_or_ge (val x) 1 with h3 | h3
  · -- `r = a - 1/2`
    obtain ⟨M, hM, hM1, hM2⟩ := mant_div hg 24 (by norm_num; linarith only [h2])
      (by norm_num; linarith only [h3])
    have hM1' : 2 ^ 23 < M := by
      by_contra hc
      have : M = 2 ^ 23 := by omega
      exact hs ⟨0, by rw [hM, this]; norm_num⟩
    have hr0 : 0 < M - 2 ^ 23 := by omega
    have c : ((M - 2 ^ 23 : ℕ) : ℝ) = M - 2 ^ 23 := by rw [Nat.cast_sub hM1]; norm_num
    have hr : ((M - 2 ^ 23 : ℕ) : ℝ) / 2 ^ 24 = val x - 1 / 2 := by rw [c, hM]; field_simp
    rw [show π * val x = π * (((M - 2 ^ 23 : ℕ) : ℝ) / 2 ^ 24) + π / 2 by rw [hr]; ring,
      cos_add_pi_div_two]
    refine GoodV.neg (goodSin (onGrid_frac (by omega) (by norm_num)) (by positivity)
      (by rw [hr]; linarith only [h3]) ?_)
    intro p hp he
    refine hnS (mode_hit cos_mode2 x hx hM hM1 hM2 (by norm_num) hp ?_)
    rw [← hM, ← he, hr]; norm_num
  · -- `cos(πa) = sin(π(a + 1/2))`
    obtain ⟨m, hm⟩ := int_mult hg h3
    rw [← sin_add_pi_div_two,
      show π * val x + π / 2 = π * (((m + 2 ^ 22 : ℕ) : ℝ) / 2 ^ 23) by rw [hm]; push_cast; ring]
    refine sin_mult fun h => hs ⟨(((m + 2 ^ 22) / 2 ^ 23 : ℕ) : ℤ) - 1, ?_⟩
    have hj : m + 2 ^ 22 = 2 ^ 23 * ((m + 2 ^ 22) / 2 ^ 23) :=
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm
    have hj' : (m : ℝ) + 2 ^ 22 = 2 ^ 23 * (((m + 2 ^ 22) / 2 ^ 23 : ℕ) : ℝ) := by
      exact_mod_cast hj
    rw [hm, Int.cast_sub, Int.cast_natCast, Int.cast_one, div_eq_iff (by positivity)]
    linarith only [hj']

end Mathri.Pi.F32.CR

namespace Mathri.TMD

open Mathri.Pi.F32.CR

/-- **The statement of the axiom `sinpif_tmd`, proved**, with no axiom beyond Lean's. -/
theorem sinpif_tmd_proved : PifTMD .sin sinpifHard := by
  intro x hx h0 _ hs
  split
  · rename_i y hy
    exact hard_word (Or.inl rfl) PiCells.sinCells_ok PiCells.sinCells_cover x hy
  · rename_i hy
    exact (goodV_sin _).1 (sinpi_good x hx h0 hs hy)

/-- **The statement of the axiom `cospif_tmd`, proved**, with no axiom beyond Lean's. -/
theorem cospif_tmd_proved : PifTMD .cos cospifHard := by
  intro x hx h0 _ hs
  split
  · rename_i y hy
    exact hard_word (Or.inr rfl) PiCells.cosCells_ok PiCells.cosCells_cover x hy
  · rename_i hy
    exact (goodV_cos _).1 (cospi_good x hx h0 hs hy)

end Mathri.TMD
