/-
A faithful rounding to binary32 in every mode: a binary64 `E` is first rounded to 24 bits on its word, to nearest
whatever the mode is (`n24`), then converted in the mode. An `E` within `2^-27·r` of a real `r > 0` gives a binary32
within an ulp of `r` (`n24_close`): the two binary32 around `r` have 24 bits, so neither step passes them. The
conversion alone would leave them where `r` is next to one of them and `E` on its other side.
-/
module

public import Mathri.Pow.Spec
public import Mathri.F64.Mode
import Mathri.Pow.F32.AnyMode.ClampErr
import Mathri.F32.EFT
import Mathri.F32.RoundUlp
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Pow.F32.Any

open Mathri.IR Mathri.Pow Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `E` rounded to 24 bits, ties up. -/
def n24 (E : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits E) + 0x10000000#64) &&& 0xffffffffe0000000#64).toNat

private theorem mask29 (u : BitVec 64) : (u &&& 0xffffffffe0000000#64).toNat = u.toNat / 2 ^ 29 * 2 ^ 29 := by
  have e : u &&& 0xffffffffe0000000#64 = (u >>> 29) <<< 29 := by
    rw [show 0xffffffffe0000000#64 = BitVec.allOnes 64 <<< 29 by decide]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, BitVec.getLsbD_ushiftRight]
    by_cases h : i < 29
    · simp [h]
    · simp [h, hi, show 29 + (i - 29) = i by omega, show i - 29 < 64 by omega]
  have := u.isLt
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

/-- Half a step above a value of 24 bits. -/
private theorem gap_up {g : ℕ} (h : g % 2 ^ 29 = 0) : wordAbs g * (1 + 1 / 2 ^ 25) ≤ wordAbs (g + 2 ^ 28) := by
  have e1 : (g + 2 ^ 28) % 2 ^ 52 = g % 2 ^ 52 + 2 ^ 28 := by omega
  have e2 : (g + 2 ^ 28) / 2 ^ 52 = g / 2 ^ 52 := by omega
  have b : g % 2 ^ 52 ≤ 2 ^ 52 := (Nat.mod_lt _ (by norm_num)).le
  unfold wordAbs
  rw [e1, e2, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (two_zpow_pos _).le
  have b' : ((g % 2 ^ 52 : ℕ) : ℝ) ≤ 2 ^ 52 := by exact_mod_cast b
  generalize g % 2 ^ 52 = a at b' ⊢
  push_cast
  linarith only [b']

/-- Half a step below one. -/
private theorem gap_down {f : ℕ} (h : f % 2 ^ 29 = 0) (h1 : 2 ^ 53 ≤ f) :
    wordAbs (f - 2 ^ 28) ≤ wordAbs f * (1 - 1 / 2 ^ 25) := by
  have b : f % 2 ^ 52 ≤ 2 ^ 52 := (Nat.mod_lt _ (by norm_num)).le
  have b' : ((f % 2 ^ 52 : ℕ) : ℝ) ≤ 2 ^ 52 := by exact_mod_cast b
  by_cases c : f % 2 ^ 52 = 0
  · have e1 : (f - 2 ^ 28) % 2 ^ 52 = 2 ^ 52 - 2 ^ 28 := by omega
    have e2 : f / 2 ^ 52 = (f - 2 ^ 28) / 2 ^ 52 + 1 := by omega
    unfold wordAbs
    rw [e1, e2, c, show (((f - 2 ^ 28) / 2 ^ 52 + 1 : ℕ) : ℤ) - 1075 = (((f - 2 ^ 28) / 2 ^ 52 : ℕ) : ℤ) - 1075 + 1 by
      push_cast; ring, zpow_add_one₀ (by norm_num)]
    have p := two_zpow_pos ((((f - 2 ^ 28) / 2 ^ 52 : ℕ) : ℤ) - 1075)
    generalize (2 : ℝ) ^ ((((f - 2 ^ 28) / 2 ^ 52 : ℕ) : ℤ) - 1075) = P at *
    norm_num
    linarith only [p]
  · have e1 : (f - 2 ^ 28) % 2 ^ 52 + 2 ^ 28 = f % 2 ^ 52 := by omega
    have e2 : (f - 2 ^ 28) / 2 ^ 52 = f / 2 ^ 52 := by omega
    have e1' : (((f - 2 ^ 28) % 2 ^ 52 : ℕ) : ℝ) + 2 ^ 28 = ((f % 2 ^ 52 : ℕ) : ℝ) := by exact_mod_cast e1
    unfold wordAbs
    rw [e2, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (two_zpow_pos _).le
    generalize f % 2 ^ 52 = a at b' e1' ⊢
    generalize (f - 2 ^ 28) % 2 ^ 52 = d at e1' ⊢
    push_cast
    linarith only [b', e1']

/-- `n·2^c` with at most 24 bits is the value of a word whose low 29 bits are zero. -/
private theorem grid_word {n : ℕ} {c : ℤ} (h0 : 1 ≤ n) (hn : n ≤ 2 ^ 24) (c0 : -149 ≤ c) (c1 : c ≤ 110) :
    ∃ f : ℕ, f % 2 ^ 29 = 0 ∧ 2 ^ 53 ≤ f ∧ f < 2 ^ 63 ∧ wordAbs f = n * 2 ^ c := by
  obtain ⟨L, l1, l2, l3⟩ : ∃ L, 2 ^ L ≤ n ∧ n < 2 ^ (L + 1) ∧ L ≤ 24 := by
    refine ⟨Nat.log2 n, Nat.log2_self_le (by omega), Nat.lt_log2_self, ?_⟩
    by_contra g
    have := Nat.log2_self_le (n := n) (by omega)
    have : 2 ^ 25 ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = c + L + 1023 := ⟨(c + L + 1023).toNat, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M, M = n * 2 ^ (52 - L) := ⟨_, rfl⟩
  have m1 : 2 ^ 52 ≤ M := by
    rw [hM, show (2 : ℕ) ^ 52 = 2 ^ L * 2 ^ (52 - L) by rw [← pow_add]; congr 1; omega]
    exact Nat.mul_le_mul_right _ l1
  have m2 : M < 2 ^ 53 := by
    rw [hM, show (2 : ℕ) ^ 53 = 2 ^ (L + 1) * 2 ^ (52 - L) by rw [← pow_add]; congr 1; omega]
    exact Nat.mul_lt_mul_of_pos_right l2 (by positivity)
  have m3 : M % 2 ^ 29 = 0 := by
    rcases Nat.lt_or_ge L 24 with g | g
    · rw [hM, show 52 - L = 29 + (23 - L) by omega, pow_add, Nat.mul_comm (2 ^ 29), ← Nat.mul_assoc]
      exact Nat.mul_mod_left _ _
    · have : n = 2 ^ 24 := le_antisymm hn (by rw [show L = 24 by omega] at l1; exact l1)
      rw [hM, this, show L = 24 by omega]
      norm_num
  refine ⟨e * 2 ^ 52 + (M - 2 ^ 52), by omega, by omega, by omega, ?_⟩
  unfold wordAbs
  rw [show (e * 2 ^ 52 + (M - 2 ^ 52)) % 2 ^ 52 = M - 2 ^ 52 by omega,
    show (e * 2 ^ 52 + (M - 2 ^ 52)) / 2 ^ 52 = e by omega, show 2 ^ 52 + (M - 2 ^ 52) = M by omega, he, hM]
  push_cast
  rw [← zpow_natCast (2 : ℝ) (52 - L), mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2
  omega

private theorem rndM_roundAt (m : Mode) {a : Binary64} (ha : Fin64 a) (h : |val a| ≤ F32.maxR) :
    F32.Fin32 (rndM m a) ∧ F32.val (rndM m a) = Model.roundAt F32.fmt (val a) m := by
  obtain ⟨h1, h2⟩ := Model.cast_finite_roundAt F32.fmt_ieee m ha h
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1, ?_⟩
  unfold rndM F32.val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

private theorem rnd_top (m : Mode) : rndM m (ExecFloat.Binary.ofNatBits (1151 * 2 ^ 52)) = (ExecFloat.Binary.ofNatBits 0x7f800000 : Binary32) ∨
    rndM m (ExecFloat.Binary.ofNatBits (1151 * 2 ^ 52)) = (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) := by
  cases m <;> decide +kernel

set_option maxRecDepth 8000 in
/-- **A faithful conversion in every mode.** -/
theorem n24_close (m : Mode) {E : Binary64} {r : ℝ} {p : ℤ} (hp : 0 ≤ p) (fE : Fin64 E)
    (lo : (2 : ℝ) ^ (-160 : ℤ) ≤ r) (h : |val E - r| ≤ 1 / 2 ^ 27 * r) (top : val E ≤ 2 ^ 128 * (1 + 1 / 2 ^ 26)) :
    Close32 (rndM m (n24 E)) r p := by
  have r0 : 0 < r := (two_zpow_pos _).trans_le lo
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have E0 : (2 : ℝ) ^ (-161 : ℤ) ≤ val E := by
    have : (2 : ℝ) ^ (-160 : ℤ) = 2 * 2 ^ (-161 : ℤ) := by norm_num
    linarith only [this, lo, h1, r0]
  obtain ⟨b1, b2, vE⟩ := pos_word fE (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) E0)
  set b := ExecFloat.Binary.toNatBits E with hb
  have w128 : wordAbs (1151 * 2 ^ 52) = 2 ^ 128 := by unfold wordAbs; norm_num
  -- the word of `n24 E`
  have b3 : b < 1151 * 2 ^ 52 + 2 ^ 28 := by
    by_contra c
    have a : wordAbs (1151 * 2 ^ 52 + 2 ^ 28) ≤ wordAbs b := by
      rcases Nat.lt_or_eq_of_le (not_lt.1 c) with g | g
      · exact (wordAbs_lt (by omega) g).le
      · rw [g]
    have g := gap_up (g := 1151 * 2 ^ 52) (by norm_num)
    rw [w128] at g
    rw [← vE] at a
    norm_num at g top a
    linarith only [a, g, top]
  have b4 : 800 * 2 ^ 52 ≤ b := by
    by_contra c
    have a := wordAbs_lt b2 (not_le.1 c)
    rw [← vE] at a
    have : wordAbs (800 * 2 ^ 52) ≤ 2 ^ (-161 : ℤ) := by unfold wordAbs; norm_num
    linarith only [a, this, E0]
  obtain ⟨N, hN⟩ : ∃ N, N = (b + 2 ^ 28) / 2 ^ 29 * 2 ^ 29 := ⟨_, rfl⟩
  have eN : n24 E = ExecFloat.Binary.ofNatBits N := by
    unfold n24
    rw [mask29, BitVec.toNat_add, BitVec.toNat_ofNat, ← hb, show (0x10000000#64).toNat = 2 ^ 28 from rfl,
      show (b % 2 ^ 64 + 2 ^ 28) % 2 ^ 64 = b + 2 ^ 28 by omega, hN]
  have n1 : N ≤ 1151 * 2 ^ 52 := by omega
  have n2 : 799 * 2 ^ 52 ≤ N := by omega
  have n3 : N % 2 ^ 29 = 0 := by omega
  obtain ⟨fN, vN⟩ : Fin64 (ExecFloat.Binary.ofNatBits N : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits N : Binary64) = wordAbs N := by
    have := val_ofNatBits_normal false (N / 2 ^ 52) (N % 2 ^ 52) (by omega) (by omega) (by omega)
    simp only [Bool.false_eq_true, ite_false, zero_add, one_mul] at this
    rw [show N / 2 ^ 52 * 2 ^ 52 + N % 2 ^ 52 = N by omega] at this
    exact this
  have N0 := wordAbs_pos N
  -- neither side is passed
  have up : ∀ g : ℕ, g % 2 ^ 29 = 0 → 2 ^ 53 ≤ g → r ≤ wordAbs g → wordAbs N ≤ wordAbs g := by
    intro g g1 g2 g3
    by_contra c
    have q : g < N := by
      by_contra q
      rcases Nat.lt_or_eq_of_le (not_lt.1 q) with s | s
      · exact c (wordAbs_lt (by omega) s).le
      · exact c (by rw [s])
    have a : wordAbs (g + 2 ^ 28) ≤ wordAbs b := by
      rcases Nat.lt_or_eq_of_le (show g + 2 ^ 28 ≤ b by omega) with s | s
      · exact (wordAbs_lt (by omega) s).le
      · rw [s]
    have d := (gap_up g1).trans a
    rw [← vE] at d
    clear a
    generalize wordAbs g = W at d g3
    linarith only [d, h2, g3, r0]
  have dn : ∀ f : ℕ, f % 2 ^ 29 = 0 → 2 ^ 53 ≤ f → wordAbs f ≤ r → wordAbs f ≤ wordAbs N := by
    intro f f1 f2 f3
    by_contra c
    have q : N < f := by
      by_contra q
      rcases Nat.lt_or_eq_of_le (not_lt.1 q) with s | s
      · exact c (wordAbs_lt (by omega) s).le
      · exact c (by rw [s])
    have a : wordAbs b < wordAbs (f - 2 ^ 28) := wordAbs_lt b2 (by omega)
    have d := a.trans_le (gap_down f1 f2)
    rw [← vE] at d
    have f0 := wordAbs_pos f
    generalize wordAbs f = W at d f3 f0
    linarith only [d, h1, f3, f0, r0]
  rw [eN]
  rcases Nat.lt_or_eq_of_le n1 with n4 | n4
  swap
  · -- next to `2^128`
    have a : 2 ^ 128 * (1 - 1 / 2 ^ 25) ≤ val E := by
      have d : wordAbs (1151 * 2 ^ 52 - 2 ^ 28) ≤ wordAbs b := by
        rcases Nat.lt_or_eq_of_le (show 1151 * 2 ^ 52 - 2 ^ 28 ≤ b by omega) with s | s
        · exact (wordAbs_lt (by omega) s).le
        · rw [s]
      rw [vE]
      refine le_trans (le_of_eq ?_) d
      unfold wordAbs; norm_num
    have l : 2 ^ 128 - 2 ^ 104 - 2 ^ 103 ≤ r := by
      norm_num at a h2 ⊢; linarith only [a, h2]
    have l' : r ≤ 2 ^ 128 + 2 ^ 103 := by
      norm_num at top h1 ⊢; linarith only [top, h1]
    rw [n4]
    rcases rnd_top m with e | e <;> rw [e]
    · exact inf_close hp l
    · exact max_close hp l l'
  have mx : wordAbs N ≤ F32.maxR := by
    have e : wordAbs (1151 * 2 ^ 52 - 2 ^ 29) = F32.maxR := by
      rw [F32.maxR, F32.posMax_eq]; unfold wordAbs; norm_num
    rw [← e]
    rcases Nat.lt_or_eq_of_le (show N ≤ 1151 * 2 ^ 52 - 2 ^ 29 by omega) with s | s
    · exact (wordAbs_lt (by omega) s).le
    · rw [s]
  obtain ⟨fz, vz⟩ := rndM_roundAt m fN (by rw [vN, abs_of_pos N0]; exact mx)
  rw [vN] at vz
  -- the two neighbours
  obtain ⟨c, c0, hu, c1, c2⟩ := F32.ulp_spec r
  rw [abs_of_pos r0] at c1 c2
  have c3 : c ≤ 110 := by
    by_contra g
    have a : (2 : ℝ) ^ (c - 1 + 24) ≤ r := by
      by_contra s
      have := F32.ulp_le_pow (v := r) (E := c + 22) r0.ne' (by
        rw [abs_of_pos r0, show c + 22 + 1 = c - 1 + 24 by ring]; exact not_le.1 s) (by omega)
      rw [hu] at this
      have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
      omega
    have b : (2 : ℝ) ^ (130 : ℤ) ≤ 2 ^ (c - 1 + 24) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at b top h1
    linarith only [a, b, top, h1]
  have P := two_zpow_pos c
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊r / 2 ^ c⌋₊ := ⟨_, rfl⟩
  have q1 : (n : ℝ) * 2 ^ c ≤ r := by
    rw [hn]; exact (le_div_iff₀ P).1 (Nat.floor_le (div_nonneg r0.le P.le))
  have q2 : r ≤ ((n + 1 : ℕ) : ℝ) * 2 ^ c := by
    rw [hn]; push_cast; exact ((div_lt_iff₀ P).1 (Nat.lt_floor_add_one _)).le
  have q3 : n + 1 ≤ 2 ^ 24 := by
    have : (n : ℝ) < 2 ^ 24 := by
      have : (n : ℝ) * 2 ^ c < 2 ^ 24 * 2 ^ c := by
        refine q1.trans_lt (c1.trans_eq ?_)
        rw [zpow_add₀ (by norm_num), mul_comm]; norm_num
      exact lt_of_mul_lt_mul_right this P.le
    exact_mod_cast this
  have onG : ∀ k : ℕ, k ≤ 2 ^ 24 → Model.roundAt F32.fmt ((k : ℝ) * 2 ^ c) m = (k : ℝ) * 2 ^ c := by
    intro k hk
    have := F32.onGrid_of_int_le (k : ℤ) c (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk) c0
    rw [Int.cast_natCast] at this
    exact Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 this) m
  have Gz : F32.val (rndM m (ExecFloat.Binary.ofNatBits N)) ≤ ((n + 1 : ℕ) : ℝ) * 2 ^ c := by
    obtain ⟨g, g1, g2, -, g4⟩ := grid_word (n := n + 1) (c := c) (by omega) q3 c0 c3
    rw [vz, ← onG _ q3]
    exact Model.roundAt_mono F32.fmt ((up g g1 g2 (by rw [g4]; exact q2)).trans_eq g4) m
  have Fz : (n : ℝ) * 2 ^ c ≤ F32.val (rndM m (ExecFloat.Binary.ofNatBits N)) := by
    rw [vz, ← onG n (by omega)]
    refine Model.roundAt_mono F32.fmt ?_ m
    by_cases s : n = 0
    · rw [s, Nat.cast_zero, zero_mul]; exact N0.le
    · obtain ⟨f, f1, f2, -, f4⟩ := grid_word (n := n) (c := c) (by omega) (by omega) c0 c3
      exact f4.symm.trans_le (dn f f1 f2 (by rw [f4]; exact q1))
  refine .inl ⟨fz, ?_⟩
  have s : |F32.val (rndM m (ExecFloat.Binary.ofNatBits N)) - r| ≤ 2 ^ c := by
    push_cast at Gz q2
    rw [abs_le]; constructor <;> linarith only [Gz, Fz, q1, q2]
  rw [hu]
  exact s.trans (le_mul_of_one_le_left P.le (one_le_zpow₀ (by norm_num) hp))

end Mathri.Pow.F32.Any
