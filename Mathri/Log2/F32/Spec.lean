/-
The binary32 `log2` (`Mathri.Log2.F32.Fn`) is faithful with no axiom (`l2Fn_faithful`), and correctly
rounded under `Mathri.TMD.log2f_tmd` with its hard cases as exceptions (`l2Fn_cr`).

On a positive finite `x ≠ 1` the kernel is within `Mathri.TMD.log2fB x` of `log2 x` (`l2Main`):
`|log2 x| ≥ 2^-25` there, so the `8η` of `l2Ker_spec` fits in the margin. At `x = 1` the kernel is
within `8η` of `0`, which rounds to `0 = log2 1`.
-/
import Mathri.Log2.F32.Kernel
import Mathri.Log2.F32.CR.TMD
import Mathri.F32.Sign
import Mathri.Exp2.F32.Spec

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Real-number facts -/

/-- A binary32 other than `1` is at least `2^-24` away from it. -/
theorem f32_sub_one {X : ℝ} (hX : F32.OnGrid X) (h1 : X ≠ 1) : (2 : ℝ) ^ (-24 : ℤ) ≤ |X - 1| := by
  obtain ⟨m, e, hm, hm1, -⟩ := hX
  have hm' : |(m : ℝ)| < 2 ^ 24 := by rw [← Int.cast_abs]; exact_mod_cast hm1
  by_cases he : e < -24
  · -- `|X| < 1/2`
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-25 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : |X| ≤ 2 ^ 24 * 2 ^ (-25 : ℤ) := by
      rw [hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
      exact mul_le_mul hm'.le h1 (by positivity) (by positivity)
    have h3 : (2 : ℝ) ^ 24 * 2 ^ (-25 : ℤ) = 1 / 2 := by norm_num
    rw [h3] at h2
    have h5 : (2 : ℝ) ^ (-24 : ℤ) ≤ 1 / 2 := by norm_num
    have h6 : 1 / 2 ≤ |X - 1| := by
      have := abs_sub_abs_le_abs_sub 1 X
      rw [abs_one, abs_sub_comm] at this; linarith
    generalize (2 : ℝ) ^ (-24 : ℤ) = c at h5 ⊢
    linarith
  · -- `X·2^24` is an integer
    push Not at he
    set N : ℤ := m * 2 ^ (e + 24).toNat - 2 ^ 24 with hN
    have hX' : X - 1 = N * 2 ^ (-24 : ℤ) := by
      rw [hm, hN]; push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), sub_mul, mul_assoc,
        ← zpow_add₀ (by norm_num)]
      norm_num
    have hN0 : N ≠ 0 := by
      intro h0; apply h1; rw [← sub_eq_zero, hX', h0]; simp
    have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN0
    rw [hX', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-24 : ℤ))]
    calc (2 : ℝ) ^ (-24 : ℤ) = 1 * 2 ^ (-24 : ℤ) := (one_mul _).symm
      _ ≤ |(N : ℝ)| * 2 ^ (-24 : ℤ) := mul_le_mul_of_nonneg_right hN1 (by positivity)

set_option maxRecDepth 8000 in
/-- `log2` of a positive finite binary32 is at most `150` in magnitude. -/
theorem abs_logb2_le {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    |Real.logb 2 (F32.val x)| ≤ 150 := by
  have hlo := f32_pos_ge hx hpos
  have hhi := F32.abs_val_lt x hx
  rw [abs_of_pos hpos] at hhi
  have e : ∀ n : ℤ, Real.logb 2 ((2 : ℝ) ^ n) = n := fun n => by
    have := Mathri.Real.logb2_mul_zpow (z := 1) (by norm_num) n
    rw [mul_one, Real.logb_one, add_zero] at this; exact this
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hlo
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hhi.le
  rw [e] at h1 h2
  rw [abs_le]; constructor <;> push_cast at h1 h2 <;> linarith

set_option maxRecDepth 8000 in
/-- A real within `2^-200` of `0` rounds to `0` in binary32. -/
theorem roundAt32_tiny {v : ℝ} (h : |v| ≤ 1 / 2 ^ 200) : Model.roundAt F32.fmt v = 0 := by
  have h1 := F32.round_nearest F32.onGrid_zero v
  rw [zero_sub, abs_neg] at h1
  have h2 : |Model.roundAt F32.fmt v| ≤ 2 / 2 ^ 200 := by
    have := abs_le_of_sub h1; linarith
  obtain ⟨m, e, hm, -, he⟩ := F32.onGrid_roundAt v
  rw [hm] at h2 ⊢
  by_contra hne
  have hm0 : m ≠ 0 := by rintro rfl; simp at hne
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm0
  have h3 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)] at h2
  have h4 : (2 : ℝ) ^ (-149 : ℤ) ≤ |(m : ℝ)| * 2 ^ e := by
    calc (2 : ℝ) ^ (-149 : ℤ) = 1 * 2 ^ (-149 : ℤ) := (one_mul _).symm
      _ ≤ |(m : ℝ)| * 2 ^ e := mul_le_mul hm1 h3 (by positivity) (by positivity)
  have h5 : (2 : ℝ) / 2 ^ 200 < 2 ^ (-149 : ℤ) := by norm_num
  generalize (2 : ℝ) ^ (-149 : ℤ) = c at h4 h5
  linarith

/-! ## The main path -/

/-- The kernel, rounded to binary32: finite, the rounding of the kernel's value, and either within
the axiom's margin of `log2 x` or, at `x = 1`, rounding to `0 = log2 1`. -/
theorem l2Main {W : L2Words} {c1 c2 c3 c4 c5 c6 c7 : ℚ} (hI : L2Inst W c1 c2 c3 c4 c5 c6 c7)
    {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    F32.Fin32 (rndF (l2KerF W x)) ∧
      F32.val (rndF (l2KerF W x)) = Model.roundAt F32.fmt (val (l2KerF W x)) ∧
      (F32.val x = 1 → Model.roundAt F32.fmt (val (l2KerF W x)) = 0) ∧
      (F32.val x ≠ 1 → |val (l2KerF W x) - Real.logb 2 (F32.val x)| ≤
        Mathri.TMD.log2fB (F32.val x)) := by
  obtain ⟨hf, hb⟩ := l2Ker_spec hI hx hpos
  set X := F32.val x with hXd
  set ℓ := Real.logb 2 X with hℓd
  set y := val (l2KerF W x) with hyd
  have hℓ150 : |ℓ| ≤ 150 := abs_logb2_le hx hpos
  have hη : η ≤ 1 / 2 ^ 1000 := by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη0 : 0 ≤ η := by positivity
  generalize η = E at hb hη hη0
  have hC : (if |X - 1| < 1 / 32 then (7 : ℝ) else 7 / 4) ≤ 7 := by split_ifs <;> norm_num
  have hb' : |y - ℓ| ≤ 7 * u * |ℓ| + 8 * E := by
    refine hb.trans ?_
    have hu : (0 : ℝ) ≤ u := by positivity
    have := mul_le_mul_of_nonneg_right hC (mul_nonneg hu (abs_nonneg ℓ))
    linarith
  have hy : |y| ≤ 2 ^ (127 : ℤ) := by
    have := abs_le_of_sub hb'
    have hu : u ≤ 1 := by norm_num
    have : 7 * u * |ℓ| ≤ 7 * 150 := by
      have := abs_nonneg ℓ; nlinarith
    have : (150 : ℝ) + 7 * 150 + 8 ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith
  obtain ⟨f', v'⟩ := rnd_spec hf hy
  refine ⟨f', v', fun h1 => ?_, fun h1 => ?_⟩
  · have hℓ0 : ℓ = 0 := by rw [hℓd, h1, Real.logb_one]
    apply roundAt32_tiny
    rw [hℓ0, sub_zero, abs_zero, mul_zero, zero_add] at hb'
    linarith
  · have hd := f32_sub_one (F32.onGrid_val hx) h1
    unfold Mathri.TMD.log2fB
    by_cases hn : |X - 1| < 1 / 32
    · simp only [hn, ↓reduceIte] at hb ⊢
      have hℓn := Mathri.Real.logb2_near hpos (by linarith [(abs_lt.1 hn).2])
      have hℓ0 : 139 / 100 * 2 ^ (-24 : ℤ) ≤ |ℓ| := by
        have := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 139 / 100); linarith
      rw [u_eq] at hb
      have h8 : 8 * E ≤ 1 / 9007199254740992 * |ℓ| := by
        have : (8 : ℝ) / 2 ^ 1000 ≤ 1 / 9007199254740992 * (139 / 100 * 2 ^ (-24 : ℤ)) := by
          norm_num
        nlinarith
      have e : (8 : ℝ) / 2 ^ 53 = 8 * (1 / 9007199254740992) := by norm_num
      rw [e]; linarith
    · simp only [hn, ↓reduceIte] at hb ⊢
      have hℓ0 := Mathri.Real.logb2_far hpos (not_lt.1 hn)
      rw [u_eq] at hb
      have h8 : 8 * E ≤ 1 / 4 * (1 / 9007199254740992) * |ℓ| := by
        have : (8 : ℝ) / 2 ^ 1000 ≤ 1 / 4 * (1 / 9007199254740992) * (1 / 32) := by norm_num
        nlinarith
      have e : (2 : ℝ) / 2 ^ 53 = 2 * (1 / 9007199254740992) := by norm_num
      rw [e]; linarith

/-! ## The whole function -/

/-- The words of the positive finite binary32 values. -/
theorem word_pos {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 := by
  obtain ⟨h1, h2, h3, h4⟩ := F32.val_word_sign x hx
  have hfw := (F32.fin_iff_word x).1 hx
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra h; push Not at h; linarith [h2 h]
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
    intro h; linarith [h4 h]
  omega

/-- The first test of the program holds exactly on the positive finite words. -/
theorem l2Test (ux : ℕ) (hw : ux < 2 ^ 32) :
    (BitVec.ofNat 32 ux - 1#32).toNat < (0x7f7fffff#32).toNat ↔ 1 ≤ ux ∧ ux < 0x7f800000 := by
  have c : (0x7f7fffff#32).toNat = 0x7f7fffff := rfl
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, c, Nat.mod_eq_of_lt hw]
  constructor
  · intro h
    by_contra h'
    rcases Nat.lt_or_ge ux 1 with h0 | h0
    · have : ux = 0 := by omega
      subst this; norm_num at h
    · have : 0x7f800000 ≤ ux := by omega
      have e : (2 ^ 32 - 1 % 2 ^ 32 + ux) % 2 ^ 32 = ux - 1 := by omega
      rw [e] at h; omega
  · rintro ⟨h1, h2⟩
    have e : (2 ^ 32 - 1 % 2 ^ 32 + ux) % 2 ^ 32 = ux - 1 := by omega
    rw [e]; omega

theorem xor_lt_one {a c : BitVec 32} (h : (a ^^^ c).toNat < (1#32).toNat) : a = c := by
  have h0 : a ^^^ c = 0#32 := BitVec.eq_of_toNat_eq (by simp at h ⊢; omega)
  have := congrArg (· ^^^ c) h0
  simpa [BitVec.xor_assoc] using this

/-- The ends and the non-finite inputs, for any kernel and exceptions. -/
theorem l2Shell_ends (ker : Binary32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) :
    Log2SpecEnds32 (l2Shell ker ex) := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  -- the test of the main path fails off the positive finite words
  have hmain : ∀ x : Binary32,
      ¬ (1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000) →
      ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x7f7fffff#32).toNat :=
    fun x h h' => h ((l2Test _ (hw x)).1 h')
  -- a word equal to that of a non-NaN constant is not a NaN
  have hne : ∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ∀ c : BitVec 32,
      (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
      ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ^^^ c).toNat < (1#32).toNat := by
    intro x hx c hc hlt
    have hxc := xor_lt_one hlt
    have : x = ExecFloat.Binary.ofNatBits c.toNat := by
      rw [← hxc, Mathri.Exp2.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [this, hc] at hx; exact Bool.false_ne_true hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx h0
    obtain ⟨-, -, h3, -⟩ := F32.val_word_sign x hx
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra h; exact h3 h h0
    have ht := hmain x (by omega)
    have ha : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (1#32).toNat := by
      rw [word_abs_toNat _ (hw x), hz]; decide
    unfold l2Shell; simp only [ht, ha, ite_false, ite_true]; rfl
  · intro x hx hneg
    obtain ⟨h1, -, h3, h4⟩ := F32.val_word_sign x hx
    have hs : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; push Not at h; linarith [h1 h]
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
      intro h; linarith [h4 h]
    have ht := hmain x (by omega)
    have ha : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (1#32).toNat := by
      rw [word_abs_toNat _ (hw x)]; simp only [BitVec.toNat_ofNat]; omega
    have hi : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ^^^ 0x7f800000#32).toNat <
        (1#32).toNat := by
      intro h
      have := congrArg BitVec.toNat (xor_lt_one h)
      rw [Mathri.Exp2.word32_toNat] at this
      simp only [BitVec.toNat_ofNat] at this; omega
    unfold l2Shell; simp only [ht, ha, hi, ite_false]; decide
  · intro x hx
    have hnf : ¬ F32.Fin32 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hnf ((F32.fin_iff_word x).2 h)
    have ht := hmain x (by have := hw x; omega)
    have ha : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (1#32).toNat := by
      rw [word_abs_toNat _ (hw x)]; simp only [BitVec.toNat_ofNat]; omega
    unfold l2Shell
    simp only [ht, ha, hne x hx 0x7f800000#32 (by decide), ite_false]
    decide
  · unfold l2Shell inf32; simp +decide only [ite_true, ite_false]
  · unfold l2Shell ninf32; simp +decide only [ite_false]

theorem l2F_ends (W : L2Words) (ex : List (BitVec 32 × BitVec 32)) : Log2SpecEnds32 (l2F W ex) :=
  l2Shell_ends _ ex

/-- The main path of the program on a positive finite input. -/
theorem l2Shell_pos (ker : Binary32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    l2Shell ker ex x =
      Mathri.Exp2.e2ExF ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndF (ker x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have ht := (l2Test _ hw).2 (word_pos hx hpos)
  unfold l2Shell; simp only [ht, ite_true]

theorem l2F_pos (W : L2Words) (ex : List (BitVec 32 × BitVec 32)) {x : Binary32}
    (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    l2F W ex x =
      Mathri.Exp2.e2ExF ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndF (l2KerF W x)) :=
  l2Shell_pos _ ex hx hpos

/-- **Faithful**, for any binary64 kernel within `e·|g x| + 8η` of a function `g` with `e ≤ 2^-26`,
`g 1 = 0`, and `2^-26 ≤ |g x| ≤ 150` at the other positive finite inputs, with no exceptions. -/
theorem l2Shell_faithful {ker : Binary32 → Binary64} {g : ℝ → ℝ} {e : ℝ} (he : e ≤ 1 / 2 ^ 26)
    (hg : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → |g (F32.val x)| ≤ 150 ∧
      (F32.val x = 1 → g (F32.val x) = 0) ∧ (F32.val x ≠ 1 → 1 / 2 ^ 26 ≤ |g (F32.val x)|))
    (hk : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → Fin64 (ker x) ∧
      |val (ker x) - g (F32.val x)| ≤ e * |g (F32.val x)| + 8 * η)
    {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    F32.Fin32 (l2Shell ker [] x) ∧
      |F32.val (l2Shell ker [] x) - g (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (g (F32.val x)) := by
  rw [l2Shell_pos _ [] hx hpos, zpow_zero, one_mul]
  simp only [Mathri.Exp2.e2ExF]
  obtain ⟨hf, hb⟩ := hk x hx hpos
  obtain ⟨hg150, hg1, hgne⟩ := hg x hx hpos
  set G := g (F32.val x) with hGd
  set y := val (ker x) with hyd
  have hη : η ≤ 1 / 2 ^ 1000 := by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη0 : 0 ≤ η := by positivity
  generalize η = E at hb hη hη0
  have hG0 := abs_nonneg G
  have heG : e * |G| ≤ 1 / 2 ^ 26 * 150 := mul_le_mul he hg150 hG0 (by norm_num)
  have hy : |y| ≤ 2 ^ (127 : ℤ) := by
    have := abs_le_of_sub hb
    have : (150 : ℝ) + 1 / 2 ^ 26 * 150 + 8 ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith
  obtain ⟨f', v'⟩ := rnd_spec hf hy
  refine ⟨f', ?_⟩
  rw [v']
  by_cases hx1 : F32.val x = 1
  · have hG : G = 0 := hg1 hx1
    have h0 : Model.roundAt F32.fmt y = 0 := by
      apply roundAt32_tiny
      rw [hG, sub_zero, abs_zero, mul_zero, zero_add] at hb
      linarith
    rw [h0, hG, sub_zero, abs_zero]
    obtain ⟨c, -, hu, -⟩ := F32.ulp_spec 0
    rw [hu]; positivity
  · refine F32.faithful (le_trans ?_ (half_ulp_rel G))
    have hlo := hgne hx1
    have h8 : 8 * E ≤ 1 / 2 ^ 26 * |G| := by
      have : (8 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 26 * (1 / 2 ^ 26) := by norm_num
      have := mul_le_mul_of_nonneg_left hlo (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 26)
      linarith
    have he' : e * |G| ≤ 1 / 2 ^ 26 * |G| := mul_le_mul_of_nonneg_right he hG0
    have e25 : (2 : ℝ) ^ (-25 : ℤ) * |G| = 1 / 2 ^ 26 * |G| + 1 / 2 ^ 26 * |G| := by
      rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 26 + 1 / 2 ^ 26 by norm_num]; ring
    rw [e25]
    linarith

/-- `log2` at the positive finite binary32 values, as `l2Shell_faithful` needs it. -/
theorem logb2_ok (x : Binary32) (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    |Real.logb 2 (F32.val x)| ≤ 150 ∧ (F32.val x = 1 → Real.logb 2 (F32.val x) = 0) ∧
      (F32.val x ≠ 1 → 1 / 2 ^ 26 ≤ |Real.logb 2 (F32.val x)|) := by
  refine ⟨abs_logb2_le hx hpos, fun h => by rw [h, Real.logb_one], fun h1 => ?_⟩
  have hd := f32_sub_one (F32.onGrid_val hx) h1
  by_cases hn : |F32.val x - 1| < 1 / 32
  · have hℓn := Mathri.Real.logb2_near hpos (by linarith [(abs_lt.1 hn).2])
    have : (1 / 2 ^ 26 : ℝ) ≤ 139 / 100 * 2 ^ (-24 : ℤ) := by norm_num
    have := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 139 / 100)
    linarith
  · have := Mathri.Real.logb2_far hpos (not_lt.1 hn)
    linarith [show (1 / 2 ^ 26 : ℝ) ≤ 1 / 32 by norm_num]

/-- **Faithful** without exceptions, with no axiom. -/
theorem l2Fn_faithful {W : L2Words} {c1 c2 c3 c4 c5 c6 c7 : ℚ} (hI : L2Inst W c1 c2 c3 c4 c5 c6 c7)
    (name : String) : Log2Spec32 (l2Fn W [] name).run 0 := by
  have hrun : (l2Fn W [] name).run = l2F W [] := funext (l2Fn_run W [] name)
  rw [hrun]
  refine ⟨fun x hx hpos => ?_, l2F_ends W []⟩
  rw [l2F_pos W [] hx hpos, zpow_zero, one_mul]
  simp only [Mathri.Exp2.e2ExF]
  obtain ⟨f', v', h1, hb⟩ := l2Main hI hx hpos
  refine ⟨f', ?_⟩
  rw [v']
  by_cases hx1 : F32.val x = 1
  · rw [h1 hx1, hx1, Real.logb_one, sub_zero, abs_zero]
    obtain ⟨c, -, hu, -⟩ := F32.ulp_spec 0
    rw [hu]; positivity
  · refine F32.faithful ((hb hx1).trans ?_)
    have h := half_ulp_rel (Real.logb 2 (F32.val x))
    unfold Mathri.TMD.log2fB
    have : ((if |F32.val x - 1| < 1 / 32 then (8 : ℝ) else 2) / 2 ^ 53) ≤ 2 ^ (-25 : ℤ) := by
      split_ifs <;> norm_num
    have := abs_nonneg (Real.logb 2 (F32.val x))
    nlinarith

/-- The program on the hard cases. -/
def l2HardOK (W : L2Words) (ex : List (BitVec 32 × BitVec 32)) (hard : List (ℕ × ℕ)) : Bool :=
  hard.all fun p =>
    ExecFloat.Binary.isFinite (ExecFloat.Binary.ofNatBits p.2 : Binary32) &&
    ExecFloat.Binary.toNatBits (l2F W ex (ExecFloat.Binary.ofNatBits p.1)) == p.2

/-- **Correctly rounded** with the hard cases as exceptions, given the axiom. -/
theorem l2Fn_cr {W : L2Words} {c1 c2 c3 c4 c5 c6 c7 : ℚ} (hI : L2Inst W c1 c2 c3 c4 c5 c6 c7)
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {hard : List (ℕ × ℕ)}
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.Log2fTMD hard) (hhard : l2HardOK W ex hard = true) :
    Log2Spec32CR (l2Fn W ex name).run := by
  have hrun : (l2Fn W ex name).run = l2F W ex := funext (l2Fn_run W ex name)
  rw [hrun]
  refine ⟨fun x hx hpos => ?_, l2F_ends W ex⟩
  have h := htmd x hx hpos
  cases hl : hard.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hl] at h
    rw [l2F_pos W ex hx hpos, Mathri.Exp2.e2ExF_skip]
    · obtain ⟨f', v', h1, hb⟩ := l2Main hI hx hpos
      refine ⟨f', v'.trans ?_⟩
      by_cases hx1 : F32.val x = 1
      · rw [h1 hx1, hx1, Real.logb_one]
        exact (Model.roundAt_zero F32.fmt).symm
      · have hB0 : 0 ≤ Mathri.TMD.log2fB (F32.val x) := by
          unfold Mathri.TMD.log2fB; split_ifs <;> positivity
        exact round_eq_of_tmd hB0 h (hb hx1)
    · intro p hp he
      have := List.all_eq_true.1 hex p hp
      rw [he, Mathri.Exp2.word32_toNat, hl] at this
      simp at this
  | some y =>
    rw [hl] at h
    have hm := List.all_eq_true.1 hhard _ (lookup_mem hl)
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨hyf, hval⟩ := hm
    rw [ExecFloat.Binary.ofNatBits_toNatBits] at hval
    have e : l2F W ex x = ExecFloat.Binary.ofNatBits y := by
      rw [← hval, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [e]
    exact ⟨hyf, h.symm⟩

end Mathri.Log2
