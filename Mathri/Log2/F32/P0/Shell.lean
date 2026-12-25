/-
The shell of the binary32 `log2` and `log` `p0` programs with the last rounding
`Mathri.F32.rndBIR` (`l2ShellBIR`): `Mathri.Log2.l2ShellWIR` with the conversion in round-to-nearest
and the rounding on the words in the other modes. Its model `l2ShellR R` takes any last rounding
`R` (`l2ShellBIR_evalM`: `R = Mathri.F32.rndBF m` in the mode `m`). `l2ShellR_ends`: the ends and
the non-finite inputs do not round; `l2ShellR_faithful`: faithful in every mode for a kernel within
`e·|g x| + 16η` of `g` and a last rounding at least as close as `RN`, as
`Mathri.Log2.l2ShellW_faithful`.
-/
module

public import Mathri.Log2.F32.AnyMode.Fn
public import Mathri.Log2.Spec
public import Mathri.F32.RndB
import Mathri.Log2.F32.Spec
import Mathri.F32.Decode
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (word_abs_toNat inf32 ninf32)

set_option exponentiation.threshold 2000

/-- `l2ShellW` with the last rounding `R`. -/
def l2ShellR (R : Binary64 → Binary32) (ker : Binary32 → Binary64) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x7f7fffff#32).toNat then
    if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x3f800000#32 then ExecFloat.Binary.ofNatBits 0
    else R (ker x)
  else if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (1#32).toNat then
    ExecFloat.Binary.ofNatBits (0xff800000#32).toNat
  else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 then
    ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The MathriIR of `l2ShellR`: `l2ShellWIR` with the last rounding `Mathri.F32.rndBIR`. -/
def l2ShellBIR (ker : Exp [.u32, .f32] .f64) : Exp [.f32] .f32 :=
  .note (.rem "Positive finite x: round the binary64 kernel")
    <| .note (.rem "value; +0 at x = 1. Else -inf at x = +-0, +inf at")
    <| .note (.rem "+inf, NaN for x < 0 and NaN.")
  <| .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
    (.ite (.eq (v# 0) (.word 0x3f800000#32)) (.f32 0) (F32.rndBIR ker))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32))
      (.flag .divByZero (v# 1) (.ofBits (.word 0xff800000#32)))
      (.ite (.eq (v# 0) (.word 0x7f800000#32))
        (.ofBits (.word 0x7f800000#32))
        (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))))

theorem l2ShellBIR_evalM (m : Mode) {ker : Exp [.u32, .f32] .f64} {kerF : Binary32 → Binary64}
    (hk : ∀ (ux : BitVec 32) (x : Binary32),
      ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerF x)
    (x : Binary32) :
    (l2ShellBIR ker).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      l2ShellR (F32.rndBF m) kerF x := by
  unfold l2ShellBIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.rndBIR_evalM, hk]
  rfl

/-- The ends and the non-finite inputs, for any kernel and last rounding. -/
theorem l2ShellR_ends (R : Binary64 → Binary32) (ker : Binary32 → Binary64) :
    Log2SpecEnds32 (l2ShellR R ker) := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hmain : ∀ x : Binary32,
      ¬ (1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000) →
      ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x7f7fffff#32).toNat :=
    fun x h h' => h ((l2Test _ (hw x)).1 h')
  have hne : ∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ∀ c : BitVec 32,
      (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
      ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
    intro x hx c hc hxc
    have : x = ExecFloat.Binary.ofNatBits c.toNat := by
      rw [← hxc, Mathri.F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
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
    unfold l2ShellR; simp only [ht, ha, ite_false, ite_true]; rfl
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
    have hi : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [Mathri.F32.word32_toNat] at this
      simp only [BitVec.toNat_ofNat] at this; omega
    unfold l2ShellR; simp only [ht, ha, hi, ite_false]; decide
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
    unfold l2ShellR
    simp only [ht, ha, hne x hx 0x7f800000#32 (by decide), ite_false]
    decide
  · unfold l2ShellR inf32; simp +decide only [ite_true, ite_false]
  · unfold l2ShellR ninf32; simp +decide only [ite_false]

/-- The main path of the shell on a positive finite input. -/
private theorem l2ShellR_pos (R : Binary64 → Binary32) (ker : Binary32 → Binary64) {x : Binary32}
    (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    l2ShellR R ker x =
      if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x3f800000#32 then
        ExecFloat.Binary.ofNatBits 0
      else R (ker x) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have ht := (l2Test _ hw).2 (word_pos hx hpos)
  unfold l2ShellR; simp only [ht, ite_true]

/-- **Faithful in every mode**, for any binary64 kernel within `e·|g x| + 16η` of a function `g`
with `e ≤ 2^-26`, `g 1 = 0`, and `2^-26 ≤ |g x| ≤ 150` at the other positive finite inputs, and a
last rounding `R` at least as close as `RN` up to the largest finite binary32. -/
theorem l2ShellR_faithful {R : Binary64 → Binary32}
    (hR : ∀ y : Binary64, Fin64 y → |val y| ≤ (Model.posMaxFinite F32.fmt).toReal →
      F32.Fin32 (R y) ∧ |F32.val (R y) - val y| ≤ |Model.roundAt F32.fmt (val y) - val y|)
    {ker : Binary32 → Binary64} {g : ℝ → ℝ} {e : ℝ} (he : e ≤ 1 / 2 ^ 26)
    (hg : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → |g (F32.val x)| ≤ 150 ∧
      (F32.val x = 1 → g (F32.val x) = 0) ∧ (F32.val x ≠ 1 → 1 / 2 ^ 26 ≤ |g (F32.val x)|))
    (hk : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → Fin64 (ker x) ∧
      |val (ker x) - g (F32.val x)| ≤ e * |g (F32.val x)| + 16 * η)
    {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    F32.Fin32 (l2ShellR R ker x) ∧
      |F32.val (l2ShellR R ker x) - g (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (g (F32.val x)) := by
  rw [l2ShellR_pos _ _ hx hpos, zpow_zero, one_mul]
  obtain ⟨hg150, hg1, hgne⟩ := hg x hx hpos
  obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  split_ifs with h1
  · -- `x = 1`: `+0`
    have hx1 : F32.val x = 1 := by
      have hb : ExecFloat.Binary.toNatBits x = 0x3f800000 := by
        have := congrArg BitVec.toNat h1
        rwa [Mathri.F32.word32_toNat] at this
      obtain ⟨-, hv⟩ := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      rw [← hb, ExecFloat.Binary.ofNatBits_toNatBits] at hv
      rw [hv]; norm_num
    refine ⟨hzf, ?_⟩
    rw [hzv, hg1 hx1]; push_cast; rw [sub_zero, abs_zero]
    obtain ⟨c, -, hu, -⟩ := F32.ulp_spec 0
    rw [hu]; positivity
  obtain ⟨hf, hb⟩ := hk x hx hpos
  set G := g (F32.val x) with hGd
  set y := val (ker x) with hyd
  have hη : η ≤ 1 / 2 ^ 1000 := by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη0 : 0 ≤ η := by positivity
  generalize η = E at hb hη hη0
  have hG0 := abs_nonneg G
  have heG : e * |G| ≤ 1 / 2 ^ 26 * 150 := mul_le_mul he hg150 hG0 (by norm_num)
  have hy : |y| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [F32.posMax_eq]
    have := abs_le_of_sub hb
    have : (150 : ℝ) + 1 / 2 ^ 26 * 150 + 16 ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    linarith
  obtain ⟨f', hw⟩ := hR _ hf hy
  refine ⟨f', F32.faithful_of_le hw ?_⟩
  by_cases hx1 : F32.val x = 1
  · have hG : G = 0 := hg1 hx1
    rw [hG] at hb ⊢
    rw [sub_zero, abs_zero, mul_zero, zero_add] at hb
    obtain ⟨c, hc, hu, -⟩ := F32.ulp_spec 0
    rw [sub_zero, hu]
    have h1 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
    have h2 : 16 * (1 : ℝ) / 2 ^ 1000 ≤ 2 ^ (-149 : ℤ) / 2 := by norm_num
    generalize (2 : ℝ) ^ (-149 : ℤ) = P at h1 h2
    generalize (2 : ℝ) ^ c = Q at h1 ⊢
    linarith
  · refine le_trans ?_ (F32.half_ulp_rel G)
    have hlo := hgne hx1
    have h8 : 16 * E ≤ 1 / 2 ^ 26 * |G| := by
      have : (16 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 26 * (1 / 2 ^ 26) := by norm_num
      have := mul_le_mul_of_nonneg_left hlo (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 26)
      linarith
    have he' : e * |G| ≤ 1 / 2 ^ 26 * |G| := mul_le_mul_of_nonneg_right he hG0
    have e25 : (2 : ℝ) ^ (-25 : ℤ) * |G| = 1 / 2 ^ 26 * |G| + 1 / 2 ^ 26 * |G| := by
      rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 26 + 1 / 2 ^ 26 by norm_num]; ring
    rw [e25]
    linarith

/-- `Mathri.F32.rndBF m` meets the hypothesis of `l2ShellR_faithful`. -/
theorem l2_rndBF_ok (m : Mode) (y : Binary64) (hy : Fin64 y)
    (hr : |val y| ≤ (Model.posMaxFinite F32.fmt).toReal) :
    F32.Fin32 (F32.rndBF m y) ∧
      |F32.val (F32.rndBF m y) - val y| ≤ |Model.roundAt F32.fmt (val y) - val y| :=
  F32.rndBF_spec m hy hr

end Mathri.Log2
