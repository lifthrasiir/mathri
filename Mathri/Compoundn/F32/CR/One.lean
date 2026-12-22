/-
`compoundnf` at `n = 1`: `(1 + x)^1 = 1 + x`, which the binary32 sum `1 + x` rounds once, for
`x < 2^25`; from `2^25` up (an ulp of `x` at least `4`), `1 + x` rounds to `x` itself, which also
keeps the sum away from the overflow (`cmOne_spec`). No axiom.

    x < 2^25  → 1 + x      (binary32)
    otherwise → x
-/
module

public import Mathri.Pow.Spec
public import Mathri.Pow.F32.Fn
public import Mathri.F32.Word
import Mathri.F32.Ops
import Mathri.F32.RoundNear
import Mathri.F32.Sign
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange
open Mathri.Pow (RN32 ofW32 ovf32 ovf32_def)

/-- `1` and `2^25` in binary32. -/
def wOne32 : Nat := 0x3f800000
def w2p25 : Nat := 0x4c000000

/-- The word of `compoundnf(x, 1)`. -/
noncomputable def cmOne (x : Binary32) : BitVec 32 :=
  if decide (x < (ExecFloat.Binary.ofNatBits w2p25 : Binary32)) then
    wordOf ((ExecFloat.Binary.ofNatBits wOne32 : Binary32) + x)
  else wordOf x

private theorem one_spec : Fin32 (ExecFloat.Binary.ofNatBits wOne32 : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits wOne32 : Binary32) = 1 := by
  have e : wOne32 = (if false = true then 2 ^ 31 else 0) + 127 * 2 ^ 23 + 0 := by
    simp only [Bool.false_eq_true, ite_false]; rfl
  obtain ⟨f, v⟩ := val32_ofNatBits_normal false 127 0 (by norm_num) (by norm_num) (by norm_num)
  rw [← e] at f v
  exact ⟨f, by rw [v]; norm_num⟩

private theorem p25_spec : Fin32 (ExecFloat.Binary.ofNatBits w2p25 : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits w2p25 : Binary32) = 2 ^ 25 := by
  have e : w2p25 = (if false = true then 2 ^ 31 else 0) + 152 * 2 ^ 23 + 0 := by
    simp only [Bool.false_eq_true, ite_false]; rfl
  obtain ⟨f, v⟩ := val32_ofNatBits_normal false 152 0 (by norm_num) (by norm_num) (by norm_num)
  rw [← e] at f v
  exact ⟨f, by rw [v]; norm_num⟩

private theorem ofW32_wordOf (x : Binary32) : ofW32 (wordOf x) = x := by
  show ExecFloat.Binary.ofNatBits (wordOf x).toNat = x
  rw [wordOf_toNat]
  exact ExecFloat.Binary.ofNatBits_toNatBits _

/-- From `2^25` up, a binary32 value absorbs any `0 ≤ d ≤ 1` added to it. -/
theorem roundAt_add_small {x : Binary32} (hx : Fin32 x) (h25 : (2 : ℝ) ^ 25 ≤ val x) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : Model.roundAt fmt (val x + d) = val x := by
  have hx0 : 0 < val x := lt_of_lt_of_le (by norm_num) h25
  set E := Int.log 2 (val x) with hE
  have hE1 : (2 : ℝ) ^ E ≤ val x := Int.zpow_log_le_self (by norm_num) hx0
  have hE2 : val x < (2 : ℝ) ^ (E + 1) := Int.lt_zpow_succ_log_self (by norm_num) (val x)
  have hE25 : 25 ≤ E := by
    have : (2 : ℝ) ^ (25 : ℤ) < 2 ^ (E + 1) := by
      have := lt_of_le_of_lt h25 hE2; exact_mod_cast this
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) E (by rwa [abs_of_pos hx0])
  have hK : (2 : ℝ) ^ E = 2 ^ (E - 23) * 2 ^ 23 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have hK1 : (2 : ℝ) ^ (E + 1) = 2 ^ (E - 23) * 2 ^ 24 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have hKp : (0 : ℝ) < 2 ^ (E - 23) := zpow_pos (by norm_num) _
  have hn24 : (n : ℝ) < 2 ^ 24 := by
    rw [hn, hK1] at hE2; nlinarith only [hE2, hKp]
  have hn0 : (0 : ℝ) ≤ n := by
    rw [hn] at hx0; nlinarith only [hx0, hKp]
  have hg : OnGrid ((n : ℝ) * 2 ^ (E - 23)) := by
    refine onGrid_of_int n (E - 23) ?_ (by omega)
    have : |(n : ℝ)| < 2 ^ 24 := by rw [abs_of_nonneg hn0]; exact hn24
    exact_mod_cast this
  have hK4 : (4 : ℝ) ≤ 2 ^ (E - 23) := by
    have : (2 : ℝ) ^ (2 : ℤ) ≤ 2 ^ (E - 23) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; exact this
  have h2 : (2 : ℝ) ^ (E - 23 + 25) = 2 ^ (E + 1) * 2 := by
    rw [show E - 23 + 25 = E + 1 + 1 by ring, zpow_add_one₀ (by norm_num)]
  have h1 : (1 : ℝ) ≤ 2 ^ (E + 1) := one_le_zpow₀ (by norm_num) (by omega)
  have hmul := roundAt_mul_of_binade (z := val x + d) (K := E - 23) (by omega)
    (by rw [show E - 23 + 23 = E by ring]; linarith only [hE1, hd0])
    (by rw [h2]; linarith only [hE2, hd1, h1])
  have e := roundAt_eq_of_near hmul hg (by
    rw [← hn, add_sub_cancel_left, abs_of_nonneg hd0]; linarith only [hd1, hK4])
  rw [e, hn]

/-- **`compoundnf(x, 1)`**: the word, below `2^31`, of `RN(1 + x)`, for finite `x > -1`. -/
theorem cmOne_spec {x : Binary32} (hx : Fin32 x) (hx1 : -1 < val x) :
    (cmOne x).toNat < 2 ^ 31 ∧ RN32 (ofW32 (cmOne x)) (1 + val x) := by
  obtain ⟨f1, v1⟩ := one_spec
  obtain ⟨f25, v25⟩ := p25_spec
  have hmax : |val x| ≤ 16777215 * 2 ^ (104 : ℤ) := by
    rw [← posMax_eq]; exact Model.abs_toReal_le_posMaxFinite_of_isFinite _ hx
  have hov : 1 + val x < ovf32 := by
    rw [ovf32_def]; have := (abs_le.1 hmax).2; norm_num at this ⊢; linarith only [this]
  have hpos : 0 < 1 + val x := by linarith only [hx1]
  have hrn : ∀ s : Binary32, Fin32 s → val s = Model.roundAt fmt (1 + val x) →
      (wordOf s).toNat < 2 ^ 31 ∧ RN32 (ofW32 (wordOf s)) (1 + val x) := by
    intro s hs hv
    refine ⟨?_, ⟨fun _ => ⟨by rw [ofW32_wordOf]; exact hs, by rw [ofW32_wordOf]; exact hv⟩,
      fun h => absurd h (not_le.2 (by rw [abs_of_pos hpos]; exact hov))⟩⟩
    rw [wordOf_toNat]
    by_contra hc
    have h0 := (val_word_sign s hs).2.1 (not_lt.1 hc)
    -- `1 + x ≥ 2^-149`, so its rounding is positive
    obtain ⟨m, e, hm, -, he⟩ := onGrid_val hx
    have hr : (2 : ℝ) ^ (-149 : ℤ) ≤ Model.roundAt fmt (1 + val x) := by
      have hg : OnGrid ((2 : ℝ) ^ (-149 : ℤ)) := ⟨1, -149, by simp, by norm_num, le_refl _⟩
      have h1 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 + val x := by
        -- `1 + x` is a positive multiple of `2^-149`
        have hv : 1 + val x = ((2 ^ 149 : ℤ) + m * 2 ^ (e + 149).toNat : ℤ) * 2 ^ (-149 : ℤ) := by
          rw [hm]; push_cast
          rw [add_mul, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1
          · norm_num
          · congr 1; rw [Int.toNat_of_nonneg (by omega)]; ring_nf
        rw [hv] at hpos ⊢
        have hp := zpow_pos (by norm_num : (0 : ℝ) < 2) (-149 : ℤ)
        have hk : (0 : ℝ) < ((2 ^ 149 : ℤ) + m * 2 ^ (e + 149).toNat : ℤ) :=
          (mul_pos_iff_of_pos_right hp).1 hpos
        have hk1 : (1 : ℝ) ≤ ((2 ^ 149 : ℤ) + m * 2 ^ (e + 149).toNat : ℤ) := by
          have : (0 : ℤ) < (2 ^ 149 : ℤ) + m * 2 ^ (e + 149).toNat := by exact_mod_cast hk
          exact_mod_cast this
        nlinarith only [hk1, hp]
      have := Model.roundAt_mono fmt h1
      rwa [roundAt_of_onGrid hg] at this
    have : (0 : ℝ) < 2 ^ (-149 : ℤ) := zpow_pos (by norm_num) _
    linarith only [hr, hv, h0, this]
  unfold cmOne
  by_cases h : val x < 2 ^ 25
  · rw [decide_eq_true ((lt_iff hx f25).2 (by rw [v25]; exact h))]
    simp only [ite_true]
    have hf : Fin32 ((ExecFloat.Binary.ofNatBits wOne32 : Binary32) + x) :=
      add_fin f1 hx (by rw [v1, abs_of_pos hpos]; norm_num; linarith only [h])
    exact hrn _ hf (by rw [add_val hf, v1])
  · rw [decide_eq_false (fun h' => h (by rw [← v25]; exact (lt_iff hx f25).1 h')),
]
    simp only [Bool.false_eq_true, ite_false]
    exact hrn x hx (by rw [add_comm, roundAt_add_small hx (not_lt.1 h) (by norm_num) le_rfl])

end Mathri.Compoundn
