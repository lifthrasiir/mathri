/-
The exact results of the binary64 `log2p1_in`: in the main arm (`|x| ≥ 2^-25`), `1 + x = X + T`
exactly (`Mathri.Log1p.log1pT_spec`). When `X` has no fraction bits and `T = ±0` (`lpExactW`),
`1 + x = X` is a power of two and `log2`'s exact result on `X` (`Mathri.Log2.l64Pow2_spec`) is
`log2(1 + x)` (`lp_exact`). Conversely, at `x = 2^n - 1` the test holds (`lp_notExact`): below
`2^53`, `X = RN(2^n) = 2^n` and `T = 0`; from `2^53` on every binary64 is even, and `2^n - 1` odd.
-/
module

public import Mathri.Log2.F64.IN.Fn
public import Mathri.Log1p.F64.P0.Fn
public import Mathri.Log2p1.Spec
public import Mathri.F64.Word
import Mathri.Log2.F64.IN.Exact
import Mathri.Log2.F64.Spec
import Mathri.Log1p.F64.P0.Red
import Mathri.F64.Exact
import Mathri.F64.Sign
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The exact test's word: the fraction bits of `X` and the magnitude bits of `T`. -/
noncomputable def lpExactW (x : Binary64) : BitVec 64 :=
  (bits64 (Mathri.Log1p.log1pT x).1 &&& wFrac64) |||
    (bits64 (Mathri.Log1p.log1pT x).2 &&& 0x7fffffffffffffff#64)

private theorem or_lt_one {a b : BitVec 64} : (a ||| b).toNat < 1 ↔ a.toNat < 1 ∧ b.toNat < 1 := by
  rw [BitVec.toNat_or, Nat.lt_one_iff, Nat.or_eq_zero_iff, Nat.lt_one_iff, Nat.lt_one_iff]

/-- A normal positive `X`: `l64Pre` leaves it alone. -/
private theorem l64Pre_normal {X : Binary64} (hX : Fin64 X) (hp : 1 / 2 ^ 56 ≤ val X) :
    l64Pre X = (X, d64 w1024, 0#64) := by
  have hn := word_normal (x := X) (by rwa [abs_of_pos (lt_of_lt_of_le (by norm_num) hp)])
  have h63 := (word_pos64 hX (lt_of_lt_of_le (by norm_num) hp)).2
  unfold l64Pre
  rw [ite_eq_right_iff.mpr (fun k => absurd k ?_)]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 X), show wMinN.toNat = 2 ^ 52 from rfl]
  omega

private theorem tw_val {T : Binary64} (hT : Fin64 T) :
    (bits64 T &&& 0x7fffffffffffffff#64).toNat < 1 ↔ val T = 0 := by
  rw [Mathri.F64.and_mask, sp64_bits]
  constructor
  · intro h; exact (val_word_sign T hT).2.2.2 (by omega)
  · intro h; have := sp64_zero hT h; omega

/-- **The exact case**: the test gives `log2(1 + x)` exactly. -/
theorem lp_exact {x : Binary64} (hx : Fin64 x) (h1 : -1 + 1 / 2 ^ 53 ≤ val x)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (h : (lpExactW x).toNat < 1) :
    Fin64 (l64Pow2 (Mathri.Log1p.log1pT x).1 (d64 w1024)) ∧
      val (l64Pow2 (Mathri.Log1p.log1pT x).1 (d64 w1024)) = log2p1R (val x) := by
  obtain ⟨fX, fT, hs, hX0, -⟩ := Mathri.Log1p.log1pT_spec hx h1 hn
  obtain ⟨hf, ht⟩ := or_lt_one.1 h
  have hT0 := (tw_val fT).1 ht
  have hpos : 0 < val (Mathri.Log1p.log1pT x).1 := lt_of_lt_of_le (by norm_num) hX0
  have hP := l64Pre_normal fX (le_trans (by norm_num) hX0)
  have := l64Pow2_spec fX hpos (by rw [hP]; exact hf)
  rw [hP] at this
  refine ⟨this.1, ?_⟩
  rw [this.2, log2p1R, ← hs, hT0, add_zero]

/-- A binary64 from `2^53` on is even. -/
private theorem big_even {x : Binary64} (hx : Fin64 x) (hb : (2 : ℝ) ^ 53 ≤ val x) :
    ∃ k : ℤ, val x = 2 * k := by
  obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val hx) 53
    (by rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hb)]; exact_mod_cast hb)
  exact ⟨k, by rw [hk]; norm_num; ring⟩

set_option maxRecDepth 8000 in
/-- **Off the exact case**, `x` is no `2^n - 1`. -/
theorem lp_notExact {x : Binary64} (hx : Fin64 x) (h1 : -1 + 1 / 2 ^ 53 ≤ val x)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (h : ¬ (lpExactW x).toNat < 1) :
    ∀ n : ℤ, val x ≠ (2 : ℝ) ^ n - 1 := by
  intro n hxn
  apply h
  obtain ⟨fX, fT, hs, hX0, -⟩ := Mathri.Log1p.log1pT_spec hx h1 hn
  have hpos : 0 < val (Mathri.Log1p.log1pT x).1 := lt_of_lt_of_le (by norm_num) hX0
  have hP := l64Pre_normal fX (le_trans (by norm_num) hX0)
  have h2n : (2 : ℝ) ^ (-53 : ℤ) ≤ 2 ^ n := by
    have e : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    rw [e]; linarith only [h1, hxn]
  have hn53 : -53 ≤ n := (zpow_le_zpow_iff_right₀ (by norm_num)).1 h2n
  -- `T = 0` and `X = 2^n`
  suffices hT : val (Mathri.Log1p.log1pT x).2 = 0 by
    have hXv : val (Mathri.Log1p.log1pT x).1 = 2 ^ n := by
      rw [← add_zero (val (Mathri.Log1p.log1pT x).1), ← hT, hs, hxn]; ring
    refine or_lt_one.2 ⟨?_, (tw_val fT).2 hT⟩
    by_contra k
    have := l64_notPow2 fX hpos (by rw [hP]; exact k) n
    exact this hXv
  unfold Mathri.Log1p.log1pT at hs ⊢
  dsimp only at hs ⊢
  rw [sp64_absW] at hs ⊢
  by_cases hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4340000000000000
  · simp only [hb, ↓reduceIte] at hs ⊢
    -- `th = RN(1 + x) = 2^n`, so `tl = 1 + x - th = 0`
    obtain ⟨f1, v1⟩ := wOne64_spec
    have hg : OnGrid ((2 : ℝ) ^ n) := by
      have := onGrid_of_int 1 n (by norm_num) (by omega)
      simpa using this
    have hxb : |val x| < 2 ^ 53 := by
      have := (word_cmp hx (by norm_num)).1 hb
      unfold wordAbs at this; norm_num at this ⊢; exact this
    have e1 : ∀ a b : Binary64, Fin64 a → Fin64 b → val a + val b = 1 + val x →
        val (a + b) = 1 + val x := by
      intro a b fa fb hab
      obtain ⟨-, v⟩ := add_ok fa fb (by
        rw [hab, abs_le]; constructor <;> linarith only [(abs_lt.1 hxb).1, (abs_lt.1 hxb).2])
      rw [v, hab, hxn, show (1 : ℝ) + (2 ^ n - 1) = 2 ^ n by ring, roundAt_of_onGrid hg]
    have hth : val (if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 then d64 wOne64
        else x) + val (if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 then x
        else d64 wOne64) = 1 + val x := by
      split_ifs <;> rw [v1]; ring
    have := e1 _ _ (by split_ifs <;> assumption) (by split_ifs <;> assumption) hth
    linarith only [this, hs]
  · exfalso
    simp only [hb, ↓reduceIte] at hs
    have hxb : (2 : ℝ) ^ 53 ≤ |val x| := by
      have := word_ge hx (by norm_num) hb; unfold wordAbs at this; norm_num at this ⊢; exact this
    have hxp : (2 : ℝ) ^ 53 ≤ val x := by
      rcases le_or_gt 0 (val x) with k | k
      · rwa [abs_of_nonneg k] at hxb
      · rw [abs_of_neg k] at hxb; linarith only [hxb, h1]
    obtain ⟨k, hk⟩ := big_even hx hxp
    have h54 : 53 < n := by
      have : (2 : ℝ) ^ (53 : ℤ) < 2 ^ n := by
        rw [show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 by norm_num]; linarith only [hxp, hxn]
      exact (zpow_lt_zpow_iff_right₀ (by norm_num)).1 this
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = (j : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_one, hk] at hxn
    have : (2 * k : ℤ) = 2 ^ j * 2 - 1 := by exact_mod_cast hxn
    omega

end Mathri.Log2p1
