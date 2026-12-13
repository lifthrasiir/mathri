/-
The reduction of the binary64 `log2`. A finite `x > 0` below `2^-1022` is first scaled by `2^52`,
exactly, with `a = 1076` in place of `1024` (`l64Pre_spec`). The normal `x'` is then reduced through
its word as in the binary32 `log2` (`Mathri.Log2.l2_red_word`): `x' = 2^(q-1024)·z` with `z` in the
`j`-th interval (`l64_red`).
-/
module

public import Mathri.Log2.F64.Fn
public import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- The word of a normal positive binary64: positive, normal, finite, and worth `x`. -/
theorem l64_word {x : Binary64} (hx : Fin64 x) (h : 2 ^ (-1022 : ℤ) ≤ val x) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2047 * 2 ^ 52 ∧
      wordAbs (ExecFloat.Binary.toNatBits x) = val x := by
  have hw := toNatBits_lt64 x
  have hfin := (fin_iff_word64 x).1 hx
  have hpos : 0 < val x := lt_of_lt_of_le (by positivity) h
  have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    push Not at hc
    have := abs_val_lt_of_word (x := x) hc
    rw [abs_of_pos hpos] at this
    linarith
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hc
    push Not at hc
    have := (sign_word hx h0).2 hc
    linarith
  have hval : wordAbs (ExecFloat.Binary.toNatBits x) = val x := by
    rw [val_word hx h0]
    simp only [hs, ↓reduceIte, one_mul]
    rw [Nat.mod_eq_of_lt hs]
  refine ⟨by omega, by omega, hval⟩

/-- A positive binary64 is at least `2^-1074`. -/
theorem f64_pos_ge {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    (2 : ℝ) ^ (-1074 : ℤ) ≤ val x := by
  obtain ⟨m, e, hX, -, he⟩ := onGrid_val hx
  rw [hX] at hpos ⊢
  have hm : 0 < m := by
    by_contra hc
    push Not at hc
    have : (m : ℝ) ≤ 0 := by exact_mod_cast hc
    nlinarith [two_zpow_pos e]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    _ = 1 * 2 ^ e := (one_mul _).symm
    _ ≤ m * 2 ^ e := mul_le_mul_of_nonneg_right hm1 (two_zpow_pos e).le

set_option maxRecDepth 8000 in
/-- **The scaling.** On a finite `x > 0`, `l64Pre x = (x', a, flag)` with `x'` normal: `x' = x`,
`a = 1024` and no flag from `2^-1022` up; `x' = x·2^52`, `a = 1076` and the sign bit below. -/
theorem l64Pre_spec {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x)
    (hw63 : ExecFloat.Binary.toNatBits x < 2 ^ 63) :
    Fin64 (l64Pre x).1 ∧ 2 ^ (-1022 : ℤ) ≤ val (l64Pre x).1 ∧ Fin64 (l64Pre x).2.1 ∧
      ((val (l64Pre x).2.1 = 1024 ∧ val (l64Pre x).1 = val x ∧ (l64Pre x).2.2 = 0#64) ∨
        (val (l64Pre x).2.1 = 1076 ∧ val (l64Pre x).1 = val x * 2 ^ 52 ∧
          (l64Pre x).2.2 = 0x8000000000000000#64)) := by
  have hw := toNatBits_lt64 x
  have hn : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
  have hm : wMinN.toNat = 2 ^ 52 := rfl
  unfold l64Pre
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat
  · simp only [hs, ↓reduceIte]
    rw [hn, hm] at hs
    obtain ⟨f52, v52⟩ := of_decodes (w := w2p52) (q := 2 ^ 52) (by decide +kernel)
    obtain ⟨fa, va⟩ := of_decodes (w := w1076) (q := 1076) (by decide +kernel)
    push_cast at v52 va
    have hlt := abs_val_lt_of_word (x := x) (by omega)
    rw [abs_of_pos hpos] at hlt
    have hge := f64_pos_ge hx hpos
    have hf : Fin64 (x * d64 w2p52) := mul_fin hx f52 (by
      rw [v52, abs_mul, abs_of_pos hpos, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 52)]
      have : val x * 2 ^ 52 ≤ 2 ^ (-1022 : ℤ) * 2 ^ 52 :=
        mul_le_mul_of_nonneg_right hlt.le (by norm_num)
      exact this.trans (by norm_num))
    have hv : val (x * d64 w2p52) = val x * 2 ^ 52 := by
      rw [mul_exact hf ?_, v52]
      rw [v52]
      obtain ⟨m, e, hX, hm1, he⟩ := onGrid_val hx
      refine ⟨m, e + 52, ?_, hm1, by omega⟩
      rw [hX, zpow_add₀ (by norm_num), mul_assoc]; norm_num
    refine ⟨hf, ?_, fa, Or.inr ⟨va, hv, trivial⟩⟩
    rw [hv]
    calc (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ (-1074 : ℤ) * 2 ^ 52 := by norm_num
      _ ≤ val x * 2 ^ 52 := mul_le_mul_of_nonneg_right hge (by norm_num)
  · simp only [hs, ↓reduceIte]
    rw [hn, hm] at hs
    push Not at hs
    obtain ⟨fa, va⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
    push_cast at va
    refine ⟨hx, ?_, fa, Or.inl ⟨va, trivial, trivial⟩⟩
    have hc := (word_cmp hx (c := 2 ^ 52) le_rfl)
    have hw' : wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) := by unfold wordAbs; norm_num
    rw [hw'] at hc
    have hs' : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
      rw [Nat.mod_eq_of_lt hw63]; exact hs
    rcases lt_or_eq_of_le hs' with h1 | h1
    · have := hc.2.2 h1; rw [abs_of_pos hpos] at this; exact this.le
    · have := hc.2.1 h1.symm; rw [abs_of_pos hpos] at this; exact this.ge

/-- **The reduction** of a normal positive `x`. -/
theorem l64_red {x : Binary64} (hx : Fin64 x) (h : 2 ^ (-1022 : ℤ) ≤ val x) :
    ∃ q j zw : ℕ, 2 ≤ q ∧ q ≤ 2048 ∧ j < 128 ∧ wOff + j * 2 ^ 45 ≤ zw ∧
      zw < wOff + (j + 1) * 2 ^ 45 ∧
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52).toNat = q ∧
      (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45).setWidth 32).toNat % 128 = j ∧
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) -
        (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52) <<< 52) +
          0x4000000000000000#64).toNat = zw ∧
      wordAbs zw * 2 ^ ((q : ℤ) - 1024) = val x := by
  obtain ⟨h1, h2, hval⟩ := l64_word hx h
  obtain ⟨q, j, zw, hq1, hq2, hj, hz1, hz2, hk, hjj, hz, hv⟩ := l2_red_word _ h2
  exact ⟨q, j, zw, by omega, by omega, hj, hz1, hz2, hk, hjj, hz, by rw [hv, hval]⟩

end Mathri.Log2
