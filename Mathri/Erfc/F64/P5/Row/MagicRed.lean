/-
Cells centred on the multiples of `2^-k` for a binary64 `x` of either sign, chosen by one addition to
nearest, as `Mathri.Erf.F32.MagicRed` for binary32:

    s = x + M,   M = 1.5·2^(52-k)        `mag64S`
    i = word(s) - (word(M) - J)          `mag64I`: the cell, `j + J` for `x ≈ j·2^-k`
    t = s - M                            `mag64T`, `j·2^-k`, exact
    x - t                                exact, at most `2^-(k+1)` in magnitude

`magic_red64`: one unsigned comparison `i < N` gives all of it, the finiteness of `x` included.
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.F64.Scale
import Mathri.F64.Word
import FloatLib.Floats.Formats.BinaryInterchange.Configured.MixedError.Rounding

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `1.5·2^(52-k)`. -/
def mag64W (k : ℕ) : ℕ := (1075 - k) * 2 ^ 52 + 2 ^ 51

/-- `1.5·2^(52-k)`. -/
def mag64M (k : ℕ) : Binary64 := ExecFloat.Binary.ofNatBits (mag64W k)

/-- `x + M`. -/
def mag64S (k : ℕ) (x : Binary64) : Binary64 := x + mag64M k

/-- The multiple of `2^-k` nearest to `x`. -/
def mag64T (k : ℕ) (x : Binary64) : Binary64 := mag64S k x - mag64M k

/-- The cell of `x`, from `0`. -/
def mag64I (k J : ℕ) (x : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mag64S k x)) - BitVec.ofNat 64 (mag64W k - J)

private theorem half_of_nearest {a δ : ℝ} (h1 : |a| ≤ |a + δ|) (h2 : |a| ≤ |a - δ|) (hδ : 0 < δ) :
    |a| ≤ δ / 2 := by
  rcases abs_cases a with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases abs_cases (a + δ) with ⟨e1, h3⟩ | ⟨e1, h3⟩ <;>
    rcases abs_cases (a - δ) with ⟨e2, h4⟩ | ⟨e2, h4⟩ <;> linarith only [e, h, e1, h3, e2, h4, h1, h2, hδ]

private theorem onGrid_near {X T δ : ℝ} (hX : OnGrid X) (hT : OnGrid T) (hd : |X - T| ≤ δ / 2)
    (h : T = 0 ∨ δ ≤ |T|) : OnGrid (X - T) := by
  rcases h with rfl | h
  · rwa [sub_zero]
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  rcases abs_cases T with ⟨e, h0⟩ | ⟨e, h0⟩
  · rw [← sterbenz hX hT (by linarith only [d2, e, h, h0]) (by linarith only [d1, e, h])]
    exact onGrid_roundAt _
  · have : X - T = -(-X - -T) := by ring
    rw [this, ← sterbenz (onGrid_neg hX) (onGrid_neg hT)
      (by linarith only [d1, e, h, h0]) (by linarith only [d2, e, h])]
    exact onGrid_neg (onGrid_roundAt _)

/-- **The reduction.** -/
theorem magic_red64 {k J N : ℕ} (hk : k = 4 ∨ k = 5) (hJ : J ≤ 2 ^ 10) (hN : N ≤ 2 ^ 11)
    {x : Binary64} (h : (mag64I k J x).toNat < N) :
    Fin64 x ∧ Fin64 (mag64T k x) ∧ val (mag64T k x) = (((mag64I k J x).toNat : ℤ) - J : ℤ) / 2 ^ k ∧
      |val x - (((mag64I k J x).toNat : ℤ) - J : ℤ) / 2 ^ k| ≤ 1 / 2 ^ (k + 1) ∧
      Fin64 (x - mag64T k x) ∧
      val (x - mag64T k x) = val x - (((mag64I k J x).toNat : ℤ) - J : ℤ) / 2 ^ k := by
  set n := (mag64I k J x).toNat with hn
  set j : ℤ := (n : ℤ) - J with hj
  have hw := toNatBits_lt64 (mag64S k x)
  have hW : mag64W k < 2 ^ 63 ∧ 2 ^ 62 ≤ mag64W k := by
    unfold mag64W; rcases hk with rfl | rfl <;> norm_num
  have hs : ExecFloat.Binary.toNatBits (mag64S k x) = mag64W k - J + n := by
    have : n = (ExecFloat.Binary.toNatBits (mag64S k x) + (2 ^ 64 - (mag64W k - J))) % 2 ^ 64 := by
      rw [hn, mag64I, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    omega
  have hE : ExecFloat.Binary.toNatBits (mag64S k x) / 2 ^ 52 % 2048 = 1075 - k := by
    rw [hs]; unfold mag64W; rcases hk with rfl | rfl <;> omega
  have hF : ExecFloat.Binary.toNatBits (mag64S k x) % 2 ^ 52 = 2 ^ 51 - J + n := by
    rw [hs]; unfold mag64W; rcases hk with rfl | rfl <;> omega
  have hsf : Fin64 (mag64S k x) := (fin_iff_word64 _).2 (by rw [hE]; omega)
  have hsv : val (mag64S k x) = ((6755399441055744 + j : ℤ) : ℝ) * 2 ^ (-(k : ℤ)) := by
    rw [val_of_word _ hsf (by rw [hE]; omega), hE, hF, ite_eq_right (by rw [hs]; omega), one_mul]
    congr 1
    · have : ((2 ^ 52 + (2 ^ 51 - J + n) : ℕ) : ℤ) = 6755399441055744 + j := by omega
      exact_mod_cast this
    · congr 1; rcases hk with rfl | rfl <;> norm_num
  obtain ⟨hMf, hMv⟩ : Fin64 (mag64M k) ∧ val (mag64M k) = 6755399441055744 * 2 ^ (-(k : ℤ)) := by
    rcases hk with rfl | rfl
    · obtain ⟨f, v⟩ := of_decodes (w := mag64W 4) (q := 422212465065984) (by decide +kernel)
      exact ⟨f, by unfold mag64M; rw [v]; push_cast; norm_num⟩
    · obtain ⟨f, v⟩ := of_decodes (w := mag64W 5) (q := 211106232532992) (by decide +kernel)
      exact ⟨f, by unfold mag64M; rw [v]; push_cast; norm_num⟩
  have hxf : Fin64 x := (ExecFloat.Binary.isFinite_of_isFinite_add hsf).1
  have hp : (0 : ℝ) < 2 ^ (-(k : ℤ)) := two_zpow_pos _
  have hpk : (2 : ℝ) ^ (-(k : ℤ)) = 1 / 2 ^ k := by rw [zpow_neg, zpow_natCast, one_div]
  have hjb : -1024 ≤ j ∧ j < 2048 := by omega
  have grid : ∀ i : ℤ, |i| < 2 ^ 53 → OnGrid ((i : ℝ) * 2 ^ (-(k : ℤ))) := fun i hi =>
    onGrid_of_int i _ hi (by omega)
  have hsr : val (mag64S k x) = Model.roundAt fmt (val x + val (mag64M k)) := add_val hsf
  -- the distance
  have hd : |val x - j / 2 ^ k| ≤ 1 / 2 ^ (k + 1) := by
    have g1 := round_nearest (grid (6755399441055744 + j + 1) (by rw [abs_lt]; omega)) (val x + val (mag64M k))
    have g2 := round_nearest (grid (6755399441055744 + j - 1) (by rw [abs_lt]; omega)) (val x + val (mag64M k))
    rw [← hsr, hsv, hMv] at g1 g2
    have := half_of_nearest (a := ((6755399441055744 + j : ℤ) : ℝ) * 2 ^ (-(k : ℤ)) -
        (val x + 6755399441055744 * 2 ^ (-(k : ℤ)))) (δ := 2 ^ (-(k : ℤ)))
      (g1.trans (le_of_eq (by congr 1; push_cast; ring)))
      (g2.trans (le_of_eq (by congr 1; push_cast; ring))) hp
    rw [abs_sub_comm]
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · congr 1; rw [hpk]; push_cast; ring
    · rw [hpk, pow_succ]; field_simp
  -- `s - M`
  have hgj : OnGrid ((j : ℝ) * 2 ^ (-(k : ℤ))) := grid j (by rw [abs_lt]; omega)
  have e1 : val (mag64S k x) - val (mag64M k) = (j : ℝ) * 2 ^ (-(k : ℤ)) := by
    rw [hsv, hMv]; push_cast; ring
  have hp1 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by rw [hpk]; exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hjr : |(j : ℝ)| ≤ 2048 := by
    rw [abs_le]; constructor
    · have : (-1024 : ℝ) ≤ j := by exact_mod_cast hjb.1
      linarith only [this]
    · have : (j : ℝ) < 2048 := by exact_mod_cast hjb.2
      exact this.le
  have hjp : |(j : ℝ) * 2 ^ (-(k : ℤ))| ≤ 2048 := by
    rw [abs_mul, abs_of_pos hp]
    calc |(j : ℝ)| * 2 ^ (-(k : ℤ)) ≤ 2048 * 1 := mul_le_mul hjr hp1 hp.le (by norm_num)
      _ = 2048 := by norm_num
  have htf : Fin64 (mag64T k x) := sub_fin hsf hMf (by rw [e1]; exact hjp.trans (by norm_num))
  have htv : val (mag64T k x) = j * 2 ^ (-(k : ℤ)) := by
    unfold mag64T; rw [sub_exact htf (by rw [e1]; exact hgj), e1]
  have ek : (j : ℝ) * 2 ^ (-(k : ℤ)) = j / 2 ^ k := by rw [hpk]; ring
  -- `x - t`
  have hg : OnGrid (val x - val (mag64T k x)) := by
    refine onGrid_near (onGrid_val hxf) (onGrid_val htf) (δ := 2 ^ (-(k : ℤ))) ?_ ?_
    · rw [htv, ek]; refine hd.trans (le_of_eq ?_); rw [hpk, pow_succ]; field_simp
    · rw [htv]
      by_cases h0 : j = 0
      · left; rw [h0]; simp
      · right; rw [abs_mul, abs_of_pos hp]
        have : (1 : ℝ) ≤ |(j : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
        exact le_mul_of_one_le_left hp.le this
  have hf : Fin64 (x - mag64T k x) := sub_fin hxf htf (by
    rw [htv, ek]; refine hd.trans ?_
    have : (1 : ℝ) / 2 ^ (k + 1) ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
    exact this.trans (by norm_num))
  refine ⟨hxf, htf, by rw [htv, ek], hd, hf, ?_⟩
  rw [sub_exact hf hg, htv, ek]

/-- `-125/32 < x < 191/64` lies in the cells `0 … 220`, of width `1/32`, the first centred on `-125/32`. -/
theorem magic_lt64 {x : Binary64} (hx : Fin64 x) (h1 : -(125 / 32) < val x) (h2 : val x < 191 / 64) :
    (mag64I 5 125 x).toNat < 221 := by
  obtain ⟨fM, vM⟩ := F64.of_decodes (w := mag64W 5) (q := 211106232532992) (by decide +kernel)
  change Fin64 (mag64M 5) at fM
  change val (mag64M 5) = _ at vM
  push_cast at vM
  have g : ∀ i : ℤ, |i| < 2 ^ 53 → OnGrid ((i : ℝ) / 32) := fun i hi => by
    have := onGrid_of_int i (-5) hi (by norm_num)
    rwa [show (2 : ℝ) ^ (-5 : ℤ) = 1 / 32 by norm_num, ← div_eq_mul_one_div] at this
  have fs : Fin64 (mag64S 5 x) := add_fin hx fM (by
    rw [vM]
    refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) (show (60 : ℤ) ≤ 1023 by norm_num))
    norm_num; rw [abs_le]; constructor <;> linarith only [h1, h2])
  have vs : val (mag64S 5 x) = Model.roundAt fmt (val x + 211106232532992) := by
    rw [← vM]; exact add_val fs
  have r2 : 211106232532992 - 125 / 32 ≤ val (mag64S 5 x) := by
    have := rn_ge (g 6755399441055619 (by norm_num)) (z := val x + 211106232532992)
      (by push_cast; linarith only [h1])
    rw [← vs] at this; push_cast at this; linarith only [this]
  have r1 : val (mag64S 5 x) ≤ 211106232532992 + 95 / 32 := by
    by_contra hc
    push Not at hc
    have n1 := round_nearest (g 6755399441055839 (by norm_num)) (val x + 211106232532992)
    rw [← vs] at n1
    push_cast at n1
    rcases lt_or_ge (val x) (95 / 32) with k | k
    · have := rn_le (g 6755399441055839 (by norm_num)) (z := val x + 211106232532992)
        (by push_cast; linarith only [k])
      rw [← vs] at this; push_cast at this; linarith only [this, hc]
    · rw [abs_of_nonpos (by linarith only [k] : 6755399441055839 / 32 - (val x + 211106232532992) ≤ 0)] at n1
      have hge : (211106232532992 : ℝ) + 96 / 32 ≤ val (mag64S 5 x) := by
        obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fs) 47 (by
          rw [abs_of_pos (by linarith only [hc])]; norm_num; linarith only [hc])
        norm_num at hm
        rw [hm] at hc ⊢
        have : (6755399441055839 : ℝ) < m := by linarith only [hc]
        have : 6755399441055840 ≤ m := by exact_mod_cast this
        have : (6755399441055840 : ℝ) ≤ m := by exact_mod_cast this
        linarith only [this]
      have := le_abs_self (val (mag64S 5 x) - (val x + 211106232532992))
      linarith only [this, n1, hge, h2]
  -- the word
  have hw := toNatBits_lt64 (mag64S 5 x)
  have hp : 0 < val (mag64S 5 x) := by linarith only [r2]
  have hsg : ExecFloat.Binary.toNatBits (mag64S 5 x) < 2 ^ 63 := by
    by_contra hc
    exact absurd ((val_word_sign _ fs).2.1 (by omega)) (not_le.2 hp)
  have e1 : wordAbs (mag64W 5 - 125) = 211106232532992 - 125 / 32 := by unfold wordAbs mag64W; norm_num
  have e2 : wordAbs (mag64W 5 + 95) = 211106232532992 + 95 / 32 := by unfold wordAbs mag64W; norm_num
  have c1 := word_cmp fs (c := mag64W 5 - 125) (by unfold mag64W; norm_num)
  have c2 := word_cmp fs (c := mag64W 5 + 95) (by unfold mag64W; norm_num)
  rw [Nat.mod_eq_of_lt hsg, abs_of_pos hp] at c1 c2
  rw [e1] at c1
  rw [e2] at c2
  have w1 : mag64W 5 - 125 ≤ ExecFloat.Binary.toNatBits (mag64S 5 x) := by
    by_contra hc; have := c1.1 (not_le.1 hc); linarith only [this, r2]
  have w2 : ExecFloat.Binary.toNatBits (mag64S 5 x) ≤ mag64W 5 + 95 := by
    by_contra hc; have := c2.2.2 (not_le.1 hc); linarith only [this, r1]
  unfold mag64I
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  unfold mag64W at w1 w2 ⊢
  omega

end Mathri.Erf
