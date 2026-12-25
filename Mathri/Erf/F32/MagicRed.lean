/-
Cells centred on the multiples of `2^-k`, chosen by one binary32 addition to nearest:

    s = x + M,   M = 1.5·2^(23-k)        `magS`
    i = word(s) - (word(M) - J)          `magI`: the cell, `j + J` for `x ≈ j·2^-k`
    t = s - M                            `magT`, `j·2^-k`, exact
    x - t                                exact, at most `2^-(k+1)` in magnitude

`magic_red`: one unsigned comparison `i < N` gives all of it, the finiteness of `x` included: a NaN,
an infinity and a large `x` fail it.
-/
module

public import Mathri.F32.Ops
import Mathri.F32.EFT
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.Asinh.F32.P2.Ops
import FloatLib.Floats.Formats.BinaryInterchange.Configured.MixedError.Rounding

@[expose] public section

namespace Mathri.Erf

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The word of `1.5·2^(23-k)`. -/
def magW (k : ℕ) : ℕ := (150 - k) * 2 ^ 23 + 2 ^ 22

/-- `1.5·2^(23-k)`. -/
def magM (k : ℕ) : Binary32 := ExecFloat.Binary.ofNatBits (magW k)

/-- `x + M`. -/
def magS (k : ℕ) (x : Binary32) : Binary32 := x + magM k

/-- The multiple of `2^-k` nearest to `x`. -/
def magT (k : ℕ) (x : Binary32) : Binary32 := magS k x - magM k

/-- The cell of `x`, from `0`. -/
def magI (k J : ℕ) (x : Binary32) : BitVec 32 :=
  BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (magS k x)) - BitVec.ofNat 32 (magW k - J)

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
  · rw [← Mathri.Asinh.sterbenz32 hX hT (by linarith only [d2, e, h, h0]) (by linarith only [d1, e, h])]
    exact onGrid_roundAt _
  · have : X - T = -(-X - -T) := by ring
    rw [this, ← Mathri.Asinh.sterbenz32 (onGrid_neg hX) (onGrid_neg hT)
      (by linarith only [d1, e, h, h0]) (by linarith only [d2, e, h])]
    exact onGrid_neg (onGrid_roundAt _)

/-- **The reduction.** -/
theorem magic_red' {k J N : ℕ} (hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) (hJ : J ≤ 2 ^ 10) (hN : N ≤ 2 ^ 11)
    {x : Binary32} (h : (magI k J x).toNat < N) :
    Fin32 x ∧ Fin32 (magT k x) ∧ val (magT k x) = (((magI k J x).toNat : ℤ) - J : ℤ) / 2 ^ k ∧
      |val x - (((magI k J x).toNat : ℤ) - J : ℤ) / 2 ^ k| ≤ 1 / 2 ^ (k + 1) ∧
      Fin32 (x - magT k x) ∧
      val (x - magT k x) = val x - (((magI k J x).toNat : ℤ) - J : ℤ) / 2 ^ k := by
  set n := (magI k J x).toNat with hn
  set j : ℤ := (n : ℤ) - J with hj
  have hw := bits32_lt (magS k x)
  have hW : magW k < 2 ^ 31 ∧ 2 ^ 30 ≤ magW k := by
    unfold magW; rcases hk with rfl | rfl | rfl | rfl <;> norm_num
  have hs : ExecFloat.Binary.toNatBits (magS k x) = magW k - J + n := by
    have : n = (ExecFloat.Binary.toNatBits (magS k x) + (2 ^ 32 - (magW k - J))) % 2 ^ 32 := by
      rw [hn, magI, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    omega
  have hE : ExecFloat.Binary.toNatBits (magS k x) / 2 ^ 23 % 256 = 150 - k := by
    rw [hs]; unfold magW; rcases hk with rfl | rfl | rfl | rfl <;> omega
  have hF : ExecFloat.Binary.toNatBits (magS k x) % 2 ^ 23 = 2 ^ 22 - J + n := by
    rw [hs]; unfold magW; rcases hk with rfl | rfl | rfl | rfl <;> omega
  have hsf : Fin32 (magS k x) := (fin_iff_word _).2 (by rw [hE]; omega)
  have hsv : val (magS k x) = ((12582912 + j : ℤ) : ℝ) * 2 ^ (-(k : ℤ)) := by
    rw [val_of_word _ hsf (by rw [hE]; omega), hE, hF, ite_eq_right (by rw [hs]; omega), one_mul]
    congr 1
    · have : ((2 ^ 23 + (2 ^ 22 - J + n) : ℕ) : ℤ) = 12582912 + j := by omega
      exact_mod_cast this
    · congr 1; rcases hk with rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨hMf, hMv⟩ : Fin32 (magM k) ∧ val (magM k) = 12582912 * 2 ^ (-(k : ℤ)) := by
    have := val32_ofNatBits_normal false (150 - k) (2 ^ 22) (by omega) (by omega) (by norm_num)
    rw [show (if (false : Bool) = true then 2 ^ 31 else 0) + (150 - k) * 2 ^ 23 + 2 ^ 22 = magW k by
      unfold magW; simp] at this
    refine ⟨this.1, this.2.trans ?_⟩
    rcases hk with rfl | rfl | rfl | rfl <;> norm_num
  have hxf : Fin32 x := (ExecFloat.Binary.isFinite_of_isFinite_add hsf).1
  have hp : (0 : ℝ) < 2 ^ (-(k : ℤ)) := two_zpow_pos _
  have hpk : (2 : ℝ) ^ (-(k : ℤ)) = 1 / 2 ^ k := by rw [zpow_neg, zpow_natCast, one_div]
  have hjb : -1024 ≤ j ∧ j < 2048 := by omega
  have grid : ∀ i : ℤ, |i| < 2 ^ 24 → OnGrid ((i : ℝ) * 2 ^ (-(k : ℤ))) := fun i hi =>
    onGrid_of_int i _ hi (by omega)
  have hsr : val (magS k x) = Model.roundAt fmt (val x + val (magM k)) := add_val hsf
  -- the distance
  have hd : |val x - j / 2 ^ k| ≤ 1 / 2 ^ (k + 1) := by
    have g1 := round_nearest (grid (12582912 + j + 1) (by rw [abs_lt]; omega)) (val x + val (magM k))
    have g2 := round_nearest (grid (12582912 + j - 1) (by rw [abs_lt]; omega)) (val x + val (magM k))
    rw [← hsr, hsv, hMv] at g1 g2
    have := half_of_nearest (a := ((12582912 + j : ℤ) : ℝ) * 2 ^ (-(k : ℤ)) -
        (val x + 12582912 * 2 ^ (-(k : ℤ)))) (δ := 2 ^ (-(k : ℤ)))
      (g1.trans (le_of_eq (by congr 1; push_cast; ring)))
      (g2.trans (le_of_eq (by congr 1; push_cast; ring))) hp
    rw [abs_sub_comm]
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · congr 1; rw [hpk]; push_cast; ring
    · rw [hpk, pow_succ]; field_simp
  -- `s - M`
  have hgj : OnGrid ((j : ℝ) * 2 ^ (-(k : ℤ))) := grid j (by rw [abs_lt]; omega)
  have e1 : val (magS k x) - val (magM k) = (j : ℝ) * 2 ^ (-(k : ℤ)) := by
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
  have htf : Fin32 (magT k x) := sub_fin hsf hMf (by rw [e1]; exact hjp.trans (by norm_num))
  have htv : val (magT k x) = j * 2 ^ (-(k : ℤ)) := by
    unfold magT; rw [sub_exact htf (by rw [e1]; exact hgj), e1]
  have ek : (j : ℝ) * 2 ^ (-(k : ℤ)) = j / 2 ^ k := by rw [hpk]; ring
  -- `x - t`
  have hg : OnGrid (val x - val (magT k x)) := by
    refine onGrid_near (onGrid_val hxf) (onGrid_val htf) (δ := 2 ^ (-(k : ℤ))) ?_ ?_
    · rw [htv, ek]; refine hd.trans (le_of_eq ?_); rw [hpk, pow_succ]; field_simp
    · rw [htv]
      by_cases h0 : j = 0
      · left; rw [h0]; simp
      · right; rw [abs_mul, abs_of_pos hp]
        have : (1 : ℝ) ≤ |(j : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
        exact le_mul_of_one_le_left hp.le this
  have hf : Fin32 (x - magT k x) := sub_fin hxf htf (by
    rw [htv, ek]; refine hd.trans ?_
    have : (1 : ℝ) / 2 ^ (k + 1) ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
    exact this.trans (by norm_num))
  refine ⟨hxf, htf, by rw [htv, ek], hd, hf, ?_⟩
  rw [sub_exact hf hg, htv, ek]

/-- The same for the widths `1/8`, `1/16` and `1/32`. -/
theorem magic_red {k J N : ℕ} (hk : k = 3 ∨ k = 4 ∨ k = 5) (hJ : J ≤ 2 ^ 10) (hN : N ≤ 2 ^ 11)
    {x : Binary32} (h : (magI k J x).toNat < N) :
    Fin32 x ∧ Fin32 (magT k x) ∧ val (magT k x) = (((magI k J x).toNat : ℤ) - J : ℤ) / 2 ^ k ∧
      |val x - (((magI k J x).toNat : ℤ) - J : ℤ) / 2 ^ k| ≤ 1 / 2 ^ (k + 1) ∧
      Fin32 (x - magT k x) ∧
      val (x - magT k x) = val x - (((magI k J x).toNat : ℤ) - J : ℤ) / 2 ^ k :=
  magic_red' (hk.imp_right (Or.imp_right Or.inl)) hJ hN h

end Mathri.Erf
