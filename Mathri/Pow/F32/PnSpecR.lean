/-
The fast path of the binary32 powers within `2^N` ulp (`Mathri.Pow.pz_fast`), on real `X` and `Y`:
`rootnf` and `compoundnf` run it on `X = x` and `Y = 1/n`, and on `X = 1 + x` and `Y = n`.

`pz_fastR`: `L` within `ρ·|log2 X|` of `log2 X`, `y` within `δ·|Y|` of `Y`, `T = y·L` (one more
rounding), `|T| < 125`, the fast path of `exp2f_pN` within `ε·2^T` of `2^T` (`PzKer`):
`E` is within `2^N` ulp of `X^Y`. The roundings of `Y` and of the product are one `τ`
(`PzBoundT`), with `2^-24·(1 + δ) + δ ≤ τ`; `pz_fast` is the case `δ = 0`, `τ = 2^-24`.
-/
module

public import Mathri.Pow.F32.PnSpec
public import Mathri.Pow.F32.Fn

@[expose] public section

namespace Mathri.Pow

open Mathri.F32 FloatLib.Floats

/-- The numbers of an instance within `2^N` ulp, for a relative error `τ` of `T` against `Y·L`
(`PzBound` is the case `τ = 2^-24`). -/
structure PzBoundT (τ ρ ε : ℝ) (N : ℤ) : Prop where
  ρ0 : 0 ≤ ρ
  ρ1 : ρ ≤ 1 / 2 ^ 10
  τ0 : 1 / 2 ^ 24 ≤ τ
  τ1 : τ ≤ 1 / 2 ^ 10
  ε0 : 0 ≤ ε
  ε8 : ε ≤ 1 / 2 ^ 8
  N0 : 0 ≤ N
  a : ∃ a : ℝ, 6931472 / 10 ^ 7 * (126 * (ρ + τ)) ≤ a ∧ a ≤ 1 ∧
    ε * (1 + a + a ^ 2) + a + a ^ 2 ≤ 2 ^ N * 2 ^ (-24 : ℤ)

/-- **The fast path** on real `X` and `Y`: within `2^N` ulp of `X^Y`. -/
theorem pz_fastR {K : Binary32 → Binary32} {ρ ε τ δ : ℝ} {N : ℤ} (hK : PzKer K ε)
    (hB : PzBoundT τ ρ ε N) {X Y : ℝ} {L y : Binary32} (hX : 0 < X)
    (hL : |val L - Real.log X / Real.log 2| ≤ ρ * |Real.log X / Real.log 2|)
    (hy : |val y - Y| ≤ δ * |Y|) (hδ : 1 / 2 ^ 24 * (1 + δ) + δ ≤ τ)
    (hg : pzGate (y * L) = true) :
    Fin32 (Exp2.e2pFast K (y * L)) ∧ 0 < val (Exp2.e2pFast K (y * L)) ∧
      |val (Exp2.e2pFast K (y * L)) - X ^ Y| ≤ 2 ^ N * ulp (X ^ Y) := by
  obtain ⟨ft, ht⟩ := pzGate_spec hg
  have hm := mul_err ft
  obtain ⟨fE, hE⟩ := Exp2.e2pFastL_spec hB.ε8 hK ft ht
  obtain ⟨a, ha, ha1, hN⟩ := hB.a
  set l := val L
  set yv := val y
  set T := val (y * L)
  have hyl : |yv * l - Y * l| ≤ δ * |Y * l| := by
    rw [← sub_mul, abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_right hy (abs_nonneg l)
    linarith only [this, show δ * |Y| * |l| = δ * (|Y| * |l|) by ring]
  have hyl2 : |yv * l| ≤ (1 + δ) * |Y * l| := by
    have := abs_sub_abs_le_abs_sub (yv * l) (Y * l)
    linarith only [this, hyl]
  have hT : |T - Y * l| ≤ τ * |Y * l| + 1 / 2 ^ 150 := by
    have hm' : |T - yv * l| ≤ 1 / 2 ^ 24 * |yv * l| + 1 / 2 ^ 150 := by simpa [u, η] using hm
    have h1 : 1 / 2 ^ 24 * |yv * l| ≤ 1 / 2 ^ 24 * ((1 + δ) * |Y * l|) :=
      mul_le_mul_of_nonneg_left hyl2 (by norm_num)
    have h2 : (1 / 2 ^ 24 * (1 + δ) + δ) * |Y * l| ≤ τ * |Y * l| :=
      mul_le_mul_of_nonneg_right hδ (abs_nonneg _)
    have h3 := abs_sub_le T (yv * l) (Y * l)
    linarith only [h3, hm', h1, hyl, h2]
  have hr := pz_realT hX hL hB.ρ0 hB.ρ1 hB.τ0 hB.τ1 hT ht hE hB.ε0 ha ha1
  have hpos : 0 < val (Exp2.e2pFast K (y * L)) := by
    have h2 := Mathri.Real.two_rpow_pos (val (y * L))
    have h3 := (abs_le.1 hE).1
    have h4 : ε * (2 : ℝ) ^ val (y * L) ≤ 1 / 2 ^ 8 * (2 : ℝ) ^ val (y * L) :=
      mul_le_mul_of_nonneg_right hB.ε8 h2.le
    linarith only [h2, h3, h4]
  refine ⟨fE, hpos, hr.trans ?_⟩
  have hP0 : 0 < X ^ Y := Real.rpow_pos_of_pos hX _
  have hu := ulp_ge (X ^ Y)
  rw [abs_of_pos hP0] at hu
  calc (ε * (1 + a + a ^ 2) + a + a ^ 2) * X ^ Y
      ≤ 2 ^ N * 2 ^ (-24 : ℤ) * X ^ Y := mul_le_mul_of_nonneg_right hN hP0.le
    _ = 2 ^ N * (2 ^ (-24 : ℤ) * X ^ Y) := by ring
    _ ≤ 2 ^ N * ulp (X ^ Y) := mul_le_mul_of_nonneg_left hu (by positivity)

/-- A finite positive value has a word below `2^31`. -/
theorem word_lt_of_pos {E : Binary32} (fE : Fin32 E) (h : 0 < val E) :
    ExecFloat.Binary.toNatBits E < 2 ^ 31 := by
  by_contra hc
  have := (val_word_sign E fE).2.1 (by omega)
  linarith only [this, h]

/-- The word of a binary32 value gives it back. -/
theorem ofW32_wordOf (x : Binary32) : ofW32 (wordOf x) = x := by
  show ExecFloat.Binary.ofNatBits (wordOf x).toNat = x
  rw [wordOf_toNat]
  exact ExecFloat.Binary.ofNatBits_toNatBits _

end Mathri.Pow
