/-
The first step of Schraudolph's trick in binary32 (`Mathri.Exp2.e2sWord`): `t = 1.5·2^23 + N`, `N` the
integer nearest to `X = x·A`, for a binary32 constant `A` and `|X| ≤ 32200`:

    t = fma(x, A, 1.5·2^23)          one rounding: `N` within 1/2 of `X`
    t = (x·A) + 1.5·2^23             two roundings: `N` within `1/2 + 1/512` of `X` (the product is
                                     within `2^-24·|X| ≤ 1/512` of `X`; exact for a power of two)

so `N/256` is within `1/512 + 1/131072` of `X/256`.
-/
module

public import Mathri.Exp2.F32.P1.Red

@[expose] public section

namespace Mathri.Exp2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **The rounding to an integer**: a binary32 `t` that is `RN(y)`, `y` within `δ ≤ 1/512` of
`1.5·2^23 + X`, `|X| ≤ 32200`, is `1.5·2^23 + N`, with `N` within `1/2 + δ` of `X`. -/
theorem schRed_core {t : Binary32} {y X δ : ℝ} (hδ1 : δ ≤ 1 / 512)
    (hty : val t = Model.roundAt fmt y) (hy : |y - 12582912 - X| ≤ δ) (hX : |X| ≤ 32200) :
    ∃ N : ℤ, |N| ≤ 32201 ∧ val t = 12582912 + N ∧ |X - N| ≤ 1 / 2 + δ := by
  have hy' := abs_le.1 hy
  have hX' := abs_le.1 hX
  obtain ⟨n, hn, hd, hlo, hhi⟩ := Mathri.Pi.round_int (y := y) 0 le_rfl
    (by norm_num; linarith only [hy'.1, hX'.1, hδ1]) (by norm_num; linarith only [hy'.2, hX'.2, hδ1])
  rw [zpow_zero, mul_one, mul_one] at hn
  set N : ℤ := n - 12582912 with hNd
  have hNr : (N : ℝ) = n - 12582912 := by rw [hNd]; push_cast; ring
  have hd' := abs_le.1 hd
  refine ⟨N, ?_, ?_, ?_⟩
  · have h1 : (N : ℝ) < 32202 := by rw [hNr]; linarith only [hd'.2, hy'.2, hX'.2, hδ1]
    have h2 : (-32202 : ℝ) < N := by rw [hNr]; linarith only [hd'.1, hy'.1, hX'.1, hδ1]
    have h1' : N < 32202 := by exact_mod_cast h1
    have h2' : -32202 < N := by exact_mod_cast h2
    rw [abs_le]; constructor <;> omega
  · rw [hty, hn, hNr]; ring
  · rw [abs_le, hNr]; constructor <;> linarith only [hd'.1, hd'.2, hy'.1, hy'.2]

/-- `t = fma(x, a, 1.5·2^23)`: `1.5·2^23 + N`, `N` within `1/2` of `x·A`. -/
theorem schRedF_spec {x a : Binary32} {A : ℝ} (hx : Fin32 x) (ha : Fin32 a) (hav : val a = A)
    (hX : |val x * A| ≤ 32200) :
    ∃ N : ℤ, |N| ≤ 32201 ∧ Fin32 (ExecFloat.Binary.fma x a Mathri.Pi.c15) ∧
      val (ExecFloat.Binary.fma x a Mathri.Pi.c15) = 12582912 + N ∧ |val x * A - N| ≤ 1 / 2 := by
  obtain ⟨c15f, c15v⟩ := Mathri.Pi.c15_dec
  push_cast at c15v
  have hX' := abs_le.1 hX
  have hf : Fin32 (ExecFloat.Binary.fma x a Mathri.Pi.c15) := fma_fin hx ha c15f (by
    rw [hav, c15v, abs_le]; constructor <;> linarith only [hX'.1, hX'.2])
  have hv := fma_val hf
  rw [hav, c15v] at hv
  obtain ⟨N, hN, htv, hNX⟩ := schRed_core (δ := 0) (X := val x * A) (by norm_num) hv
    (by rw [abs_le]; constructor <;> linarith only) hX
  exact ⟨N, hN, hf, htv, by linarith only [hNX]⟩

/-- `t = x·a + 1.5·2^23`: `1.5·2^23 + N`, `N` within `1/2 + 1/512` of `x·A`. -/
theorem schRedN_spec {x a : Binary32} {A : ℝ} (hx : Fin32 x) (ha : Fin32 a) (hav : val a = A)
    (hX : |val x * A| ≤ 32200) :
    ∃ N : ℤ, |N| ≤ 32201 ∧ Fin32 (x * a + Mathri.Pi.c15) ∧
      val (x * a + Mathri.Pi.c15) = 12582912 + N ∧ |val x * A - N| ≤ 1 / 2 + 1 / 512 := by
  obtain ⟨c15f, c15v⟩ := Mathri.Pi.c15_dec
  push_cast at c15v
  have hX' := abs_le.1 hX
  have hpf : Fin32 (x * a) := mul_fin hx ha (by
    rw [hav, abs_le]; constructor <;> norm_num <;> linarith only [hX'.1, hX'.2])
  have hpe := mul_err hpf
  rw [hav] at hpe
  have hpe' : |val (x * a) - val x * A| ≤ 1 / 512 := by
    refine hpe.trans ?_
    have h1 : u * |val x * A| ≤ u * 32200 := mul_le_mul_of_nonneg_left hX (by norm_num [u])
    norm_num [u, η] at h1 ⊢
    linarith only [h1]
  have hpb := abs_le.1 hpe'
  have hf : Fin32 (x * a + Mathri.Pi.c15) := add_fin hpf c15f (by
    rw [c15v, abs_le]; constructor <;> linarith only [hpb.1, hpb.2, hX'.1, hX'.2])
  have hv := add_val hf
  rw [c15v] at hv
  obtain ⟨N, hN, htv, hNX⟩ := schRed_core (δ := 1 / 512) (X := val x * A) (y := val (x * a) + 12582912)
    le_rfl hv (by rw [abs_le]; constructor <;> linarith only [hpb.1, hpb.2]) hX
  exact ⟨N, hN, hf, htv, hNX⟩

end Mathri.Exp2
