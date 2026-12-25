/-
The reduction in front of the row kernels of `sinf`, `cosf` and `tanf`, for `2^-12 ≤ |x| < 2^10`:

    kf = fma(x, RN32(1/π), C)                     -- binary32: x/π + C to the nearest 2^-s
    r  = fma(x, C2, fma(x, C1, (double)(C - kf)))  -- binary64

with `C = c·2^-s`, `c ≈ 1.5·2^23`, `s = 6` (sine, cosine) or `7` (tangent). Then
`x/π = K·2^-s + ρ` with `K + c` the low bits of `kf`'s word, `|ρ| ≤ 2^-(s+1) + 1/70000`, and `r` is `ρ`
within `u|ρ| + |x|·2^-84`. `C1` holds the first 28 bits of `1/π`, so the inner product and sum are
exact, and `C1 + C2` is `1/π` within `2^-85`.

`redR1` does it with one FMA, `r = fma(x, RN64(1/π), (double)(C - kf))`, within `u|ρ| + 1.97e-17·|x|`
(`red1_err`): enough for a faithful result while `|x| < 2^7` (`Mathri.Sin.F32.P0.RowFn`).
-/
module

public import Mathri.F64.Cvt
import Mathri.F32.Step
import Mathri.F32.Grid
import Mathri.F32.Decode
import Mathri.F64.Err
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Sin.Row

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `kf = fma(x, RN32(1/π), C)`, `C` the binary32 of the word `w`. -/
def redK (w : Nat) (x : Binary32) : Binary32 :=
  ExecFloat.Binary.fma x (ExecFloat.Binary.ofNatBits 0x3ea2f983) (ExecFloat.Binary.ofNatBits w)

/-- The reduced argument, in units of `π`. -/
def redR (w : Nat) (x : Binary32) : Binary64 :=
  ExecFloat.Binary.fma (extF x) (ExecFloat.Binary.ofNatBits 0xbdeb1bbead603d8b)
    (ExecFloat.Binary.fma (extF x) (ExecFloat.Binary.ofNatBits 0x3fd45f306e000000)
      (extF (ExecFloat.Binary.ofNatBits w - redK w x)))

private theorem q32_pi : |(10680707 / 33554432 : ℝ) - 1 / Real.pi| ≤ 1 / 71680000 := by
  have h0 := Real.pi_pos
  have h1 := Real.pi_gt_d20; have h2 := Real.pi_lt_d20
  have e : (10680707 / 33554432 : ℝ) - 1 / Real.pi = (10680707 / 33554432 * Real.pi - 1) / Real.pi := by
    field_simp
  rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_le]
  constructor <;> linarith only [h1, h2]

private theorem q64_pi : |(170891319 / 536870912 + -7630330137689483 / 38685626227668133590597632 : ℝ) -
    1 / Real.pi| ≤ 1 / 2 ^ 85 := by
  have h0 := Real.pi_pos
  obtain ⟨h1, h2⟩ := Mathri.Real.pi_mem96
  have e : (170891319 / 536870912 + -7630330137689483 / 38685626227668133590597632 : ℝ) -
      1 / Real.pi = ((170891319 / 536870912 + -7630330137689483 / 38685626227668133590597632) *
        Real.pi - 1) / Real.pi := by field_simp
  rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_le]
  constructor <;> linarith only [h1, h2]

/-- The inner sum is a grid point: `X·C1 - K·2^-s` for a binary32 `X`. -/
private theorem inner_grid {X : ℝ} (hX : F32.OnGrid X) (h2 : |X| < 1024) {K : ℤ} {s : ℕ}
    (hs : s = 6 ∨ s = 7) (hK : |X * (10680707 / 33554432) * 2 ^ s - K| ≤ 1 / 2)
    (hd : |X * (170891319 / 536870912) - K * 2 ^ (-(s : ℤ))| ≤ 1 / 100) :
    OnGrid (X * (170891319 / 536870912) - K * 2 ^ (-(s : ℤ))) := by
  by_cases h0 : K = 0
  · subst h0
    obtain ⟨m, e, rfl, hm, he⟩ := hX
    have := onGrid_of_int (m * 170891319) (e - 29) (by
      rw [abs_mul]
      calc |m| * |(170891319 : ℤ)| ≤ 2 ^ 24 * 170891319 :=
            mul_le_mul hm.le (by norm_num) (abs_nonneg _) (by norm_num)
        _ < 2 ^ 53 := by norm_num) (by omega)
    convert this using 1
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; push_cast; ring
  · have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    have hX7 : (2 : ℝ) ^ (-7 : ℤ) ≤ |X| := by
      have a := abs_sub_abs_le_abs_sub (K : ℝ) (X * (10680707 / 33554432) * 2 ^ s)
      rw [abs_sub_comm, abs_mul, abs_mul] at a
      rcases hs with rfl | rfl <;> norm_num at a hK ⊢ <;> linarith only [a, hK, hK1]
    obtain ⟨n, hn⟩ := F32.exists_int_of_le hX (-7) hX7
    have key : X * (170891319 / 536870912) - K * 2 ^ (-(s : ℤ)) =
        ((n * 170891319 - K * 2 ^ (59 - s) : ℤ) : ℝ) * 2 ^ (-59 : ℤ) := by
      rw [hn]; rcases hs with rfl | rfl <;> push_cast <;> norm_num <;> ring
    rw [key] at hd ⊢
    refine onGrid_of_int _ _ ?_ (by norm_num)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-59 : ℤ))] at hd
    have : |((n * 170891319 - K * 2 ^ (59 - s) : ℤ) : ℝ)| < 2 ^ 53 := by
      rw [zpow_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hd
      exact hd.trans_lt (by norm_num)
    rw [← Int.cast_abs] at this
    exact_mod_cast this

/-- The reduction, with what is left of `x/π` after the first step exact. -/
private theorem red_err' {w s : ℕ} {c : ℤ} (hs : s = 6 ∨ s = 7)
    (hw : F32.Fin32 (ExecFloat.Binary.ofNatBits w : Binary32))
    (vw : F32.val (ExecFloat.Binary.ofNatBits w : Binary32) = c * 2 ^ (-(s : ℤ)))
    (hc1 : 12582912 ≤ c) (hc2 : c ≤ 12582976) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : 1 / 4096 ≤ |F32.val x|) (h2 : |F32.val x| < 1024) :
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (redK w x) : ℤ) % 128 = (K + c) % 128 ∧ Fin64 (redR w x) ∧
      |F32.val x / Real.pi - K * 2 ^ (-(s : ℤ))| ≤ 1 / 2 * 2 ^ (-(s : ℤ)) + 1 / 70000 ∧
      |val (redR w x) - (F32.val x / Real.pi - K * 2 ^ (-(s : ℤ)))| ≤
        1 / 2 ^ 53 * |F32.val x / Real.pi - K * 2 ^ (-(s : ℤ))| + |F32.val x| / 2 ^ 84 ∧
      Fin64 (extF (ExecFloat.Binary.ofNatBits w - redK w x)) ∧
      val (extF (ExecFloat.Binary.ofNatBits w - redK w x)) = -(K * 2 ^ (-(s : ℤ))) := by
  obtain ⟨cf, cv⟩ := F32.of_decodes (w := 0x3ea2f983) (q := 10680707 / 33554432) (by decide +kernel)
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3fd45f306e000000) (q := 170891319 / 536870912)
    (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0xbdeb1bbead603d8b)
    (q := -7630330137689483 / 38685626227668133590597632) (by decide +kernel)
  push_cast at cv v1 v2
  have hc1r : (12582912 : ℝ) ≤ c := by exact_mod_cast hc1
  have hc2r : (c : ℝ) ≤ 12582976 := by exact_mod_cast hc2
  have hp0 : (0 : ℝ) < 2 ^ (-(s : ℤ)) := by positivity
  have hp1 : (2 : ℝ) ^ (-(s : ℤ)) ≤ 1 / 64 := by rcases hs with rfl | rfl <;> norm_num
  have hps : (2 : ℝ) ^ s * 2 ^ (-(s : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
  have hs2 : (2 : ℝ) ^ s ≤ 128 := by rcases hs with rfl | rfl <;> norm_num
  have hs0 : (0 : ℝ) < 2 ^ s := by positivity
  set X := F32.val x with hX
  have hz : |X * (10680707 / 33554432)| ≤ 326 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10680707 / 33554432)]; linarith only [h2]
  have hz2 : |X * (10680707 / 33554432) * 2 ^ s| ≤ 41728 := by
    rw [abs_mul, abs_of_pos hs0]
    exact (mul_le_mul hz hs2 hs0.le (by norm_num)).trans (by norm_num)
  obtain ⟨z1, z2⟩ := abs_le.1 hz2
  have hkf : F32.Fin32 (redK w x) := F32.fma_fin hx cf hw (by
    rw [cv, vw]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (c : ℝ), abs_of_pos hp0, abs_of_pos (by linarith only [hc1r] : (0 : ℝ) < c)]
    have a : (c : ℝ) * 2 ^ (-(s : ℤ)) ≤ 12582976 * (1 / 64) :=
      mul_le_mul hc2r hp1 hp0.le (by norm_num)
    have b : (12582976 * (1 / 64) + 326 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [a, b, hz])
  have hkv := F32.fma_val hkf
  rw [cv, vw] at hkv
  obtain ⟨K, df, dv, hK, hword, hKb⟩ := F32.step_spec (s := s) (by omega) hw vw hkf hkv
    (by linarith only [z1, hc1r]) (by linarith only [z2, hc2r]) (by omega) (by omega)
  -- `C - kf = -(kf - C)`
  have hneg : F32.Fin32 (ExecFloat.Binary.ofNatBits w - redK w x) ∧
      F32.val (ExecFloat.Binary.ofNatBits w - redK w x) = -(K * 2 ^ (-(s : ℤ))) := by
    have e := F32.sub_val df
    rw [dv] at e
    have f : F32.Fin32 (ExecFloat.Binary.ofNatBits w - redK w x) := F32.sub_fin hw hkf (by
      have a := F32.fma_err hkf
      change |F32.val (redK w x) - _| ≤ _ at a
      rw [cv, vw] at a
      have b := abs_add_le (X * (10680707 / 33554432)) (c * 2 ^ (-(s : ℤ)))
      have b' := abs_sub_abs_le_abs_sub (F32.val (redK w x))
        (X * (10680707 / 33554432) + c * 2 ^ (-(s : ℤ)))
      have c1 : |(c : ℝ) * 2 ^ (-(s : ℤ))| ≤ 12582976 * (1 / 64) := by
        rw [abs_mul, abs_of_pos hp0, abs_of_pos (by linarith only [hc1r] : (0 : ℝ) < c)]
        exact mul_le_mul hc2r hp1 hp0.le (by norm_num)
      have t := abs_sub (F32.val (ExecFloat.Binary.ofNatBits w)) (F32.val (redK w x))
      rw [vw] at t ⊢
      have hu : F32.u ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      have hη : F32.η ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      have m := mul_le_mul_of_nonneg_right hu
        (abs_nonneg (X * (10680707 / 33554432) + c * 2 ^ (-(s : ℤ))))
      have big : (2 : ℝ) ^ (24 : ℤ) ≤ 2 ^ (127 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have big' : (2 : ℝ) ^ (24 : ℤ) = 16777216 := by norm_num
      linarith only [a, b, b', c1, t, hη, m, big, big', hz])
    refine ⟨f, ?_⟩
    rw [F32.sub_val f, ← neg_sub, Model.roundAt_neg_nearest, ← e]
  obtain ⟨nf, nv⟩ := hneg
  obtain ⟨xf, xv⟩ := ext_spec hx
  obtain ⟨kf', kv'⟩ := ext_spec nf
  rw [nv] at kv'
  rw [← hX] at xv
  have hKs : |X * (10680707 / 33554432) - K * 2 ^ (-(s : ℤ))| ≤ 1 / 2 * 2 ^ (-(s : ℤ)) := by
    rw [show X * (10680707 / 33554432) - K * 2 ^ (-(s : ℤ)) =
      (X * (10680707 / 33554432) * 2 ^ s - K) * 2 ^ (-(s : ℤ)) by
        linear_combination (-(X * (10680707 / 33554432))) * hps, abs_mul, abs_of_pos hp0]
    exact mul_le_mul_of_nonneg_right hK hp0.le
  have hdb : |X * (170891319 / 536870912) - K * 2 ^ (-(s : ℤ))| ≤ 1 / 100 := by
    rw [show X * (170891319 / 536870912) - K * 2 ^ (-(s : ℤ)) =
      (X * (10680707 / 33554432) - K * 2 ^ (-(s : ℤ))) + X * (7 / 536870912) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul X, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 536870912)]
    linarith only [hKs, hp1, h2]
  have h1023 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  set d := ExecFloat.Binary.fma (extF x) (ExecFloat.Binary.ofNatBits 0x3fd45f306e000000)
    (extF (ExecFloat.Binary.ofNatBits w - redK w x)) with hd
  have de : val (extF x) * val (ExecFloat.Binary.ofNatBits 0x3fd45f306e000000 : Binary64) +
      val (extF (ExecFloat.Binary.ofNatBits w - redK w x)) =
      X * (170891319 / 536870912) - K * 2 ^ (-(s : ℤ)) := by rw [xv, v1, kv']; ring
  have hdf : Fin64 d := fma_fin xf f1 kf' (by
    rw [de]; exact hdb.trans ((by norm_num : (1 / 100 : ℝ) ≤ 1).trans h1023))
  have hdv : val d = X * (170891319 / 536870912) - K * 2 ^ (-(s : ℤ)) := by
    rw [fma_exact hdf (by rw [de]; exact inner_grid (F32.onGrid_val hx) h2 hs hK hdb), de]
  set ρ := X / Real.pi - K * 2 ^ (-(s : ℤ)) with hρ
  have hT : |val (extF x) * val (ExecFloat.Binary.ofNatBits 0xbdeb1bbead603d8b : Binary64) + val d -
      ρ| ≤ |X| / 2 ^ 85 := by
    rw [xv, v2, hdv, hρ, show X * (-7630330137689483 / 38685626227668133590597632) +
      (X * (170891319 / 536870912) - K * 2 ^ (-(s : ℤ))) - (X / Real.pi - K * 2 ^ (-(s : ℤ))) =
      X * ((170891319 / 536870912 + -7630330137689483 / 38685626227668133590597632) -
        1 / Real.pi) by ring, abs_mul, div_eq_mul_one_div |X|]
    exact mul_le_mul_of_nonneg_left q64_pi (abs_nonneg _)
  have hρb : |ρ| ≤ 1 / 2 * 2 ^ (-(s : ℤ)) + 1 / 70000 := by
    rw [hρ, show X / Real.pi - K * 2 ^ (-(s : ℤ)) =
      (X * (10680707 / 33554432) - K * 2 ^ (-(s : ℤ))) -
        X * (10680707 / 33554432 - 1 / Real.pi) by ring]
    refine (abs_sub _ _).trans (add_le_add hKs ?_)
    rw [abs_mul]
    exact (mul_le_mul h2.le q32_pi (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hTb := abs_sub_abs_le_abs_sub (val (extF x) *
    val (ExecFloat.Binary.ofNatBits 0xbdeb1bbead603d8b : Binary64) + val d) ρ
  have hrf : Fin64 (redR w x) := fma_fin xf f2 hdf (by
    change |val (extF x) * val (ExecFloat.Binary.ofNatBits 0xbdeb1bbead603d8b : Binary64) + val d| ≤ _
    refine le_trans ?_ h1023
    linarith only [hTb, hT, hρb, hp1, h2, abs_nonneg X])
  have hre := roundAt_err (val (extF x) *
    val (ExecFloat.Binary.ofNatBits 0xbdeb1bbead603d8b : Binary64) + val d)
  rw [show Model.roundAt fmt _ = val (redR w x) from (fma_val hrf).symm] at hre
  refine ⟨K, hword, hrf, hρb, ?_, kf', kv'⟩
  have tri := abs_sub_le (val (redR w x)) (val (extF x) *
    val (ExecFloat.Binary.ofNatBits 0xbdeb1bbead603d8b : Binary64) + val d) ρ
  have hη := η_le
  rw [u_eq] at hre
  linarith only [tri, hre, hT, hTb, hη, h1]

/-- **The reduction.** -/
theorem red_err {w s : ℕ} {c : ℤ} (hs : s = 6 ∨ s = 7)
    (hw : F32.Fin32 (ExecFloat.Binary.ofNatBits w : Binary32))
    (vw : F32.val (ExecFloat.Binary.ofNatBits w : Binary32) = c * 2 ^ (-(s : ℤ)))
    (hc1 : 12582912 ≤ c) (hc2 : c ≤ 12582976) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : 1 / 4096 ≤ |F32.val x|) (h2 : |F32.val x| < 1024) :
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (redK w x) : ℤ) % 128 = (K + c) % 128 ∧ Fin64 (redR w x) ∧
      |F32.val x / Real.pi - K * 2 ^ (-(s : ℤ))| ≤ 1 / 2 * 2 ^ (-(s : ℤ)) + 1 / 70000 ∧
      |val (redR w x) - (F32.val x / Real.pi - K * 2 ^ (-(s : ℤ)))| ≤
        1 / 2 ^ 53 * |F32.val x / Real.pi - K * 2 ^ (-(s : ℤ))| + |F32.val x| / 2 ^ 84 := by
  obtain ⟨K, a, b, c, d, -⟩ := red_err' hs hw vw hc1 hc2 hx h1 h2
  exact ⟨K, a, b, c, d⟩

/-! ## With one FMA in binary64 -/

/-- The reduced argument, in units of `π`, by one FMA with `RN64(1/π)`. -/
def redR1 (w : Nat) (x : Binary32) : Binary64 :=
  ExecFloat.Binary.fma (extF x) (ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883)
    (extF (ExecFloat.Binary.ofNatBits w - redK w x))

private theorem q1_pi : |(5734161139222659 / 18014398509481984 : ℝ) - 1 / Real.pi| ≤
    1.969e-17 := by
  have h0 := Real.pi_pos
  obtain ⟨h1, h2⟩ := Mathri.Real.pi_mem96
  have e : (5734161139222659 / 18014398509481984 : ℝ) - 1 / Real.pi =
      (5734161139222659 / 18014398509481984 * Real.pi - 1) / Real.pi := by field_simp
  rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_le]
  constructor <;> linarith only [h1, h2]

/-- **The reduction with one FMA**, whose error is that of `RN64(1/π)`: for small `|x|`. -/
theorem red1_err {w s : ℕ} {c : ℤ} (hs : s = 6 ∨ s = 7)
    (hw : F32.Fin32 (ExecFloat.Binary.ofNatBits w : Binary32))
    (vw : F32.val (ExecFloat.Binary.ofNatBits w : Binary32) = c * 2 ^ (-(s : ℤ)))
    (hc1 : 12582912 ≤ c) (hc2 : c ≤ 12582976) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : 1 / 4096 ≤ |F32.val x|) (h2 : |F32.val x| < 1024) :
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (redK w x) : ℤ) % 128 = (K + c) % 128 ∧ Fin64 (redR1 w x) ∧
      |F32.val x / Real.pi - K * 2 ^ (-(s : ℤ))| ≤ 1 / 2 * 2 ^ (-(s : ℤ)) + 1 / 70000 ∧
      |val (redR1 w x) - (F32.val x / Real.pi - K * 2 ^ (-(s : ℤ)))| ≤
        1 / 2 ^ 53 * |F32.val x / Real.pi - K * 2 ^ (-(s : ℤ))| + 1.97e-17 * |F32.val x| := by
  obtain ⟨K, a, -, c, -, f, v⟩ := red_err' hs hw vw hc1 hc2 hx h1 h2
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3fd45f306dc9c883) (q := 5734161139222659 / 18014398509481984)
    (by decide +kernel)
  push_cast at v1
  obtain ⟨xf, xv⟩ := ext_spec hx
  have hp1 : (2 : ℝ) ^ (-(s : ℤ)) ≤ 1 / 64 := by rcases hs with rfl | rfl <;> norm_num
  set X := F32.val x
  set ρ := X / Real.pi - K * 2 ^ (-(s : ℤ)) with hρ
  have hT : |val (extF x) * val (ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883 : Binary64) +
      val (extF (ExecFloat.Binary.ofNatBits w - redK w x)) - ρ| ≤ 1.969e-17 * |X| := by
    rw [xv, v1, v, hρ, show X * (5734161139222659 / 18014398509481984) + -(K * 2 ^ (-(s : ℤ))) -
      (X / Real.pi - K * 2 ^ (-(s : ℤ))) = (5734161139222659 / 18014398509481984 - 1 / Real.pi) * X by
        ring, abs_mul]
    exact mul_le_mul_of_nonneg_right q1_pi (abs_nonneg _)
  have hTb := abs_sub_abs_le_abs_sub (val (extF x) *
    val (ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883 : Binary64) +
      val (extF (ExecFloat.Binary.ofNatBits w - redK w x))) ρ
  have hrf : Fin64 (redR1 w x) := fma_fin xf f1 f (by
    refine le_trans ?_ (one_le_zpow₀ (by norm_num) (by norm_num) : (1 : ℝ) ≤ 2 ^ (1023 : ℤ))
    linarith only [hTb, hT, c, hp1, h2, abs_nonneg X])
  have hre := roundAt_err (val (extF x) *
    val (ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883 : Binary64) +
      val (extF (ExecFloat.Binary.ofNatBits w - redK w x)))
  rw [show Model.roundAt fmt _ = val (redR1 w x) from (fma_val hrf).symm] at hre
  refine ⟨K, a, hrf, c, ?_⟩
  have tri := abs_sub_le (val (redR1 w x)) (val (extF x) *
    val (ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883 : Binary64) +
      val (extF (ExecFloat.Binary.ofNatBits w - redK w x))) ρ
  have hη := η_le
  rw [u_eq] at hre
  linarith only [tri, hre, hT, hTb, hη, h1]

end Mathri.Sin.Row
