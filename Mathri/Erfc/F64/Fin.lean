/-
The last step of the big path of the binary64 `erfc` kernel (`Mathri.Erfc.c64BigFin`): `S + L`
(round-to-nearest) or `fixDD` (the directed modes), then the scaling by `2^-K` as `·2^(600-K)`
(exact) and `·2^-600`.

* `c64BigFin_dir`: in a directed mode, for `|S + L - V| ≤ (2^-54 - 2^-60)·V` and `2^-K·V` normal,
  the scaling is exact: faithful to `2^-K·V`.
* `c64BigFin_rn`: in round-to-nearest, for `|S + L - V| ≤ 31·2^-60·V`, faithful to `2^-K·V` even
  where it is subnormal: there `RN(S + L)·2^-K` is within `2^-1076 + 31·2^-60·2^-K·V` of it, under
  half the spacing `2^-1074`, and the second rounding stays within an ulp.
-/
module

public import Mathri.Erfc.F64.Fn
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.F64.EFT
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem one_spec : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := by
  have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact_mod_cast this

private theorem m600_spec : Fin64 (f64w wM600) ∧ val (f64w wM600) = 2 ^ (-600 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := wM600) (q := 1 / 2 ^ 600) (by decide +kernel)
  refine ⟨f, ?_⟩; rw [v]; push_cast; norm_num

set_option maxRecDepth 8000 in
/-- The word of `2^(600-K)`. -/
theorem pw_spec {K : BitVec 64} (hK : K.toNat ≤ 1200) :
    Fin64 (f64w ((1623#64 - K) <<< 52).toNat) ∧
      val (f64w ((1623#64 - K) <<< 52).toNat) = 2 ^ (600 - (K.toNat : ℤ)) := by
  obtain ⟨f1, v1⟩ := one_spec
  have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (f64w wOne64) := by rw [v1]; norm_num
  have hk1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (f64w wOne64) * 2 ^ (600 - (K.toNat : ℤ)) := by
    rw [v1, one_mul]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hk2 : val (f64w wOne64) * 2 ^ (600 - (K.toNat : ℤ)) < 2 ^ (1024 : ℤ) := by
    rw [v1, one_mul]; exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
  obtain ⟨f, v⟩ := scale_word f1 (600 - (K.toNat : ℤ)) h1 hk1 hk2
  have hK' : K.toNat < 2 ^ 64 := K.isLt
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (f64w wOne64)) +
      BitVec.ofInt 64 ((600 - (K.toNat : ℤ)) * 2 ^ 52)).toNat = ((1623#64 - K) <<< 52).toNat := by
    rw [toNatBits_ofNatBits64 wOne64 (by unfold wOne64; norm_num)]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt, BitVec.toNat_shiftLeft,
      BitVec.toNat_sub, wOne64]
    omega
  rw [hw] at f v
  rw [v1, one_mul] at v
  exact ⟨f, v⟩

/-- A grid point times `2^k`, both normal, is a grid point. -/
theorem onGrid_scale {v : ℝ} (hv : OnGrid v) (k : ℤ) (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|)
    (h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ k|) : OnGrid (v * 2 ^ k) := by
  have := roundAt_mul_two_zpow k h1 h2
  rw [roundAt_of_onGrid hv] at this
  rw [← this]; exact onGrid_roundAt _

/-- The scaling: `r·2^(600-K)` exactly, then `·2^-600` rounded. -/
theorem c64Scale_val (m : Mode) {r : Binary64} (fr : Fin64 r) {K : BitVec 64} (hK : K.toNat ≤ 1200)
    (hr1 : 1 / 2 ^ 12 ≤ val r) (hr2 : val r ≤ 4) :
    Fin64 (c64Scale m K r) ∧
      val (c64Scale m K r) = Model.roundAt fmt (val r * 2 ^ (-(K.toNat : ℤ))) m := by
  obtain ⟨fp, vp⟩ := pw_spec hK
  obtain ⟨fm, vm⟩ := m600_spec
  have hr0 : 0 < val r := lt_of_lt_of_le (by norm_num) hr1
  have hra : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val r| := by
    rw [abs_of_pos hr0]; exact le_trans (by norm_num) hr1
  have hp0 : (0 : ℝ) < 2 ^ (600 - (K.toNat : ℤ)) := two_zpow_pos _
  have hpl : (2 : ℝ) ^ (600 - (K.toNat : ℤ)) ≤ 2 ^ (600 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hpg : (2 : ℝ) ^ (-600 : ℤ) ≤ 2 ^ (600 - (K.toNat : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hprod : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val r * 2 ^ (600 - (K.toNat : ℤ))| := by
    rw [abs_mul, abs_of_pos hr0, abs_of_pos hp0]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 12 * 2 ^ (-600 : ℤ) := by norm_num
    exact this.trans (mul_le_mul hr1 hpg (by positivity) (by linarith only [hr1]))
  have hpb : |val r * 2 ^ (600 - (K.toNat : ℤ))| ≤ 4 * 2 ^ (600 : ℤ) := by
    rw [abs_mul, abs_of_pos hr0, abs_of_pos hp0]
    exact mul_le_mul hr2 hpl hp0.le (by norm_num)
  have h1023 : (4 : ℝ) * 2 ^ (600 : ℤ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨f1, v1⟩ := mulM_exact (m := m) fr fp (by rw [vp]; linarith only [hpb, h1023])
    (by rw [vp]; exact onGrid_scale (onGrid_val fr) _ hra hprod)
  rw [vp] at v1
  have hq : |val r * 2 ^ (600 - (K.toNat : ℤ)) * 2 ^ (-600 : ℤ)| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul, abs_of_pos (two_zpow_pos _)]
    have : (2 : ℝ) ^ (-600 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have := mul_le_mul hpb this (two_zpow_pos _).le (by positivity)
    linarith only [this, h1023]
  obtain ⟨f2, v2⟩ := mulM_spec m f1 fm (by rw [v1, vm]; exact hq)
  refine ⟨f2, ?_⟩
  unfold c64Scale; dsimp only [mul64M]
  rw [v2, v1, vm, mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; ring_nf

/-- `2^-K·ulp V ≤ ulp (2^-K·V)`, for a normal `V`. -/
private theorem ulp_scale_le {V : ℝ} (hV : 1 / 2 ^ 11 ≤ V) (k : ℤ) (hk : 0 ≤ k) :
    ulp V * 2 ^ (-k) ≤ ulp (V * 2 ^ (-k)) := by
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) hV
  by_cases ht : (2 : ℝ) ^ (-1022 : ℤ) ≤ |V * 2 ^ (-k)|
  · rw [ulp_mul_two_zpow (-k) (by rw [abs_of_pos hV0]; exact le_trans (by norm_num) hV) ht]
  · push Not at ht
    rw [abs_of_pos (mul_pos hV0 (two_zpow_pos _))] at ht
    have hVk : |V| < 2 ^ (k - 1022) := by
      rw [abs_of_pos hV0]
      have : V = V * 2 ^ (-k) * 2 ^ k := by rw [mul_assoc, ← zpow_add₀ (by norm_num)]; simp
      rw [this, show k - 1022 = -1022 + k by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact mul_lt_mul_of_pos_right ht (two_zpow_pos _)
    have hk1 : 1 ≤ k := by
      by_contra hc
      have h1 : (1 : ℝ) ≤ 2 ^ (-k) := one_le_zpow₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-1022 : ℤ) < 1 / 2 ^ 11 := by norm_num
      have h3 := mul_le_mul_of_nonneg_left h1 hV0.le
      rw [mul_one] at h3
      exact absurd hV (not_le.2 (h3.trans_lt (ht.trans h2)))
    have hu := ulp_le_of_lt hV0.ne' (by omega) hVk
    have := mul_le_mul_of_nonneg_right hu (two_zpow_pos (-k)).le
    rw [← zpow_add₀ (by norm_num)] at this
    refine this.trans ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans (ulp64_ge_min _))

/-- The final rounding of `r·2^-K`, exact for a normal result. -/
private theorem scale_exact (m : Mode) {r : Binary64} (fr : Fin64 r) {K : BitVec 64}
    (hr1 : 1 / 2 ^ 12 ≤ val r) (hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val r * 2 ^ (-(K.toNat : ℤ))) :
    Model.roundAt fmt (val r * 2 ^ (-(K.toNat : ℤ))) m = val r * 2 ^ (-(K.toNat : ℤ)) := by
  have hr0 : 0 < val r := lt_of_lt_of_le (by norm_num) hr1
  refine roundAtM_of_onGrid m (onGrid_scale (onGrid_val fr) _ ?_ ?_)
  · rw [abs_of_pos hr0]; exact le_trans (by norm_num) hr1
  · rwa [abs_of_pos (mul_pos hr0 (two_zpow_pos _))]

/-- `ulp V ≤ 2^-51` for `0 < V ≤ 3`. -/
private theorem ulp_small {V : ℝ} (hV0 : 0 < V) (hV : V ≤ 3) : ulp V ≤ 1 / 2 ^ 51 := by
  have := ulp_le_of_lt hV0.ne' (E := 2) (by norm_num) (by rw [abs_of_pos hV0]; linarith only [hV])
  rwa [show (2 : ℝ) ^ ((2 : ℤ) - 53) = 1 / 2 ^ 51 by norm_num] at this

set_option maxRecDepth 8000 in
/-- **The directed modes**: `fixDD`, then an exact scaling. -/
theorem c64BigFin_dir {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {S L : Binary64}
    (fS : Fin64 S) (fL : Fin64 L) (hS1 : 1 / 2 ^ 11 ≤ val S) (hS2 : val S ≤ 2)
    (hL : |val L| ≤ |val S| / 4) {V : ℝ} (hV : 1 / 2 ^ 11 ≤ V)
    (hSL : |val S + val L - V| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * V) {K : BitVec 64}
    (hK : K.toNat ≤ 1000) :
    Fin64 (c64BigFin true m K S L) ∧
      |val (c64BigFin true m K S L) - V * 2 ^ (-(K.toNat : ℤ))| ≤ ulp (V * 2 ^ (-(K.toNat : ℤ))) := by
  have hS0 : 0 < val S := lt_of_lt_of_le (by norm_num) hS1
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) hV
  obtain ⟨fr, er⟩ := fixDD_faithful hm fS fL
    (by rw [abs_of_pos hS0]; exact le_trans (by norm_num) hS1)
    (by rw [abs_of_pos hS0]; exact hS2.trans (by norm_num)) hL
    (by rw [abs_of_pos hV0]; exact le_trans (by norm_num) hV) (by rwa [abs_of_pos hV0])
  set r := fixDD m S L
  have hVb : V ≤ 3 := by
    have h1 := (abs_le.1 hSL).1
    have h2 := (abs_le.1 hL).2; rw [abs_of_pos hS0] at h2
    nlinarith only [h1, h2, hS2, hV0]
  have hu := ulp_small hV0 hVb
  have hr1 : 1 / 2 ^ 12 ≤ val r := by have := (abs_le.1 er).1; linarith only [this, hu, hV]
  have hr2 : val r ≤ 4 := by have := (abs_le.1 er).2; linarith only [this, hu, hVb]
  obtain ⟨f, v⟩ := c64Scale_val m fr (K := K) (by omega) hr1 hr2
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val r * 2 ^ (-(K.toNat : ℤ)) := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 12 * 2 ^ (-1000 : ℤ) := by norm_num
    exact this.trans (mul_le_mul hr1 (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)
      (by linarith only [hr1]))
  refine ⟨f, ?_⟩
  unfold c64BigFin Mathri.Erf.e64Fin
  simp only [ite_true]
  rw [v, scale_exact m fr hr1 hn, ← sub_mul, abs_mul, abs_of_pos (two_zpow_pos _)]
  exact (mul_le_mul_of_nonneg_right er (two_zpow_pos _).le).trans
    (ulp_scale_le hV _ (by omega))

set_option maxRecDepth 8000 in
/-- **Round-to-nearest**: `RN(S + L)`, then the scaling, faithful also on subnormal results. -/
theorem c64BigFin_rn {S L : Binary64} (fS : Fin64 S) (fL : Fin64 L) (hS2 : |val S| ≤ 2)
    (hL : |val L| ≤ 1) {V : ℝ} (hV : 1 / 2 ^ 11 ≤ V) (hV3 : V ≤ 3)
    (hSL : |val S + val L - V| ≤ 31 / 2 ^ 60 * V) {K : BitVec 64} (hK : K.toNat ≤ 1200) :
    Fin64 (c64BigFin false .nearest K S L) ∧
      |val (c64BigFin false .nearest K S L) - V * 2 ^ (-(K.toNat : ℤ))| ≤
        ulp (V * 2 ^ (-(K.toNat : ℤ))) := by
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) hV
  have hsum : |val S + val L| ≤ 2 ^ (1023 : ℤ) := by
    have := abs_add_le (val S) (val L)
    have h : (3 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [this, hS2, hL, h]
  obtain ⟨fr, vr⟩ := addM_spec (m := .nearest) fS fL hsum
  set r := ExecFloat.Binary.add S L .nearest
  -- `r` is faithful to `V`
  have hu := ulp_ge V
  have hfa : |val r - V| ≤ ulp V := by
    rw [vr]; apply F64.faithful
    have h53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    rw [h53, abs_of_pos hV0] at hu
    linarith only [hSL, hu, hV0]
  have hus := ulp_small hV0 hV3
  have hr1 : 1 / 2 ^ 12 ≤ val r := by have := (abs_le.1 hfa).1; linarith only [this, hus, hV]
  have hr2 : val r ≤ 4 := by have := (abs_le.1 hfa).2; linarith only [this, hus, hV3]
  obtain ⟨f, v⟩ := c64Scale_val .nearest fr (K := K) hK hr1 hr2
  refine ⟨f, ?_⟩
  have hfin : c64BigFin false .nearest K S L = c64Scale .nearest K r := rfl
  rw [hfin, v]
  set k : ℤ := (K.toNat : ℤ)
  have hp0 : (0 : ℝ) < 2 ^ (-k) := two_zpow_pos _
  by_cases hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val r * 2 ^ (-k)
  · -- a normal result: exact
    rw [scale_exact .nearest fr hr1 hn, ← sub_mul, abs_mul, abs_of_pos hp0]
    exact (mul_le_mul_of_nonneg_right hfa hp0.le).trans
      (ulp_scale_le hV _ (by omega))
  · -- a subnormal result: `|r·2^-k - V·2^-k| ≤ 2^-1076 + 31·2^-60·V·2^-k < 2^-1075`
    push Not at hn
    have hr0 : 0 < val r := lt_of_lt_of_le (by norm_num) hr1
    have hk : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ (k - 1022) * 2 ^ (-k) := by
      rw [← zpow_add₀ (by norm_num)]; congr 1; ring
    have hrk : val r < 2 ^ (k - 1022) := by
      rw [hk] at hn; exact lt_of_mul_lt_mul_right hn hp0.le
    have hk1 : 1 ≤ k := by
      by_contra hc
      have h1 : (2 : ℝ) ^ (k - 1022) ≤ 2 ^ (-1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-1022 : ℤ) < 1 / 2 ^ 12 := by norm_num
      exact lt_irrefl _ ((h2.trans_le hr1).trans_le (hrk.le.trans h1))
    -- `S + L < 2^(k-1022)`: else `r = RN(S + L) ≥ 2^(k-1022)`
    have hz : val S + val L < 2 ^ (k - 1022) := by
      by_contra hc
      push Not at hc
      have hg : OnGrid ((2 : ℝ) ^ (k - 1022)) :=
        ⟨1, k - 1022, by simp, by norm_num, by omega⟩
      have := Model.roundAt_mono fmt hc
      rw [roundAt_of_onGrid hg, ← vr] at this
      linarith only [this, hrk]
    have hz0 : 0 < val S + val L := by
      have h1 := (abs_le.1 hSL).1
      have h2 : (0 : ℝ) < V - 31 / 2 ^ 60 * V := by nlinarith only [hV0]
      linarith only [h1, h2]
    have hulp : ulp (val S + val L) ≤ 2 ^ (k - 1022 - 53) :=
      ulp_le_of_lt hz0.ne' (by omega) (by rwa [abs_of_pos hz0])
    have hrz : |val r - (val S + val L)| ≤ 2 ^ (k - 1022 - 53) / 2 := by
      rw [vr]
      have := Model.abs_roundAt_sub_le fmt (val S + val L)
      exact this.trans (by unfold Model.halfUlpAt; exact div_le_div_of_nonneg_right hulp (by norm_num))
    have hV1 : V ≤ 2 ^ (k - 1022) * (1 + 1 / 2 ^ 50) := by
      have := (abs_le.1 hSL).1
      have : V * (1 - 31 / 2 ^ 60) ≤ val S + val L := by linarith only [this]
      have hp := two_zpow_pos (k - 1022)
      nlinarith only [this, hz, hp, hV0]
    have hy : |val r * 2 ^ (-k) - V * 2 ^ (-k)| ≤ 2 ^ (-1074 : ℤ) / 2 := by
      rw [← sub_mul, abs_mul, abs_of_pos hp0]
      have e1 : val r - V = (val r - (val S + val L)) + (val S + val L - V) := by ring
      have hb : |val r - V| ≤ 2 ^ (k - 1022 - 53) / 2 + 31 / 2 ^ 60 * V := by
        rw [e1]; have := abs_add_le (val r - (val S + val L)) (val S + val L - V)
        linarith only [this, hrz, hSL]
      have hb' : |val r - V| ≤ 2 ^ (k - 1022) * (1 / 2 ^ 54 + 31 / 2 ^ 60 * (1 + 1 / 2 ^ 50)) := by
        have e2 : (2 : ℝ) ^ (k - 1022 - 53) / 2 = 2 ^ (k - 1022) * (1 / 2 ^ 54) := by
          rw [zpow_sub₀ (by norm_num)]; field_simp
        have := mul_le_mul_of_nonneg_left hV1 (by norm_num : (0 : ℝ) ≤ 31 / 2 ^ 60)
        rw [e2] at hb; nlinarith only [hb, this]
      have := mul_le_mul_of_nonneg_right hb' hp0.le
      rw [mul_comm (2 ^ (k - 1022) : ℝ), mul_assoc, ← hk] at this
      refine this.trans ?_
      rw [show (2 : ℝ) ^ (-1074 : ℤ) / 2 = 1 / 2 ^ 53 * 2 ^ (-1022 : ℤ) by norm_num]
      exact mul_le_mul_of_nonneg_right
        (by norm_num : (1 : ℝ) / 2 ^ 54 + 31 / 2 ^ 60 * (1 + 1 / 2 ^ 50) ≤ 1 / 2 ^ 53)
        (two_zpow_pos _).le
    apply F64.faithful
    exact hy.trans (div_le_div_of_nonneg_right (ulp64_ge_min _) (by norm_num))

end Mathri.Erfc
