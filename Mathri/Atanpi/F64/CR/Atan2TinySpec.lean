/-
The tiny branch of the correctly rounded binary64 `atan2pi` (`a2pTinyAcc` around the word program
`a2tWIR gTOut D`, its accurate path), on finite `0 < a`, `b ≥ 2^-967`, `Q = a/b ≤ 2^-55`:

* `a2pTiny_word`: `a1 = a·2^64` (subnormal `a`, `s = 1`) or `a` (`s = 0`) is normal, and on the
  words of `a1`, `b` the model's `f` (`a2tF`) is `arctan(Q)/π`, with `d ≥ 55`;
* `a2pTinyAcc_rn`, with no axiom: where the word is not `paUnd`, the branch gives `RN(arctan(Q)/π)`
  (`pow`'s `paOut_spec`; `+0` below `2^-1100` where `ie' = 0`);
* `a2pTinyAcc_und`: where it is `paUnd`, a midpoint lies within `2^-248` of `arctan(Q)/π`,
  relatively (`pow`'s `paOut_und`), and `mid_round_ne` turns that into two roundings apart.
-/
module

public import Mathri.Atanpi.F64.CR.Atan2TinyFn
public import Mathri.Atanpi.F64.Atan2TinyOut
public import Mathri.Atanpi.F64.Atan2AccSpec
public import Mathri.Pow.F64.CR.Und
import Mathri.Pow.F64.CR.LinOut
import Mathri.Atanpi.F64.Atan2TinyWord
import Mathri.Atan2.F64.Word
import Mathri.F64.Ops
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Special
import Mathri.Exp2.F64.CR.AccOut

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (arcM arcE)
open Mathri.Atan2 (A2AccData A2AccInst A2LinOK a2WordF)
open Mathri.Pow (paOut paUnd IsMid64)

set_option exponentiation.threshold 2000

/-! ## `a1` -/

set_option maxRecDepth 8000 in
/-- `a1 = a·2^64` for a subnormal `a` (`s = 1`), `a` otherwise (`s = 0`): finite, normal, and
`a = a1·2^(-64·s)`. -/
theorem a2p_a1 {a : Binary64} (fa : Fin64 a) (ha : 0 < val a) :
    let sub := decide ((bits64 a).toNat < (0x0010000000000000#64).toNat)
    let a1 := if sub then a * d64 w2p64 else a
    Fin64 a1 ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ val a1 ∧
      val a = val a1 * 2 ^ (-(64 * (if sub then 1 else 0 : ℕ) : ℤ)) := by
  have hab : (bits64 a).toNat = ExecFloat.Binary.toNatBits a := sp64_bits a
  have waI := Mathri.Atan2.w64_pos_word fa ha
  have da : d64 (ExecFloat.Binary.toNatBits a) = a := ExecFloat.Binary.ofNatBits_toNatBits a
  by_cases hs : (bits64 a).toNat < (0x0010000000000000#64).toNat
  · have hw : ExecFloat.Binary.toNatBits a < 2 ^ 52 := by
      have h := hs; rw [hab, BitVec.toNat_ofNat] at h; omega
    simp only [hs, decide_true, ↓reduceIte]
    have vs : val a = (ExecFloat.Binary.toNatBits a : ℝ) * 2 ^ (-1074 : ℤ) := by
      have h := (val_sub_word hw).2; rwa [ExecFloat.Binary.ofNatBits_toNatBits] at h
    have hw0 : 1 ≤ ExecFloat.Binary.toNatBits a := by
      by_contra h0
      have : ExecFloat.Binary.toNatBits a = 0 := by omega
      rw [this] at vs; simp at vs; linarith only [vs, ha]
    obtain ⟨f64, v64⟩ := a2pPow_word (f := 1087) (by norm_num) (by norm_num)
    rw [show (1087 * 2 ^ 52 : ℕ) = w2p64 by norm_num [w2p64]] at f64 v64
    norm_num at v64
    have e1 : val a * val (d64 w2p64) = ((ExecFloat.Binary.toNatBits a : ℤ) : ℝ) * 2 ^ (-1010 : ℤ) := by
      rw [vs, v64, mul_assoc]; push_cast
      rw [show (18446744073709551616 : ℝ) = 2 ^ (64 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      norm_num
    have hwr : (1 : ℝ) ≤ ((ExecFloat.Binary.toNatBits a : ℤ) : ℝ) := by exact_mod_cast hw0
    have hwr2 : ((ExecFloat.Binary.toNatBits a : ℤ) : ℝ) < 2 ^ 52 := by exact_mod_cast hw
    have fa1 : Fin64 (a * d64 w2p64) := by
      refine mul_fin fa f64 ?_
      rw [e1, abs_of_pos (by positivity)]
      calc _ ≤ (2 : ℝ) ^ 52 * 2 ^ (-1010 : ℤ) :=
            mul_le_mul_of_nonneg_right hwr2.le (two_zpow_pos _).le
        _ ≤ _ := by
            rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
            exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have va1 : val (a * d64 w2p64) = val a * val (d64 w2p64) := by
      refine mul_exact fa1 ?_
      rw [e1]; exact onGrid_of_int _ _ (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : (ExecFloat.Binary.toNatBits a : ℤ) < 2 ^ 53)) (by norm_num)
    have hlo : (2 : ℝ) ^ (-1010 : ℤ) ≤ val (a * d64 w2p64) := by
      rw [va1, e1]
      calc (2 : ℝ) ^ (-1010 : ℤ) = 1 * 2 ^ (-1010 : ℤ) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hwr (two_zpow_pos _).le
    refine ⟨fa1, le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hlo, ?_⟩
    rw [va1, v64]
    norm_num
    ring
  · have hw : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits a := by
      have h := hs; rw [hab, BitVec.toNat_ofNat] at h; omega
    simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fa, ?_, by simp⟩
    rw [← da, Mathri.Atan2.w64_val_normal hw waI]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) (wordAbs_bounds _).1

/-! ## The words -/

/-- `Q = P·2^-d` on the decoded words, `d ≥ 55`. -/
theorem a2p_tinyQ {a1 b : Binary64} (fa1 : Fin64 a1) (fb : Fin64 b)
    (ha1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a1) (hb : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b) {s : ℕ}
    (hQ : val a1 * 2 ^ (-(64 * s : ℕ) : ℤ) / val b ≤ 1 / 2 ^ 55) :
    55 ≤ a2tD (ExecFloat.Binary.toNatBits a1) (ExecFloat.Binary.toNatBits b) s ∧
      val a1 * 2 ^ (-(64 * s : ℕ) : ℤ) / val b =
        (arcM (ExecFloat.Binary.toNatBits a1) : ℝ) / arcM (ExecFloat.Binary.toNatBits b) /
          2 ^ a2tD (ExecFloat.Binary.toNatBits a1) (ExecFloat.Binary.toNatBits b) s := by
  have va := a2p_word_dec fa1 ha1
  have vb := a2p_word_dec fb hb
  set wa := ExecFloat.Binary.toNatBits a1
  set wb := ExecFloat.Binary.toNatBits b
  have hMa : (2 : ℝ) ^ 52 ≤ arcM wa := by exact_mod_cast arcM_ge wa
  have hMb2 : (arcM wb : ℝ) < 2 ^ 53 := by exact_mod_cast Mathri.Atan.arcM_lt wb
  have hMb0 : (0 : ℝ) < arcM wb := by have := arcM_ge wb; positivity
  set E : ℤ := (arcE wa : ℤ) - 64 * s - arcE wb with hE
  have eQ : val a1 * 2 ^ (-(64 * s : ℕ) : ℤ) / val b = (arcM wa : ℝ) / arcM wb * 2 ^ E := by
    rw [va, vb, hE]
    have h1 : (2 : ℝ) ^ ((arcE wa : ℤ) - 1075) * 2 ^ (-(64 * s : ℕ) : ℤ) =
        2 ^ ((arcE wa : ℤ) - 64 * s - arcE wb) * 2 ^ ((arcE wb : ℤ) - 1075) := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    rw [mul_assoc, h1]; field_simp
  have hP : (1 : ℝ) / 2 < (arcM wa : ℝ) / arcM wb := by
    rw [lt_div_iff₀ hMb0]; linarith only [hMa, hMb2]
  have hE55 : E ≤ -55 := by
    by_contra h
    have h2 : (2 : ℝ) ^ (-54 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [eQ] at hQ
    have : (1 : ℝ) / 2 * 2 ^ (-54 : ℤ) < (arcM wa : ℝ) / arcM wb * 2 ^ E :=
      mul_lt_mul hP h2 (by positivity) (by positivity)
    have e : (1 : ℝ) / 2 * 2 ^ (-54 : ℤ) = 1 / 2 ^ 55 := by norm_num
    linarith only [this, e, hQ]
  have hD : (a2tD wa wb s : ℤ) = -E := by
    unfold a2tD; rw [hE] at hE55 ⊢; omega
  refine ⟨by omega, ?_⟩
  rw [eQ, div_eq_mul_inv _ ((2 : ℝ) ^ _), ← zpow_natCast, ← zpow_neg, hD, neg_neg]

/-! ## Rounding -/

set_option maxRecDepth 8000 in
/-- `RN` of `+0` on `(0, 2^-1100)`. -/
theorem rn64_zero_tiny {f : ℝ} (h0 : 0 < f) (h1 : f < (2 : ℝ) ^ (-1100 : ℤ)) :
    RN64 (ExecFloat.Binary.ofNatBits 0) f := by
  refine Mathri.Pow.rn64_fin h0.le ?_ ?_ ?_
  · have : (2 : ℝ) ^ (-1100 : ℤ) < ovf64 := by rw [ovf64_def]; norm_num
    linarith only [h1, this]
  · exact (of_decodes (w := 0) (q := 0) (by decide +kernel)).1
  · rw [(of_decodes (w := 0) (q := 0) (by decide +kernel)).2]
    have hsm : f < 2 ^ (-1074 : ℤ) / 2 := lt_trans h1 (by norm_num)
    have e := Mathri.Pow.roundAt_eq_of_near64 (z := f) (M := 0) (K := -1074)
      (Mathri.Exp2.roundAt_mul_of_step (le_refl _) (Or.inl rfl))
      (by simpa using onGrid_of_int_le 0 (-1074) (by norm_num) (le_refl _))
      (by rw [Int.cast_zero, zero_mul, sub_zero, abs_of_pos h0]; exact hsm)
    rw [e]; simp

set_option maxRecDepth 8000 in
/-- **Across a midpoint the roundings differ**: a midpoint within `2^-248·f` of `f > 0` lies
between `f ∓ f/2^224`, which round to its two neighbours. -/
theorem mid_round_ne {m f : ℝ} (hm : IsMid64 m) (hf : 0 < f) (hmf : |f - m| < f / 2 ^ 248) :
    Model.roundAt fmt (f - |f| / 2 ^ 224) ≠ Model.roundAt fmt (f + |f| / 2 ^ 224) := by
  obtain ⟨P, eb, hP, heb, hPn, rfl⟩ := hm
  rw [abs_of_pos hf]
  set K : ℤ := (eb : ℤ) - 1074 with hK
  have hu : (2 : ℝ) ^ ((eb : ℤ) - 1075) * 2 = 2 ^ K := by
    rw [hK, show (eb : ℤ) - 1074 = ((eb : ℤ) - 1075) + 1 by ring, zpow_add_one₀ (by norm_num)]
  set u := (2 : ℝ) ^ ((eb : ℤ) - 1075) with hud
  have hu0 : 0 < u := by positivity
  have hm' : (((2 * P + 1 : ℕ) : ℝ)) * u = (2 * P + 1) * u := by push_cast; ring
  rw [hm'] at hmf
  obtain ⟨h1, h2⟩ := abs_lt.1 hmf
  have hPr : (P : ℝ) < 2 ^ 53 := by exact_mod_cast hP
  -- `δ = f/2^226` is below `u`
  have hfm : f < (4 * P + 2) * u := by
    have : f / 2 ^ 248 ≤ f / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hf]
    linarith only [h2, this]
  have hδ : f / 2 ^ 226 < u := by
    rw [div_lt_iff₀ (by positivity)]
    have : (4 * P + 2 : ℝ) ≤ 2 ^ 226 := by linarith only [hPr]
    nlinarith only [hfm, this, hu0]
  have hδ0 : 0 < f / 2 ^ 226 := by positivity
  have hK1 : -1074 ≤ K := by rw [hK]; omega
  -- the step: `2^(K+52) ≤ 2P·u` unless `K = -1074`
  have hstep : ∀ y : ℝ, 2 * P * u ≤ y → K = -1074 ∨ (2 : ℝ) ^ (K + 52) ≤ y := by
    intro y hy
    rcases hPn with hPn | hPn
    · right
      have : (2 : ℝ) ^ (K + 52) = 2 ^ 52 * 2 ^ K := by
        rw [zpow_add₀ (by norm_num), mul_comm]; norm_num
      rw [this, ← hu]
      have : (2 : ℝ) ^ 52 ≤ P := by exact_mod_cast hPn
      nlinarith only [this, hy, hu0]
    · left; rw [hK, hPn]; norm_num
  -- below: rounds to `P·2^K`; above: to `(P+1)·2^K`
  have hlo : Model.roundAt fmt ((2 * P + 1) * u - f / 2 ^ 226) = (P : ℤ) * 2 ^ K := by
    refine Mathri.Pow.roundAt_eq_of_near64
      (Mathri.Exp2.roundAt_mul_of_step hK1 (hstep _ (by linarith only [hδ]))) ?_ ?_
    · exact onGrid_of_int _ _ (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hP) hK1
    · rw [← hu, abs_lt]; push_cast; constructor <;> linarith only [hδ, hδ0]
  have hhi : Model.roundAt fmt ((2 * P + 1) * u + f / 2 ^ 226) = ((P + 1 : ℕ) : ℤ) * 2 ^ K := by
    refine Mathri.Pow.roundAt_eq_of_near64
      (Mathri.Exp2.roundAt_mul_of_step hK1 (hstep _ (by linarith only [hδ0, hu0]))) ?_ ?_
    · exact onGrid_of_int_le _ _ (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hP) hK1
    · rw [← hu, abs_lt]; push_cast; constructor <;> linarith only [hδ, hδ0]
  have l1 : f - f / 2 ^ 224 ≤ (2 * P + 1) * u - f / 2 ^ 226 := by
    have : f / 2 ^ 248 + f / 2 ^ 226 ≤ f / 2 ^ 224 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hf]
    linarith only [h2, this]
  have l2 : (2 * P + 1) * u + f / 2 ^ 226 ≤ f + f / 2 ^ 224 := by
    have : f / 2 ^ 248 + f / 2 ^ 226 ≤ f / 2 ^ 224 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hf]
    linarith only [h1, this]
  have m1 := Model.roundAt_mono fmt l1
  have m2 := Model.roundAt_mono fmt l2
  rw [hlo] at m1
  rw [hhi] at m2
  intro h
  rw [h] at m1
  have hK0 : (0 : ℝ) < 2 ^ K := by positivity
  push_cast at m1 m2
  nlinarith only [m1, m2, hK0]

end Mathri.Atanpi
