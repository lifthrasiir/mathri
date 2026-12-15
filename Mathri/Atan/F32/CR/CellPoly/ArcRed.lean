/-
The reduction of the CellPoly `mathri_asinf_cr` and `mathri_acosf_cr`
(`Mathri.Atan.F32.CR.CellPoly.ArcFn`) on a finite binary64 `2^-13 ≤ t ≤ 2^200`, in any rounding
mode (`arcRed_spec`). With `k = bits(t)/2^48` and the index `i` of `k` (`arcIx`), the computed `h`
is finite and within `δ = 3·2^-52 + 2^-100` (`0` for `t < 2^-6`) relatively of

    x = t                         t < 2^-6           (i = 0, C[0] = 0)
      = (t - c)/(1 + t·c)         2^-6 ≤ t < 64      (c = C[i], 1 ≤ i ≤ 192)
      = -1/t                      t ≥ 64             (i = 193)

and `arctan t = acpTarget i + arctan x`. `t - c` is exact, `t·c` and `1 + t·c` are rounded (unlike
`atanf`, `t` has 53 bits), so `h` takes one more `2^-52` than there. `x` is `0` exactly when `t = c`,
and then `h = 0`; otherwise `|x| ≥ 2^-200`. Also `|x| ≤ 1/64 + 2^-29`, and `|x| ≤ arctan t / 15`
from `2^-6` on.

For `t` the centre `C[i]` and the binade of the word: `t = T·P`, `c = M·P` with `P = 2^(E-1075)` the
spacing of `t`, `2^52 ≤ T, M < 2^53` and `|T - M| ≤ 2^47 + 2^24` (`arc_mid_words`).
-/
module

public import Mathri.Atan.F32.CR.CellPoly.ArcFn
public import Mathri.Atan.F32.CR.CellPoly.Tab
public import Mathri.F64.Scale
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The relative error of the computed `h`. -/
noncomputable abbrev arcδ : ℝ := 3 / 2 ^ 52 + 1 / 2 ^ 100

/-- The table index of `k = bits(t)/2^48`. -/
def arcIx (k : ℕ) : ℕ := if k < 16272 then 0 else if k < 16464 then k - 16271 else 193

theorem arcIx_le (k : ℕ) : arcIx k ≤ 193 := by unfold arcIx; split_ifs <;> omega

/-- The exact reduced argument of `t`, by `k`. -/
noncomputable def arcHX (k : ℕ) (t : ℝ) : ℝ :=
  if k < 16272 then t
  else if k < 16464 then (t - acpCQ (arcIx k)) / (1 + t * acpCQ (arcIx k))
  else -1 / t

private theorem two_m1022_le : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 200 := by
  rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-! ## The words -/

theorem arcK_toNat {t : Binary64} (hb : ExecFloat.Binary.toNatBits t < 2 ^ 63) :
    (arcK t).toNat = ExecFloat.Binary.toNatBits t / 2 ^ 48 := by
  unfold arcK
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

theorem arcIdx_eq {k : ℕ} (hk : k < 2 ^ 15) :
    arcIdx (BitVec.ofNat 32 k) = BitVec.ofNat 32 (arcIx k) := by
  have hk32 : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold arcIdx arcIx
  simp only [hk32, show (16272#32).toNat = 16272 from rfl, show (16464#32).toNat = 16464 from rfl]
  split_ifs with h1 h2
  · rfl
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hk32, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rfl

/-- The word of a positive normal `t`: `k < 2^15`, `arcK t = k`, and the table entry of `t`. -/
theorem arcTab_eq {t : Binary64} (hb : ExecFloat.Binary.toNatBits t < 2 ^ 63)
    (L : List (BitVec 64)) (hlen : L.length = 256) :
    arcK t = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t / 2 ^ 48) ∧
      acpTab L (arcIdx (arcK t)) =
        ExecFloat.Binary.ofNatBits (L.getD (arcIx (ExecFloat.Binary.toNatBits t / 2 ^ 48)) 0).toNat := by
  have hk : arcK t = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t / 2 ^ 48) := by
    apply BitVec.eq_of_toNat_eq
    rw [arcK_toNat hb, BitVec.toNat_ofNat]; omega
  refine ⟨hk, ?_⟩
  have hix := arcIx_le (ExecFloat.Binary.toNatBits t / 2 ^ 48)
  rw [hk, arcIdx_eq (by omega), acpTab, hlen, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : arcIx (ExecFloat.Binary.toNatBits t / 2 ^ 48) < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : arcIx (ExecFloat.Binary.toNatBits t / 2 ^ 48) < 256)]

/-- The rational facts of a word of `[2^-6, 64)`: `t = T·P`, `c = M·P`, `P = 2^(E-1075)`. -/
private theorem arc_mid_words {b : ℕ} (hb0 : 16272 * 2 ^ 48 ≤ b) (hb1 : b < 16464 * 2 ^ 48) :
    ∃ (T M : ℕ) (N : ℤ) (E : ℕ), wordAbs b = (T : ℝ) * 2 ^ ((E : ℤ) - 1075) ∧
      (acpCQ (arcIx (b / 2 ^ 48)) : ℝ) = (M : ℝ) * 2 ^ ((E : ℤ) - 1075) ∧ 2 ^ 52 ≤ T ∧
      T < 2 ^ 53 ∧ 2 ^ 52 ≤ M ∧ M < 2 ^ 53 ∧ (N : ℝ) = (T : ℝ) - M ∧ |N| ≤ 2 ^ 47 + 2 ^ 24 ∧
      1017 ≤ E ∧ E ≤ 1028 ∧ 1 ≤ arcIx (b / 2 ^ 48) ∧ arcIx (b / 2 ^ 48) ≤ 192 := by
  have hix : arcIx (b / 2 ^ 48) = b / 2 ^ 48 - 16271 := by
    unfold arcIx; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have hk : arcIx (b / 2 ^ 48) + 1935 = b / 2 ^ 48 - 14336 := by omega
  obtain ⟨E, hE⟩ : ∃ E, E = b / 2 ^ 52 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = b % 2 ^ 52 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = b / 2 ^ 48 % 16 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = b % 2 ^ 48 := ⟨_, rfl⟩
  have hFjl : F = j * 2 ^ 48 + l := by omega
  have hEk : (b / 2 ^ 48 - 14336) / 16 = E - 896 := by omega
  have hjk : (b / 2 ^ 48 - 14336) % 16 = j := by omega
  refine ⟨2 ^ 52 + F, 2 ^ 52 + (2 * j + 1) * 2 ^ 47 + 2 ^ 24, (l : ℤ) - 2 ^ 47 - 2 ^ 24, E, ?_, ?_,
    by omega, by omega, by omega, by omega, ?_, ?_, by omega, by omega, by omega, by omega⟩
  · rw [wordAbs, ← hE, ← hF]
  · rw [acpCQ, ite_eq_right (by omega), hk, hEk, hjk]
    push_cast
    rw [Nat.cast_sub (by omega : 896 ≤ E)]
    push_cast
    rw [show ((E : ℤ) - 896 - 155) = ((E : ℤ) - 1075) + 24 by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num; ring
  · have h1 : (F : ℝ) = (j : ℝ) * 2 ^ 48 + l := by exact_mod_cast hFjl
    push_cast
    rw [h1]; ring
  · rw [abs_le]; constructor <;> omega

/-- **The reduced argument of an entry `1 ≤ i ≤ 192`**, in the reals. -/
theorem arc_mid_real {P t c N : ℝ} (hP0 : 1 / 2 ^ 58 ≤ P) (hP1 : P ≤ 1 / 2 ^ 47)
    (ht0 : 2 ^ 52 * P ≤ t) (ht1 : t ≤ 2 ^ 53 * P) (hc0 : 2 ^ 52 * P ≤ c) (hc1 : c ≤ 2 ^ 53 * P)
    (hN : t - c = N * P) (hN1 : |N| ≤ 2 ^ 47 + 2 ^ 24) :
    0 < 1 + t * c ∧ 1 + t * c ≤ 2 ^ 13 ∧ |(t - c) / (1 + t * c)| ≤ 1 / 64 + 1 / 2 ^ 29 ∧
      |(t - c) / (1 + t * c)| ≤ arctan t / 15 ∧ (1 ≤ |N| → 1 / 2 ^ 71 ≤ |(t - c) / (1 + t * c)|) := by
  have hPp : 0 < P := lt_of_lt_of_le (by norm_num) hP0
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht0
  have hcp : 0 < c := lt_of_lt_of_le (by positivity) hc0
  have htc0 : 0 ≤ t * c := by positivity
  have hD : 0 < 1 + t * c := by linarith only [htc0]
  have hdabs : |t - c| = |N| * P := by rw [hN, abs_mul, abs_of_pos hPp]
  have hDu : 1 + t * c ≤ 2 ^ 13 := by
    have h1 : t * c ≤ (2 ^ 53 * P) * (2 ^ 53 * P) := mul_le_mul ht1 hc1 hcp.le (by positivity)
    have h2 : 2 ^ 53 * P ≤ 64 := by
      have := mul_le_mul_of_nonneg_left hP1 (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
      linarith only [this, show (2 : ℝ) ^ 53 * (1 / 2 ^ 47) = 64 by norm_num]
    have h3 : (2 ^ 53 * P) * (2 ^ 53 * P) ≤ 64 * 64 := mul_le_mul h2 h2 (by positivity) (by norm_num)
    linarith only [h1, h3]
  rw [abs_div, abs_of_pos hD, hdabs]
  refine ⟨hD, hDu, ?_, ?_, ?_⟩
  · -- `1 + t·c ≥ 1 + (2^52 P)^2 ≥ 2·2^52 P`
    have h1 : (2 ^ 52 * P) * (2 ^ 52 * P) ≤ t * c := mul_le_mul ht0 hc0 (by positivity) htp.le
    have h2 : 2 * (2 ^ 52 * P) ≤ 1 + (2 ^ 52 * P) * (2 ^ 52 * P) := by
      nlinarith only [sq_nonneg (2 ^ 52 * P - 1)]
    rw [div_le_iff₀ hD]
    have h3 : (2 ^ 47 + 2 ^ 24) * P ≤ (1 / 64 + 1 / 2 ^ 29) * (2 * (2 ^ 52 * P)) := by
      have : (1 / 64 + 1 / 2 ^ 29 : ℝ) * (2 * 2 ^ 52) = 2 ^ 47 + 2 ^ 24 := by norm_num
      nlinarith only [this, hPp]
    have h4 : (1 / 64 + 1 / 2 ^ 29) * (2 * (2 ^ 52 * P)) ≤ (1 / 64 + 1 / 2 ^ 29) * (1 + t * c) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by norm_num)
    have h5 : |N| * P ≤ (2 ^ 47 + 2 ^ 24) * P := mul_le_mul_of_nonneg_right hN1 hPp.le
    linarith only [h5, h3, h4]
  · -- `|t - c|·(1 + t²) ≤ 2·|t - c|·(1 + t·c)` and `2|t - c| ≤ t/15`
    have hat := Mathri.Real.div_one_add_sq_le_arctan htp.le
    have hA : 0 < 1 + t ^ 2 := by positivity
    have h1 : t ^ 2 ≤ 2 * (t * c) := by
      have : t ≤ 2 * c := by linarith only [ht1, hc0]
      nlinarith only [this, htp]
    have h2 : 2 * (|N| * P) ≤ t / 15 := by
      have h5 : |N| * P ≤ (2 ^ 47 + 2 ^ 24) * P := mul_le_mul_of_nonneg_right hN1 hPp.le
      have : 2 * ((2 ^ 47 + 2 ^ 24) * P) ≤ 2 ^ 52 * P / 15 := by nlinarith only [hPp]
      linarith only [h5, this, ht0]
    have h3 : |N| * P / (1 + t * c) ≤ (t / 15) / (1 + t ^ 2) := by
      rw [div_le_div_iff₀ hD hA]
      have h0 : 0 ≤ |N| * P := by positivity
      have : |N| * P * (1 + t ^ 2) ≤ |N| * P * (2 * (1 + t * c)) :=
        mul_le_mul_of_nonneg_left (by linarith only [h1]) h0
      nlinarith only [this, h2, hD]
    have h4 : (t / 15) / (1 + t ^ 2) = (t / (1 + t ^ 2)) / 15 := by ring
    rw [h4] at h3
    linarith only [h3, hat]
  · intro hN0
    rw [le_div_iff₀ hD]
    have : 1 / 2 ^ 71 * (1 + t * c) ≤ 1 / 2 ^ 71 * 2 ^ 13 :=
      mul_le_mul_of_nonneg_left hDu (by norm_num)
    have e : (1 : ℝ) / 2 ^ 71 * 2 ^ 13 = 1 / 2 ^ 58 := by norm_num
    have h5 : 1 * P ≤ |N| * P := mul_le_mul_of_nonneg_right hN0 hPp.le
    linarith only [this, e, hP0, h5]

/-- **The rounded quotient** `h ≈ n/d`, `d` within `(2 + 2^-51)·2^-52` of `D ≥ 1` relatively: within
`δ` of `n/D` relatively, for `|n/D| ≥ 2^-71`. -/
theorem arc_div_real {n D d h : ℝ} (hD : 1 ≤ D) (hd : |d - D| ≤ (2 / 2 ^ 52 + 1 / 2 ^ 103) * D)
    (hh : |h - n / d| ≤ 1 / 2 ^ 52 * |n / d| + 2 * η) (hlo : 1 / 2 ^ 71 ≤ |n / D|) :
    |h - n / D| ≤ arcδ * |n / D| := by
  obtain ⟨x, hx⟩ : ∃ x, x = n / D := ⟨_, rfl⟩
  rw [← hx] at hlo ⊢
  have hDp : 0 < D := by linarith only [hD]
  have hd0 : (1 - (2 / 2 ^ 52 + 1 / 2 ^ 103)) * D ≤ d := by
    have := (abs_le.1 hd).1; linarith only [this]
  have hdp : 0 < d := lt_of_lt_of_le (by nlinarith only [hDp]) hd0
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (2 / 2 ^ 52 + 1 / 2 ^ 103) * (1 + 1 / 2 ^ 50) := ⟨_, rfl⟩
  have e : n / d - x = x * (D - d) / d := by rw [hx]; field_simp
  have hq : |n / d - x| ≤ K * |x| := by
    rw [e, abs_div, abs_mul, abs_of_pos hdp, div_le_iff₀ hdp]
    have h1 : |D - d| ≤ (2 / 2 ^ 52 + 1 / 2 ^ 103) * D := by rw [abs_sub_comm]; exact hd
    have h2 : |x| * |D - d| ≤ |x| * ((2 / 2 ^ 52 + 1 / 2 ^ 103) * D) :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h3 : (2 / 2 ^ 52 + 1 / 2 ^ 103) * D ≤ K * d := by
      have hk : (2 / 2 ^ 52 + 1 / 2 ^ 103 : ℝ) ≤ K * (1 - (2 / 2 ^ 52 + 1 / 2 ^ 103)) := by
        rw [hK]; norm_num
      have hK0 : 0 ≤ K := by rw [hK]; norm_num
      have := mul_le_mul_of_nonneg_left hd0 hK0
      nlinarith only [hk, this, hDp]
    have h4 : |x| * ((2 / 2 ^ 52 + 1 / 2 ^ 103) * D) ≤ |x| * (K * d) :=
      mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    linarith only [h2, h4]
  have hnd : |n / d| ≤ (1 + K) * |x| := by
    have := abs_sub_abs_le_abs_sub (n / d) x
    linarith only [this, hq]
  have hη : 2 * η ≤ 1 / 2 ^ 1000 * |x| := by
    have : 2 * η = 1 / 2 ^ 1074 := by norm_num [η]
    rw [this]
    have h2 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 1000 * (1 / 2 ^ 71) := by norm_num
    have := mul_le_mul_of_nonneg_left hlo (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 1000)
    linarith only [h2, this]
  have h5 := abs_sub_le h (n / d) x
  have h6 : 1 / 2 ^ 52 * |n / d| ≤ 1 / 2 ^ 52 * ((1 + K) * |x|) :=
    mul_le_mul_of_nonneg_left hnd (by norm_num)
  have h7 : 1 / 2 ^ 52 * ((1 + K) * |x|) + K * |x| + 1 / 2 ^ 1000 * |x| ≤ arcδ * |x| := by
    have : 1 / 2 ^ 52 * (1 + K) + K + 1 / 2 ^ 1000 ≤ arcδ := by rw [hK]; norm_num [arcδ]
    nlinarith only [this, abs_nonneg x]
  calc |h - x| ≤ |h - n / d| + |n / d - x| := h5
    _ ≤ (1 / 2 ^ 52 * |n / d| + 2 * η) + K * |x| := add_le_add hh hq
    _ ≤ (1 / 2 ^ 52 * ((1 + K) * |x|) + 1 / 2 ^ 1000 * |x|) + K * |x| :=
        add_le_add (add_le_add h6 hη) le_rfl
    _ = 1 / 2 ^ 52 * ((1 + K) * |x|) + K * |x| + 1 / 2 ^ 1000 * |x| := by ring
    _ ≤ arcδ * |x| := h7

/-! ## The three ranges -/

variable (m : Mode) (W : ACPWords)

/-- **The middle entries.** -/
theorem arcRed_mid (hC : acpCOK W.C = true) {t : Binary64} (hf : Fin64 t)
    (hb : ExecFloat.Binary.toNatBits t < 2 ^ 63) (hb52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits t)
    (hv : val t = wordAbs (ExecFloat.Binary.toNatBits t))
    (hk0 : 16272 ≤ ExecFloat.Binary.toNatBits t / 2 ^ 48)
    (hk1 : ExecFloat.Binary.toNatBits t / 2 ^ 48 < 16464) :
    Fin64 (arcRedM m W t) ∧
      |val (arcRedM m W t) - arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t)| ≤
        arcδ * |arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t)| ∧
      (arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t) = 0 → val (arcRedM m W t) = 0) ∧
      (arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t) ≠ 0 →
        1 / 2 ^ 71 ≤ |arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t)|) ∧
      |arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t)| ≤ 1 / 64 + 1 / 2 ^ 29 ∧
      |arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t)| ≤ arctan (val t) / 15 ∧
      arctan (val t) = acpTarget (arcIx (ExecFloat.Binary.toNatBits t / 2 ^ 48)) +
        arctan (arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t)) := by
  obtain ⟨b, hbd⟩ : ∃ b, ExecFloat.Binary.toNatBits t = b := ⟨_, rfl⟩
  rw [hbd] at hb hb52 hv hk0 hk1 ⊢
  obtain ⟨T, M, N, E, ht, hc, hT0, hT1, hM0, hM1, hN, hN1, hE0, hE1, hi0, hi1⟩ :=
    arc_mid_words (b := b) (by omega) (by omega)
  set P : ℝ := 2 ^ ((E : ℤ) - 1075) with hP
  have hPp : 0 < P := by positivity
  have hP0 : 1 / 2 ^ 58 ≤ P := by
    rw [hP, show (1 : ℝ) / 2 ^ 58 = 2 ^ (-58 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hP1 : P ≤ 1 / 2 ^ 47 := by
    rw [hP, show (1 : ℝ) / 2 ^ 47 = 2 ^ (-47 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  set c : ℝ := (acpCQ (arcIx (b / 2 ^ 48)) : ℝ) with hcd
  have hT0' : (2 : ℝ) ^ 52 ≤ (T : ℝ) := by exact_mod_cast hT0
  have hT1' : (T : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hT1.le
  have hM0' : (2 : ℝ) ^ 52 ≤ (M : ℝ) := by exact_mod_cast hM0
  have hM1' : (M : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hM1.le
  have ht' : val t = T * P := by rw [hv, ht]
  have hd : val t - c = (N : ℝ) * P := by rw [ht', hc, hN]; ring
  have hN1' : |(N : ℝ)| ≤ 2 ^ 47 + 2 ^ 24 := by exact_mod_cast hN1
  obtain ⟨hD, hDu, hb1, hb2, hb3⟩ := arc_mid_real (P := P) (t := val t) (c := c) (N := (N : ℝ))
    hP0 hP1 (by rw [ht']; exact mul_le_mul_of_nonneg_right hT0' hPp.le)
    (by rw [ht']; exact mul_le_mul_of_nonneg_right hT1' hPp.le)
    (by rw [hc]; exact mul_le_mul_of_nonneg_right hM0' hPp.le)
    (by rw [hc]; exact mul_le_mul_of_nonneg_right hM1' hPp.le) hd hN1'
  have h64 : 2 ^ 53 * P ≤ 64 := by
    have := mul_le_mul_of_nonneg_left hP1 (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
    linarith only [this, show (2 : ℝ) ^ 53 * (1 / 2 ^ 47) = 64 by norm_num]
  have ht64 : val t ≤ 64 := by
    rw [ht']; linarith only [mul_le_mul_of_nonneg_right hT1' hPp.le, h64]
  have hc64 : c ≤ 64 := by
    rw [hc]; linarith only [mul_le_mul_of_nonneg_right hM1' hPp.le, h64]
  have ht0 : 0 ≤ val t := by rw [ht']; positivity
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hHX : arcHX (b / 2 ^ 48) (val t) = (val t - c) / (1 + val t * c) := by
    rw [arcHX, ite_eq_right (by omega), ite_eq_left hk1]
  rw [hHX]
  -- the program
  simp only [acpCOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hC
  obtain ⟨hlen, hdec⟩ := hC
  obtain ⟨fc, vc⟩ := of_decodes (hdec (arcIx (b / 2 ^ 48)) (by omega))
  rw [← hcd] at vc
  obtain ⟨hkk, htab⟩ := arcTab_eq (t := t) (by rw [hbd]; exact hb) W.C hlen
  rw [hbd] at hkk htab
  have hcond : (arcK t).toNat < (16464#32).toNat := by
    rw [hkk, BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) hk1
  set cw := (ExecFloat.Binary.ofNatBits (W.C.getD (arcIx (b / 2 ^ 48)) 0).toNat : Binary64)
  have hred : arcRedM m W t = div64M m (sub64M m t cw) (add64M m (f64w wACPOne) (mul64M m t cw)) := by
    unfold arcRedM; dsimp only; rw [htab, ite_eq_left hcond]
  rw [hred]
  -- `t - c`, exact
  obtain ⟨fs, vs⟩ := subM_exact m hf fc
    (by
      rw [vc, hd]
      have : |(N : ℝ) * P| ≤ (2 ^ 47 + 2 ^ 24) * (1 / 2 ^ 47) := by
        rw [abs_mul, abs_of_pos hPp]; exact mul_le_mul hN1' hP1 hPp.le (by norm_num)
      have h3 : (2 ^ 47 + 2 ^ 24) * (1 / 2 ^ 47) ≤ (2 : ℝ) ^ (1023 : ℤ) := by norm_num
      linarith only [this, h3])
    (by
      rw [vc, hd]
      exact onGrid_of_int N ((E : ℤ) - 1075)
        (lt_of_le_of_lt hN1 (by norm_num)) (by omega))
  -- `t·c`, rounded
  have htc : val t * val cw = val t * c := by rw [vc]
  have htc0 : 0 ≤ val t * c := mul_nonneg ht0 hc0
  have htcl : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val t * c| := by
    rw [abs_of_nonneg htc0]
    have h1 : (2 ^ 52 * P) * (2 ^ 52 * P) ≤ val t * c :=
      mul_le_mul (by rw [ht']; exact mul_le_mul_of_nonneg_right hT0' hPp.le)
        (by rw [hc]; exact mul_le_mul_of_nonneg_right hM0' hPp.le) (by positivity) ht0
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 ^ 52 * P) * (2 ^ 52 * P) := by
      have : (1 : ℝ) / 2 ^ 6 ≤ 2 ^ 52 * P := by
        have := mul_le_mul_of_nonneg_left hP0 (by norm_num : (0 : ℝ) ≤ 2 ^ 52)
        linarith only [this, show (2 : ℝ) ^ 52 * (1 / 2 ^ 58) = 1 / 2 ^ 6 by norm_num]
      have h3 : (1 : ℝ) / 2 ^ 6 * (1 / 2 ^ 6) ≤ (2 ^ 52 * P) * (2 ^ 52 * P) :=
        mul_le_mul this this (by norm_num) (by positivity)
      exact le_trans two_m1022_le (le_trans (by norm_num) h3)
    linarith only [h1, h2]
  have htcu : val t * c ≤ 64 * 64 := mul_le_mul ht64 hc64 hc0 (by norm_num)
  obtain ⟨fp, vp⟩ := mulM_spec m hf fc
    (by rw [htc, abs_of_nonneg htc0]; linarith only [htcu, show (64 : ℝ) * 64 ≤ 2 ^ (1023 : ℤ) by norm_num])
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have ep : |val (mul64M m t cw) - val t * c| ≤ 1 / 2 ^ 52 * (val t * c) := by
    rw [show mul64M m t cw = ExecFloat.Binary.mul t cw m from rfl, vp, htc]
    have := roundAtM_relErr m htcl
    rwa [hu, abs_of_nonneg htc0] at this
  -- `1 + t·c`, rounded
  obtain ⟨f1, v1⟩ := of_decodes (w := wACPOne) (q := 1) (by decide +kernel)
  set D : ℝ := 1 + val t * c with hDdef
  have hp0 : 0 ≤ val (mul64M m t cw) := by
    have := (abs_le.1 ep).1
    have h2 : 1 / 2 ^ 52 * (val t * c) ≤ val t * c := by nlinarith only [htc0]
    linarith only [this, h2]
  have hsum : val (f64w wACPOne) + val (mul64M m t cw) = 1 + val (mul64M m t cw) := by
    rw [v1]; push_cast; ring
  obtain ⟨fd, vd⟩ := addM_spec m f1 fp
    (by
      rw [hsum, abs_of_nonneg (by linarith only [hp0])]
      have := (abs_le.1 ep).2
      have h2 : 1 / 2 ^ 52 * (val t * c) ≤ val t * c := by nlinarith only [htc0]
      linarith only [this, h2, htcu, show (1 : ℝ) + (64 * 64 + 64 * 64) ≤ 2 ^ (1023 : ℤ) by norm_num])
  set d := val (add64M m (f64w wACPOne) (mul64M m t cw)) with hd_def
  have ed : |d - D| ≤ (2 / 2 ^ 52 + 1 / 2 ^ 103) * D := by
    have hz : (2 : ℝ) ^ (-1022 : ℤ) ≤ |1 + val (mul64M m t cw)| := by
      rw [abs_of_nonneg (by linarith only [hp0] : (0 : ℝ) ≤ 1 + val (mul64M m t cw))]
      exact le_trans two_m1022_le (by linarith only [hp0])
    have e1 := roundAtM_relErr m hz
    rw [hu, abs_of_nonneg (by linarith only [hp0] : (0 : ℝ) ≤ 1 + val (mul64M m t cw))] at e1
    have e2 : d = Model.roundAt fmt (1 + val (mul64M m t cw)) m := by
      rw [vd, hsum]
    rw [e2]
    have e3 : Model.roundAt fmt (1 + val (mul64M m t cw)) m - D =
        (Model.roundAt fmt (1 + val (mul64M m t cw)) m - (1 + val (mul64M m t cw))) +
          (val (mul64M m t cw) - val t * c) := by rw [hDdef]; ring
    rw [e3]
    refine (abs_add_le _ _).trans ?_
    have h4 : 1 + val (mul64M m t cw) ≤ D + 1 / 2 ^ 52 * (val t * c) := by
      have := (abs_le.1 ep).2; rw [hDdef]; linarith only [this]
    have h5 : val t * c ≤ D := by rw [hDdef]; linarith only
    have h6 : 1 / 2 ^ 52 * (1 + val (mul64M m t cw)) ≤
        1 / 2 ^ 52 * (D + 1 / 2 ^ 52 * D) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have : 1 / 2 ^ 52 * (val t * c) ≤ 1 / 2 ^ 52 * D :=
        mul_le_mul_of_nonneg_left h5 (by norm_num)
      linarith only [h4, this]
    have h7 : 1 / 2 ^ 52 * (val t * c) ≤ 1 / 2 ^ 52 * D :=
      mul_le_mul_of_nonneg_left h5 (by norm_num)
    have hD0 : 0 ≤ D := by rw [hDdef]; linarith only [htc0]
    have h8 : 1 / 2 ^ 52 * (D + 1 / 2 ^ 52 * D) + 1 / 2 ^ 52 * D ≤ (2 / 2 ^ 52 + 1 / 2 ^ 103) * D := by
      nlinarith only [hD0]
    linarith only [e1, ep, h6, h7, h8]
  have hD1 : 1 ≤ D := by rw [hDdef]; linarith only [htc0]
  have hdpos : 1 / 2 ≤ d := by
    have := (abs_le.1 ed).1
    have h2 : (2 / 2 ^ 52 + 1 / 2 ^ 103) * D ≤ 1 / 2 * D :=
      mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [hD1])
    linarith only [this, h2, hD1]
  have hn : val (sub64M m t cw) = val t - c := by
    rw [show sub64M m t cw = ExecFloat.Binary.sub t cw m from rfl, vs, vc]
  have hq_le : |val (sub64M m t cw) / d| ≤ (2 : ℝ) ^ (1023 : ℤ) := by
    rw [hn, abs_div, abs_of_pos (show (0 : ℝ) < d by linarith only [hdpos]),
      div_le_iff₀ (show (0 : ℝ) < d by linarith only [hdpos])]
    have : |val t - c| ≤ 64 := by
      rw [abs_le]; constructor <;> linarith only [ht64, hc64, ht0, hc0]
    have h3 : (64 : ℝ) ≤ 2 ^ (1023 : ℤ) * (1 / 2) := by norm_num
    have h4 : (2 : ℝ) ^ (1023 : ℤ) * (1 / 2) ≤ 2 ^ (1023 : ℤ) * d :=
      mul_le_mul_of_nonneg_left hdpos (by positivity)
    linarith only [this, h3, h4]
  -- the angles
  have hang : arctan (val t) = acpTarget (arcIx (b / 2 ^ 48)) + arctan ((val t - c) / D) := by
    have hi193 : arcIx (b / 2 ^ 48) ≠ 193 := by omega
    rw [acpTarget, ite_eq_right hi193]
    have hac : -1 < val t * c := by linarith only [htc0]
    have := Mathri.Real.arctan_sub_eq hac
    rw [← hcd]
    linarith only [this]
  by_cases hN0 : N = 0
  · -- `t = c`: `h = 0`
    have hx0 : val t - c = 0 := by rw [hd, hN0]; simp
    obtain ⟨fh, vh⟩ := divM_zero m fs fd (by rw [hn, hx0])
      (by rw [← hd_def]; linarith only [hdpos])
    rw [hx0, zero_div, abs_zero, mul_zero]
    refine ⟨fh, by rw [vh, sub_zero, abs_zero], fun _ => vh, fun h => absurd rfl h,
      by norm_num, by have := arctan_nonneg.2 ht0; linarith only [this], ?_⟩
    rw [hang, hx0, zero_div]
  · have hN0' : (1 : ℝ) ≤ |(N : ℝ)| := by
      have : 1 ≤ |N| := Int.one_le_abs hN0
      exact_mod_cast this
    have hlo := hb3 hN0'
    obtain ⟨fh, eh⟩ := divM_err m fs fd (by rw [← hd_def]; linarith only [hdpos])
      (by rw [← hd_def]; exact hq_le)
    rw [hu, ← hd_def, hn] at eh
    refine ⟨fh, arc_div_real hD1 ed eh hlo, fun h0 => ?_, fun _ => hlo, hb1, hb2, hang⟩
    rw [h0, abs_zero] at hlo
    norm_num at hlo

/-- **Below `2^-6`**: `h = t` exactly. -/
theorem arcRed_small (hC : acpCOK W.C = true) {t : Binary64} (hf : Fin64 t)
    (hb : ExecFloat.Binary.toNatBits t < 2 ^ 63) (ht0 : 0 ≤ val t) (ht1 : val t ≤ 1)
    (hk : ExecFloat.Binary.toNatBits t / 2 ^ 48 < 16272) :
    Fin64 (arcRedM m W t) ∧ val (arcRedM m W t) = val t := by
  simp only [acpCOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hC
  obtain ⟨hlen, hdec⟩ := hC
  have hix : arcIx (ExecFloat.Binary.toNatBits t / 2 ^ 48) = 0 := by unfold arcIx; rw [ite_eq_left hk]
  obtain ⟨fc, vc⟩ := of_decodes (hdec 0 (by omega))
  have hc0 : (acpCQ 0 : ℝ) = 0 := by simp [acpCQ]
  rw [hc0] at vc
  obtain ⟨hkk, htab⟩ := arcTab_eq hb W.C hlen
  rw [hix] at htab
  have hcond : (arcK t).toNat < (16464#32).toNat := by
    rw [hkk, BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (lt_trans hk (by norm_num))
  unfold arcRedM
  dsimp only
  rw [htab, ite_eq_left hcond]
  have hab : |val t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
  obtain ⟨fs, vs⟩ := subM_exact m hf fc (by rw [vc, sub_zero]; exact hab.trans (by norm_num))
    (by rw [vc, sub_zero]; exact onGrid_val hf)
  obtain ⟨fp, vp⟩ := mulM_exact m hf fc (by rw [vc, mul_zero, abs_zero]; positivity)
    (by rw [vc, mul_zero]; exact onGrid_zero)
  obtain ⟨f1, v1⟩ := of_decodes (w := wACPOne) (q := 1) (by decide +kernel)
  obtain ⟨fd, vd⟩ := addM_exact m f1 fp
    (by rw [vp, vc, mul_zero, add_zero, v1]; norm_num)
    (by rw [vp, vc, mul_zero, add_zero]; exact onGrid_val f1)
  obtain ⟨fh, vh⟩ := divM_spec m fs fd (by rw [vd, vp, vc, mul_zero, add_zero, v1]; norm_num)
    (by
      rw [vd, vp, vc, mul_zero, add_zero, v1, vs, vc, sub_zero, Rat.cast_one, div_one]
      exact hab.trans (by norm_num))
  refine ⟨fh, ?_⟩
  rw [show div64M m _ _ = ExecFloat.Binary.div _ _ m from rfl, vh, vd, vp, vc, mul_zero, add_zero,
    v1, vs, vc, sub_zero, Rat.cast_one, div_one, roundAtM_of_onGrid m (onGrid_val hf)]

/-- **From `64` on**: `h ≈ -1/t`. -/
theorem arcRed_big (hC : acpCOK W.C = true) {t : Binary64} (hf : Fin64 t)
    (hb : ExecFloat.Binary.toNatBits t < 2 ^ 63) (ht0 : 64 ≤ val t) (ht1 : val t ≤ 2 ^ 200)
    (hk : 16464 ≤ ExecFloat.Binary.toNatBits t / 2 ^ 48) :
    Fin64 (arcRedM m W t) ∧ |val (arcRedM m W t) - -1 / val t| ≤ arcδ * |-1 / val t| := by
  simp only [acpCOK, Bool.and_eq_true, beq_iff_eq] at hC
  obtain ⟨hkk, -⟩ := arcTab_eq hb W.C hC.1
  have hcond : ¬ (arcK t).toNat < (16464#32).toNat := by
    rw [hkk, BitVec.toNat_ofNat, show (16464#32).toNat = 16464 from rfl]
    have : ExecFloat.Binary.toNatBits t / 2 ^ 48 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt this]; omega
  unfold arcRedM
  dsimp only
  rw [ite_eq_right hcond]
  obtain ⟨f1, v1⟩ := of_decodes (w := wACPM1) (q := -1) (by decide +kernel)
  have htp : 0 < val t := by linarith only [ht0]
  have hq : |val (f64w wACPM1) / val t| = 1 / val t := by
    rw [v1, abs_div, abs_of_pos htp]; push_cast; rw [abs_neg, abs_one]
  obtain ⟨fh, eh⟩ := divM_relErr m f1 hf htp.ne'
    (by
      rw [hq]
      have : (1 : ℝ) / 2 ^ 200 ≤ 1 / val t := one_div_le_one_div_of_le htp ht1
      exact le_trans two_m1022_le this)
    (by
      rw [hq]
      have : 1 / val t ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) ht0
      linarith only [this, show (1 : ℝ) / 64 ≤ 2 ^ (1023 : ℤ) by norm_num])
  refine ⟨fh, ?_⟩
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have e : val (f64w wACPM1) / val t = -1 / val t := by rw [v1]; push_cast; rfl
  rw [hu, e] at eh
  refine eh.trans (mul_le_mul_of_nonneg_right (by norm_num [arcδ]) (abs_nonneg _))

/-! ## Every `t` -/

/-- **The reduction** of a finite `2^-13 ≤ t ≤ 2^199`. -/
theorem arcRed_spec (hC : acpCOK W.C = true) {t : Binary64} (hf : Fin64 t)
    (hlo : 1 / 2 ^ 13 ≤ val t) (hhi : val t ≤ 2 ^ 199) :
    ExecFloat.Binary.toNatBits t < 2 ^ 63 ∧
    Fin64 (arcRedM m W t) ∧
      |val (arcRedM m W t) - arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t)| ≤
        (if ExecFloat.Binary.toNatBits t / 2 ^ 48 < 16272 then 0 else arcδ) *
          |arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t)| ∧
      (arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t) = 0 → val (arcRedM m W t) = 0) ∧
      (arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t) ≠ 0 →
        1 / 2 ^ 199 ≤ |arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t)|) ∧
      |arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t)| ≤ 1 / 64 + 1 / 2 ^ 29 ∧
      (16272 ≤ ExecFloat.Binary.toNatBits t / 2 ^ 48 →
        |arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t)| ≤ arctan (val t) / 15) ∧
      (ExecFloat.Binary.toNatBits t / 2 ^ 48 < 16272 ↔ val t < 1 / 2 ^ 6) ∧
      arctan (val t) = acpTarget (arcIx (ExecFloat.Binary.toNatBits t / 2 ^ 48)) +
        arctan (arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t)) := by
  obtain ⟨hb, hb52, hv⟩ := pos_word hf (le_trans (by norm_num) hlo)
  refine ⟨hb, ?_⟩
  have htp : 0 < val t := lt_of_lt_of_le (by norm_num) hlo
  obtain ⟨wl, wh⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits t)
  rw [← hv] at wl wh
  -- the binades of the thresholds
  have hsmall : ExecFloat.Binary.toNatBits t / 2 ^ 48 < 16272 ↔ val t < 1 / 2 ^ 6 := by
    constructor
    · intro h
      refine lt_of_lt_of_le wh ?_
      rw [show (1 : ℝ) / 2 ^ 6 = 2 ^ (-6 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · intro h
      by_contra hc
      have : (2 : ℝ) ^ (-6 : ℤ) ≤ 2 ^ (((ExecFloat.Binary.toNatBits t / 2 ^ 52 : ℕ) : ℤ) - 1023) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 2 ^ 6 by norm_num] at this
      linarith only [this, wl, h]
  refine ?_
  by_cases hs : ExecFloat.Binary.toNatBits t / 2 ^ 48 < 16272
  · have ht6 := hsmall.1 hs
    obtain ⟨fh, vh⟩ := arcRed_small m W hC hf hb htp.le (by linarith only [ht6]) hs
    have hH : arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t) = val t := by
      rw [arcHX, ite_eq_left hs]
    have hix : arcIx (ExecFloat.Binary.toNatBits t / 2 ^ 48) = 0 := by
      unfold arcIx; rw [ite_eq_left hs]
    rw [hH, ite_eq_left hs, vh, sub_self, abs_zero, zero_mul, abs_of_pos htp, hix]
    refine ⟨fh, le_rfl, fun h => h, fun _ => le_trans (by norm_num) hlo,
      by linarith only [ht6], fun h => absurd hs (by omega), hsmall, ?_⟩
    simp [acpTarget, acpCQ]
  · rw [ite_eq_right hs]
    by_cases hbig : ExecFloat.Binary.toNatBits t / 2 ^ 48 < 16464
    · obtain ⟨f, e, z, nz, b1, b2, b3⟩ := arcRed_mid m W hC hf hb hb52 hv (by omega) hbig
      exact ⟨f, e, z, fun h => le_trans (by norm_num) (nz h), b1, fun _ => b2, hsmall, b3⟩
    · have ht64 : 64 ≤ val t := by
        refine le_trans ?_ wl
        rw [show (64 : ℝ) = 2 ^ (6 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      obtain ⟨fh, eh⟩ := arcRed_big m W hC hf hb ht64 (le_trans hhi (by norm_num)) (by omega)
      have hH : arcHX (ExecFloat.Binary.toNatBits t / 2 ^ 48) (val t) = -1 / val t := by
        rw [arcHX, ite_eq_right hs, ite_eq_right hbig]
      have hix : arcIx (ExecFloat.Binary.toNatBits t / 2 ^ 48) = 193 := by
        unfold arcIx; rw [ite_eq_right hs, ite_eq_right hbig]
      have habs : |-1 / val t| = 1 / val t := by
        rw [abs_div, abs_neg, abs_one, abs_of_pos htp]
      have hinv : 1 / val t ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) ht64
      rw [hH, hix]
      refine ⟨fh, eh, fun h => ?_, fun _ => ?_, by rw [habs]; linarith only [hinv],
        fun _ => ?_, hsmall, ?_⟩
      · rw [div_eq_zero_iff] at h
        rcases h with h | h
        · norm_num at h
        · exact absurd h htp.ne'
      · rw [habs]; exact one_div_le_one_div_of_le htp hhi
      · -- `arctan t ≥ arctan 1 = π/4 > 15/64`
        have h1 : arctan 1 ≤ arctan (val t) := arctan_strictMono.monotone (by linarith only [ht64])
        rw [arctan_one] at h1
        have := pi_gt_three
        rw [habs]
        linarith only [h1, this, hinv]
      · rw [acpTarget, ite_eq_left rfl, neg_div, arctan_neg, one_div, arctan_inv_of_pos htp]
        ring

end Mathri.Atan
