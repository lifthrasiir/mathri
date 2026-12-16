/-
The reduction of the binary32 `sinhf_p2`, `coshf_p2` and `tanhf_p3`, all in binary32, on an input
`x` with `|x| < 87` (`a = |x|` for `sinh` and `cosh`, `2|x|` for `tanh`):

    t  = RN(x·IL2E + 1.5·2^23)       -- 1.5·2^23 + n, n = round(x·IL2E) ∈ [-126, 126]
    n  = t - 1.5·2^23                -- exact
    r1 = fma(n, -LN2H, x)            -- x - n·LN2H, exact
    r  = fma(n, LN2L, r1)            -- x - n·(LN2H - LN2L), rounded once

as in `mathri_expf_p1` (`Mathri.Exp.epFast`), but with the rounding of `r` bounded by half an ulp
below `1/2`: `r` is within `2^-26 + 126·2^-53` of `x - n·log 2`, and is `x` itself at `n = 0`
(`shRed`). `t` is any binary32 with the value of `RN(x·IL2E + 1.5·2^23)`: `tanh` computes it as
`fma(|x|, 2·IL2E, 1.5·2^23)`.

From the word of `t` the programs build the powers of two `±2^(n-1)` (`shHi`) and `2^-n` (`shM`),
for `0 ≤ n ≤ 126`.
-/
module

public import Mathri.Exp.F32.P1.Red
public import Mathri.Exp2.F32.P1.Estrin
public import Mathri.F32.Cmp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 Mathri.Exp FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- `r = fma(n, LN2L, fma(n, -LN2H, x))` with `n = t - 1.5·2^23`. -/
def shR (x t : Binary32) : Binary32 :=
  ExecFloat.Binary.fma (t - Mathri.Pi.c15) cLN2L (ExecFloat.Binary.fma (t - Mathri.Pi.c15) cMLN2H x)

/-- `126 - 0x4b400000` modulo `2^32`: added to the word of `t = 1.5·2^23 + n`, it gives
`(n - 1) + 127`. -/
def wKh : BitVec 32 := 0xb4c0007e#32

/-- `127 + 0x4b400000`: less the word of `t = 1.5·2^23 + n`, it gives `-n + 127`. -/
def wKm : BitVec 32 := 0x4b40007f#32

/-- `±2^(n-1)` from the word of `t`, plus the sign word `sg` (`0` or `2^31`). -/
def shHi (t : Binary32) (sg : BitVec 32) : Binary32 :=
  ExecFloat.Binary.ofNatBits
    ((((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t) + wKh) <<< 23) + sg).toNat)

/-- `2^-n` from the word of `t`. -/
def shM (t : Binary32) : Binary32 :=
  ExecFloat.Binary.ofNatBits (((wKm - BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t)) <<< 23).toNat)

/-! ## The constants -/

theorem cIL2E_dec' : Fin32 cIL2E ∧ val cIL2E = 12102203 / 8388608 := by
  have h := Mathri.F32.of_decodes (w := 0x3fb8aa3b) (q := 12102203 / 8388608) (by decide +kernel)
  push_cast at h; exact h

theorem cMLN2H_dec' : Fin32 cMLN2H ∧ val cMLN2H = -1453635 / 2097152 := by
  have h := Mathri.F32.of_decodes (w := 0xbf317218) (q := -1453635 / 2097152) (by decide +kernel)
  push_cast at h; exact h

theorem cLN2L_dec' : Fin32 cLN2L ∧ val cLN2L = 1072225 / 562949953421312 := by
  have h := Mathri.F32.of_decodes (w := 0x3102e308) (q := 1072225 / 562949953421312)
    (by decide +kernel)
  push_cast at h; exact h

/-- The facts on `log 2` the reduction uses. -/
theorem log2_facts' :
    |1 - 12102203 / 8388608 * Real.log 2| ≤ 1 / 2 ^ 26 ∧
      |1453635 / 2097152 - 1072225 / 562949953421312 - Real.log 2| ≤ 1 / 2 ^ 53 ∧
      693147 / 1000000 ≤ Real.log 2 ∧ Real.log 2 ≤ 693148 / 1000000 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at h1
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [h2, h1]
  · rw [abs_le]; constructor <;> linarith only [h2, h1]
  · linarith only [h1]
  · linarith only [h2]

/-! ## The reduction -/

/-- **The reduction**: `t = 1.5·2^23 + n` with `|n| ≤ 126` the nearest integer to `x·IL2E`, and
`r` within `2^-26 + 126·2^-53` of `x - n·log 2`, `|r| ≤ 0.3466`, `r = x` at `n = 0`. -/
theorem shRed {x t : Binary32} (hx : Fin32 x) (h : |val x| < 87) (ht : Fin32 t)
    (htv : val t = Model.roundAt fmt (val x * (12102203 / 8388608) + 12582912)) :
    ∃ n : ℤ, |n| ≤ 126 ∧ |val x * (12102203 / 8388608) - n| ≤ 1 / 2 ∧ val t = 12582912 + n ∧
      Fin32 (shR x t) ∧ |val (shR x t) - (val x - n * Real.log 2)| ≤ 1 / 2 ^ 26 + 126 / 2 ^ 53 ∧
      |val (shR x t)| ≤ 1733 / 5000 ∧ (n = 0 → val (shR x t) = val x) := by
  obtain ⟨c15f, c15v⟩ := Mathri.Pi.c15_dec
  push_cast at c15v
  obtain ⟨hHf, hHv⟩ := cMLN2H_dec'
  obtain ⟨hCf, hCv⟩ := cLN2L_dec'
  obtain ⟨hIL, hLc, hL1, hL2⟩ := log2_facts'
  set L := Real.log 2 with hLd
  set X := val x with hXd
  have hx' := abs_lt.1 h
  -- `t = 1.5·2^23 + n`
  have hXI : |X * (12102203 / 8388608)| < 126 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12102203 / 8388608)]
    calc |X| * (12102203 / 8388608) < 87 * (12102203 / 8388608) :=
          mul_lt_mul_of_pos_right h (by norm_num)
      _ < 126 := by norm_num
  have hXI' := abs_lt.1 hXI
  obtain ⟨m, hm, hd, hlo, hhi⟩ := Mathri.Pi.round_int (y := X * (12102203 / 8388608) + 12582912) 0
    le_rfl (by norm_num; linarith only [hXI'.1]) (by norm_num; linarith only [hXI'.2])
  rw [zpow_zero, mul_one, mul_one] at hm
  have htv' : val t = m := by rw [htv, hm]
  set n : ℤ := m - 12582912 with hnd
  have hnr : (n : ℝ) = m - 12582912 := by rw [hnd]; push_cast; ring
  have hd' := abs_le.1 hd
  have hnX : |X * (12102203 / 8388608) - n| ≤ 1 / 2 := by
    rw [abs_le, hnr]; constructor <;> linarith only [hd'.1, hd'.2]
  have hnX' := abs_le.1 hnX
  have hn : |n| ≤ 126 := by
    have h1 : (n : ℝ) < 127 := by linarith only [hnX'.1, hXI'.2]
    have h2 : (-127 : ℝ) < n := by linarith only [hnX'.2, hXI'.1]
    have h1' : n < 127 := by exact_mod_cast h1
    have h2' : -127 < n := by exact_mod_cast h2
    rw [abs_le]; constructor <;> omega
  have hnR : |(n : ℝ)| ≤ 126 := by exact_mod_cast hn
  -- `t - 1.5·2^23 = n`
  set nn := t - Mathri.Pi.c15 with hnnd
  have hnnf : Fin32 nn := sub_fin ht c15f (by
    rw [htv', c15v, show (m : ℝ) - 12582912 = n by rw [hnr]]
    exact hnR.trans (by norm_num))
  have hnnv : val nn = n := by
    have hg := onGrid_of_int n 0 (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    rw [zpow_zero, mul_one] at hg
    rw [hnnd, sub_exact hnnf (by rw [htv', c15v, ← hnr]; exact hg), htv', c15v, hnr]
  -- `x - n·log 2`
  have hrt : |X - n * L| ≤ 17329 / 50000 := by
    have e : X - n * L = X * (1 - 12102203 / 8388608 * L) +
        L * (X * (12102203 / 8388608) - n) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hL1] : (0 : ℝ) < L)]
    have h1 : |X| * |1 - 12102203 / 8388608 * L| ≤ 87 * (1 / 2 ^ 26) :=
      mul_le_mul h.le hIL (abs_nonneg _) (by norm_num)
    have h2 : L * |X * (12102203 / 8388608) - n| ≤ 693148 / 1000000 * (1 / 2) :=
      mul_le_mul hL2 hnX (abs_nonneg _) (by norm_num)
    linarith only [h1, h2]
  -- `r1 = x - n·LN2H`, exact
  have hHn : |(n : ℝ) * (1453635 / 2097152 - L)| ≤ 1 / 2 ^ 20 := by
    have hLH : |1453635 / 2097152 - L| ≤ 1 / 2 ^ 27 := by
      have hc : |(1072225 / 562949953421312 : ℝ)| ≤ 1 / 2 ^ 28 := by norm_num [abs_le]
      have e : (1453635 / 2097152 - L : ℝ) =
          (1453635 / 2097152 - 1072225 / 562949953421312 - L) + 1072225 / 562949953421312 := by
        ring
      rw [e]; refine (abs_add_le _ _).trans ?_
      have : (1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 28 ≤ 1 / 2 ^ 27 := by norm_num
      linarith only [hLc, this, hc]
    rw [abs_mul]
    calc |(n : ℝ)| * |1453635 / 2097152 - L| ≤ 126 * (1 / 2 ^ 27) :=
          mul_le_mul hnR hLH (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 2 ^ 20 := by norm_num
  have hr1b : |X - n * (1453635 / 2097152)| ≤ 7 / 20 := by
    have e : X - n * (1453635 / 2097152) = (X - n * L) - n * (1453635 / 2097152 - L) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_
    linarith only [hrt, hHn]
  have hgrid : OnGrid (X - n * (1453635 / 2097152)) := by
    by_cases hx4 : 1 / 4 ≤ |X|
    · obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val hx) (-2) (by norm_num; exact hx4)
      have e : X - n * (1453635 / 2097152) = ((k - n * 23258160 : ℤ) : ℝ) * 2 ^ (-25 : ℤ) := by
        rw [hXd, hk]; push_cast; norm_num; ring
      rw [e]
      refine onGrid_of_int _ _ ?_ (by norm_num)
      have hb := hr1b
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-25 : ℤ))] at hb
      have : |((k - n * 23258160 : ℤ) : ℝ)| < 2 ^ 24 := by
        have e2 : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
        rw [e2] at hb
        generalize |((k - n * 23258160 : ℤ) : ℝ)| = z at hb ⊢
        have h7 := mul_le_mul_of_nonneg_right hb (by norm_num : (0 : ℝ) ≤ 2 ^ 25)
        rw [mul_assoc, show (1 / 2 ^ 25 * 2 ^ 25 : ℝ) = 1 by norm_num] at h7
        linarith only [h7]
      exact_mod_cast this
    · push Not at hx4
      have hn0 : n = 0 := by
        have hx4' := abs_lt.1 hx4
        have h1 : (n : ℝ) < 1 := by linarith only [hnX'.1, hx4'.2]
        have h2 : (-1 : ℝ) < n := by linarith only [hnX'.2, hx4'.1]
        have h1' : n < 1 := by exact_mod_cast h1
        have h2' : -1 < n := by exact_mod_cast h2
        omega
      rw [hn0]; simpa using onGrid_val hx
  set r1 := ExecFloat.Binary.fma nn cMLN2H x with hr1d
  have hr1e : val nn * val cMLN2H + val x = X - n * (1453635 / 2097152) := by
    rw [hnnv, hHv, hXd]; ring
  have hr1f : Fin32 r1 := fma_fin hnnf hHf hx (by rw [hr1e]; exact hr1b.trans (by norm_num))
  have hr1v : val r1 = X - n * (1453635 / 2097152) := by
    rw [hr1d, fma_exact hr1f (by rw [hr1e]; exact hgrid), hr1e]
  -- `r = RN(x - n·(LN2H - LN2L))`
  set z := X - n * (1453635 / 2097152 - 1072225 / 562949953421312) with hzd
  have hz : |z - (X - n * L)| ≤ 126 / 2 ^ 53 := by
    have e : z - (X - n * L) = -(n * (1453635 / 2097152 - 1072225 / 562949953421312 - L)) := by
      rw [hzd]; ring
    rw [e, abs_neg, abs_mul]
    calc |(n : ℝ)| * |1453635 / 2097152 - 1072225 / 562949953421312 - L| ≤ 126 * (1 / 2 ^ 53) :=
          mul_le_mul hnR hLc (abs_nonneg _) (by norm_num)
      _ = 126 / 2 ^ 53 := by ring
  have hzb : |z| ≤ 17329 / 50000 + 126 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub z (X - n * L); linarith only [this, hz, hrt]
  have hre : val nn * val cLN2L + val r1 = z := by
    rw [hnnv, hCv, hr1v, hzd]; ring
  have hrf : Fin32 (shR x t) := fma_fin hnnf hCf hr1f (by
    rw [hre]; exact hzb.trans (by norm_num))
  have herr : |val (shR x t) - z| ≤ 1 / 2 ^ 26 := by
    have h1 := ExecFloat.Binary.abs_toReal_fma_sub_le hrf
    have h2 : |z| < 2 ^ (-1 : ℤ) := by
      have : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      rw [this]; linarith only [hzb]
    have h3 := Mathri.Exp2.halfUlp_lt_pow (by norm_num) h2
    have e : u / 2 * (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 ^ 26 := by rw [u_eq]; norm_num
    rw [e] at h3
    change |val (shR x t) - (val nn * val cLN2L + val r1)| ≤ _ at h1
    rw [hre] at h1
    exact h1.trans h3
  refine ⟨n, hn, hnX, by rw [htv', hnr]; ring, hrf, ?_, ?_, ?_⟩
  · have e : val (shR x t) - (X - n * L) = (val (shR x t) - z) + (z - (X - n * L)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [herr, hz]
  · have hab := abs_sub_abs_le_abs_sub (val (shR x t)) z
    have : (17329 / 50000 + 126 / 2 ^ 53 + 1 / 2 ^ 26 : ℝ) ≤ 1733 / 5000 := by norm_num
    linarith only [herr, hzb, this, hab]
  · intro hn0
    have hzx : z = X := by rw [hzd, hn0]; push_cast; ring
    have hg : OnGrid (val nn * val cLN2L + val r1) := by rw [hre, hzx]; exact onGrid_val hx
    have := fma_exact hrf hg
    change val (shR x t) = _ at this
    rw [this, hre, hzx]

/-! ## Powers of two from words -/

set_option maxRecDepth 8000 in
/-- The word of a binary32 that holds an integer `n ∈ [2^23, 2^24)`: `0x4b000000 + (n - 2^23)`. -/
theorem toNatBits_int32' (t : Binary32) (hfin : Fin32 t) (n : ℤ) (ht : val t = n)
    (hlo : 8388608 ≤ n) (hhi : n < 16777216) :
    (ExecFloat.Binary.toNatBits t : ℤ) = 1258291200 + (n - 8388608) := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel t = m := ⟨_, rfl⟩
  have hv : m.toReal = n := by rw [← hm]; exact ht
  have hfin' : m.isFinite = true := by rw [← hm]; exact hfin
  have hb : ExecFloat.Binary.toNatBits t = m.bits.toNat := by rw [← hm]; rfl
  rw [hb]
  have hn : (8388608 : ℝ) ≤ n := by exact_mod_cast hlo
  have hn' : (n : ℝ) < 16777216 := by exact_mod_cast hhi
  by_cases he : m.expField = 0
  · have := model_abs_toReal_lt_of_expField_eq_zero m he
    rw [hv] at this
    have h1 : (2 : ℝ) ^ (-126 : ℤ) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [abs_of_pos (by linarith only [hn])]; linarith only [hn]
    linarith only [this, h1, h2]
  have hd := model_toReal_normal m hfin' he
  rw [hv] at hd
  have hf := fracField_lt m
  have hs : m.signBit = false := by
    cases hsb : m.signBit
    · rfl
    · rw [hsb] at hd; simp only [ite_true] at hd
      have : (0 : ℝ) ≤ ((2 ^ 23 + m.fracField : ℕ) : ℝ) * 2 ^ ((m.expField : ℤ) - 150) := by
        positivity
      linarith only [this, hd, hn]
  rw [hs] at hd
  simp only [Bool.false_eq_true, ite_false, one_mul] at hd
  have hF : (8388608 : ℝ) ≤ ((2 ^ 23 + m.fracField : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 8388608 ≤ 2 ^ 23 + m.fracField)
  have hF' : ((2 ^ 23 + m.fracField : ℕ) : ℝ) < 16777216 := by
    exact_mod_cast (by omega : 2 ^ 23 + m.fracField < 16777216)
  have hE : (m.expField : ℤ) - 150 = 0 := by
    generalize (m.expField : ℤ) - 150 = E at hd
    generalize ((2 ^ 23 + m.fracField : ℕ) : ℝ) = F at hd hF hF'
    rcases lt_trichotomy E 0 with h | h | h
    · have h1 : (2 : ℝ) ^ E ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      rw [h2] at h1
      generalize (2 : ℝ) ^ E = P at hd h1
      have := mul_le_mul_of_nonneg_left h1 (by linarith only [hF] : (0 : ℝ) ≤ F)
      linarith only [this, hd, hn, hF']
    · exact h
    · have h1 : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (1 : ℤ) = 2 := by norm_num
      rw [h2] at h1
      generalize (2 : ℝ) ^ E = P at hd h1
      have := mul_le_mul_of_nonneg_left h1 (by linarith only [hF] : (0 : ℝ) ≤ F)
      linarith only [this, hd, hn', hF]
  rw [hE, zpow_zero, mul_one] at hd
  have hnf : n = 2 ^ 23 + m.fracField := by exact_mod_cast hd
  obtain ⟨hsw, hEw, hFw⟩ := fields_of_word m
  rw [hs] at hsw
  have hlt : m.bits.toNat < 2 ^ 32 := m.bits.isLt
  have hs31 : m.bits.toNat / 2 ^ 31 ≠ 1 := by
    intro h; rw [h] at hsw; simp at hsw
  have he150 : m.expField = 150 := by omega
  rw [hnf, hFw]
  rw [he150] at hEw
  omega

/-- A normal power-of-two word `E·2^23` (`0 < E < 255`), with the sign bit `s`, is
`±2^(E - 127)`. -/
theorem pow2_word_sg {E : ℕ} (s : Bool) (h0 : 0 < E) (h1 : E < 255) :
    Fin32 (ExecFloat.Binary.ofNatBits (E * 2 ^ 23 + (if s then 2 ^ 31 else 0)) : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (E * 2 ^ 23 + (if s then 2 ^ 31 else 0)) : Binary32) =
        (if s then -1 else 1) * 2 ^ ((E : ℤ) - 127) := by
  have hlt : E * 2 ^ 23 + (if s then 2 ^ 31 else 0) < 2 ^ 32 := by split_ifs <;> omega
  have hb : ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.ofNatBits (E * 2 ^ 23 + (if s then 2 ^ 31 else 0)) : Binary32) =
      E * 2 ^ 23 + (if s then 2 ^ 31 else 0) :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) _ hlt
  have hfin : Fin32 (ExecFloat.Binary.ofNatBits (E * 2 ^ 23 + (if s then 2 ^ 31 else 0)) :
      Binary32) := by
    exact (fin_iff_word _).2 (by rw [hb]; split_ifs <;> omega)
  refine ⟨hfin, ?_⟩
  rw [val_of_word _ hfin (by rw [hb]; split_ifs <;> omega), hb]
  have e2 : (E * 2 ^ 23 + (if s then 2 ^ 31 else 0)) % 2 ^ 23 = 0 := by split_ifs <;> omega
  have e3 : (E * 2 ^ 23 + (if s then 2 ^ 31 else 0)) / 2 ^ 23 % 256 = E := by split_ifs <;> omega
  rw [e2, e3]
  have e4 : (2 : ℝ) ^ ((E : ℤ) - 127) = ((2 ^ 23 + 0 : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 150) := by
    rw [show (((2 ^ 23 + 0 : ℕ)) : ℝ) = (2 : ℝ) ^ (23 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    congr 1; ring
  rw [e4]
  cases s
  · have e1 : (E * 2 ^ 23 + 0) / 2 ^ 31 = 0 := by omega
    simp only [Bool.false_eq_true, ite_false, e1, zero_ne_one, one_mul]
  · have e1 : (E * 2 ^ 23 + 2 ^ 31) / 2 ^ 31 = 1 := by omega
    simp only [ite_true, e1]
    ring

/-- `shHi t sg = ±2^(n-1)` from `t = 1.5·2^23 + n`, `0 ≤ n ≤ 126`, the sign from `sg`. -/
theorem shHi_spec {t : Binary32} (ht : Fin32 t) {n : ℤ} (hv : val t = 12582912 + n)
    (h0 : 0 ≤ n) (h1 : n ≤ 126) (s : Bool) :
    Fin32 (shHi t (if s then 0x80000000#32 else 0#32)) ∧
      val (shHi t (if s then 0x80000000#32 else 0#32)) = (if s then -1 else 1) * 2 ^ (n - 1) := by
  have hbt := toNatBits_int32' t ht (12582912 + n) (by rw [hv]; push_cast; ring)
    (by linarith only [h0]) (by linarith only [h1])
  have hlt : ExecFloat.Binary.toNatBits t < 2 ^ 32 :=
    (ExecFloat.Binary.toModel t).toNatBits_lt_two_pow
  have hw : (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t) + wKh) <<< 23) +
      (if s then 0x80000000#32 else 0#32)).toNat =
      (n + 126).toNat * 2 ^ 23 + (if s then 2 ^ 31 else 0) := by
    have hK : wKh.toNat = 3032481918 := by decide
    have hs : (if s then 0x80000000#32 else 0#32).toNat = (if s then 2 ^ 31 else 0) := by
      cases s <;> rfl
    rw [BitVec.toNat_add, hs, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt, hK, Nat.shiftLeft_eq]
    generalize ExecFloat.Binary.toNatBits t = b at hbt hlt
    split_ifs <;> omega
  unfold shHi
  rw [hw]
  obtain ⟨hf, hval⟩ := pow2_word_sg (E := (n + 126).toNat) s (by omega) (by omega)
  refine ⟨hf, ?_⟩
  rw [hval, show (((n + 126).toNat : ℕ) : ℤ) - 127 = n - 1 by omega]

/-- `shM t = 2^-n` from `t = 1.5·2^23 + n`, `0 ≤ n ≤ 126`. -/
theorem shM_spec {t : Binary32} (ht : Fin32 t) {n : ℤ} (hv : val t = 12582912 + n)
    (h0 : 0 ≤ n) (h1 : n ≤ 126) : Fin32 (shM t) ∧ val (shM t) = 2 ^ (-n) := by
  have hbt := toNatBits_int32' t ht (12582912 + n) (by rw [hv]; push_cast; ring)
    (by linarith only [h0]) (by linarith only [h1])
  have hlt : ExecFloat.Binary.toNatBits t < 2 ^ 32 :=
    (ExecFloat.Binary.toModel t).toNatBits_lt_two_pow
  have hw : ((wKm - BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t)) <<< 23).toNat =
      (127 - n).toNat * 2 ^ 23 + (if false = true then 2 ^ 31 else 0) := by
    have hK : wKm.toNat = 1262485631 := by decide
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hK,
      Nat.shiftLeft_eq]
    simp only [Bool.false_eq_true, ite_false, add_zero]
    generalize ExecFloat.Binary.toNatBits t = b at hbt hlt
    omega
  obtain ⟨hf, hval⟩ := pow2_word_sg (E := (127 - n).toNat) false (by omega) (by omega)
  have e : shM t = ExecFloat.Binary.ofNatBits ((127 - n).toNat * 2 ^ 23 +
      (if false = true then 2 ^ 31 else 0)) := by
    unfold shM; rw [hw]
  rw [e]
  refine ⟨hf, ?_⟩
  rw [hval, show (((127 - n).toNat : ℕ) : ℤ) - 127 = -n by omega]
  simp only [Bool.false_eq_true, ite_false, one_mul]

end Mathri.Sinh
