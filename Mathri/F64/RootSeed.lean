/-
A seed of `1/(2√p)` from the word of `p`, with no floating-point operation: the word
`0x5fd8010000000000 − (w >>> 1)`. Times `2√p` it is between `1 + 2^-13` and `1.1` (`rootSeed_spec`): never too
small, for the ending of `Mathri.F64.ModeRoot`.
-/
module

public import Mathri.F64.Ops
public import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Interval
import Mathri.F64.Bits
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats

/-- The seed of `1/(2√p)`. -/
def rootSeed (p : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (0x5fd8010000000000#64 - (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p) >>> 1)).toNat

/-- The linear seed on an even binade, `x = √(1 + f)`. -/
private theorem even_poly {x e : ℝ} (h1 : 1 ≤ x) (h2 : x ^ 2 ≤ 2) (he : 1 / 2 ^ 12 ≤ e) (he' : e ≤ 1 / 1000) :
    1 + 1 / 2 ^ 13 ≤ (2 - (x ^ 2 - 1) / 2 + e) * x / 2 ∧ (2 - (x ^ 2 - 1) / 2 + e) * x / 2 ≤ 11 / 10 := by
  have hx : x ≤ 3 / 2 := by nlinarith only [h1, h2]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ 4 - x ^ 2 - x by linarith only [h2, hx]),
      mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ e by linarith only [he]), he]
  · have k : (5 - x ^ 2) * x ≤ 4305 / 1000 := by
      have := mul_nonneg (show 0 ≤ x + 2582 / 1000 by linarith only [h1]) (sq_nonneg (x - 1291 / 1000))
      nlinarith only [this, h1, hx]
    nlinarith only [k, he', hx, h1, mul_nonneg (sub_nonneg.2 he') (show 0 ≤ x by linarith only [h1])]

/-- The same on an odd one, `x = √(2(1 + f))`. -/
private theorem odd_poly {x e : ℝ} (h1 : 2 ≤ x ^ 2) (h0 : 0 ≤ x) (h2 : x ≤ 2) (he : 1 / 2 ^ 12 ≤ e)
    (he' : e ≤ 1 / 1000) :
    1 + 1 / 2 ^ 13 ≤ (2 - x ^ 2 / 4 + e) * x / 2 ∧ (2 - x ^ 2 / 4 + e) * x / 2 ≤ 11 / 10 := by
  have hx : 7 / 5 ≤ x := by nlinarith only [h1, h0]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ x ^ 2 + 2 * x - 4 by linarith only [h1, hx]),
      mul_nonneg (show 0 ≤ x - 1 by linarith only [hx]) (show 0 ≤ e by linarith only [he]), he]
  · have k : (8 - x ^ 2) * x ≤ 871 / 100 := by
      have := mul_nonneg (show 0 ≤ x + 3266 / 1000 by linarith only [h0]) (sq_nonneg (x - 1633 / 1000))
      nlinarith only [this, h0, h2]
    nlinarith only [k, he', h2, h0, mul_nonneg (sub_nonneg.2 he') h0]

/-- The value of a word near `2^52·(K + 1)` from its excess over `2^52·K`. -/
private theorem near_word {w K : ℕ} {s : ℝ} (h1 : K * 2 ^ 52 ≤ w) (h2 : w ≤ (K + 1) * 2 ^ 52 + 2 ^ 40)
    (hs : s = ((w : ℝ) - K * 2 ^ 52) / 2 ^ 52 + 1) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ 1 / 2 ^ 12 ∧ wordAbs w = (s + e) * 2 ^ ((K : ℤ) - 1023) := by
  unfold wordAbs
  by_cases c : w < (K + 1) * 2 ^ 52
  · have e1 : w / 2 ^ 52 = K := by omega
    have e2 : w % 2 ^ 52 = w - K * 2 ^ 52 := by omega
    have e3 : ((w - K * 2 ^ 52 : ℕ) : ℝ) = (w : ℝ) - K * 2 ^ 52 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    refine ⟨0, le_rfl, by positivity, ?_⟩
    rw [e1, e2, hs, Nat.cast_add, e3]; push_cast
    rw [show (K : ℤ) - 1075 = (K - 1023) + (-52) by ring, zpow_add₀ (by norm_num)]
    norm_num; ring
  · obtain ⟨d, hd⟩ : ∃ d, w = (K + 1) * 2 ^ 52 + d := ⟨w - (K + 1) * 2 ^ 52, by omega⟩
    have e1 : w / 2 ^ 52 = K + 1 := by omega
    have e2 : w % 2 ^ 52 = d := by omega
    have hd' : (d : ℝ) ≤ 2 ^ 40 := by exact_mod_cast (by omega : d ≤ 2 ^ 40)
    refine ⟨d / 2 ^ 52, by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]; exact hd'.trans (by norm_num)
    · rw [e1, e2, hs, hd]; push_cast
      rw [show (K : ℤ) + 1 - 1075 = (K - 1023) + (-51) by ring, zpow_add₀ (by norm_num)]
      norm_num; ring

set_option maxRecDepth 20000 in
/-- **The seed**: `2√p` times it is in `[1 + 2^-13, 1.1]`. -/
theorem rootSeed_spec {p : Binary64} (fp : Fin64 p) (h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val p) :
    Fin64 (rootSeed p) ∧ 0 < val (rootSeed p) ∧
      1 + 1 / 2 ^ 13 ≤ 2 * val (rootSeed p) * Real.sqrt (val p) ∧
      2 * val (rootSeed p) * Real.sqrt (val p) ≤ 11 / 10 := by
  have p0 : 0 < val p := (two_zpow_pos _).trans_le h0
  have hw := toNatBits_lt64 p
  have hn : ExecFloat.Binary.toNatBits p < 2 ^ 63 := by
    by_contra c
    have h := val_word_sign p fp
    have := h.2.1 (by omega)
    linarith only [this, p0]
  have hfin := (fin_iff_word64 p).1 fp
  have hv := val_eq_wordVal fp hn
  set n := ExecFloat.Binary.toNatBits p with hnd
  have h52 : 2 ^ 52 ≤ n := by
    by_contra c
    rw [hv, wordVal, ite_eq_left (by omega)] at h0
    have : (n : ℝ) < 2 ^ 52 := by exact_mod_cast (by omega : n < 2 ^ 52)
    have h1 := h0.trans_lt (mul_lt_mul_of_pos_right this (two_zpow_pos (-1074)))
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)] at h1
    exact absurd h1 (not_lt.2 (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  rw [wordVal, ite_eq_right (by omega)] at hv
  -- the word of the seed
  have hW : (0x5fd8010000000000#64 - (BitVec.ofNat 64 n >>> 1)).toNat = 0x5fd8010000000000 - n / 2 := by
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.shiftRight_eq_div_pow]
      change n / 2 ^ 1 ≤ 0x5fd8010000000000
      omega), BitVec.toNat_ushiftRight, BitVec.toNat_ofNat n, Nat.mod_eq_of_lt hw, Nat.shiftRight_eq_div_pow]
    rfl
  set W := 0x5fd8010000000000 - n / 2 with hWd
  have hWb : 2 ^ 52 ≤ W ∧ W < 2047 * 2 ^ 52 := by omega
  have tW : ExecFloat.Binary.toNatBits (rootSeed p) = W := by
    unfold rootSeed; rw [← hnd, hW]; exact toNatBits_ofNatBits_lt _ (by omega)
  have fW : Fin64 (rootSeed p) := by
    unfold Fin64; rw [fin_iff_word64, tW]; omega
  have vW : val (rootSeed p) = wordAbs W := by
    rw [val_eq_wordVal fW (by rw [tW]; omega), tW, wordVal, ite_eq_right (by omega)]
  refine ⟨fW, by rw [vW]; exact wordAbs_pos _, ?_⟩
  rw [vW, hv]
  clear_value n W
  clear hv vW fW tW hW fp p0 h0 hnd
  obtain ⟨j, b, F, hb, hF, hnj⟩ : ∃ j b F : ℕ, b < 2 ∧ F < 2 ^ 52 ∧ n = (2 * j + b) * 2 ^ 52 + F :=
    ⟨n / 2 ^ 53, n / 2 ^ 52 % 2, n % 2 ^ 52, by omega, by omega, by omega⟩
  have hj : j ≤ 1023 := by omega
  have e1 : n / 2 ^ 52 = 2 * j + b := by omega
  have e2 : n % 2 ^ 52 = F := by omega
  have hF' : (F : ℝ) / 2 ^ 52 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hF.le
  have hF0 : 0 ≤ (F : ℝ) / 2 ^ 52 := by positivity
  have hv : wordAbs n = (1 + F / 2 ^ 52) * 2 ^ (2 * (j : ℤ) + b - 1023) := by
    unfold wordAbs
    rw [e1, e2, show ((2 * j + b : ℕ) : ℤ) - 1075 = (2 * (j : ℤ) + b - 1023) + (-52) by push_cast; ring,
      zpow_add₀ (by norm_num)]
    push_cast; norm_num; ring
  -- the halved fraction, rounded down
  obtain ⟨g, hg1, hg2, hg⟩ : ∃ g : ℝ, 0 ≤ g ∧ g ≤ 1 / 2 ^ 53 ∧
      ((F / 2 : ℕ) : ℝ) / 2 ^ 52 = F / 2 ^ 52 / 2 - g := by
    refine ⟨((F % 2 : ℕ) : ℝ) / 2 ^ 53, by positivity, ?_, ?_⟩
    · have : ((F % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : F % 2 ≤ 1)
      exact div_le_div_of_nonneg_right this (by positivity)
    · have : (F : ℝ) = 2 * ((F / 2 : ℕ) : ℝ) + ((F % 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : F = 2 * (F / 2) + F % 2)
      rw [this]; ring
  interval_cases b
  · -- an odd exponent: `p = 2(1 + f)·4^(j - 512)`
    set x := Real.sqrt (2 * (1 + F / 2 ^ 52)) with hx
    have xx : x ^ 2 = 2 * (1 + F / 2 ^ 52) := Real.sq_sqrt (by positivity)
    have hs : Real.sqrt (wordAbs n) = x * 2 ^ ((j : ℤ) - 512) := by
      rw [hv, show (1 + (F : ℝ) / 2 ^ 52) * 2 ^ (2 * (j : ℤ) + (0 : ℕ) - 1023) =
        2 * (1 + F / 2 ^ 52) * (2 ^ ((j : ℤ) - 512)) ^ 2 by
          rw [← zpow_natCast (2 ^ ((j : ℤ) - 512)) 2, ← zpow_mul, show 2 * (j : ℤ) + (0 : ℕ) - 1023 = 1 + ((j : ℤ) - 512) * (2 : ℕ) by
            push_cast; ring, zpow_add₀ (by norm_num), zpow_one]; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (two_zpow_pos _).le]
    obtain ⟨e, h1, h2, hW'⟩ := near_word (w := W) (K := 1533 - j) (by omega) (by omega) rfl
    have cW : ((W : ℝ) - ((1533 - j : ℕ) : ℝ) * 2 ^ 52) / 2 ^ 52 + 1 =
        2 - x ^ 2 / 4 + (1 / 2 ^ 12 + g) := by
      have : W = (1533 - j) * 2 ^ 52 + (2 ^ 51 + 2 ^ 40 - F / 2) := by omega
      rw [this, Nat.cast_add, Nat.cast_sub (by omega : F / 2 ≤ 2 ^ 51 + 2 ^ 40), xx]
      push_cast
      linear_combination -hg
    have q : 2 * wordAbs W * Real.sqrt (wordAbs n) = (2 - x ^ 2 / 4 + (1 / 2 ^ 12 + g + e)) * x / 2 := by
      have z : (2 : ℝ) ^ (((1533 - j : ℕ) : ℤ) - 1023) * 2 ^ ((j : ℤ) - 512) = 1 / 4 := by
        rw [← zpow_add₀ (by norm_num), show ((1533 - j : ℕ) : ℤ) - 1023 + ((j : ℤ) - 512) = -2 by omega]; norm_num
      rw [hW', hs, cW]
      linear_combination 2 * (2 - x ^ 2 / 4 + (1 / 2 ^ 12 + g) + e) * x * z
    rw [q]
    refine odd_poly (by rw [xx]; linarith only [hF0]) (Real.sqrt_nonneg _) ?_ (by linarith only [hg1, h1]) ?_
    · rw [hx, Real.sqrt_le_left (by norm_num)]; linarith only [hF']
    · refine (add_le_add (add_le_add_right hg2 _) h2).trans (by norm_num)
  · -- an even one: `p = (1 + f)·4^(j - 511)`
    set x := Real.sqrt (1 + F / 2 ^ 52) with hx
    have xx : x ^ 2 = 1 + F / 2 ^ 52 := Real.sq_sqrt (by positivity)
    have hs : Real.sqrt (wordAbs n) = x * 2 ^ ((j : ℤ) - 511) := by
      rw [hv, show (1 + (F : ℝ) / 2 ^ 52) * 2 ^ (2 * (j : ℤ) + (1 : ℕ) - 1023) =
        (1 + F / 2 ^ 52) * (2 ^ ((j : ℤ) - 511)) ^ 2 by
          rw [← zpow_natCast (2 ^ ((j : ℤ) - 511)) 2, ← zpow_mul, show 2 * (j : ℤ) + (1 : ℕ) - 1023 = ((j : ℤ) - 511) * (2 : ℕ) by
            push_cast; ring],
        Real.sqrt_mul (by positivity), Real.sqrt_sq (two_zpow_pos _).le]
    obtain ⟨e, h1, h2, hW'⟩ := near_word (w := W) (K := 1532 - j) (by omega) (by omega) rfl
    have cW : ((W : ℝ) - ((1532 - j : ℕ) : ℝ) * 2 ^ 52) / 2 ^ 52 + 1 =
        2 - (x ^ 2 - 1) / 2 + (1 / 2 ^ 12 + g) := by
      have : W = (1532 - j) * 2 ^ 52 + (2 ^ 52 + 2 ^ 40 - F / 2) := by omega
      rw [this, Nat.cast_add, Nat.cast_sub (by omega : F / 2 ≤ 2 ^ 52 + 2 ^ 40), xx]
      push_cast
      linear_combination -hg
    have q : 2 * wordAbs W * Real.sqrt (wordAbs n) =
        (2 - (x ^ 2 - 1) / 2 + (1 / 2 ^ 12 + g + e)) * x / 2 := by
      have z : (2 : ℝ) ^ (((1532 - j : ℕ) : ℤ) - 1023) * 2 ^ ((j : ℤ) - 511) = 1 / 4 := by
        rw [← zpow_add₀ (by norm_num), show ((1532 - j : ℕ) : ℤ) - 1023 + ((j : ℤ) - 511) = -2 by omega]; norm_num
      rw [hW', hs, cW]
      linear_combination 2 * (2 - (x ^ 2 - 1) / 2 + (1 / 2 ^ 12 + g) + e) * x * z
    rw [q]
    refine even_poly ?_ (by rw [xx]; linarith only [hF']) (by linarith only [hg1, h1]) ?_
    · rw [hx, Real.one_le_sqrt]; linarith only [hF0]
    · refine (add_le_add (add_le_add_right hg2 _) h2).trans (by norm_num)

end Mathri.F64
