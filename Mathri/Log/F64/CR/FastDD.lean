/-
`log(X + T)` for a double-double argument, the kernel that the fast paths of the binary64 correctly
rounded `log1p`, `asinh`, `acosh` and `atanh` share. `X` is normal below `2^1020` and `T` a few units
of `2^-53·X`. With `X = 2^k·z`, `v = z·R - 1`, `s`, `lo` as in `Mathri.Log.F64.CR.FastRed`:

    sc = 2^-k                       its word: (2047 - kk)·2^52
    d  = T·(sc·R)                   ≈ (T/X)·(1 + v): no division
    a  = lo + fma(-v, d, d)

since `log(1 + v + d) = log(1 + v) + d·(1 - v) + O(d·v²)`. The neglected term is proportional to `v²`,
as the rest of the error is (`κ` of `Mathri.Log.LFPoly`), so the test of
`Mathri.Log.F64.CR.FastEnd` serves (`lfDD_spec`).
-/
module

public import Mathri.Log.F64.CR.FastRed
public import Mathri.Log.F64.CR.FastPoly
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- `2^-k`. -/
def lfSc (X : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits ((2047#64 - lfK X) <<< 52).toNat

/-- `d = T·(2^-k·R)`. -/
def lfD (P : LFWords) (X T : Binary64) : Binary64 := T * (lfSc X * l64Tab P.R (lfI X))

/-- The rest `a`. -/
def lfDA (P : LFWords) (X T : Binary64) : Binary64 :=
  lfLo P X + ExecFloat.Binary.fma (-(lfV P X)) (lfD P X T) (lfD P X T)

/-- `f` of `log(X + T)`, or `slow`. -/
def lfDD (P : LFWords) (X T : Binary64) (f : Binary64 → Binary64) (slow : Binary64) : Binary64 :=
  lfEndF P (lfV P X) (lfS P X) (lfV P X) (lfDA P X T) f slow

/-! ## The error -/

/-- `log(1 + δ)` within `1.001·δ²` of `δ`. -/
private theorem log_one_add_sq {δ : ℝ} (h : |δ| ≤ 1 / 2 ^ 10) :
    |Real.log (1 + δ) - δ| ≤ 1001 / 1000 * δ ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hp : 0 < 1 + δ := by linarith only [h1]
  obtain ⟨lo, hi⟩ := Mathri.Real.log_bounds hp
  have e : 1 - 1 / (1 + δ) = δ - δ ^ 2 / (1 + δ) := by field_simp; ring
  have k : δ ^ 2 / (1 + δ) ≤ 1001 / 1000 * δ ^ 2 := by
    rw [div_le_iff₀ hp]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 1001 / 1000 * (1 + δ) by linarith only [h1])
      (sq_nonneg δ)
    linarith only [this]
  have k0 : 0 ≤ δ ^ 2 / (1 + δ) := by positivity
  rw [abs_le]; constructor <;> linarith only [lo, hi, e, k, k0]

/-- The value of the word of an exponent alone. -/
private theorem wordAbs_exp (n : ℕ) : wordAbs (n * 2 ^ 52) = 2 ^ ((n : ℤ) - 1023) := by
  unfold wordAbs
  rw [show n * 2 ^ 52 % 2 ^ 52 = 0 by omega, show n * 2 ^ 52 / 2 ^ 52 = n by omega]
  push_cast
  rw [show ((n : ℤ) - 1023) = 52 + ((n : ℤ) - 1075) by ring, zpow_add₀ (by norm_num)]
  norm_num

/-- `log(X + T)` on real numbers: `K = k·log 2 - log r`, `D = T·2^-k·r`. -/
private theorem dd_real {τ v D d d1 K Y ℓ δ : ℝ} (hτ : τ ≤ 3) (hv : |v| ≤ 23 / 4000)
    (hδ : |δ| ≤ τ / 2 ^ 53) (hD : D = δ * (1 + v)) (hd : Rnd d D) (hd1 : Rnd d1 (-v * d + d))
    (hℓ : ℓ = K + Real.log (1 + v) + Real.log (1 + δ)) (hY : |ℓ - Y| ≤ |Y| / 2 ^ 71) :
    |d1| ≤ 8 / 10 / 2 ^ 51 ∧
      |K + Real.log (1 + v) + d1 - Y| ≤ |Y| / 2 ^ 71 + 1 / 2 ^ 101 + τ / 2 ^ 53 * (v * v) := by
  have hδ3 : |δ| ≤ 3 / 2 ^ 53 := hδ.trans (by linarith only [hτ])
  have hlog := log_one_add_sq (hδ3.trans (by norm_num))
  have hδ2 : δ ^ 2 ≤ 9 / 2 ^ 106 := by
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg δ) hδ3 2
    linarith only [this]
  have h1v : |1 + v| ≤ 1006 / 1000 := by
    have := abs_le.1 hv; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have bD : |D| ≤ 302 / 100 / 2 ^ 53 := by
    rw [hD, abs_mul]
    have := mul_le_mul hδ3 h1v (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨ed, bd⟩ := hd.abs_le bD
  have bd' : |d| ≤ 303 / 100 / 2 ^ 53 := by linarith only [bd]
  have hvd : -v * d + d = d * (1 - v) := by ring
  have h1v' : |1 - v| ≤ 1006 / 1000 := by
    have := abs_le.1 hv; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have bm : |-v * d + d| ≤ 305 / 100 / 2 ^ 53 := by
    rw [hvd, abs_mul]
    have := mul_le_mul bd' h1v' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨e1, b1⟩ := hd1.abs_le bm
  refine ⟨by linarith only [b1], ?_⟩
  -- `d·(1 - v)` against `δ`
  have k1 : |d * (1 - v) - δ| ≤ (302 / 100 / 2 ^ 53 / 2 ^ 53 + 1 / 2 ^ 200) * (1006 / 1000) +
      τ / 2 ^ 53 * (v * v) := by
    have e : d * (1 - v) - δ = (d - D) * (1 - v) + -(δ * (v * v)) := by rw [hD]; ring
    rw [e]
    have h2 := abs_add_le ((d - D) * (1 - v)) (-(δ * (v * v)))
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (mul_self_nonneg v)] at h2
    have h3 := mul_le_mul ed h1v' (abs_nonneg _) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_right hδ (mul_self_nonneg v)
    linarith only [h2, h3, h4]
  have e : K + Real.log (1 + v) + d1 - Y = (d1 - (-v * d + d)) + (d * (1 - v) - δ) +
      -(Real.log (1 + δ) - δ) + (ℓ - Y) := by rw [hℓ]; ring
  rw [e]
  have a1 := abs_add_le ((d1 - (-v * d + d)) + (d * (1 - v) - δ) + -(Real.log (1 + δ) - δ)) (ℓ - Y)
  have a2 := abs_add_le ((d1 - (-v * d + d)) + (d * (1 - v) - δ)) (-(Real.log (1 + δ) - δ))
  have a3 := abs_add_le (d1 - (-v * d + d)) (d * (1 - v) - δ)
  rw [abs_neg] at a2
  linarith only [a1, a2, a3, e1, k1, hlog, hδ2, hY]

/-- `log(1 + v)` is about `v`. -/
private theorem log_rest {v : ℝ} (hv : |v| ≤ 23 / 4000) :
    |Real.log (1 + v) - v| ≤ 58 / 10000 * |v| := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have hp : 0 < 1 + v := by linarith only [h1]
  obtain ⟨lo, hi⟩ := Mathri.Real.log_bounds hp
  have e : 1 - 1 / (1 + v) = v - v * v / (1 + v) := by field_simp; ring
  have k : v * v / (1 + v) ≤ 58 / 10000 * |v| := by
    rw [div_le_iff₀ hp, ← abs_mul_abs_self v]
    have h3 := mul_le_mul_of_nonneg_right hv (abs_nonneg v)
    have h4 := mul_le_mul_of_nonneg_left (show 1 - 23 / 4000 ≤ 1 + v by linarith only [h1])
      (abs_nonneg v)
    linarith only [h3, h4, abs_nonneg v]
  rw [abs_le]
  constructor <;> linarith only [lo, hi, e, k, abs_nonneg v]

/-- A positive normal word: finite, of its value. -/
private theorem word_fin {a : ℕ} (h1 : 2 ^ 52 ≤ a) (h2 : a < 2047 * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits a : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits a : Binary64) = wordAbs a := by
  have hw : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits a : Binary64) = a :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)
  have hf : Fin64 (ExecFloat.Binary.ofNatBits a : Binary64) := (fin_iff_word64 _).2 (by rw [hw]; omega)
  refine ⟨hf, ?_⟩
  rw [val_word hf (by rw [hw]; omega), hw]
  simp only [show a < 2 ^ 63 by omega, ↓reduceIte, one_mul]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- The scale `2^-k`, for `kk = k + 1024`. -/
private theorem lfSc_spec {X : Binary64} {k : ℤ} (hk : (lfK X).toNat = k + 1024) (h1 : -1022 ≤ k)
    (h2 : k ≤ 1020) : Fin64 (lfSc X) ∧ val (lfSc X) = 2 ^ (-k) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (lfK X).toNat = q := ⟨_, rfl⟩
  have hw : ((2047#64 - lfK X) <<< 52).toNat = (2047 - q) * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, hq]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.shiftLeft_eq]
    omega
  unfold lfSc
  rw [hw]
  obtain ⟨f, v⟩ := word_fin (a := (2047 - q) * 2 ^ 52) (by omega) (by omega)
  exact ⟨f, by rw [v, wordAbs_exp, show ((2047 - q : ℕ) : ℤ) - 1023 = -k by omega]⟩

set_option maxHeartbeats 1000000 in
/-- **The kernel**: where the test passes, `h + l` is `RN(Y)`, for `Y` within `2^-71·|Y|` of
`log(X + T)`. -/
theorem lfDD_spec {P : LFWords} {Llo Lhi ch cl c0h c0l κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hI : LFInst P 1 Llo Lhi ch cl c0h c0l) (hQ : LFPoly P (lfG 1) κ B φ cE p0 p1 p2 p3 p4 p5)
    {X T : Binary64} {Y : ℝ} (hκ : κ ≤ 3) (fX : Fin64 X) (fT : Fin64 T)
    (hX0 : 2 ^ (-1022 : ℤ) ≤ val X)
    (hX1 : val X ≤ 2 ^ (1020 : ℤ)) (hT : |val T| ≤ κ / 2 ^ 53 * val X)
    (hY0 : 1 / 2 ^ 27 ≤ |Y|) (hY : |Real.log (val X + val T) - Y| ≤ |Y| / 2 ^ 71)
    (hs : ¬ 0 < (lfOut P (lfV P X) (lfS P X) (lfV P X) (lfDA P X T)).2.toNat) :
    Fin64 (lfOut P (lfV P X) (lfS P X) (lfV P X) (lfDA P X T)).1 ∧
      val (lfOut P (lfV P X) (lfS P X) (lfV P X) (lfDA P X T)).1 = Model.roundAt fmt Y := by
  obtain ⟨k, r, h⟩ := lfRed_spec hI fX hX0
  have hv := h.hv
  have fv := h.fv
  have hr0 := h.hr0
  have hXp : 0 < val X := lt_of_lt_of_le (two_zpow_pos _) hX0
  have hκ' : (κ : ℝ) ≤ 3 := by exact_mod_cast hκ
  have hκ0 : 0 ≤ (κ : ℝ) := by
    have hb := hQ.bnd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact_mod_cast hb.1.1.1.1.1.1.1.1.2
  -- `k ≤ 1020`
  have hk : k ≤ 1020 := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (-k) ≤ 2 ^ (-1021 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 := mul_le_mul hX1 h1 (two_zpow_pos _).le (two_zpow_pos _).le
    rw [← zpow_add₀ (by norm_num), show (1020 : ℤ) + -1021 = -1 by norm_num,
      show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at h2
    linarith only [h2, h.hz.1]
  -- `sc·R`, exact
  obtain ⟨fsc, vsc⟩ := lfSc_spec h.hk h.hk1 hk
  have hr7 : 7 / 10 ≤ r := by
    have h1 := mul_le_mul_of_nonneg_right h.hz.2 hr0.le
    rw [h.hX] at h1; linarith only [h1, (abs_le.1 hv).1]
  have h2k : (2 : ℝ) ^ (-k) ≤ 2 ^ (1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by linarith only [h.hk1])
  have hsr : |val (lfSc X) * val (l64Tab P.R (lfI X))| ≤ 2 ^ (1023 : ℤ) := by
    rw [vsc, h.vR, abs_of_pos (mul_pos (two_zpow_pos _) hr0)]
    have := mul_le_mul h2k h.hr1 hr0.le (two_zpow_pos _).le
    refine this.trans ?_
    rw [show (1023 : ℤ) = 1022 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have fsr := mul_fin fsc h.fR hsr
  have vsr : val (lfSc X * l64Tab P.R (lfI X)) = 2 ^ (-k) * r := by
    rw [mul_exact fsr ?_, vsc, h.vR]
    rw [vsc, h.vR]
    obtain ⟨m, e, hm, hmb, -⟩ := (h.vR ▸ onGrid_val h.fR : OnGrid r)
    have he : -53 ≤ e := by
      by_contra hc
      have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : |(m : ℝ)| ≤ 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hmb.le
      have h3 := mul_le_mul h2 h1 (two_zpow_pos _).le (by norm_num)
      rw [← abs_of_pos (two_zpow_pos e), ← abs_mul, ← hm, abs_of_pos hr0] at h3
      rw [show (2 : ℝ) ^ 53 * 2 ^ (-54 : ℤ) = 1 / 2 by norm_num] at h3
      linarith only [hr7, h3]
    refine ⟨m, -k + e, ?_, hmb, by omega⟩
    rw [hm, zpow_add₀ (by norm_num)]; ring
  -- `T/X`
  set δ := val T / val X with hδd
  have hδ : |δ| ≤ κ / 2 ^ 53 := by
    rw [hδd, abs_div, abs_of_pos hXp, div_le_iff₀ hXp]; exact hT
  have hD : val T * (2 ^ (-k) * r) = δ * (1 + val (lfV P X)) := by
    rw [← h.hX, hδd]; field_simp
  have hδ1 : 0 < 1 + δ := by linarith only [(abs_le.1 hδ).1, hκ']
  have hℓ : Real.log (val X + val T) = k * Real.log 2 - Real.log r + Real.log (1 + val (lfV P X)) +
      Real.log (1 + δ) := by
    rw [← h.hlog, ← Real.log_mul hXp.ne' hδ1.ne']
    congr 1; rw [hδd]; field_simp
  have h1v : |1 + val (lfV P X)| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 hv).1, (abs_le.1 hv).2]
  -- `d`, `d1`
  have bD : |val T * val (lfSc X * l64Tab P.R (lfI X))| ≤ 1 := by
    rw [vsr, hD, abs_mul]
    have := mul_le_mul hδ h1v (abs_nonneg _) (by positivity); linarith only [this, hκ']
  obtain ⟨fd, vd⟩ := mul_ok fT fsr (bD.trans (by norm_num))
  have rd : Rnd (val (lfD P X T)) (δ * (1 + val (lfV P X))) := by
    rw [Rnd, lfD, vd, vsr, hD]; exact rn_err _
  have bd : |val (lfD P X T)| ≤ 2 := by
    rw [vsr, hD] at bD; have := (rd.abs_le bD).2; linarith only [this]
  have fnv := neg_fin fv
  have bm : |val (-lfV P X) * val (lfD P X T) + val (lfD P X T)| ≤ 2 ^ 64 := by
    rw [val_neg fv]
    have h1 := abs_add_le (-val (lfV P X) * val (lfD P X T)) (val (lfD P X T))
    rw [abs_mul, abs_neg] at h1
    have h2 := mul_le_mul hv bd (abs_nonneg _) (by norm_num)
    linarith only [h1, h2, bd]
  have fd1 : Fin64 (ExecFloat.Binary.fma (-lfV P X) (lfD P X T) (lfD P X T)) :=
    fma_fin fnv fd fd (big64 bm)
  have rd1 : Rnd (val (ExecFloat.Binary.fma (-lfV P X) (lfD P X T) (lfD P X T)))
      (-val (lfV P X) * val (lfD P X T) + val (lfD P X T)) := by
    rw [Rnd, fma_val fd1, val_neg fv]; exact rn_err _
  obtain ⟨b1, hreal⟩ := dd_real hκ' hv hδ rfl rd rd1 hℓ hY
  set d1 := ExecFloat.Binary.fma (-lfV P X) (lfD P X T) (lfD P X T)
  have hlo1 : |val (lfLo P X)| ≤ 1 := by
    rcases h.hs with ⟨-, l0, -⟩ | ⟨-, l1, -⟩
    · rw [l0]; norm_num
    · linarith only [l1, h.hsb]
  obtain ⟨fa, va⟩ := add_ok h.flo fd1 (by
    have := abs_add_le (val (lfLo P X)) (val d1); linarith only [this, hlo1, b1])
  have ra : Rnd (val (lfLo P X + d1)) (val (lfLo P X) + val d1) := by rw [Rnd, va]; exact rn_err _
  unfold lfDA at hs ⊢
  have hG : lfG 1 (val (lfV P X)) = Real.log (1 + val (lfV P X)) - val (lfV P X) := by
    rw [lfG, div_one]
  have hvv : val (lfV P X) = 0 ∨ 1 / 2 ^ 100 ≤ |val (lfV P X)| :=
    h.v0.imp_right fun h => le_trans (by norm_num) h
  have hv1 : |val (lfV P X)| ≤ 1 := by linarith only [hv]
  have hW : (κ : ℝ) / 2 ^ 53 * (val (lfV P X) * val (lfV P X)) ≤ 1 / 2 ^ 60 := by
    have h1 := mul_le_mul hv hv (abs_nonneg _) (by norm_num)
    rw [abs_mul_abs_self] at h1
    have h2 := mul_le_mul_of_nonneg_right hκ' (mul_self_nonneg (val (lfV P X)))
    linarith only [h1, h2]
  have hℓv := log_rest hv
  obtain ⟨hM, hs4, hlo⟩ : 98 / 100 * |Y| ≤ |val (lfS P X) + val (lfV P X)| ∧
      |val (lfS P X) + val (lfLo P X) - (k * Real.log 2 - Real.log r)| ≤
        |val (lfS P X) + val (lfV P X)| / 2 ^ 74 ∧
      |val (lfLo P X)| ≤ |val (lfS P X) + val (lfV P X)| / 2 ^ 28 := by
    rcases h.hs with ⟨s0, l0, hk0, -⟩ | ⟨s1, l1, e1⟩
    · rw [s0, l0, hk0]
      simp only [zero_add, add_zero, sub_zero, abs_zero]
      rw [hk0] at hreal
      refine ⟨?_, by positivity, by positivity⟩
      have e : Y = val (lfV P X) + (Real.log (1 + val (lfV P X)) - val (lfV P X)) + val d1 -
          (0 + Real.log (1 + val (lfV P X)) + val d1 - Y) := by ring
      have a1 := abs_sub (val (lfV P X) + (Real.log (1 + val (lfV P X)) - val (lfV P X)) + val d1)
        (0 + Real.log (1 + val (lfV P X)) + val d1 - Y)
      rw [← e] at a1
      have a2 := abs_add_le (val (lfV P X) + (Real.log (1 + val (lfV P X)) - val (lfV P X))) (val d1)
      have a3 := abs_add_le (val (lfV P X)) (Real.log (1 + val (lfV P X)) - val (lfV P X))
      have w1 : (κ : ℝ) / 2 ^ 53 * (val (lfV P X) * val (lfV P X)) ≤ 1 / 2 ^ 50 * |val (lfV P X)| := by
        rw [← abs_mul_abs_self (val (lfV P X))]
        have := mul_le_mul (show (κ : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ 50 by linarith only [hκ'])
          (mul_le_mul_of_nonneg_right hv1 (abs_nonneg (val (lfV P X)))) (by positivity) (by norm_num)
        linarith only [this]
      linarith only [a1, a2, a3, hreal, b1, hℓv, hY0, w1]
    · rw [mul_one] at s1 e1
      have hM : |val (lfS P X)| / 4 ≤ |val (lfS P X) + val (lfV P X)| := by
        have := abs_sub_abs_le_abs_sub (val (lfS P X)) (-val (lfV P X))
        rw [abs_neg, sub_neg_eq_add] at this
        linarith only [this, s1, hv]
      refine ⟨?_, by linarith only [hM, e1], by linarith only [hM, l1]⟩
      have e : Y = (val (lfS P X) + val (lfV P X)) +
          (Real.log (1 + val (lfV P X)) - val (lfV P X)) + val d1 + (val (lfLo P X) -
          (val (lfS P X) + val (lfLo P X) - (k * Real.log 2 - Real.log r))) -
          (k * Real.log 2 - Real.log r + Real.log (1 + val (lfV P X)) + val d1 - Y) := by ring
      have a1 := abs_sub ((val (lfS P X) + val (lfV P X)) +
          (Real.log (1 + val (lfV P X)) - val (lfV P X)) + val d1 + (val (lfLo P X) -
          (val (lfS P X) + val (lfLo P X) - (k * Real.log 2 - Real.log r))))
        (k * Real.log 2 - Real.log r + Real.log (1 + val (lfV P X)) + val d1 - Y)
      rw [← e] at a1
      have a2 := abs_add_le ((val (lfS P X) + val (lfV P X)) +
          (Real.log (1 + val (lfV P X)) - val (lfV P X)) + val d1) (val (lfLo P X) -
          (val (lfS P X) + val (lfLo P X) - (k * Real.log 2 - Real.log r)))
      have a3 := abs_add_le ((val (lfS P X) + val (lfV P X)) +
          (Real.log (1 + val (lfV P X)) - val (lfV P X))) (val d1)
      have a4 := abs_add_le (val (lfS P X) + val (lfV P X))
          (Real.log (1 + val (lfV P X)) - val (lfV P X))
      have a5 := abs_sub (val (lfLo P X))
          (val (lfS P X) + val (lfLo P X) - (k * Real.log 2 - Real.log r))
      linarith only [a1, a2, a3, a4, a5, hreal, b1, hℓv, hW, e1, l1, s1, hM, hv]
  have hlod : |val (lfLo P X) + val d1| ≤ |val (lfS P X) + val (lfV P X)| / 2 ^ 28 + 8 / 10 / 2 ^ 51 :=
    (abs_add_le _ _).trans (add_le_add hlo b1)
  obtain ⟨ea, ba⟩ := ra.abs_le hlod
  refine lfOut_spec hQ fv h.fs fv fa hv h.hsg h.hsb hv1 hvv (by linarith only [hM, hY0])
    (by linarith only [hM, hY0, ba]) ?_ hs
  rw [hG]
  have e : val (lfS P X) + val (lfV P X) + val (lfLo P X + d1) +
      (Real.log (1 + val (lfV P X)) - val (lfV P X)) - Y =
      (val (lfLo P X + d1) - (val (lfLo P X) + val d1)) +
      (val (lfS P X) + val (lfLo P X) - (k * Real.log 2 - Real.log r)) +
      (k * Real.log 2 - Real.log r + Real.log (1 + val (lfV P X)) + val d1 - Y) := by ring
  rw [e]
  have a1 := abs_add_le ((val (lfLo P X + d1) - (val (lfLo P X) + val d1)) +
      (val (lfS P X) + val (lfLo P X) - (k * Real.log 2 - Real.log r)))
      (k * Real.log 2 - Real.log r + Real.log (1 + val (lfV P X)) + val d1 - Y)
  have a2 := abs_add_le (val (lfLo P X + d1) - (val (lfLo P X) + val d1))
      (val (lfS P X) + val (lfLo P X) - (k * Real.log 2 - Real.log r))
  linarith only [a1, a2, ea, hs4, hreal, hM, hY0]

/-- `lfDD`, from its slow path. -/
theorem lfDD_of {P : LFWords} {X T slow : Binary64} {f : Binary64 → Binary64} {Q : Binary64 → Prop}
    (h : ¬ 0 < (lfOut P (lfV P X) (lfS P X) (lfV P X) (lfDA P X T)).2.toNat →
      Q (f (lfOut P (lfV P X) (lfS P X) (lfV P X) (lfDA P X T)).1)) (hs : Q slow) :
    Q (lfDD P X T f slow) := by
  unfold lfDD lfEndF
  split_ifs with hx
  · exact hs
  · exact h hx

end Mathri.Log
