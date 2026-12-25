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
import Mathri.Log.F64.CR.FastDDErr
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

/-- The head `h` of the kernel. -/
def lfH (P : LFWords) (X : Binary64) : Binary64 := lfS P X + lfV P X

/-- The tail `l` of the kernel. -/
noncomputable def lfDDl (P : LFWords) (X T : Binary64) : Binary64 :=
  lfL P (lfV P X) (lfV P X * lfV P X) (((lfS P X - lfH P X) + lfV P X) + lfDA P X T)

/-- The width `e` of the kernel. -/
def lfW (P : LFWords) (X : Binary64) : Binary64 := lfE P (lfV P X * lfV P X) (lfH P X)

/-- `f` of `log(X + T)`, or `slow`. -/
noncomputable def lfDD (P : LFWords) (X T : Binary64) (f : Binary64 → Binary64) (slow : Binary64) : Binary64 :=
  lfEndF P (lfV P X) (lfS P X) (lfV P X) (lfDA P X T) f slow

/-! ## The error -/

/-- The value of the word of an exponent alone. -/
theorem lf_wordAbs_exp (n : ℕ) : wordAbs (n * 2 ^ 52) = 2 ^ ((n : ℤ) - 1023) := by
  unfold wordAbs
  rw [show n * 2 ^ 52 % 2 ^ 52 = 0 by omega, show n * 2 ^ 52 / 2 ^ 52 = n by omega]
  push_cast
  rw [show ((n : ℤ) - 1023) = 52 + ((n : ℤ) - 1075) by ring, zpow_add₀ (by norm_num)]
  norm_num

/-- A positive normal word: finite, of its value. -/
theorem lf_word_fin {a : ℕ} (h1 : 2 ^ 52 ≤ a) (h2 : a < 2047 * 2 ^ 52) :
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
  obtain ⟨f, v⟩ := lf_word_fin (a := (2047 - q) * 2 ^ 52) (by omega) (by omega)
  exact ⟨f, by rw [v, lf_wordAbs_exp, show ((2047 - q : ℕ) : ℤ) - 1023 = -k by omega]⟩

/-- With `T = 0` the scale is of no account, as long as it is finite. -/
private theorem lfD_zero {P : LFWords} {X T : Binary64} {k : ℤ} (hk : (lfK X).toNat = k + 1024)
    (h1 : -1022 ≤ k) (h2 : k ≤ 1023) (fR : Fin64 (l64Tab P.R (lfI X))) (r0 : 0 < val (l64Tab P.R (lfI X)))
    (r1 : val (l64Tab P.R (lfI X)) ≤ 3 / 2) (fT : Fin64 T) (hT : val T = 0) :
    Fin64 (lfD P X T) ∧ val (lfD P X T) = 0 := by
  obtain ⟨fs, s0, s1⟩ : Fin64 (lfSc X) ∧ 0 ≤ val (lfSc X) ∧ val (lfSc X) ≤ 2 ^ (1022 : ℤ) := by
    rcases (show k ≤ 1020 ∨ 1020 < k by omega) with h | h
    · obtain ⟨f, v⟩ := lfSc_spec hk h1 h
      exact ⟨f, v ▸ (two_zpow_pos _).le, v ▸ zpow_le_zpow_right₀ (by norm_num) (by omega)⟩
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, (lfK X).toNat = q := ⟨_, rfl⟩
      have hw : ((2047#64 - lfK X) <<< 52).toNat = (2047 - q) * 2 ^ 52 := by
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, hq]
        simp only [BitVec.toNat_ofNat]
        rw [Nat.shiftLeft_eq]
        omega
      have hz : (0 : ℝ) ≤ 2 ^ (1022 : ℤ) ∧ (1 : ℝ) ≤ 2 ^ (1022 : ℤ) :=
        ⟨(two_zpow_pos _).le, one_le_zpow₀ (by norm_num) (by norm_num)⟩
      unfold lfSc
      rw [hw]
      rcases (show 2047 - q = 0 ∨ 2047 - q = 1 ∨ 2047 - q = 2 by omega) with e | e | e <;> rw [e]
      · obtain ⟨f, v⟩ := of_decodes (w := 0 * 2 ^ 52) (q := 0) (by decide +kernel)
        rw [show val (ExecFloat.Binary.ofNatBits (0 * 2 ^ 52) : Binary64) = 0 by simpa using v]
        exact ⟨f, le_rfl, hz.1⟩
      · obtain ⟨f, v⟩ := lf_word_fin (a := 1 * 2 ^ 52) (by norm_num) (by norm_num)
        rw [lf_wordAbs_exp] at v
        exact ⟨f, v ▸ (two_zpow_pos _).le, v ▸ zpow_le_zpow_right₀ (by norm_num) (by norm_num)⟩
      · obtain ⟨f, v⟩ := lf_word_fin (a := 2 * 2 ^ 52) (by norm_num) (by norm_num)
        rw [lf_wordAbs_exp] at v
        exact ⟨f, v ▸ (two_zpow_pos _).le, v ▸ zpow_le_zpow_right₀ (by norm_num) (by norm_num)⟩
  have fsr : Fin64 (lfSc X * l64Tab P.R (lfI X)) := mul_fin fs fR (by
    rw [abs_of_nonneg (mul_nonneg s0 r0.le), show (1023 : ℤ) = 1022 + 1 by norm_num,
      zpow_add_one₀ (by norm_num)]
    exact mul_le_mul s1 (r1.trans (by norm_num)) r0.le (two_zpow_pos _).le)
  obtain ⟨fd, vd⟩ := mul_ok fT fsr (by rw [hT, zero_mul, abs_zero]; norm_num)
  refine ⟨fd, ?_⟩
  unfold lfD
  rw [vd, hT, zero_mul]; exact roundAt_of_onGrid onGrid_zero

set_option maxHeartbeats 1000000 in
/-- **The kernel** without its test: `h + l` near `Y`, for `Y` within `2^-71·|Y|` of `log(X + T)`,
and `v²` against `|s + v|`. -/
theorem lfDD_near {P : LFWords} {Llo Lhi ch cl c0h c0l κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hI : LFInst P 1 Llo Lhi ch cl c0h c0l) (hQ : LFPoly P (lfG 1) κ B φ cE p0 p1 p2 p3 p4 p5)
    {X T : Binary64} {Y : ℝ} (hκ : κ ≤ 13 / 4) (fX : Fin64 X) (fT : Fin64 T)
    (hX0 : 2 ^ (-1022 : ℤ) ≤ val X)
    (hX1 : val X ≤ 2 ^ (1020 : ℤ) ∨ val T = 0 ∧ val X ≤ 2 ^ (1023 : ℤ)) (hT : |val T| ≤ κ / 2 ^ 53 * val X)
    (hY0 : 1 / 2 ^ 27 ≤ |Y|) (hY : |Real.log (val X + val T) - Y| ≤ |Y| / 2 ^ 71) :
    LFKNear (lfH P X) (lfDDl P X T) (lfW P X) cE B (val (lfV P X) * val (lfV P X))
      |val (lfS P X) + val (lfV P X)| Y ∧
      val (lfV P X) * val (lfV P X) ≤ 1696 / 100000 * |val (lfS P X) + val (lfV P X)| ∧
      1 / 2 ^ 60 ≤ |val (lfS P X) + val (lfV P X)| := by
  obtain ⟨k, r, h⟩ := lfRed_spec hI fX hX0
  have hv := h.hv
  have fv := h.fv
  have hr0 := h.hr0
  have hXp : 0 < val X := lt_of_lt_of_le (two_zpow_pos _) hX0
  have hκ' : (κ : ℝ) ≤ 13 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hκ; push_cast at this; exact this
  have hκ0 : 0 ≤ (κ : ℝ) := by
    have hb := hQ.bnd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact_mod_cast hb.1.1.1.1.1.1.1.1.2
  -- `T/X`
  set δ := val T / val X with hδd
  have hδ : |δ| ≤ κ / 2 ^ 53 := by
    rw [hδd, abs_div, abs_of_pos hXp, div_le_iff₀ hXp]; exact hT
  have hδ1 : 0 < 1 + δ := by linarith only [(abs_le.1 hδ).1, hκ']
  have hℓ : Real.log (val X + val T) = k * Real.log 2 - Real.log r + Real.log (1 + val (lfV P X)) +
      Real.log (1 + δ) := by
    rw [← h.hlog, ← Real.log_mul hXp.ne' hδ1.ne']
    congr 1; rw [hδd]; field_simp
  have h1v : |1 + val (lfV P X)| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 hv).1, (abs_le.1 hv).2]
  -- `d`, `d1`
  have bδv : |δ * (1 + val (lfV P X))| ≤ 1 := by
    rw [abs_mul]
    have := mul_le_mul hδ h1v (abs_nonneg _) (by positivity); linarith only [this, hκ']
  obtain ⟨fd, rd⟩ : Fin64 (lfD P X T) ∧ Rnd (val (lfD P X T)) (δ * (1 + val (lfV P X))) := by
    rcases hX1 with hX1 | ⟨hT0, hX1⟩
    · -- `k ≤ 1020`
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
      have hD : val T * (2 ^ (-k) * r) = δ * (1 + val (lfV P X)) := by
        rw [← h.hX, hδd]; field_simp
      have bD : |val T * val (lfSc X * l64Tab P.R (lfI X))| ≤ 1 := by
        rw [vsr, hD, abs_mul]
        have := mul_le_mul hδ h1v (abs_nonneg _) (by positivity); linarith only [this, hκ']
      obtain ⟨fd, vd⟩ := mul_ok fT fsr (bD.trans (by norm_num))
      have rd : Rnd (val (lfD P X T)) (δ * (1 + val (lfV P X))) := by
        rw [Rnd, lfD, vd, vsr, hD]; exact rn_err _
      exact ⟨fd, rd⟩
    · obtain ⟨f, v⟩ := lfD_zero (P := P) h.hk h.hk1 (by
        by_contra hc
        have h1 : (2 : ℝ) ^ (-k) ≤ 2 ^ (-1024 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h2 := mul_le_mul hX1 h1 (two_zpow_pos _).le (two_zpow_pos _).le
        rw [← zpow_add₀ (by norm_num), show (1023 : ℤ) + -1024 = -1 by norm_num,
          show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at h2
        linarith only [h2, h.hz.1]) h.fR (h.vR ▸ hr0) (h.vR ▸ h.hr1) fT hT0
      refine ⟨f, ?_⟩
      rw [v, hδd, hT0, zero_div, zero_mul]
      simp [Rnd]
  have bd : |val (lfD P X T)| ≤ 2 := by
    have := (rd.abs_le bδv).2; linarith only [this]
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
  unfold lfDDl lfW lfH lfDA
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
  have hlod : |val (lfLo P X) + val d1| ≤ |val (lfS P X) + val (lfV P X)| / 2 ^ 28 + 83 / 100 / 2 ^ 51 :=
    (abs_add_le _ _).trans (add_le_add hlo b1)
  obtain ⟨ea, ba⟩ := ra.abs_le hlod
  refine ⟨lfOut_near hQ fv h.fs fv fa hv h.hsg h.hsb hv1 hvv (by linarith only [hM, hY0])
    (by linarith only [hM, hY0, ba]) ?_, ?_, by linarith only [hM, hY0]⟩
  swap
  · have w1 := mul_le_mul_of_nonneg_right hv (abs_nonneg (val (lfV P X)))
    rw [abs_mul_abs_self] at w1
    rcases h.hs with ⟨s0, -, -, -⟩ | ⟨s1, -, -⟩
    · rw [s0, zero_add]; linarith only [w1, abs_nonneg (val (lfV P X))]
    · rw [mul_one] at s1
      have := abs_sub_abs_le_abs_sub (val (lfS P X)) (-val (lfV P X))
      rw [abs_neg, sub_neg_eq_add] at this
      linarith only [this, s1, hv, w1]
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

/-- **The kernel**: where the test passes, `h + l` is `RN(Y)`, for `Y` within `2^-71·|Y|` of
`log(X + T)`. -/
theorem lfDD_spec {P : LFWords} {Llo Lhi ch cl c0h c0l κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hI : LFInst P 1 Llo Lhi ch cl c0h c0l) (hQ : LFPoly P (lfG 1) κ B φ cE p0 p1 p2 p3 p4 p5)
    {X T : Binary64} {Y : ℝ} (hκ : κ ≤ 13 / 4) (fX : Fin64 X) (fT : Fin64 T)
    (hX0 : 2 ^ (-1022 : ℤ) ≤ val X)
    (hX1 : val X ≤ 2 ^ (1020 : ℤ) ∨ val T = 0 ∧ val X ≤ 2 ^ (1023 : ℤ)) (hT : |val T| ≤ κ / 2 ^ 53 * val X)
    (hY0 : 1 / 2 ^ 27 ≤ |Y|) (hY : |Real.log (val X + val T) - Y| ≤ |Y| / 2 ^ 71)
    (hs : ¬ 0 < (lfOut P (lfV P X) (lfS P X) (lfV P X) (lfDA P X T)).2.toNat) :
    Fin64 (lfOut P (lfV P X) (lfS P X) (lfV P X) (lfDA P X T)).1 ∧
      val (lfOut P (lfV P X) (lfS P X) (lfV P X) (lfDA P X T)).1 = Model.roundAt fmt Y :=
  (lfDD_near hI hQ hκ fX fT hX0 hX1 hT hY0 hY).1.ziv (lf_eq_of_xor hs)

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
