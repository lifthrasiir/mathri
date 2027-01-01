/-
`log(X + T)` for a double-double argument, the kernel that the fast paths of the binary64 correctly
rounded `log1p`, `asinh`, `acosh` and `atanh` share. `X` is normal below `2^1020`, or `2^1023` where `T = 0`, and `T` a few units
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

/-- `d1 = d·(1 - v)`. -/
def lfD1 (P : LFWords) (X T : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-(lfV P X)) (lfD P X T) (lfD P X T)

/-- The rest `a`. -/
def lfDA (P : LFWords) (X T : Binary64) : Binary64 := lfLo P X + lfD1 P X T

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

/-- `LFRed` for any `v`, `s` and `lo` of the right values: with FMA those of `lfV`, `lfS` and `lfLo`,
without it other programs of the same exact `v` and `s`. -/
structure LFRedV (P : LFWords) (L : ℝ) (X : Binary64) (k : ℤ) (r : ℝ) (v s lo : Binary64) : Prop where
  hk : (lfK X).toNat = k + 1024
  hk1 : -1022 ≤ k
  fR : Fin64 (l64Tab P.R (lfI X))
  vR : val (l64Tab P.R (lfI X)) = r
  hr0 : 0 < r
  hr1 : r ≤ 3 / 2
  fv : Fin64 v
  hv : |val v| ≤ 23 / 4000
  v0 : val v = 0 ∨ 1 / 2 ^ 60 ≤ |val v|
  hz : 7 / 10 ≤ val X * 2 ^ (-k) ∧ val X * 2 ^ (-k) ≤ 141 / 100
  hX : val X * 2 ^ (-k) * r = 1 + val v
  hlog : Real.log (val X) = k * Real.log 2 - Real.log r + Real.log (1 + val v)
  fs : Fin64 s
  hsg : ∃ n : ℤ, val s = n * 2 ^ (-42 : ℤ)
  hsb : |val s| ≤ 1100
  flo : Fin64 lo
  hs : (val s = 0 ∧ val lo = 0 ∧ k * Real.log 2 - Real.log r = 0) ∨
    (77 / 10000 ≤ |val s| * L ∧ |val lo| ≤ |val s| / 2 ^ 29 ∧ ∃ l : ℝ, |val lo - l| ≤ |val s| / 2 ^ 74 ∧
      |(val s + l) * L - (k * Real.log 2 - Real.log r)| ≤ |val s| / 2 ^ 76)

theorem LFRed.toV {P : LFWords} {L : ℝ} {X : Binary64} {k : ℤ} {r : ℝ} (h : LFRed P L X k r) :
    LFRedV P L X k r (lfV P X) (lfS P X) (lfLo P X) :=
  ⟨h.hk, h.hk1, h.fR, h.vR, h.hr0, h.hr1, h.fv, h.hv, h.v0, h.hz, h.hX, h.hlog, h.fs, h.hsg, h.hsb,
    h.flo, h.hs.imp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) fun h => ⟨h.1,
      h.2.1.trans (by linarith only [abs_nonneg (val (lfS P X))]), _,
      by rw [sub_self, abs_zero]; positivity, h.2.2⟩⟩

/-- **`d`**, in any base: `T/X·(1 + v)` rounded, and `log(X + T)` in terms of `T/X`. -/
theorem lfD_spec {P : LFWords} {L κ : ℝ} {X T v s lo : Binary64} {k : ℤ} {r : ℝ} (h : LFRedV P L X k r v s lo)
    (hκ' : κ ≤ 13 / 4) (hX0 : 2 ^ (-1022 : ℤ) ≤ val X) (hX1 : val X ≤ 2 ^ (1020 : ℤ) ∨ val T = 0 ∧ val X ≤ 2 ^ (1023 : ℤ)) (fT : Fin64 T)
    (hT : |val T| ≤ κ / 2 ^ 53 * val X) :
    Fin64 (lfD P X T) ∧ |val (lfD P X T)| ≤ 2 ∧ |val T / val X| ≤ κ / 2 ^ 53 ∧
      Rnd (val (lfD P X T)) (val T / val X * (1 + val v)) ∧
      Real.log (val X + val T) = k * Real.log 2 - Real.log r + Real.log (1 + val v) +
        Real.log (1 + val T / val X) := by
  have hv := h.hv
  have fv := h.fv
  have hr0 := h.hr0
  have hXp : 0 < val X := lt_of_lt_of_le (two_zpow_pos _) hX0
  -- `T/X`
  set δ := val T / val X with hδd
  have hδ : |δ| ≤ κ / 2 ^ 53 := by
    rw [hδd, abs_div, abs_of_pos hXp, div_le_iff₀ hXp]; exact hT
  have hδ1 : 0 < 1 + δ := by linarith only [(abs_le.1 hδ).1, hκ']
  have hℓ : Real.log (val X + val T) = k * Real.log 2 - Real.log r + Real.log (1 + val v) +
      Real.log (1 + δ) := by
    rw [← h.hlog, ← Real.log_mul hXp.ne' hδ1.ne']
    congr 1; rw [hδd]; field_simp
  have h1v : |1 + val v| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 hv).1, (abs_le.1 hv).2]
  -- `d`
  have bδv : |δ * (1 + val v)| ≤ 1 := by
    rw [abs_mul]
    have := mul_le_mul hδ h1v (abs_nonneg _) ((abs_nonneg _).trans hδ); linarith only [this, hκ']
  obtain ⟨fd, rd⟩ : Fin64 (lfD P X T) ∧ Rnd (val (lfD P X T)) (δ * (1 + val v)) := by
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
      have hD : val T * (2 ^ (-k) * r) = δ * (1 + val v) := by
        rw [← h.hX, hδd]; field_simp
      have bD : |val T * val (lfSc X * l64Tab P.R (lfI X))| ≤ 1 := by
        rw [vsr, hD, abs_mul]
        have := mul_le_mul hδ h1v (abs_nonneg _) ((abs_nonneg _).trans hδ); linarith only [this, hκ']
      obtain ⟨fd, vd⟩ := mul_ok fT fsr (bD.trans (by norm_num))
      have rd : Rnd (val (lfD P X T)) (δ * (1 + val v)) := by
        rw [Rnd, lfD, vd, vsr, hD]; exact rn_err _
      exact ⟨fd, rd⟩
    · obtain ⟨f, v0⟩ := lfD_zero (P := P) h.hk h.hk1 (by
        by_contra hc
        have h1 : (2 : ℝ) ^ (-k) ≤ 2 ^ (-1024 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h2 := mul_le_mul hX1 h1 (two_zpow_pos _).le (two_zpow_pos _).le
        rw [← zpow_add₀ (by norm_num), show (1023 : ℤ) + -1024 = -1 by norm_num,
          show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at h2
        linarith only [h2, h.hz.1]) h.fR (h.vR ▸ hr0) (h.vR ▸ h.hr1) fT hT0
      refine ⟨f, ?_⟩
      rw [v0, hδd, hT0, zero_div, zero_mul]
      simp [Rnd]
  have bd : |val (lfD P X T)| ≤ 2 := by
    have := (rd.abs_le bδv).2; linarith only [this]
  exact ⟨fd, bd, hδ, rd, hℓ⟩

/-- **The part of `T`**, in any base: `d1` is within `κ·2^-53·v²` and a little of `log(1 + T/X)`. Its operations within `203/100` half ulps. -/
theorem lfD1_spec2 {P : LFWords} {L κ : ℝ} {X T v s lo d1 : Binary64} {k : ℤ} {r : ℝ} (h : LFRedV P L X k r v s lo)
    (hκ' : κ ≤ 13 / 4) (hX0 : 2 ^ (-1022 : ℤ) ≤ val X) (hX1 : val X ≤ 2 ^ (1020 : ℤ) ∨ val T = 0 ∧ val X ≤ 2 ^ (1023 : ℤ)) (fT : Fin64 T)
    (hT : |val T| ≤ κ / 2 ^ 53 * val X)
    (hd1 : |val d1 - (-val v * val (lfD P X T) + val (lfD P X T))| ≤
      203 / 100 * |-val v * val (lfD P X T) + val (lfD P X T)| / 2 ^ 53 + 1 / 2 ^ 198) :
    |val d1| ≤ 83 / 100 / 2 ^ 51 ∧
      |k * Real.log 2 - Real.log r + Real.log (1 + val v) + val d1 -
        Real.log (val X + val T)| ≤ 1 / 2 ^ 101 + κ / 2 ^ 53 * (val v * val v) := by
  obtain ⟨-, -, hδ, rd, hℓ⟩ := lfD_spec h hκ' hX0 hX1 fT hT
  exact dd_real0 hκ' h.hv hδ rfl rd hd1 hℓ

/-- The same within `102/100` half ulps. -/
theorem lfD1_spec {P : LFWords} {L κ : ℝ} {X T v s lo d1 : Binary64} {k : ℤ} {r : ℝ} (h : LFRedV P L X k r v s lo)
    (hκ' : κ ≤ 13 / 4) (hX0 : 2 ^ (-1022 : ℤ) ≤ val X) (hX1 : val X ≤ 2 ^ (1020 : ℤ) ∨ val T = 0 ∧ val X ≤ 2 ^ (1023 : ℤ)) (fT : Fin64 T)
    (hT : |val T| ≤ κ / 2 ^ 53 * val X)
    (hd1 : |val d1 - (-val v * val (lfD P X T) + val (lfD P X T))| ≤
      102 / 100 * |-val v * val (lfD P X T) + val (lfD P X T)| / 2 ^ 53 + 1 / 2 ^ 198) :
    |val d1| ≤ 83 / 100 / 2 ^ 51 ∧
      |k * Real.log 2 - Real.log r + Real.log (1 + val v) + val d1 -
        Real.log (val X + val T)| ≤ 1 / 2 ^ 101 + κ / 2 ^ 53 * (val v * val v) :=
  lfD1_spec2 h hκ' hX0 hX1 fT hT (hd1.trans (by
    linarith only [abs_nonneg (-val v * val (lfD P X T) + val (lfD P X T))]))

/-- `d1` with FMA. -/
theorem lfD1_fma {P : LFWords} {X T : Binary64} (fv : Fin64 (lfV P X)) (hv : |val (lfV P X)| ≤ 23 / 4000)
    (fd : Fin64 (lfD P X T)) (bd : |val (lfD P X T)| ≤ 2) :
    Fin64 (lfD1 P X T) ∧
      |val (lfD1 P X T) - (-val (lfV P X) * val (lfD P X T) + val (lfD P X T))| ≤
        102 / 100 * |-val (lfV P X) * val (lfD P X T) + val (lfD P X T)| / 2 ^ 53 + 1 / 2 ^ 198 := by
  have fnv := neg_fin fv
  have bm : |val (-lfV P X) * val (lfD P X T) + val (lfD P X T)| ≤ 2 ^ 64 := by
    rw [val_neg fv]
    have h1 := abs_add_le (-val (lfV P X) * val (lfD P X T)) (val (lfD P X T))
    rw [abs_mul, abs_neg] at h1
    have h2 := mul_le_mul hv bd (abs_nonneg _) (by norm_num)
    linarith only [h1, h2, bd]
  have fd1 : Fin64 (lfD1 P X T) :=
    fma_fin fnv fd fd (big64 bm)
  have rd1 : Rnd (val (lfD1 P X T))
      (-val (lfV P X) * val (lfD P X T) + val (lfD P X T)) := by
    rw [Rnd, lfD1, fma_val fd1, val_neg fv]; exact rn_err _
  refine ⟨fd1, ?_⟩
  rw [Rnd] at rd1
  linarith only [rd1, abs_nonneg (-val (lfV P X) * val (lfD P X T) + val (lfD P X T))]

/-- What the end of the kernel asks of `v`, `s` and `lo`, in base `e`: `s + lo` near `D`. -/
structure LFTail (v s lo : Binary64) (D : ℝ) : Prop where
  fv : Fin64 v
  hv : |val v| ≤ 23 / 4000
  v0 : val v = 0 ∨ 1 / 2 ^ 60 ≤ |val v|
  fs : Fin64 s
  hsg : ∃ n : ℤ, val s = n * 2 ^ (-42 : ℤ)
  hsb : |val s| ≤ 1100
  flo : Fin64 lo
  hs : (val s = 0 ∧ val lo = 0 ∧ D = 0) ∨
    (77 / 10000 ≤ |val s| ∧ |val lo| ≤ |val s| / 2 ^ 29 ∧ |val s + val lo - D| ≤ 5 / 4 * |val s| / 2 ^ 74)

theorem LFRedV.tail {P : LFWords} {X v s lo : Binary64} {k : ℤ} {r : ℝ} (h : LFRedV P 1 X k r v s lo) :
    LFTail v s lo (k * Real.log 2 - Real.log r) := by
  refine ⟨h.fv, h.hv, h.v0, h.fs, h.hsg, h.hsb, h.flo, h.hs.imp_right fun ⟨s1, l1, lx, e0, e1⟩ => ?_⟩
  rw [mul_one] at s1 e1
  have := abs_add_le (val lo - lx) (val s + lx - (k * Real.log 2 - Real.log r))
  rw [show val lo - lx + (val s + lx - (k * Real.log 2 - Real.log r)) =
    val s + val lo - (k * Real.log 2 - Real.log r) by ring] at this
  exact ⟨s1, l1, by linarith only [this, e0, e1]⟩

/-- **The kernel** in base `e`, on any `v`, `s`, `lo` and `d1` near `ℓ`: what the end of the fast path asks, for
`Y` within `2^-71·|Y|` of `ℓ`. -/
theorem lfDD_preD {κ : ℚ} {v s lo d1 : Binary64} {D ℓ Y : ℝ}
    (h : LFTail v s lo D) (hκ : κ ≤ 13 / 4) (hκ0 : 0 ≤ κ) (fd1 : Fin64 d1)
    (b1 : |val d1| ≤ 83 / 100 / 2 ^ 51)
    (hreal0 : |D + Real.log (1 + val v) + val d1 - ℓ| ≤
      1 / 2 ^ 101 + κ / 2 ^ 53 * (val v * val v))
    (hY0 : 1 / 2 ^ 27 ≤ |Y|) (hY : |ℓ - Y| ≤ |Y| / 2 ^ 71) : LFPreF (lfG 1) κ v s v (lo + d1) Y := by
  have hv := h.hv
  have fv := h.fv
  have hκ' : (κ : ℝ) ≤ 13 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hκ; push_cast at this; exact this
  replace hκ0 : 0 ≤ (κ : ℝ) := by exact_mod_cast hκ0
  have hreal : |D + Real.log (1 + val v) + val d1 - Y| ≤
      |Y| / 2 ^ 71 + 1 / 2 ^ 101 + κ / 2 ^ 53 * (val v * val v) := by
    have := abs_sub_le (D + Real.log (1 + val v) +
      val d1) ℓ Y
    linarith only [this, hreal0, hY]
  have hlo1 : |val lo| ≤ 1 := by
    rcases h.hs with ⟨-, l0, -⟩ | ⟨-, l1, -⟩
    · rw [l0]; norm_num
    · linarith only [l1, h.hsb]
  obtain ⟨fa, va⟩ := add_ok h.flo fd1 (by
    have := abs_add_le (val lo) (val d1); linarith only [this, hlo1, b1])
  have ra : Rnd (val (lo + d1)) (val lo + val d1) := by rw [Rnd, va]; exact rn_err _
  have hG : lfG 1 (val v) = Real.log (1 + val v) - val v := by
    rw [lfG, div_one]
  have hvv : val v = 0 ∨ 1 / 2 ^ 100 ≤ |val v| :=
    h.v0.imp_right fun h => le_trans (by norm_num) h
  have hv1 : |val v| ≤ 1 := by linarith only [hv]
  have hW : (κ : ℝ) / 2 ^ 53 * (val v * val v) ≤ 1 / 2 ^ 60 := by
    have h1 := mul_le_mul hv hv (abs_nonneg _) (by norm_num)
    rw [abs_mul_abs_self] at h1
    have h2 := mul_le_mul_of_nonneg_right hκ' (mul_self_nonneg (val v))
    linarith only [h1, h2]
  have hℓv := log_rest hv
  obtain ⟨hM, hs4, hlo⟩ : 98 / 100 * |Y| ≤ |val s + val v| ∧
      |val s + val lo - D| ≤
        5 / 4 * |val s + val v| / 2 ^ 72 ∧
      |val lo| ≤ |val s + val v| / 2 ^ 27 := by
    rcases h.hs with ⟨s0, l0, hk0⟩ | ⟨s1, l1, e1⟩
    · rw [s0, l0, hk0]
      simp only [zero_add, add_zero, sub_zero, abs_zero]
      rw [hk0] at hreal
      refine ⟨?_, by positivity, by positivity⟩
      have e : Y = val v + (Real.log (1 + val v) - val v) + val d1 -
          (0 + Real.log (1 + val v) + val d1 - Y) := by ring
      have a1 := abs_sub (val v + (Real.log (1 + val v) - val v) + val d1)
        (0 + Real.log (1 + val v) + val d1 - Y)
      rw [← e] at a1
      have a2 := abs_add_le (val v + (Real.log (1 + val v) - val v)) (val d1)
      have a3 := abs_add_le (val v) (Real.log (1 + val v) - val v)
      have w1 : (κ : ℝ) / 2 ^ 53 * (val v * val v) ≤ 1 / 2 ^ 50 * |val v| := by
        rw [← abs_mul_abs_self (val v)]
        have := mul_le_mul (show (κ : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ 50 by linarith only [hκ'])
          (mul_le_mul_of_nonneg_right hv1 (abs_nonneg (val v))) (by positivity) (by norm_num)
        linarith only [this]
      linarith only [a1, a2, a3, hreal, b1, hℓv, hY0, w1]
    · have hM : |val s| / 4 ≤ |val s + val v| := by
        have := abs_sub_abs_le_abs_sub (val s) (-val v)
        rw [abs_neg, sub_neg_eq_add] at this
        linarith only [this, s1, hv]
      refine ⟨?_, by linarith only [hM, e1], by linarith only [hM, l1]⟩
      have e : Y = (val s + val v) +
          (Real.log (1 + val v) - val v) + val d1 + (val lo -
          (val s + val lo - D)) -
          (D + Real.log (1 + val v) + val d1 - Y) := by ring
      have a1 := abs_sub ((val s + val v) +
          (Real.log (1 + val v) - val v) + val d1 + (val lo -
          (val s + val lo - D)))
        (D + Real.log (1 + val v) + val d1 - Y)
      rw [← e] at a1
      have a2 := abs_add_le ((val s + val v) +
          (Real.log (1 + val v) - val v) + val d1) (val lo -
          (val s + val lo - D))
      have a3 := abs_add_le ((val s + val v) +
          (Real.log (1 + val v) - val v)) (val d1)
      have a4 := abs_add_le (val s + val v)
          (Real.log (1 + val v) - val v)
      have a5 := abs_sub (val lo)
          (val s + val lo - D)
      linarith only [a1, a2, a3, a4, a5, hreal, b1, hℓv, hW, e1, l1, s1, hM, hv]
  have hlod : |val lo + val d1| ≤ |val s + val v| / 2 ^ 27 + 83 / 100 / 2 ^ 51 :=
    (abs_add_le _ _).trans (add_le_add hlo b1)
  obtain ⟨ea, ba⟩ := ra.abs_le hlod
  refine ⟨fv, h.fs, fv, fa, hv, h.hsg, h.hsb, hv1, hvv, by linarith only [hM, hY0],
    by linarith only [hM, hY0, ba], ?_⟩
  rw [hG]
  have e : val s + val v + val (lo + d1) +
      (Real.log (1 + val v) - val v) - Y =
      (val (lo + d1) - (val lo + val d1)) +
      (val s + val lo - D) +
      (D + Real.log (1 + val v) + val d1 - Y) := by ring
  rw [e]
  have a1 := abs_add_le ((val (lo + d1) - (val lo + val d1)) +
      (val s + val lo - D))
      (D + Real.log (1 + val v) + val d1 - Y)
  have a2 := abs_add_le (val (lo + d1) - (val lo + val d1))
      (val s + val lo - D)
  linarith only [a1, a2, ea, hs4, hreal, hM, hY0]

/-- `lfDD_preD` after a reduction. -/
theorem lfDD_preR {P : LFWords} {κ : ℚ} {X v s lo d1 : Binary64} {k : ℤ} {r ℓ Y : ℝ}
    (h : LFRedV P 1 X k r v s lo) (hκ : κ ≤ 13 / 4) (hκ0 : 0 ≤ κ) (fd1 : Fin64 d1)
    (b1 : |val d1| ≤ 83 / 100 / 2 ^ 51)
    (hreal0 : |k * Real.log 2 - Real.log r + Real.log (1 + val v) + val d1 - ℓ| ≤
      1 / 2 ^ 101 + κ / 2 ^ 53 * (val v * val v))
    (hY0 : 1 / 2 ^ 27 ≤ |Y|) (hY : |ℓ - Y| ≤ |Y| / 2 ^ 71) : LFPreF (lfG 1) κ v s v (lo + d1) Y :=
  lfDD_preD h.tail hκ hκ0 fd1 b1 hreal0 hY0 hY

/-- `lfDD_preR` on any `v`, `s`, `lo` and `d1` of the right values: what the end of the fast
path asks, for `Y` within `2^-71·|Y|` of `log(X + T)`. -/
theorem lfDD_preV {P : LFWords} {κ : ℚ} {X T v s lo d1 : Binary64} {k : ℤ} {r Y : ℝ}
    (h : LFRedV P 1 X k r v s lo) (hκ : κ ≤ 13 / 4) (hκ0 : 0 ≤ κ) (fT : Fin64 T)
    (hX0 : 2 ^ (-1022 : ℤ) ≤ val X)
    (hX1 : val X ≤ 2 ^ (1020 : ℤ) ∨ val T = 0 ∧ val X ≤ 2 ^ (1023 : ℤ)) (hT : |val T| ≤ κ / 2 ^ 53 * val X) (fd1 : Fin64 d1)
    (hd1 : |val d1 - (-val v * val (lfD P X T) + val (lfD P X T))| ≤
      203 / 100 * |-val v * val (lfD P X T) + val (lfD P X T)| / 2 ^ 53 + 1 / 2 ^ 198)
    (hY0 : 1 / 2 ^ 27 ≤ |Y|) (hY : |Real.log (val X + val T) - Y| ≤ |Y| / 2 ^ 71) :
    LFPreF (lfG 1) κ v s v (lo + d1) Y := by
  have hκ' : (κ : ℝ) ≤ 13 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hκ; push_cast at this; exact this
  obtain ⟨b1, hreal0⟩ := lfD1_spec2 h hκ' hX0 hX1 fT hT hd1
  exact lfDD_preR h hκ hκ0 fd1 b1 hreal0 hY0 hY

/-- **The kernel** in base `e`: what the end of the fast path asks, for `Y` within `2^-71·|Y|` of
`log(X + T)`. -/
theorem lfDD_pre {P : LFWords} {Llo Lhi ch cl c0h c0l κ : ℚ}
    (hI : LFInst P 1 Llo Lhi ch cl c0h c0l)
    {X T : Binary64} {Y : ℝ} (hκ : κ ≤ 13 / 4) (hκ0 : 0 ≤ κ) (fX : Fin64 X) (fT : Fin64 T)
    (hX0 : 2 ^ (-1022 : ℤ) ≤ val X)
    (hX1 : val X ≤ 2 ^ (1020 : ℤ) ∨ val T = 0 ∧ val X ≤ 2 ^ (1023 : ℤ)) (hT : |val T| ≤ κ / 2 ^ 53 * val X)
    (hY0 : 1 / 2 ^ 27 ≤ |Y|) (hY : |Real.log (val X + val T) - Y| ≤ |Y| / 2 ^ 71) :
    LFPreF (lfG 1) κ (lfV P X) (lfS P X) (lfV P X) (lfDA P X T) Y := by
  obtain ⟨k, r, h⟩ := lfRed_spec hI fX hX0
  have hκ' : (κ : ℝ) ≤ 13 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hκ; push_cast at this; exact this
  obtain ⟨fd, bd, -⟩ := lfD_spec h.toV hκ' hX0 hX1 fT hT
  obtain ⟨fd1, hd1⟩ := lfD1_fma h.fv h.hv fd bd
  exact lfDD_preV h.toV hκ hκ0 fT hX0 hX1 hT fd1 (hd1.trans (by
    linarith only [abs_nonneg (-val (lfV P X) * val (lfD P X T) + val (lfD P X T))])) hY0 hY

/-- **The kernel** without its test: `h + l` near `Y`, and `v²` against `|s + v|`. -/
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
  have hb := hQ.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have H := lfDD_pre hI hκ hb.1.1.1.1.1.1.1.1.2 fX fT hX0 hX1 hT hY0 hY
  refine ⟨lfHL_near hQ H, ?_, H.hM0⟩
  obtain ⟨k, r, h⟩ := lfRed_spec hI fX hX0
  have hv := h.hv
  have w1 := mul_le_mul_of_nonneg_right hv (abs_nonneg (val (lfV P X)))
  rw [abs_mul_abs_self] at w1
  rcases h.hs with ⟨s0, -, -, -⟩ | ⟨s1, -, -⟩
  · rw [s0, zero_add]; linarith only [w1, abs_nonneg (val (lfV P X))]
  · rw [mul_one] at s1
    have := abs_sub_abs_le_abs_sub (val (lfS P X)) (-val (lfV P X))
    rw [abs_neg, sub_neg_eq_add] at this
    linarith only [this, s1, hv, w1]

/-- **The kernel**: where the test passes, `h + l` is `RN(Y)`. -/
theorem lfDD_spec {P : LFWords} {Llo Lhi ch cl c0h c0l κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hI : LFInst P 1 Llo Lhi ch cl c0h c0l) (hQ : LFPoly P (lfG 1) κ B φ cE p0 p1 p2 p3 p4 p5)
    {X T : Binary64} {Y : ℝ} (hκ : κ ≤ 13 / 4) (fX : Fin64 X) (fT : Fin64 T)
    (hX0 : 2 ^ (-1022 : ℤ) ≤ val X)
    (hX1 : val X ≤ 2 ^ (1020 : ℤ) ∨ val T = 0 ∧ val X ≤ 2 ^ (1023 : ℤ)) (hT : |val T| ≤ κ / 2 ^ 53 * val X)
    (hY0 : 1 / 2 ^ 27 ≤ |Y|) (hY : |Real.log (val X + val T) - Y| ≤ |Y| / 2 ^ 71)
    (hs : ¬ 0 < (lfOut P (lfV P X) (lfS P X) (lfV P X) (lfDA P X T)).2.toNat) :
    Fin64 (lfOut P (lfV P X) (lfS P X) (lfV P X) (lfDA P X T)).1 ∧
      val (lfOut P (lfV P X) (lfS P X) (lfV P X) (lfDA P X T)).1 = Model.roundAt fmt Y := by
  have hb := hQ.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact lfOut_pre hQ (lfDD_pre hI hκ hb.1.1.1.1.1.1.1.1.2 fX fT hX0 hX1 hT hY0 hY) hs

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
