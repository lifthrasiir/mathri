/-
The front of the fast paths of the correctly rounded logarithms (`Mathri.Log.F64.CR.FastRed`) without FMA, on
the same tables. `R[j]` is a multiple of `2^-8` below `2`, 9 bits. With `zh` the significand `z` without its
low 13 bits:

    v  = (zh·R[j] - 1) + (z - zh)·R[j]         every operation exact
    s  = kk·CH + Lh[j]                         exact
    lo = kk·CL + Ll[j]

`v` and `s` have the values of the program with FMA, and `lo` is as good (`lfRedN_spec`).
-/
module

public import Mathri.Log.F64.CR.FastDD
import Mathri.Log2.F64.Red
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- `z` without its low 13 bits. -/
def lfZh (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits ((((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - (lfK x <<< 52)) +
    0x4000000000000000#64)) &&& 0xffffffffffffe000#64).toNat

def lfVN (P : LFWords) (x : Binary64) : Binary64 :=
  (lfZh x * l64Tab P.R (lfI x) + d64 wMOne64) + (lfZ x - lfZh x) * l64Tab P.R (lfI x)

def lfSN (P : LFWords) (x : Binary64) : Binary64 :=
  cvt64F (lfK x) * d64 P.wCH + l64Tab P.Lh (lfI x)

def lfLoN (P : LFWords) (x : Binary64) : Binary64 :=
  cvt64F (lfK x) * d64 P.wCL + l64Tab P.Ll (lfI x)

/-! ## The values -/

private theorem mask13 {w : BitVec 64} :
    (w &&& 0xffffffffffffe000#64).toNat = w.toNat / 2 ^ 13 * 2 ^ 13 := by
  rw [BitVec.toNat_and, show (0xffffffffffffe000#64).toNat = (2 ^ 51 - 1) <<< 13 from rfl]
  have hw : w.toNat < 2 ^ 64 := w.isLt
  have : w.toNat &&& ((2 ^ 51 - 1) <<< 13) = ((w.toNat >>> 13) &&& (2 ^ 51 - 1)) <<< 13 := by
    rw [Nat.shiftLeft_and_distrib]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hk : 13 ≤ k
    · simp [hk, Nat.add_sub_cancel' hk]
    · simp [hk]
  rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega)]

private theorem int8_of_den {q : ℚ} (h : (q * 2 ^ 8).den = 1) :
    ∃ m : ℤ, (q : ℝ) = m * 2 ^ (-8 : ℤ) := by
  refine ⟨(q * 2 ^ 8).num, ?_⟩
  have hq : (((q * 2 ^ 8).num : ℚ) : ℝ) = ((q * 2 ^ 8 : ℚ) : ℝ) :=
    congrArg _ ((Rat.den_eq_one_iff _).1 h)
  push_cast at hq
  rw [hq]; norm_num; ring

/-- `R` is a multiple of `2^-8`. -/
private theorem entry_r8 {Llo Lhi ch cl : ℚ} {i : ℕ} {r lh ll : ℚ}
    (h : lfEntryOK Llo Lhi ch cl i r lh ll = true) : ∃ m : ℤ, (r : ℝ) = m * 2 ^ (-8 : ℤ) := by
  by_cases hr : r = 1
  · exact ⟨256, by rw [hr]; norm_num⟩
  · unfold lfEntryOK at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hc := h.2
    simp only [hr, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hc
    rcases hc.2 with ⟨-, hd⟩ | ⟨-, hd⟩
    · obtain ⟨n, hn⟩ : ∃ n : ℤ, r * 2 ^ 7 = n := ⟨_, ((Rat.den_eq_one_iff _).1 hd).symm⟩
      refine int8_of_den ?_
      rw [show r * 2 ^ 8 = ((2 * n : ℤ) : ℚ) by push_cast; rw [← hn]; ring]
      exact Rat.den_intCast _
    · exact int8_of_den hd

private theorem ex_mul {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hg : OnGrid (val x * val y))
    (hb : |val x * val y| ≤ 2 ^ 64) : Fin64 (x * y) ∧ val (x * y) = val x * val y := by
  obtain ⟨f, v⟩ := mul_ok fx fy hb
  exact ⟨f, by rw [v, roundAt_of_onGrid hg]⟩

private theorem ex_add {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hg : OnGrid (val x + val y))
    (hb : |val x + val y| ≤ 2 ^ 64) : Fin64 (x + y) ∧ val (x + y) = val x + val y := by
  obtain ⟨f, v⟩ := add_ok fx fy hb
  exact ⟨f, by rw [v, roundAt_of_onGrid hg]⟩

/-- **`v` is exact**: `z·R - 1`, for `z` of the word `zw` and `R` a multiple of `2^-8`. -/
private theorem v_exact {zw : ℕ} {zh z R : Binary64} {n : ℤ} (h1 : 1022 * 2 ^ 52 ≤ zw)
    (h2 : zw < 1024 * 2 ^ 52) (fz : Fin64 z) (vz : val z = wordAbs zw) (fh : Fin64 zh)
    (vh : val zh = wordAbs (zw / 2 ^ 13 * 2 ^ 13)) (fR : Fin64 R) (vR : val R = n * 2 ^ (-8 : ℤ))
    (hR0 : 0 < val R) (hR1 : val R ≤ 3 / 2) (hv : |val z * val R - 1| ≤ 23 / 4000)
    (hg : OnGrid (val z * val R - 1)) :
    Fin64 ((zh * R + d64 wMOne64) + (z - zh) * R) ∧
      val ((zh * R + d64 wMOne64) + (z - zh) * R) = val z * val R - 1 := by
  obtain ⟨fm1, vm1⟩ := F64.of_decodes (w := wMOne64) (q := -1) (by decide +kernel)
  push_cast at vm1
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = (2 ^ 52 + zw % 2 ^ 52) / 2 ^ 13 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = zw % 2 ^ 13 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = ((zw / 2 ^ 52 : ℕ) : ℤ) - 1075 := ⟨_, rfl⟩
  have he1 : -53 ≤ e ∧ e ≤ -52 := by omega
  have hA1 : A < 2 ^ 40 := by omega
  have hB1 : B < 2 ^ 13 := by omega
  have ez : val z = ((A : ℝ) * 2 ^ 13 + B) * 2 ^ e := by
    rw [vz]; unfold wordAbs
    rw [← he, show 2 ^ 52 + zw % 2 ^ 52 = A * 2 ^ 13 + B by omega]; push_cast; ring
  have eh : val zh = (A : ℝ) * 2 ^ 13 * 2 ^ e := by
    rw [vh]; unfold wordAbs
    rw [show zw / 2 ^ 13 * 2 ^ 13 / 2 ^ 52 = zw / 2 ^ 52 by omega, ← he,
      show 2 ^ 52 + zw / 2 ^ 13 * 2 ^ 13 % 2 ^ 52 = A * 2 ^ 13 by omega]; push_cast; ring
  have p2 : (2 : ℝ) ^ e * 2 ^ (-8 : ℤ) = 2 ^ (e - 8) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1
  have hq := two_zpow_pos e
  have hq1 : (2 : ℝ) ^ e ≤ 1 / 2 ^ 52 := by
    rw [show (1 : ℝ) / 2 ^ 52 = 2 ^ (-52 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) he1.2
  have hn0 : 0 ≤ n ∧ n ≤ 384 := by
    rw [vR] at hR0 hR1
    norm_num at hR0 hR1
    refine ⟨by exact_mod_cast hR0.le, ?_⟩
    have : (n : ℝ) ≤ 384 := by linarith only [hR1]
    exact_mod_cast this
  have hAr : (A : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hA1.le
  have hBr : (B : ℝ) ≤ 2 ^ 13 := by exact_mod_cast hB1.le
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have zh0 : 0 ≤ val zh := by rw [eh]; positivity
  have zh2 : val zh ≤ 2 := by
    rw [eh]
    have := mul_le_mul (mul_le_mul_of_nonneg_right hAr (by norm_num : (0 : ℝ) ≤ 2 ^ 13)) hq1 hq.le
      (by norm_num)
    exact this.trans (by norm_num)
  have dl : val z - val zh = B * 2 ^ e := by rw [ez, eh]; ring
  have dl0 : 0 ≤ (B : ℝ) * 2 ^ e := by positivity
  have dl1 : (B : ℝ) * 2 ^ e ≤ 1 / 2 ^ 39 := by
    have := mul_le_mul hBr hq1 hq.le (by norm_num)
    exact this.trans (by norm_num)
  -- `zh·R`
  have g1 : val zh * val R = ((A * n : ℤ) : ℝ) * 2 ^ (e + 5) := by
    rw [eh, vR]; push_cast
    rw [show e + 5 = (e - 8) + 13 by ring, zpow_add₀ (by norm_num), ← p2]; norm_num; ring
  have hAn : 0 ≤ (A : ℤ) * n ∧ (A : ℤ) * n ≤ 2 ^ 49 := by
    constructor
    · exact mul_nonneg (Int.natCast_nonneg _) hn0.1
    · have := mul_le_mul (show (A : ℤ) ≤ 2 ^ 40 by exact_mod_cast hA1.le) hn0.2 hn0.1 (by norm_num)
      exact this.trans (by norm_num)
  have b1 : |val zh * val R| ≤ 3 := by
    rw [abs_of_nonneg (mul_nonneg zh0 hR0.le)]
    have := mul_le_mul zh2 hR1 hR0.le (by norm_num); linarith only [this]
  obtain ⟨f1, v1⟩ := ex_mul fh fR (by
    rw [g1]; exact onGrid_of_int _ _ (by rw [abs_lt]; omega) (by omega)) (b1.trans (by norm_num))
  -- `z - zh`, times `R`
  obtain ⟨f2, v2'⟩ := sub_ok fz fh (by rw [dl, abs_of_nonneg dl0]; exact dl1.trans (by norm_num))
  have v2 : val (z - zh) = B * 2 ^ e := by
    rw [v2', dl]
    refine roundAt_of_onGrid ?_
    exact_mod_cast onGrid_of_int (B : ℤ) e (by rw [abs_lt]; omega) (by omega)
  have g3 : val (z - zh) * val R = ((B * n : ℤ) : ℝ) * 2 ^ (e - 8) := by
    rw [v2, vR, ← p2]; push_cast; ring
  have hBn : 0 ≤ (B : ℤ) * n ∧ (B : ℤ) * n ≤ 2 ^ 22 := by
    constructor
    · exact mul_nonneg (Int.natCast_nonneg _) hn0.1
    · have := mul_le_mul (show (B : ℤ) ≤ 2 ^ 13 by exact_mod_cast hB1.le) hn0.2 hn0.1 (by norm_num)
      exact this.trans (by norm_num)
  have b3 : |val (z - zh) * val R| ≤ 1 / 2 ^ 38 := by
    rw [v2, abs_of_nonneg (mul_nonneg dl0 hR0.le)]
    have := mul_le_mul dl1 hR1 hR0.le (by norm_num); linarith only [this]
  obtain ⟨f3, v3⟩ := ex_mul f2 fR (by
    rw [g3]; exact onGrid_of_int _ _ (by rw [abs_lt]; omega) (by omega)) (b3.trans (by norm_num))
  -- `zh·R - 1`
  have hsum : val zh * val R + -1 + val (z - zh) * val R = val z * val R - 1 := by
    rw [v2, ← dl]; ring
  have b4 : |val zh * val R + -1| ≤ 1 := by
    have e : val zh * val R + -1 = (val z * val R - 1) - val (z - zh) * val R := by
      rw [← hsum]; ring
    rw [e]
    have := abs_sub (val z * val R - 1) (val (z - zh) * val R)
    linarith only [this, hv, b3]
  have g4 : OnGrid (val zh * val R + -1) := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = -(e + 5) := ⟨(-(e + 5)).toNat, by omega⟩
    have hm1 : m ≤ 48 := by omega
    have e1 : val zh * val R + -1 = ((A * n - 2 ^ m : ℤ) : ℝ) * 2 ^ (e + 5) := by
      rw [g1]; push_cast
      rw [sub_mul, ← zpow_natCast (2 : ℝ) m, ← zpow_add₀ (by norm_num),
        show (m : ℤ) + (e + 5) = 0 by omega, zpow_zero]; ring
    rw [e1]
    have hp : (2 : ℤ) ^ m ≤ 2 ^ 48 := pow_le_pow_right₀ (by norm_num) hm1
    have hp0 : (0 : ℤ) < 2 ^ m := by positivity
    exact onGrid_of_int _ _ (by rw [abs_lt]; omega) (by omega)
  obtain ⟨f4, v4⟩ := ex_add f1 fm1 (by rw [v1, vm1]; exact g4)
    (by rw [v1, vm1]; exact b4.trans (by norm_num))
  rw [v1, vm1] at v4
  obtain ⟨f5, v5⟩ := ex_add f4 f3 (by rw [v4, v3, hsum]; exact hg)
    (by rw [v4, v3, hsum]; exact hv.trans (by norm_num))
  exact ⟨f5, by rw [v5, v4, v3, hsum]⟩

set_option maxHeartbeats 1000000 in
/-- **The front without FMA.** -/
theorem lfRedN_spec {P : LFWords} {L : ℝ} {Llo Lhi ch cl c0h c0l : ℚ}
    (hI : LFInst P L Llo Lhi ch cl c0h c0l) {X : Binary64} (hx : Fin64 X)
    (hn : 2 ^ (-1022 : ℤ) ≤ val X) :
    ∃ (k : ℤ) (r : ℝ), LFRedV P L X k r (lfVN P X) (lfSN P X) (lfLoN P X) := by
  obtain ⟨hL1, hL2, ⟨nCH, hnCH⟩, hch0, hch1, hcl, -⟩ := lfBase_spec hI.base hI.hL
  have hL0 : 0 < L := by linarith only [hL1]
  have hd := hI.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨d1, d2⟩, -⟩, -⟩ := hd
  obtain ⟨fCH, vCH⟩ := of_decodes d1
  obtain ⟨fCL, vCL⟩ := of_decodes d2
  obtain ⟨k, r', h⟩ := lfRed_spec hI hx hn
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l64_red hx hn
  obtain ⟨hRl, hLhl, hLll, hT⟩ := l2TabP_spec hI.tab
  obtain ⟨r, lh, ll, fR, vR, fLh, vLh, fLl, vLl, hE⟩ := hT j hj
  obtain ⟨-, -, hr0, hr1, ⟨nl, hnl⟩, hlh, hll, hlog, -, hcase⟩ := lfEntry_spec hE hI.hL
  obtain ⟨nr, hnr⟩ := entry_r8 hE
  have hTab : ∀ T : List (BitVec 64), T.length = 128 →
      l64Tab T (lfI X) = ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l64Tab lfI; rw [hTl, hjj]
  have hr : r' = r := by rw [← h.vR, hTab _ hRl, vR]
  subst hr
  have hKn : (lfK X).toNat = q := hkk
  have hqk : (q : ℤ) = k + 1024 := by rw [← hKn]; exact h.hk
  -- `v`
  have hzwlo : 1022 * 2 ^ 52 ≤ zw := by unfold wOff at hz1; omega
  have hzwhi : zw < 1024 * 2 ^ 52 := by unfold wOff at hz2; omega
  obtain ⟨fZ, vZ⟩ := f64_word (a := zw) (by omega) (by omega)
  have eZ : lfZ X = ExecFloat.Binary.ofNatBits zw := by unfold lfZ lfK; rw [hzw]
  have eZh : lfZh X = ExecFloat.Binary.ofNatBits (zw / 2 ^ 13 * 2 ^ 13) := by
    unfold lfZh; rw [mask13]; unfold lfK; rw [hzw]
  obtain ⟨fZh, vZh⟩ := f64_word (a := zw / 2 ^ 13 * 2 ^ 13) (by omega) (by omega)
  have hXz : val X * 2 ^ (-k) = wordAbs zw := by
    rw [← hzx, mul_assoc, ← zpow_add₀ (by norm_num), show (q : ℤ) - 1024 + -k = 0 by omega, zpow_zero,
      mul_one]
  have evv : wordAbs zw * (r : ℝ) - 1 = val (lfV P X) := by
    have := h.hX; rw [hXz] at this; linarith only [this]
  have hv : Fin64 (lfVN P X) ∧ val (lfVN P X) = val (lfV P X) := by
    unfold lfVN
    rw [hTab _ hRl, eZ, eZh, ← evv]
    have := v_exact (zw := zw) (zh := ExecFloat.Binary.ofNatBits (zw / 2 ^ 13 * 2 ^ 13))
      (z := ExecFloat.Binary.ofNatBits zw) (R := ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat)
      (n := nr) hzwlo hzwhi fZ vZ fZh vZh fR (by rw [vR, hnr]) (by rw [vR]; exact hr0)
      (by rw [vR]; exact hr1) (by rw [vZ, vR, evv]; exact h.hv)
      (by rw [vZ, vR, evv]; exact onGrid_val h.fv)
    rwa [vZ, vR] at this
  -- `s`
  obtain ⟨fkd, vkd⟩ := cvt_small (a := lfK X) (by omega)
  rw [hKn] at vkd
  have hqr : (q : ℝ) = k + 1024 := by exact_mod_cast hqk
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hqb : (q : ℝ) ≤ 2048 := by exact_mod_cast hq3
  have hn1 : 0 ≤ nCH ∧ nCH ≤ 2 ^ 42 := by
    rw [hnCH] at hch0 hch1
    norm_num at hch0 hch1
    refine ⟨by exact_mod_cast hch0, ?_⟩
    have : (nCH : ℝ) ≤ 2 ^ 42 := by linarith only [hch1]
    exact_mod_cast this
  have bs : |(q : ℝ) * ch| ≤ 2048 := by
    rw [abs_of_nonneg (mul_nonneg hq0 hch0)]
    have := mul_le_mul hqb hch1 hch0 (by norm_num); linarith only [this]
  obtain ⟨f1, v1⟩ := ex_mul fkd fCH (by
    rw [vkd, vCH, hnCH, show (q : ℝ) * (nCH * 2 ^ (-42 : ℤ)) = ((q * nCH : ℤ) : ℝ) * 2 ^ (-42 : ℤ) by
      push_cast; ring]
    refine onGrid_of_int_le _ _ ?_ (by norm_num)
    rw [abs_of_nonneg (mul_nonneg (Int.natCast_nonneg _) hn1.1)]
    have := mul_le_mul (show (q : ℤ) ≤ 2048 by exact_mod_cast hq3) hn1.2 hn1.1 (by norm_num)
    exact this.trans (by norm_num)) (by rw [vkd, vCH]; exact bs.trans (by norm_num))
  rw [vkd, vCH] at v1
  -- the exact value of the program with FMA
  have eS : val (lfS P X) = q * ch + lh := by
    have fs := h.fs
    have e : lfS P X = ExecFloat.Binary.fma (cvt64F (lfK X)) (d64 P.wCH)
      (ExecFloat.Binary.ofNatBits (P.Lh.getD j 0).toNat) := by unfold lfS; rw [hTab _ hLhl]
    obtain ⟨n, hn⟩ := h.hsg
    have hsx : (q : ℝ) * ch + lh = ((q * nCH + nl : ℤ) : ℝ) * 2 ^ (-42 : ℤ) := by
      rw [hnCH, hnl]; push_cast; ring
    have hlh1 : |(lh : ℝ) + 1024 * ch| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hL1 (abs_nonneg ((lh : ℝ) + 1024 * ch))
      linarith only [this, hlh]
    have hb : |(q : ℝ) * ch + lh| ≤ 1025 := by
      rw [show (q : ℝ) * ch + lh = k * ch + (lh + 1024 * ch) by rw [hqr]; ring]
      have h1 := abs_add_le ((k : ℝ) * ch) (lh + 1024 * ch)
      rw [abs_mul, abs_of_nonneg hch0] at h1
      have h2 : |(k : ℝ)| ≤ 1024 := by rw [abs_le]; constructor <;> linarith only [hqr, hq0, hqb]
      have h3 := mul_le_mul h2 hch1 hch0 (by norm_num)
      linarith only [h1, h3, hlh1]
    rw [e] at fs ⊢
    rw [fma_exact fs ?_, vkd, vCH, vLh]
    rw [vkd, vCH, vLh, hsx]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    rw [hsx, abs_mul, abs_of_pos (two_zpow_pos (-42)), show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num]
      at hb
    have h3 : |((q * nCH + nl : ℤ) : ℝ)| < 2 ^ 53 := by linarith only [hb]
    rw [← Int.cast_abs] at h3; exact_mod_cast h3
  have hs : Fin64 (lfSN P X) ∧ val (lfSN P X) = val (lfS P X) := by
    unfold lfSN
    rw [hTab _ hLhl]
    obtain ⟨f, v⟩ := ex_add f1 fLh (by rw [v1, vLh, ← eS]; exact onGrid_val h.fs)
      (by rw [v1, vLh, ← eS]; exact h.hsb.trans (by norm_num))
    exact ⟨f, by rw [v, v1, vLh, eS]⟩
  -- `lo`
  have bl : |(q : ℝ) * cl| ≤ 1 / 2 ^ 31 := by
    rw [abs_mul, abs_of_nonneg hq0]
    have := mul_le_mul hqb hcl (abs_nonneg _) (by norm_num); linarith only [this]
  have hlx : (q : ℝ) * cl + ll = k * cl + (ll + 1024 * cl) := by rw [hqr]; ring
  obtain ⟨f2, v2⟩ := mul_ok fkd fCL (by rw [vkd, vCL]; exact bl.trans (by norm_num))
  rw [vkd, vCL] at v2
  have r2 := rn_err ((q : ℝ) * cl)
  rw [← v2] at r2
  have bll : |(ll : ℝ)| ≤ 1 := by
    have h1 := abs_sub ((ll : ℝ) + 1024 * cl) (1024 * cl)
    rw [add_sub_cancel_right, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1024)] at h1
    linarith only [h1, hll, hcl]
  have b2 : |val (cvt64F (lfK X) * d64 P.wCL)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (cvt64F (lfK X) * d64 P.wCL)) (q * cl)
    linarith only [this, r2, bl]
  obtain ⟨f3, v3⟩ := add_ok f2 fLl (by
    rw [vLl]; have := abs_add_le (val (cvt64F (lfK X) * d64 P.wCL)) ll; linarith only [this, b2, bll])
  rw [vLl] at v3
  have eN : lfLoN P X = cvt64F (lfK X) * d64 P.wCL + ExecFloat.Binary.ofNatBits (P.Ll.getD j 0).toNat := by
    unfold lfLoN; rw [hTab _ hLll]
  rw [← eN] at f3 v3
  have r3 := rn_err (val (cvt64F (lfK X) * d64 P.wCL) + ll)
  rw [← v3] at r3
  have eLo : |val (lfLo P X) - (q * cl + ll)| ≤ |(q : ℝ) * cl + ll| / 2 ^ 53 + 1 / 2 ^ 200 := by
    have flo := h.flo
    have e : lfLo P X = ExecFloat.Binary.fma (cvt64F (lfK X)) (d64 P.wCL)
      (ExecFloat.Binary.ofNatBits (P.Ll.getD j 0).toNat) := by unfold lfLo; rw [hTab _ hLll]
    rw [e] at flo ⊢
    rw [fma_val flo, vkd, vCL, vLl]; exact rn_err _
  have hlo2 : |(q : ℝ) * cl + ll| ≤ 1 / 2 ^ 31 := by
    rw [hlx]
    have h1 := abs_add_le ((k : ℝ) * cl) (ll + 1024 * cl)
    rw [abs_mul] at h1
    have h2 : |(k : ℝ)| ≤ 1024 := by rw [abs_le]; constructor <;> linarith only [hqr, hq0, hqb]
    have h3 := mul_le_mul h2 hcl (abs_nonneg _) (by norm_num)
    linarith only [h1, h3, hll]
  have hd : |val (lfLoN P X) - val (lfLo P X)| ≤ 301 / 100 / 2 ^ 84 := by
    have e : val (lfLoN P X) - val (lfLo P X) =
        (val (lfLoN P X) - (val (cvt64F (lfK X) * d64 P.wCL) + ll)) +
        (val (cvt64F (lfK X) * d64 P.wCL) - q * cl) + -(val (lfLo P X) - (q * cl + ll)) := by ring
    have h1 := abs_add_le ((val (lfLoN P X) - (val (cvt64F (lfK X) * d64 P.wCL) + ll)) +
        (val (cvt64F (lfK X) * d64 P.wCL) - q * cl)) (-(val (lfLo P X) - (q * cl + ll)))
    have h2 := abs_add_le (val (lfLoN P X) - (val (cvt64F (lfK X) * d64 P.wCL) + ll))
        (val (cvt64F (lfK X) * d64 P.wCL) - q * cl)
    have h3 := abs_add_le (val (cvt64F (lfK X) * d64 P.wCL) - q * cl) (q * cl + ll)
    rw [show val (cvt64F (lfK X) * d64 P.wCL) - q * cl + (q * cl + ll) =
      val (cvt64F (lfK X) * d64 P.wCL) + ll by ring] at h3
    rw [abs_neg] at h1
    rw [e]
    linarith only [h1, h2, h3, r2, r3, eLo, hlo2, bl]
  refine ⟨k, (r : ℝ), ⟨h.hk, h.hk1, h.fR, h.vR, h.hr0, h.hr1, hv.1, by rw [hv.2]; exact h.hv,
    by rw [hv.2]; exact h.v0, h.hz, by rw [hv.2]; exact h.hX, by rw [hv.2]; exact h.hlog, hs.1,
    by rw [hs.2]; exact h.hsg, by rw [hs.2]; exact h.hsb, f3, ?_⟩⟩
  rw [hs.2]
  rcases h.hs with ⟨s0, l0, hk0, -⟩ | ⟨s1, l1, e1⟩
  · refine .inl ⟨s0, ?_, hk0⟩
    -- `|log R|` is below `log 2`: `k = 0`, and the entry is that of `R = 1`
    have hk : k = 0 := by
      by_contra hc
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hc
      have h2 : |Real.log (r : ℝ)| ≤ 1 / 2 := by
        have e : Real.log (r : ℝ) = ((lh : ℝ) + 1024 * ch + (ll + 1024 * cl)) * L + Real.log (r : ℝ) -
            ((lh : ℝ) + 1024 * ch) * L - (ll + 1024 * cl) * L := by ring
        rw [e]
        have a1 := abs_sub (((lh : ℝ) + 1024 * ch + (ll + 1024 * cl)) * L + Real.log (r : ℝ) -
          ((lh : ℝ) + 1024 * ch) * L) ((ll + 1024 * cl) * L)
        have a2 := abs_sub (((lh : ℝ) + 1024 * ch + (ll + 1024 * cl)) * L + Real.log (r : ℝ))
          (((lh : ℝ) + 1024 * ch) * L)
        rw [abs_mul _ L, abs_of_pos hL0] at a1 a2
        have a3 := mul_le_mul hll hL2 hL0.le (by norm_num)
        linarith only [a1, a2, a3, hlog, hlh]
      have h3 : |(k : ℝ) * Real.log 2| = |Real.log (r : ℝ)| := by
        rw [show (k : ℝ) * Real.log 2 = Real.log (r : ℝ) by linarith only [hk0]]
      have l2 := Real.log_two_gt_d9
      rw [abs_mul, abs_of_pos (by linarith only [l2] : 0 < Real.log 2)] at h3
      have := mul_le_mul h1 l2.le (by norm_num) (abs_nonneg _)
      linarith only [this, h2, h3]
    have hq1 : (q : ℝ) = 1024 := by rw [hqr, hk]; norm_num
    have hl0 : (ll : ℝ) + 1024 * cl = 0 := by
      rcases hcase with ⟨-, -, hl0⟩ | h77
      · exact hl0
      · exfalso
        rw [eS, hq1, add_comm, mul_comm] at s0
        rw [mul_comm (1024 : ℝ), s0, abs_zero, zero_mul] at h77
        norm_num at h77
    have ex : val (cvt64F (lfK X) * d64 P.wCL) = 1024 * cl := by
      rw [v2, hq1]
      refine roundAt_of_onGrid ?_
      obtain ⟨m, e, hm, hmb, he⟩ := onGrid_val fCL
      rw [vCL] at hm
      refine ⟨m, e + 10, ?_, hmb, by omega⟩
      rw [hm, zpow_add₀ (by norm_num)]; norm_num; ring
    rw [v3, ex, add_comm, hl0]; exact roundAt_of_onGrid onGrid_zero
  · have hs2 : 32 / 10000 ≤ |val (lfS P X)| := by
      have := mul_le_mul_of_nonneg_left hL2 (abs_nonneg (val (lfS P X))); linarith only [this, s1]
    refine .inr ⟨s1, ?_, val (lfLo P X), by linarith only [hd, hs2], e1⟩
    have := abs_sub_abs_le_abs_sub (val (lfLoN P X)) (val (lfLo P X))
    linarith only [this, hd, l1, hs2]

end Mathri.Log
