/-
The error of the main accurate path of the binary64 `log2p1_cr` (`lpAccM_err`), for finite
`x ≥ -1 + 2^-53` with `|x| ≥ 2^-8`, split from `Mathri.Log2p1.F64.CR.AccMain` (its output and the
axiom) for compile time.

With `X + T = 1 + x` (`Mathri.Log1p.log1pT_spec`), log2's reduction of `X = 2^k·z` and the table's
`R`, `log2(1 + x) = k + λ + log2(1 + w)`, `w = (z + T/2^k)·R - 1`. The program's
`P·2^32 ± Tq - 2^128` is `w·2^128` up to the truncation of `Tq` (`lpTq_spec`, in
`Mathri.Log2p1.F64.CR.AccRed`): below one unit.
The table keeps `|z·R - 1| ≤ 2^-8 - 2^-16` (`lpTabOK`), so `|w| ≤ 2^-8` with room for `T`.
log2's polynomial (`Mathri.Log2.l64M_spec`) and `Λ` then put `S1 - S2` within `0.6·2^-119·|y|·2^256`
of `y·2^256`, `y = log2(1 + x)`, `|y| ≥ 2^-7.5`.
-/
module

public import Mathri.Log2p1.F64.CR.AccRed
public import Mathri.Log2p1.Spec
public import Mathri.Log2.F64.CR.AccSpec
public import Mathri.Log1p.F64.P0.Fn
import Mathri.Log1p.F64.P0.Red
import Mathri.Log2p1.F64.Consts
import Mathri.Log2p1.Real
import Mathri.Log2.Red
import Mathri.Log2.Table
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F64 Mathri.Log2 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- What the word program needs, and the value of `S1 - S2`. -/
def LpMOK (D : L64AccData) (wX wT : ℕ) (y : ℝ) : Prop :=
  (lpAW D wX wT).1 ≤ 2 ^ 120 ∧ wT / 2 ^ 52 % 2048 + 1155 < (l64AccRed wX).1 + 79 ∧
    (l64AccRed wX).1 < 2 ^ 13 ∧
    |((lpS D (l64AccRed wX).1 (l64AccRed wX).2.1 (lpAW D wX wT)).1 : ℝ) -
        (lpS D (l64AccRed wX).1 (l64AccRed wX).2.1 (lpAW D wX wT)).2 - y * 2 ^ 256| ≤
      6 / 10 * (|y| * 2 ^ 256 / 2 ^ 119) ∧ 1 / 2 ^ 8 ≤ |y| ∧ |y| ≤ 1076

/-- A normal `T` is at least `2^(E - 1023)`. -/
private theorem lpT_abs_ge {T : Binary64} (hT : Fin64 T)
    (hE0 : ¬ExecFloat.Binary.toNatBits T / 2 ^ 52 % 2048 = 0) :
    (2 : ℝ) ^ ((ExecFloat.Binary.toNatBits T / 2 ^ 52 % 2048 : ℕ) - 1023 : ℤ) ≤ |val T| := by
  have hw := toNatBits_lt64 T
  set w := ExecFloat.Binary.toNatBits T with hwd
  have hn : 2 ^ 52 ≤ w % 2 ^ 63 := by omega
  obtain ⟨-, -, -, h⟩ := sp64_abs hT hn
  rw [← hwd] at h; rw [h]
  unfold wordAbs
  have e1 : w % 2 ^ 63 / 2 ^ 52 = w / 2 ^ 52 % 2048 := by omega
  rw [e1]
  have : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + w % 2 ^ 63 % 2 ^ 52 : ℕ) : ℝ) := by
    have : 2 ^ 52 ≤ 2 ^ 52 + w % 2 ^ 63 % 2 ^ 52 := by omega
    exact_mod_cast this
  calc (2 : ℝ) ^ ((w / 2 ^ 52 % 2048 : ℕ) - 1023 : ℤ)
      = 2 ^ 52 * 2 ^ (((w / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)

private theorem logb_sub_eq {a b : ℝ} (ha : 0 < 1 + a) (hb : 0 < 1 + b) :
    Real.logb 2 (1 + a) - Real.logb 2 (1 + b) = Real.logb 2 (1 + (a - b) / (1 + b)) := by
  rw [← Real.logb_div ha.ne' hb.ne']
  congr 1; field_simp; ring

/-- The truncation of `w` moves `log2(1 + w)` by at most `1.47·2^-128`. -/
private theorem lp_trunc_logb {w wt : ℝ} (hw1 : |w| ≤ 1 / 256 - 1 / 2 ^ 16 + 1 / 2 ^ 50)
    (hwt1 : |wt| ≤ 1 / 256) (hwt : |wt - w| < 1 / 2 ^ 128) :
    |Real.logb 2 (1 + wt) - Real.logb 2 (1 + w)| ≤ 147 / 100 / 2 ^ 128 := by
  have hw0 : 0 < 1 + w := by have := (abs_le.1 hw1).1; linarith only [this]
  have hwt0 : 0 < 1 + wt := by have := (abs_le.1 hwt1).1; linarith only [this]
  rw [logb_sub_eq hwt0 hw0]
  have hu : |(wt - w) / (1 + w)| ≤ 1 / 2 ^ 128 * (256 / 254) := by
    rw [abs_div, abs_of_pos hw0, div_le_iff₀ hw0]
    have := (abs_le.1 hw1).1
    have h3 : 1 / 2 ^ 128 * (256 / 254) * (1 + w) ≥ 1 / 2 ^ 128 := by nlinarith only [this]
    linarith only [hwt, h3]
  refine (Mathri.Real.abs_logb2_one_add_le (hu.trans (by norm_num))).trans ?_
  have := mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 1449 / 1000)
  have e : (1449 / 1000 : ℝ) * (1 / 2 ^ 128 * (256 / 254)) ≤ 147 / 100 / 2 ^ 128 := by norm_num
  linarith only [this, e]

/-- The bounds on `|y|`, `y = log2(1 + x)`, for `|x| ≥ 2^-8`. -/
private theorem lp_y_bounds {x : Binary64} (hx : Fin64 x) (h1 : -1 + 1 / 2 ^ 53 ≤ val x)
    (h8 : 1 / 2 ^ 8 ≤ |val x|) (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    1 / 2 ^ 8 * (1 / (1 + 1 / 2 ^ 8)) * (1442 / 1000) ≤ |log2p1R (val x)| ∧
      |log2p1R (val x)| ≤ 1076 := by
  obtain ⟨-, -, -, -, -, -, -, -, k1, -⟩ := kConsts
  obtain ⟨fX, -, hsum, hX0, hTX⟩ := Mathri.Log1p.log1pT_spec hx h1 hn
  set X := (Mathri.Log1p.log1pT x).1
  set T := (Mathri.Log1p.log1pT x).2
  have hXp : 0 < val X := lt_of_lt_of_le (by norm_num) hX0
  set y := log2p1R (val x) with hyd
  have hx1 : -1 < val x := by linarith only [h1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]
  have hy8 : 1 / 2 ^ 8 * (1 / (1 + 1 / 2 ^ 8)) * (1442 / 1000) ≤ |y| := by
    rw [hyd, lp_eq, abs_mul, abs_of_pos (by linarith only [k1] : (0 : ℝ) < iL2)]
    have g := abs_log_one_add_ge hx1
    have m : 1 / 2 ^ 8 * (1 / (1 + 1 / 2 ^ 8)) ≤ |val x| / (1 + |val x|) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [h8]
    exact mul_le_mul (m.trans g) k1 (by norm_num) (abs_nonneg _)
  have hyB : |y| ≤ 1076 := by
    have h2 := abs_logb2_le64 (x := X) fX hXp
    have hu : |val T / val X| ≤ 1 / 2 ^ 52 := by
      rw [abs_div, abs_of_pos hXp, div_le_iff₀ hXp]; linarith only [hTX]
    have hu0 : 0 < 1 + val T / val X := by have := (abs_le.1 hu).1; linarith only [this]
    have e1 : 1 + val x = val X * (1 + val T / val X) := by
      rw [← hsum, mul_add, mul_div_cancel₀ _ hXp.ne', mul_one]
    have e : y = Real.logb 2 (val X) + Real.logb 2 (1 + val T / val X) := by
      rw [hyd, log2p1R, e1, Real.logb_mul hXp.ne' hu0.ne']
    have h3 : |Real.logb 2 (1 + val T / val X)| ≤ 1 := by
      refine (Mathri.Real.abs_logb2_one_add_le (hu.trans (by norm_num))).trans ?_
      have := abs_nonneg (val T / val X)
      linarith only [this, hu]
    rw [e]; have := abs_add_le (Real.logb 2 (val X)) (Real.logb 2 (1 + val T / val X))
    linarith only [this, h2, h3]
  exact ⟨hy8, hyB⟩

/-- The error of `S1 - S2`: the table, the polynomial and the truncation of `w`. -/
private theorem lp_err_comb {Lm lam Ms lwt lw y : ℝ} (hLamE : |Lm - (1 + lam) * 2 ^ 256| ≤ 64)
    (t4 : |Ms - 2 ^ 256 * lwt| ≤ 2 ^ 124) (hlt : |lwt - lw| ≤ 147 / 100 / 2 ^ 128)
    (hy8 : 1 / 2 ^ 8 * (1 / (1 + 1 / 2 ^ 8)) * (1442 / 1000) ≤ |y|) :
    |Lm - (1 + lam) * 2 ^ 256 + (Ms - 2 ^ 256 * lwt) + 2 ^ 256 * (lwt - lw)| ≤
      6 / 10 * (|y| * 2 ^ 256 / 2 ^ 119) := by
  have t1 := abs_add_le (Lm - (1 + lam) * 2 ^ 256 + (Ms - 2 ^ 256 * lwt))
    (2 ^ 256 * (lwt - lw))
  have t2 := abs_add_le (Lm - (1 + lam) * 2 ^ 256) (Ms - 2 ^ 256 * lwt)
  have t3 : |2 ^ 256 * (lwt - lw)| ≤ 2 ^ 256 * (147 / 100 / 2 ^ 128) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)]
    exact mul_le_mul_of_nonneg_left hlt (by positivity)
  have t5 : 6 / 10 * ((1 / 2 ^ 8 * (1 / (1 + 1 / 2 ^ 8)) * (1442 / 1000)) * 2 ^ 256 / 2 ^ 119) ≤
      6 / 10 * (|y| * 2 ^ 256 / 2 ^ 119) := by gcongr
  have t6 : (64 : ℝ) + 2 ^ 124 + 2 ^ 256 * (147 / 100 / 2 ^ 128) ≤
      6 / 10 * ((1 / 2 ^ 8 * (1 / (1 + 1 / 2 ^ 8)) * (1442 / 1000)) * 2 ^ 256 / 2 ^ 119) := by
    norm_num
  refine (t1.trans (add_le_add t2 le_rfl)).trans ?_
  exact ((add_le_add (add_le_add hLamE t4) t3).trans t6).trans t5

set_option maxHeartbeats 300000 in
/-- **The main accurate path's `S1 - S2`**: within `0.6·2^-119·|y|·2^256` of `y·2^256`. -/
theorem lpAccM_err {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hTab : lpTabOK D = true) {x : Binary64} (hx : Fin64 x)
    (h1 : -1 + 1 / 2 ^ 53 ≤ val x) (h8 : 1 / 2 ^ 8 ≤ |val x|)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    LpMOK D (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).1)
      (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).2) (log2p1R (val x)) := by
  obtain ⟨-, -, -, -, -, -, -, -, k1, k2⟩ := kConsts
  obtain ⟨fX, fT, hsum, hX0, hTX⟩ := Mathri.Log1p.log1pT_spec hx h1 hn
  set X := (Mathri.Log1p.log1pT x).1
  set T := (Mathri.Log1p.log1pT x).2
  have hXp : 0 < val X := lt_of_lt_of_le (by norm_num) hX0
  have hX1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X := le_trans (by norm_num) hX0
  obtain ⟨hix1, hix2, hval⟩ := l64_word fX hX1022
  set ix := ExecFloat.Binary.toNatBits X with hixd
  obtain ⟨q, j, zw, hq1, hq2, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l2_red_word ix hix2
  obtain ⟨bk, bj, bz⟩ := l2_bits ix hix2
  rw [hkk] at bk; rw [hjj] at bj; rw [hzw] at bz
  have hred := l64AccRed_eq hix1 hix2 (sc := 0)
  rw [← bk, ← bj, ← bz, Nat.zero_mul, Nat.add_zero, Nat.mul_zero, Nat.sub_zero] at hred
  have hZ := l64Z zw (by omega) (by omega)
  set Zn := (2 ^ 52 + zw % 2 ^ 52) * (if zw / 2 ^ 52 % 2 = 1 then 2 else 1) with hZnd
  -- the tables
  obtain ⟨-, -, -, -, hEnt, -, -⟩ := L64AccOK_spec hD
  obtain ⟨r', -, hRn, hLam1, hLam2⟩ := l64AccEntry_spec (hEnt j hj)
  obtain ⟨hR1, hTb⟩ := lpTabOK_spec hTab
  obtain ⟨hR0, hR45, hwb⟩ := hTb j hj
  set Rn := D.Rn.getD j 0 with hRnd
  set Lam := D.Lam.getD j 0 with hLamd
  set r : ℝ := (Rn : ℝ) / 2 ^ 43 with hrd
  have hr0 : 0 < r := by rw [hrd]; have : (0 : ℝ) < Rn := by exact_mod_cast hR0
                         positivity
  have hrr : (r' : ℝ) = r := by rw [hrd, hRn]; ring
  -- `z`
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff at hz1; omega
  set z := wordAbs zw with hzd
  have hzlo : (zLo j : ℝ) ≤ z := by
    unfold zLo; rw [← wordAbs_eq]
    rcases Nat.lt_or_ge (wOff + j * 2 ^ 45) zw with h | h
    · exact (wordAbs_lt (by unfold wOff; omega) h).le
    · rw [hzd, show zw = wOff + j * 2 ^ 45 by omega]
  have hzhi : z ≤ (zHi j : ℝ) := by
    unfold zHi; rw [← wordAbs_eq]; exact (wordAbs_lt hzwlo hz2).le
  have hwb' := hwb z hzlo hzhi
  have hz0 : 0 < z := wordAbs_pos zw
  obtain ⟨-, -, -, hT⟩ := l2TabP_spec hI.tab
  obtain ⟨r0, lh, ll, -, -, -, -, -, -, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, -⟩ := l2EntryG_spec hE
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz15 : z ≤ 3 / 2 := by have := hzhi.trans zh141; linarith only [this]
  -- `X = z·2^k`, `k = q - 1024`
  set k : ℤ := (q : ℤ) - 1024 with hkd
  have hXz : val X = z * 2 ^ k := by rw [← hval, ← hzx, hkd]
  have hq970 : 970 ≤ q := by
    by_contra hc; push Not at hc
    have h1 : z * 2 ^ k ≤ 3 / 2 * 2 ^ (-55 : ℤ) :=
      mul_le_mul hz15 (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by norm_num)
    rw [← hXz] at h1
    have : (3 / 2 : ℝ) * 2 ^ (-55 : ℤ) < 1 / 2 ^ 53 := by norm_num
    exact absurd (hX0.trans h1) (not_le.2 this)
  have hq2048 : q ≤ 2048 := by omega
  set K := q + 1024 with hKd
  have hK : 1994 ≤ K := by omega
  -- `Tq`
  obtain ⟨tq1, tq2⟩ := lpTq_spec fT hR45 hK
  set Tq := lpTq Rn K (ExecFloat.Binary.toNatBits T) with hTqd
  have hKk : (2133 : ℤ) - K = 85 - k := by rw [hKd, hkd]; push_cast; ring
  rw [hKk] at tq1 tq2
  -- the sign of `T`
  set sT := decide (ExecFloat.Binary.toNatBits T / 2 ^ 63 = 1) with hsTd
  have hσT : (if sT then -1 else 1) * |val T| = val T := by
    obtain ⟨s0, s1, -, -⟩ := val_word_sign T fT
    have hw := toNatBits_lt64 T
    rw [hsTd]
    by_cases h : ExecFloat.Binary.toNatBits T < 2 ^ 63
    · rw [decide_eq_false (by omega)]; simp only [Bool.false_eq_true, ite_false, one_mul]
      exact abs_of_nonneg (s0 h)
    · rw [decide_eq_true (by omega)]; simp only [ite_true, neg_one_mul]
      rw [abs_of_nonpos (s1 (by omega)), neg_neg]
  -- `w` and the truncated `wt`
  set w : ℝ := (z + val T * 2 ^ (-k)) * r - 1 with hwd
  set D0 : ℝ := (((Zn * Rn : ℕ) : ℝ) * 2 ^ 32 + (if sT then -1 else 1) * Tq - 2 ^ 128) with hD0
  have hZR : ((Zn * Rn : ℕ) : ℝ) * 2 ^ 32 = z * r * 2 ^ 128 := by
    rw [Nat.cast_mul, hZ, hrd]; ring
  have hTr : |val T| * Rn * 2 ^ (85 - k) = |val T| * 2 ^ (-k) * r * 2 ^ 128 := by
    rw [hrd, show (85 : ℤ) - k = -k + 85 by ring, zpow_add₀ (by norm_num)]
    rw [show (2 : ℝ) ^ (85 : ℤ) = 2 ^ 128 / 2 ^ 43 by norm_num]; ring
  rw [hTr] at tq1 tq2
  have hwt : |D0 / 2 ^ 128 - w| < 1 / 2 ^ 128 := by
    have e : D0 / 2 ^ 128 - w = (if sT then -1 else 1) * ((Tq : ℝ) - |val T| * 2 ^ (-k) * r * 2 ^ 128) / 2 ^ 128 := by
      rw [hD0, hwd, hZR]
      set aT := |val T|
      rw [← hσT]; ring
    rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
    have : |(if sT then -1 else 1 : ℝ)| = 1 := by split_ifs <;> simp
    rw [this, one_mul, div_lt_div_iff_of_pos_right (by positivity), abs_lt]
    constructor <;> linarith only [tq1, tq2]
  -- `|w| ≤ 2^-8 - 2^-16 + 2^-50`, `|wt| ≤ 2^-8`
  have hTk : |val T * 2 ^ (-k)| ≤ 3 / 2 / 2 ^ 52 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-k))]
    have e : val X * 2 ^ (-k) = z := by rw [hXz, mul_assoc, ← zpow_add₀ (by norm_num)]; simp
    calc |val T| * 2 ^ (-k) ≤ val X / 2 ^ 52 * 2 ^ (-k) :=
          mul_le_mul_of_nonneg_right hTX (by positivity)
      _ = z / 2 ^ 52 := by rw [← e]; ring
      _ ≤ 3 / 2 / 2 ^ 52 := by gcongr
  have hr2 : r ≤ 3 / 2 := by
    have := (abs_le.1 hwb').2
    nlinarith only [this, hz7, hr0]
  have hw1 : |w| ≤ 1 / 256 - 1 / 2 ^ 16 + 1 / 2 ^ 50 := by
    have e : w = (z * r - 1) + val T * 2 ^ (-k) * r := by rw [hwd]; ring
    rw [e]
    have := abs_add_le (z * r - 1) (val T * 2 ^ (-k) * r)
    have h2 : |val T * 2 ^ (-k) * r| ≤ 3 / 2 / 2 ^ 52 * (3 / 2) := by
      rw [abs_mul, abs_of_pos hr0]; exact mul_le_mul hTk hr2 hr0.le (by positivity)
    linarith only [this, h2, hwb']
  set wt := D0 / 2 ^ 128 with hwtd
  have hwt1 : |wt| ≤ 1 / 256 := by
    have := abs_sub_abs_le_abs_sub wt w; linarith only [this, hwt, hw1]
  obtain ⟨haw1, haw2⟩ := lpW_spec (Zn * Rn) Tq sT
  rw [← hD0] at haw1 haw2
  have hAW : lpAW D ix (ExecFloat.Binary.toNatBits T) = lpW64 (Zn * Rn) Tq sT := by
    unfold lpAW; rw [hred]
  have ha : ((lpW64 (Zn * Rn) Tq sT).1 : ℝ) = |wt| * 2 ^ 128 := by
    rw [haw1, hwtd, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]; field_simp
  have hneg : (lpW64 (Zn * Rn) Tq sT).2 = true ↔ wt < 0 := by
    rw [haw2, hwtd, div_neg_iff]; constructor
    · intro h; exact Or.inr ⟨h, by positivity⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h (not_lt.2 (by positivity))
      · exact h
  have hM := l64M_spec hD hwt1 ha _ hneg
  set aw := lpW64 (Zn * Rn) Tq sT with hawd
  set H := l64Hor aw.2 aw.1 D.C
  set Ms : ℝ := if aw.2 then -((2 * (aw.1 * H) : ℕ) : ℝ) else ((2 * (aw.1 * H) : ℕ) : ℝ) with hMsd
  -- `y = k + λ + log2(1 + w)`
  set lam := -Real.log r / Real.log 2 with hlamd
  set y := log2p1R (val x) with hyd
  have hzT : 0 < z + val T * 2 ^ (-k) := by
    have := (abs_le.1 hTk).1; linarith only [this, hz7]
  have hyk : y = k + lam + Real.logb 2 (1 + w) := by
    have h1x : 1 + val x = (z + val T * 2 ^ (-k)) * 2 ^ k := by
      rw [← hsum, hXz, add_mul, mul_assoc, ← zpow_add₀ (by norm_num)]; simp
    rw [hyd, log2p1R, h1x]
    exact l2_decomp hzT hr0 rfl (by rw [hwd])
  -- the error of the truncation in `log2`
  have hlt := lp_trunc_logb hw1 hwt1 hwt
  -- the table's error
  have hLamE : |(Lam : ℝ) - (1 + lam) * 2 ^ 256| ≤ 64 := by
    by_cases hjo : j = iOne
    · have hr1 : r = 1 := by rw [hrd, hRnd, hjo, hR1]; norm_num
      rw [hLam1 hjo, hlamd, hr1, Real.log_one]; norm_num
    · have := hLam2 hjo
      rw [hrr] at this
      have e2 : (Lam : ℝ) - (1 + lam) * 2 ^ 256 = 2 ^ 256 * ((Lam : ℝ) / 2 ^ 256 - 1 - lam) := by
        field_simp; ring
      rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)]
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      linarith only [this]
  -- `S1 - S2`
  have hS : ((lpS D K j aw).1 : ℝ) - (lpS D K j aw).2 = (k - 1) * 2 ^ 256 + Lam + Ms := by
    have eH : l64Hor aw.2 aw.1 D.C = H := rfl
    unfold lpS; dsimp only
    rw [eH, ← hLamd, hMsd, hKd, hkd]
    cases aw.2 <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> push_cast <;> ring
  -- `|y|` bounds
  have hx1 : -1 < val x := by linarith only [h1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]
  obtain ⟨hy8, hyB⟩ := lp_y_bounds hx h1 h8 hn
  -- the exponent of `T`
  have hET : ExecFloat.Binary.toNatBits T / 2 ^ 52 % 2048 + 1155 < K + 79 := by
    rw [hKd]
    by_cases hE0 : ExecFloat.Binary.toNatBits T / 2 ^ 52 % 2048 = 0
    · omega
    have hlo := lpT_abs_ge fT hE0
    have hhi : |val T| ≤ 3 / 2 * 2 ^ ((q : ℤ) - 1076) := by
      have e : (3 / 2 : ℝ) * 2 ^ ((q : ℤ) - 1076) = 3 / 2 * 2 ^ k / 2 ^ 52 := by
        rw [hkd, show (q : ℤ) - 1076 = ((q : ℤ) - 1024) + (-52) by ring, zpow_add₀ (by norm_num)]
        norm_num; ring
      rw [e]
      refine hTX.trans ?_
      rw [hXz]; gcongr
    have h2 : (2 : ℝ) ^ ((ExecFloat.Binary.toNatBits T / 2 ^ 52 % 2048 : ℕ) - 1023 : ℤ) <
        2 ^ ((q : ℤ) - 1075) := by
      refine (hlo.trans hhi).trans_lt ?_
      rw [show (q : ℤ) - 1075 = ((q : ℤ) - 1076) + 1 by ring, zpow_add₀ (by norm_num)]
      have : (0 : ℝ) < 2 ^ ((q : ℤ) - 1076) := by positivity
      norm_num; linarith only [this]
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
    omega
  refine ⟨?_, by rw [hred]; exact hET, by rw [hred]; omega, ?_, by linarith only [hy8], hyB⟩
  · rw [hAW]
    have : (aw.1 : ℝ) ≤ 2 ^ 120 := by
      rw [ha]; have := mul_le_mul_of_nonneg_right hwt1 (by positivity : (0 : ℝ) ≤ 2 ^ 128)
      linarith only [this]
    exact_mod_cast this
  · rw [hred]; dsimp only; rw [hAW, hS, hyk]
    have e : (k - 1) * 2 ^ 256 + Lam + Ms - (k + lam + Real.logb 2 (1 + w)) * 2 ^ 256 =
        ((Lam : ℝ) - (1 + lam) * 2 ^ 256) + (Ms - 2 ^ 256 * Real.logb 2 (1 + wt)) +
          2 ^ 256 * (Real.logb 2 (1 + wt) - Real.logb 2 (1 + w)) := by ring
    rw [e, ← hyk]
    have t4 : |Ms - 2 ^ 256 * Real.logb 2 (1 + wt)| ≤ 2 ^ 124 := by
      have := mul_le_mul_of_nonneg_right hwt1 (by positivity : (0 : ℝ) ≤ 2 ^ 132)
      linarith only [hM, this]
    exact lp_err_comb hLamE t4 hlt hy8

end Mathri.Log2p1
