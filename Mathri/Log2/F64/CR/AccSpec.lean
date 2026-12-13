/-
**The accurate path of the correctly rounded binary64 `log2` rounds right** (axiom
`Mathri.TMD.log2_tmd`): on a finite `x > 0`, `l64Acc D W` on the word `W` that `cr` passes it is the
word of `RN(log2 x)`, for data `D` that passes `L64AccOK` and fast-path data that passes `L64Inst`.

* `l64AccRed_eq`: the reduction reads `k + 2048`, the index `j` of the fast path and `Z = z·2^53`
  off `W`; with `P = Z·Rn[j] = z·R·2^96`, `l64W` gives `a = |z·R - 1|·2^128` and its sign.
* `l64AccKer_err`: `S1 - S2` is within `2^-120·|log2 x|·2^256` of `log2 x·2^256`. The table
  contributes at most `2^6` units (none at the interval of `1`), the polynomial `2^132·|w|`
  (`l64M_spec`); against `|log2 x| ≥ 0.46` for `k ≠ 0`, `≥ 2^-9` away from the interval of `1`,
  and `≥ 1.39·|w|` in it.
* `l64Out_spec`: the output is `RN(v)` for a `v` within `2^-119·|log2 x|` of `log2 x` (`+0` at
  `x = 1`, where `S1 = S2`); the axiom makes it `RN(log2 x)`.
-/
module

public import Mathri.Log2.F64.CR.AccKernel
import Mathri.Log2.F64.CR.TMD
public import Mathri.Log2.F64.Spec
public import Mathri.Sin.F64.CR.AccRound
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The word that `cr` passes its accurate path: that of `x'`, with the sign bit set when `x` was
scaled. -/
def l64AccW (x : Binary64) : ℕ :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2).toNat

/-! ## The reduction -/

/-- `|w|·2^128` and the sign of `w` from `P = (1 + w)·2^96`. -/
theorem l64W_spec (P : ℕ) :
    ((l64W P).1 : ℝ) = |(P : ℝ) / 2 ^ 96 - 1| * 2 ^ 128 ∧
      ((l64W P).2 = true ↔ (P : ℝ) / 2 ^ 96 - 1 < 0) := by
  unfold l64W
  split_ifs with h
  · have h' : (P : ℝ) < 2 ^ 96 := by exact_mod_cast h
    have hn : (P : ℝ) / 2 ^ 96 - 1 < 0 := by
      rw [sub_neg, div_lt_one (by positivity)]; exact h'
    refine ⟨?_, by simp only [true_iff]; exact hn⟩
    rw [Nat.cast_mul, Nat.cast_sub h.le, abs_of_neg hn]; push_cast; ring
  · have h' : (2 : ℝ) ^ 96 ≤ P := by exact_mod_cast not_lt.1 h
    have hn : 0 ≤ (P : ℝ) / 2 ^ 96 - 1 := by
      rw [sub_nonneg, le_div_iff₀ (by positivity), one_mul]; exact h'
    refine ⟨?_, by simp only [false_iff, not_lt]; exact hn⟩
    rw [Nat.cast_mul, Nat.cast_sub (not_lt.1 h), abs_of_nonneg hn]; push_cast; ring

/-- `Z = z·2^53` from the word `zw` of `z ∈ [0.7, 1.41)`. -/
theorem l64Z (zw : ℕ) (h1 : wOff ≤ zw) (h2 : zw < wOff + 2 ^ 52) :
    (((2 ^ 52 + zw % 2 ^ 52) * (if zw / 2 ^ 52 % 2 = 1 then 2 else 1) : ℕ) : ℝ) =
      wordAbs zw * 2 ^ 53 := by
  unfold wOff at h1 h2
  unfold wordAbs
  rcases Nat.lt_or_ge zw (1023 * 2 ^ 52) with h | h
  · have e : zw / 2 ^ 52 = 1022 := by omega
    rw [e]; norm_num; ring
  · have e : zw / 2 ^ 52 = 1023 := by omega
    rw [e]; norm_num; ring

/-- **The reduction of the accurate path**, on the word `ix + sc·2^63` of a normal `x'`. -/
theorem l64AccRed_eq {ix sc : ℕ} (h1 : 2 ^ 52 ≤ ix) (h2 : ix < 2047 * 2 ^ 52) :
    l64AccRed (ix + sc * 2 ^ 63) =
      ((ix + 7201068154180949) / 2 ^ 52 + 1024 - 52 * sc, (ix + 7201068154180949) % 2 ^ 52 / 2 ^ 45,
        (2 ^ 52 + ((ix + 7201068154180949) % 2 ^ 52 + wOff) % 2 ^ 52) *
          (if ((ix + 7201068154180949) % 2 ^ 52 + wOff) / 2 ^ 52 % 2 = 1 then 2 else 1)) := by
  have e1 : (ix + sc * 2 ^ 63) % 2 ^ 63 = ix := by omega
  have e2 : (ix + sc * 2 ^ 63) / 2 ^ 63 = sc := by omega
  have e3 : ix + 2 ^ 62 - (ix + 7201068154180949) / 2 ^ 52 * 2 ^ 52 =
      (ix + 7201068154180949) % 2 ^ 52 + wOff := by unfold wOff; omega
  have e4 : (ix + 7201068154180949) / 2 ^ 45 % 128 = (ix + 7201068154180949) % 2 ^ 52 / 2 ^ 45 := by
    omega
  simp only [l64AccRed, e1, e2, e3, e4]

/-- The word `l64AccW x`, and `log2 x` against `log2 x'`. -/
theorem l64AccW_eq {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    ∃ sc : ℕ, sc ≤ 1 ∧ l64AccW x = ExecFloat.Binary.toNatBits (l64Pre x).1 + sc * 2 ^ 63 ∧
      Real.logb 2 (val x) = Real.logb 2 (val (l64Pre x).1) - 52 * sc := by
  have hw63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign x hx).2.1 (by omega); linarith
  obtain ⟨f1, hlo, -, hcase⟩ := l64Pre_spec hx hpos hw63
  obtain ⟨-, hix, -⟩ := l64_word f1 hlo
  have hlt : ExecFloat.Binary.toNatBits (l64Pre x).1 < 2 ^ 64 := by omega
  rcases hcase with ⟨-, vx, hf⟩ | ⟨-, vx, hf⟩
  · refine ⟨0, by norm_num, ?_, by rw [vx]; simp⟩
    unfold l64AccW
    rw [hf, BitVec.or_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; simp
  · refine ⟨1, le_rfl, ?_, ?_⟩
    · unfold l64AccW
      rw [hf, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, Nat.lor_comm]
      have := Nat.two_pow_add_eq_or_of_lt (show ExecFloat.Binary.toNatBits (l64Pre x).1 < 2 ^ 63 by omega) 1
      rw [Nat.mul_one] at this
      rw [← this]; omega
    · rw [vx, mul_comm, show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num,
        Mathri.Real.logb2_mul_zpow hpos]
      push_cast; ring

/-- `S1 - S2` from the outputs of the reduction. -/
private theorem l64AccKer_val (D : L64AccData) {Wd K j Zn : ℕ} (h : l64AccRed Wd = (K, j, Zn)) :
    ((l64AccKer D Wd).1 : ℝ) - (l64AccKer D Wd).2 =
      ((K : ℝ) - 2049) * 2 ^ 256 + D.Lam.getD j 0 +
        (if (l64W (Zn * D.Rn.getD j 0)).2 then
          -((2 * ((l64W (Zn * D.Rn.getD j 0)).1 *
            l64Hor (l64W (Zn * D.Rn.getD j 0)).2 (l64W (Zn * D.Rn.getD j 0)).1 D.C) : ℕ) : ℝ)
        else ((2 * ((l64W (Zn * D.Rn.getD j 0)).1 *
            l64Hor (l64W (Zn * D.Rn.getD j 0)).2 (l64W (Zn * D.Rn.getD j 0)).1 D.C) : ℕ) : ℝ)) := by
  unfold l64AccKer
  rw [h]
  dsimp only
  cases (l64W (Zn * D.Rn.getD j 0)).2 <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    push_cast <;> ring

/-! ## The error -/

set_option maxHeartbeats 1000000 in
/-- **The kernel of the accurate path**: `|w|·2^128 ≤ 2^120`, and `S1 - S2` within
`2^-120·|log2 x|·2^256` of `log2 x·2^256`. -/
theorem l64AccKer_err {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    (l64W ((l64AccRed (l64AccW x)).2.2 * D.Rn.getD (l64AccRed (l64AccW x)).2.1 0)).1 ≤ 2 ^ 120 ∧
    |((l64AccKer D (l64AccW x)).1 : ℝ) - (l64AccKer D (l64AccW x)).2 -
        Real.logb 2 (val x) * 2 ^ 256| ≤ |Real.logb 2 (val x)| * 2 ^ 256 / 2 ^ 120 := by
  obtain ⟨sc, hsc, hW, hy⟩ := l64AccW_eq hx hpos
  have hw63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign x hx).2.1 (by omega); linarith
  obtain ⟨f1, hlo, -, -⟩ := l64Pre_spec hx hpos hw63
  set x' := (l64Pre x).1 with hx'
  set ix := ExecFloat.Binary.toNatBits x' with hixd
  obtain ⟨hix1, hix2, hval⟩ := l64_word f1 hlo
  obtain ⟨q, j, zw, hq1, hq2, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l2_red_word ix hix2
  obtain ⟨bk, bj, bz⟩ := l2_bits ix hix2
  rw [hkk] at bk; rw [hjj] at bj; rw [hzw] at bz
  have hq0 : 2 ≤ q := by omega
  have hq3 : q ≤ 2048 := by omega
  -- the reduction
  have hred := l64AccRed_eq hix1 hix2 (sc := sc)
  rw [← bk, ← bj, ← bz] at hred
  have hZ := l64Z zw (by omega) (by omega)
  -- the tables
  obtain ⟨hRl, -, -, hT⟩ := l2TabP_spec hI.tab
  obtain ⟨r, lh, ll, -, vR, -, -, -, -, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, -, -, -, hlh, hll, hwb, hlam, hone, hother⟩ := l2EntryG_spec hE
  push_cast at hll hlam
  obtain ⟨-, hRnl, hLaml, -, hEnt, -, -⟩ := L64AccOK_spec hD
  obtain ⟨r', vR', hRn, hLam1, hLam2⟩ := l64AccEntry_spec (hEnt j hj)
  have hrr : (r' : ℝ) = r := by rw [← vR', ← vR]
  rw [hrr] at hRn hLam2
  set Rn := D.Rn.getD j 0 with hRnd
  set Lam := D.Lam.getD j 0 with hLamd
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
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hwb' := hwb z hzlo hzhi
  -- `P = z·R·2^96`
  set Zn := (2 ^ 52 + zw % 2 ^ 52) * (if zw / 2 ^ 52 % 2 = 1 then 2 else 1) with hZnd
  have hP : ((Zn * Rn : ℕ) : ℝ) / 2 ^ 96 = z * r := by
    rw [Nat.cast_mul, hZ, hRn]; ring
  obtain ⟨ha, hneg⟩ := l64W_spec (Zn * Rn)
  rw [hP] at ha hneg
  set w := z * r - 1 with hwd
  set aw := l64W (Zn * Rn)
  refine ⟨?_, ?_⟩
  · have hred' : l64AccRed (l64AccW x) = (q + 1024 - 52 * sc, j, Zn) := by rw [hW]; exact hred
    rw [hred']
    show aw.1 ≤ 2 ^ 120
    have : (aw.1 : ℝ) ≤ 2 ^ 120 := by
      rw [ha]
      have := mul_le_mul_of_nonneg_right hwb' (by positivity : (0 : ℝ) ≤ 2 ^ 128)
      linarith only [this]
    exact_mod_cast this
  have hM := l64M_spec hD hwb' ha aw.2 hneg
  rw [show 1 + w = z * r by rw [hwd]; ring] at hM
  set H := l64Hor aw.2 aw.1 D.C
  set Ms : ℝ := if aw.2 then -((2 * (aw.1 * H) : ℕ) : ℝ) else ((2 * (aw.1 * H) : ℕ) : ℝ) with hMsd
  -- `S1 - S2`
  have hS : ((l64AccKer D (l64AccW x)).1 : ℝ) - (l64AccKer D (l64AccW x)).2 =
      ((q : ℝ) - 1025 - 52 * sc) * 2 ^ 256 + Lam + Ms := by
    have hK : ((q + 1024 - 52 * sc : ℕ) : ℝ) = ((q : ℝ) + 1024 - 52 * sc) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hW, l64AccKer_val D hred, hK]; ring
  rw [hS]
  -- `log2 x = k + λ + log2 (z·R)`
  have hdec := l2_decomp hz0 hr0' (by rw [hzx, hval]) (w := w) rfl
  rw [show 1 + w = z * r by rw [hwd]; ring] at hdec
  set lam := -Real.log r / Real.log 2 with hlamd
  set ell := Real.logb 2 (z * r) with hell
  set k : ℝ := (q : ℝ) - 1024 - 52 * sc with hkd
  have hyk : Real.logb 2 (val x) = k + lam + ell := by
    rw [hy, hdec, hkd]; push_cast; ring
  rw [hyk]
  have e : ((q : ℝ) - 1025 - 52 * sc) * 2 ^ 256 + Lam + Ms - (k + lam + ell) * 2 ^ 256 =
      (Lam - (1 + lam) * 2 ^ 256) + (Ms - 2 ^ 256 * ell) := by rw [hkd]; ring
  rw [e]
  have hW0 := abs_nonneg w
  have hy0 := abs_nonneg (k + lam + ell)
  -- the table's error
  have hLamE : |(Lam : ℝ) - (1 + lam) * 2 ^ 256| ≤ 64 ∧ (j = iOne → (Lam : ℝ) - (1 + lam) * 2 ^ 256 = 0) := by
    constructor
    · by_cases hjo : j = iOne
      · obtain ⟨hr1, -, -⟩ := hone hjo
        rw [hLam1 hjo, hlamd, show (r : ℝ) = 1 by rw [hr1]; norm_num, Real.log_one]; norm_num
      · have := hLam2 hjo
        have e2 : (Lam : ℝ) - (1 + lam) * 2 ^ 256 = 2 ^ 256 * ((Lam : ℝ) / 2 ^ 256 - 1 - lam) := by
          field_simp; ring
        rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)]
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 ^ 256)
        linarith only [this]
    · intro hjo
      obtain ⟨hr1, -, -⟩ := hone hjo
      rw [hLam1 hjo, hlamd, show (r : ℝ) = 1 by rw [hr1]; norm_num, Real.log_one]; norm_num
  have hsum := abs_add_le ((Lam : ℝ) - (1 + lam) * 2 ^ 256) (Ms - 2 ^ 256 * ell)
  -- `|λ| ≤ 0.53`, `|log2 (z·R)| ≤ 1.449·|w|`
  have hlam' : |lam| ≤ 53 / 100 := by
    have e3 : lam = (lh + ll) - (lh + ll - lam) := by ring
    rw [e3]; have := abs_sub ((lh : ℝ) + ll) (lh + ll - lam); have := abs_add_le (lh : ℝ) ll
    linarith
  have hell' : |ell| ≤ 1449 / 1000 * |w| := by
    have := Mathri.Real.abs_logb2_one_add_le hwb'
    rwa [show 1 + (z * r - 1) = z * r by ring] at this
  have hfin : (1 / 256 : ℝ) * 2 ^ 132 = 2 ^ 124 := by norm_num
  have hMw : |Ms - 2 ^ 256 * ell| ≤ 2 ^ 124 := by
    have := mul_le_mul_of_nonneg_right hwb' (by positivity : (0 : ℝ) ≤ 2 ^ 132)
    linarith only [hM, this, hfin]
  by_cases hk0 : k = 0
  · -- `y = log2 z`
    have hyz : k + lam + ell = Real.logb 2 z := by
      rw [hk0, zero_add, hlamd, hell, Real.logb_mul hz0.ne' hr0'.ne', Mathri.Real.logb2_eq r]; ring
    rw [hyz] at hy0 ⊢
    by_cases hjo : j = iOne
    · obtain ⟨hr1, -, -⟩ := hone hjo
      have hR1 : (r : ℝ) = 1 := by rw [hr1]; norm_num
      have hwz : w = z - 1 := by rw [hwd, hR1, mul_one]
      rw [hwz] at hM hwb'
      have hzn := Mathri.Real.logb2_near hz0 (by linarith [(abs_le.1 hwb').2])
      rw [hLamE.2 hjo, zero_add]
      rw [hwz] at hW0
      have h1 : |z - 1| * 2 ^ 132 ≤ |Real.logb 2 z| * 2 ^ 256 / 2 ^ 120 := by
        rw [mul_div_assoc]
        have : |z - 1| ≤ |Real.logb 2 z| := by linarith only [hzn, hW0]
        have h2 : (2 : ℝ) ^ 132 ≤ 2 ^ 256 / 2 ^ 120 := by norm_num
        exact mul_le_mul this h2 (by positivity) hy0
      exact hM.trans h1
    · obtain ⟨-, h2⟩ := hother hjo z hzlo hzhi
      have hy9 : 1 / 512 ≤ |Real.logb 2 z| := by
        by_cases hn : |z - 1| ≤ 1 / 32
        · have hzn := Mathri.Real.logb2_near hz0 (by linarith [(abs_le.1 hn).2])
          linarith
        · have hf := Mathri.Real.logb2_far hz0 (le_of_lt (not_le.1 hn))
          linarith
      have h3 : (1 / 512 : ℝ) * (2 ^ 256 / 2 ^ 120) ≤ |Real.logb 2 z| * (2 ^ 256 / 2 ^ 120) :=
        mul_le_mul_of_nonneg_right hy9 (by positivity)
      rw [mul_div_assoc]
      have h4 : (64 : ℝ) + 2 ^ 124 ≤ 1 / 512 * (2 ^ 256 / 2 ^ 120) := by norm_num
      exact hsum.trans ((add_le_add hLamE.1 hMw).trans (h4.trans h3))
  · have hk1 : 1 ≤ |k| := by
      have hki : k = (((q : ℤ) - 1024 - 52 * sc : ℤ) : ℝ) := by rw [hkd]; push_cast; ring
      have hne : (q : ℤ) - 1024 - 52 * sc ≠ 0 := by
        intro h; apply hk0; rw [hki, h]; simp
      rw [hki, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hne
    have hy46 : 46 / 100 ≤ |k + lam + ell| := by
      have := abs_sub_abs_le_abs_sub k (k + lam + ell)
      rw [show k - (k + lam + ell) = -(lam + ell) by ring, abs_neg] at this
      have := abs_add_le lam ell
      linarith [(abs_le.1 hwb').2]
    have h3 : (46 / 100 : ℝ) * (2 ^ 256 / 2 ^ 120) ≤ |k + lam + ell| * (2 ^ 256 / 2 ^ 120) :=
      mul_le_mul_of_nonneg_right hy46 (by positivity)
    rw [mul_div_assoc]
    have h4 : (64 : ℝ) + 2 ^ 124 ≤ 46 / 100 * (2 ^ 256 / 2 ^ 120) := by norm_num
    exact hsum.trans ((add_le_add hLamE.1 hMw).trans (h4.trans h3))

/-! ## The output -/

/-- `c64Bits` with the exponent raised by `32`: the word of `±RN(N/2^192)`. -/
private theorem c64Bits32_spec {N : ℕ} (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) (s : Bool) :
    Fin64 (ExecFloat.Binary.ofNatBits (c64Bits N s + 32 * 2 ^ 52) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (c64Bits N s + 32 * 2 ^ 52) : Binary64) =
        (if s then -1 else 1) * Model.roundAt fmt ((N : ℝ) / 2 ^ 192) := by
  have hN0 : N ≠ 0 := by positivity
  set L := N.log2 with hL
  have hL1 : 162 ≤ L := (Nat.le_log2 hN0).2 hlo
  have hL2 : L < 225 := (Nat.log2_lt hN0).2 hhi
  have hH : roundShiftRightEven (shiftRightJam N (L - 63)) 11 =
      Model.roundMantissaToLeadingBitEven N 52 := by
    rw [show 11 = (L - 52) - (L - 63) by omega, roundShiftRightEven_shiftRightJam _ _ _ (by omega),
      Model.roundMantissaToLeadingBitEven]
    simp only [show (52 ≤ N.log2) = True from eq_true (by omega), ite_true]
    rfl
  set H := Model.roundMantissaToLeadingBitEven N 52 with hHdef
  have hH1 : 2 ^ 52 ≤ H := by
    have := Model.pow2_le_roundMantissaToLeadingBitEven N 52 hN0; simpa [Model.pow2] using this
  have hH2 : H ≤ 2 ^ 53 := by
    have := Model.roundMantissaToLeadingBitEven_le_pow2_succ N 52; simpa [Model.pow2] using this
  have hsc : Model.roundAt fmt ((N : ℝ) / 2 ^ 192) = Model.roundAt fmt ((N : ℝ) / 2 ^ 224) * 2 ^ (32 : ℤ) := by
    have hN : (2 : ℝ) ^ 162 ≤ N := by exact_mod_cast hlo
    have hv : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(N : ℝ) / 2 ^ 224| := by
      rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
      have : (2 : ℝ) ^ (-1022 : ℤ) * 2 ^ 224 ≤ 2 ^ 162 := by norm_num
      linarith only [this, hN]
    have e : (N : ℝ) / 2 ^ 192 = (N : ℝ) / 2 ^ 224 * 2 ^ (32 : ℤ) := by
      rw [show (2 : ℝ) ^ (32 : ℤ) = 2 ^ 32 by norm_num]; ring
    rw [e]
    refine roundAt_mul_two_zpow 32 hv (hv.trans ?_)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (32 : ℤ))]
    exact le_mul_of_one_le_right (abs_nonneg _) (by norm_num)
  rw [hsc, c64_round_fixed, ← hL]
  unfold c64Bits
  rw [← hL, hH]
  rcases Nat.lt_or_ge H (2 ^ 53) with h | h
  · obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (L + 831) (H - 2 ^ 52) (by omega) (by omega) (by omega)
    rw [show (if s then 2 ^ 63 else 0) + (L + 798) * 2 ^ 52 + H + 32 * 2 ^ 52 =
      (if s then 2 ^ 63 else 0) + (L + 831) * 2 ^ 52 + (H - 2 ^ 52) by omega]
    refine ⟨hf, ?_⟩
    have he : ((L + 831 : ℕ) : ℤ) - 1075 = ((L : ℤ) - 276) + 32 := by push_cast; ring
    rw [hv, show 2 ^ 52 + (H - 2 ^ 52) = H by omega, mul_assoc, he, zpow_add₀ (by norm_num)]
    ring
  · have hH53 : H = 2 ^ 53 := by omega
    obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (L + 832) 0 (by omega) (by omega) (by norm_num)
    rw [show (if s then 2 ^ 63 else 0) + (L + 798) * 2 ^ 52 + H + 32 * 2 ^ 52 =
      (if s then 2 ^ 63 else 0) + (L + 832) * 2 ^ 52 + 0 by omega]
    refine ⟨hf, ?_⟩
    have he : ((L + 832 : ℕ) : ℤ) - 1075 = ((L : ℤ) - 276) + 1 + 32 := by push_cast; ring
    rw [hv, ← hHdef, hH53, mul_assoc, he, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
    rw [show ((2 ^ 52 + 0 : ℕ) : ℝ) = 2 ^ 52 by norm_num, show ((2 ^ 53 : ℕ) : ℝ) = 2 ^ 53 by norm_num]
    ring

/-- `±RN(u)` with the sign as a factor. -/
private theorem roundAt_sgn (s : Bool) (u : ℝ) :
    (if s then -1 else 1) * Model.roundAt fmt u = Model.roundAt fmt ((if s then -1 else 1) * u) := by
  cases s
  · simp
  · simp only [ite_true, neg_one_mul, Model.roundAt_neg_nearest]

/-- **The output**: from `±T` within `(2^-120 + 2^-180)·|Y|·2^256` of `Y·2^256` (the sign `-` for
`s`), the word of `RN(v)` for a `v` within `2^-119·|Y|` of `Y`. -/
theorem l64OutT_spec {T : ℕ} {s : Bool} {Y : ℝ} (hY : |Y| ≤ 1100) (hY0 : Y = 0 ∨ 1 / 2 ^ 55 ≤ |Y|)
    (hD : |(if s then -1 else 1) * (T : ℝ) - Y * 2 ^ 256| ≤
      |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180) :
    Fin64 (ExecFloat.Binary.ofNatBits (l64OutT T s) : Binary64) ∧ ∃ v : ℝ, |v - Y| ≤ |Y| / 2 ^ 119 ∧
      val (ExecFloat.Binary.ofNatBits (l64OutT T s) : Binary64) = Model.roundAt fmt v := by
  have hY0' := abs_nonneg Y
  set σ : ℝ := if s then -1 else 1 with hσ
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  rcases hY0 with h0 | hYl
  · simp only [h0, abs_zero, zero_mul, zero_div, add_zero, sub_zero] at hD
    have hT : T = 0 := by
      have : |σ * (T : ℝ)| = T := by rw [abs_mul, hσ1, one_mul, Nat.abs_cast]
      have : (T : ℝ) = 0 := by linarith only [this, hD, (Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
      exact_mod_cast this
    have hout : l64OutT T s = 0 := by unfold l64OutT; rw [hT]; simp
    rw [hout]
    obtain ⟨hf, hv⟩ := Mathri.F64.zero64_spec
    refine ⟨hf, 0, by rw [h0]; simp, ?_⟩
    rw [show (ExecFloat.Binary.ofNatBits 0 : Binary64) = Mathri.F64.zero64 from rfl, hv,
      roundAt_of_onGrid onGrid_zero]
  · -- `T` against `|Y|·2^256`, and the sign of `Y`
    set B := |Y| * 2 ^ 136 + |Y| * 2 ^ 76 with hB
    have hE : |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180 = B := by rw [hB]; ring
    rw [hE] at hD
    obtain ⟨d1, d2⟩ := abs_le.1 hD
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    have hBY : B ≤ |Y| * 2 ^ 137 := by rw [hB]; nlinarith only [hY0']
    have hYs : Y = σ * |Y| := by
      rw [hσ] at d1 d2 ⊢
      split_ifs at d1 d2 ⊢ with hsv
      · have : Y < 0 := by
          by_contra hc; push Not at hc; rw [abs_of_nonneg hc] at hYl hBY
          linarith only [d1, hBY, hYl, hT0]
        rw [abs_of_neg this]; ring
      · have : 0 ≤ Y := by
          by_contra hc; push Not at hc; rw [abs_of_neg hc] at hYl hBY
          linarith only [d2, hBY, hYl, hT0]
        rw [abs_of_nonneg this]; ring
    have hTY : |(T : ℝ) - |Y| * 2 ^ 256| ≤ B := by
      have e : σ * T - Y * 2 ^ 256 = σ * ((T : ℝ) - |Y| * 2 ^ 256) := by
        conv_lhs => rw [hYs]
        ring
      rw [e, abs_mul, hσ1, one_mul] at hD
      exact hD
    obtain ⟨t1, t2⟩ := abs_le.1 hTY
    have hTlo : |Y| * 2 ^ 256 - B ≤ T := by linarith only [t1]
    have hThi : (T : ℝ) ≤ 1101 * 2 ^ 256 := by
      have : |Y| * 2 ^ 137 ≤ 1100 * 2 ^ 137 := mul_le_mul_of_nonneg_right hY (by positivity)
      have h2 : |Y| * 2 ^ 256 ≤ 1100 * 2 ^ 256 := mul_le_mul_of_nonneg_right hY (by positivity)
      linarith only [t2, this, h2, hBY]
    have hYlo : 1 / 2 ^ 55 * 2 ^ 256 - 1 / 2 ^ 55 * 2 ^ 137 ≤ |Y| * 2 ^ 256 - B := by
      have : (1 / 2 ^ 55 : ℝ) * (2 ^ 256 - 2 ^ 137) ≤ |Y| * (2 ^ 256 - 2 ^ 137) :=
        mul_le_mul_of_nonneg_right hYl (by norm_num)
      linarith only [this, hBY]
    have hTn : T ≠ 0 := by
      intro h
      have : (T : ℝ) = 0 := by rw [h]; simp
      have h3 : (0 : ℝ) < 1 / 2 ^ 55 * 2 ^ 256 - 1 / 2 ^ 55 * 2 ^ 137 := by norm_num
      linarith only [this, hTlo, hYlo, h3]
    have hout : l64OutT T s = if 2 ^ 256 ≤ T then c64Bits (T / 2 ^ 64) s + 32 * 2 ^ 52
        else c64Bits (T / 2 ^ 32) s := by
      unfold l64OutT; simp only [hTn, ↓reduceIte]
    have a3 : |(T : ℝ) - |Y| * 2 ^ 256| / 2 ^ 256 ≤ |Y| / 2 ^ 120 + |Y| / 2 ^ 180 := by
      rw [div_le_iff₀ (by positivity),
        show (|Y| / 2 ^ 120 + |Y| / 2 ^ 180) * 2 ^ 256 = B by rw [hB]; ring]
      exact hTY
    rw [hout]
    split_ifs with hbig
    · -- `|Y| ≥ 1/2`: `N = ⌊T/2^64⌋`, the word of `±RN(N/2^192)`
      set N := T / 2 ^ 64 with hN
      have hN1 : N * 2 ^ 64 ≤ T := Nat.div_mul_le_self T _
      have hN2 : T < N * 2 ^ 64 + 2 ^ 64 := by
        have := Nat.lt_div_mul_add (a := T) (show 0 < 2 ^ 64 by positivity); linarith
      have hNlo : 2 ^ 162 ≤ N := by
        rw [hN, Nat.le_div_iff_mul_le (by positivity)]; exact le_trans (by norm_num) hbig
      have hNhi : N < 2 ^ 225 := by
        have hT' : T < 2 ^ 267 := by
          have : (T : ℝ) < 2 ^ 267 := by linarith only [hThi]
          exact_mod_cast this
        rw [hN, Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le hT' (by norm_num)
      obtain ⟨hf, hv⟩ := c64Bits32_spec hNlo hNhi s
      refine ⟨hf, σ * ((N : ℝ) / 2 ^ 192), ?_, by rw [hv, roundAt_sgn]⟩
      have hN1' : (N : ℝ) * 2 ^ 64 ≤ T := by exact_mod_cast hN1
      have hN2' : (T : ℝ) < N * 2 ^ 64 + 2 ^ 64 := by exact_mod_cast hN2
      have hbig' : (2 : ℝ) ^ 256 ≤ T := by exact_mod_cast hbig
      have hYh : 1 / 2 ≤ |Y| := by
        by_contra hc; push Not at hc
        have : |Y| * 2 ^ 256 + |Y| * 2 ^ 137 < 1 / 2 * 2 ^ 256 + 1 / 2 * 2 ^ 137 := by
          have := mul_lt_mul_of_pos_right hc (by positivity : (0 : ℝ) < 2 ^ 256 + 2 ^ 137)
          linarith only [this]
        have h5 : (1 / 2 : ℝ) * 2 ^ 256 + 1 / 2 * 2 ^ 137 < 2 ^ 256 := by norm_num
        linarith only [t2, hbig', this, h5, hBY]
      have e : σ * ((N : ℝ) / 2 ^ 192) - Y = σ * (((N : ℝ) * 2 ^ 64 - T) / 2 ^ 256 + ((T : ℝ) - |Y| * 2 ^ 256) / 2 ^ 256) := by
        conv_lhs => rw [hYs]
        ring
      rw [e, abs_mul, hσ1, one_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)]
      have a1 : |(N : ℝ) * 2 ^ 64 - T| ≤ 2 ^ 64 := by rw [abs_le]; constructor <;> linarith
      have a2 : (2 : ℝ) ^ 64 / 2 ^ 256 ≤ |Y| / 2 ^ 191 := by
        rw [show (2 : ℝ) ^ 64 / 2 ^ 256 = (1 / 2) / 2 ^ 191 by norm_num]
        exact div_le_div_of_nonneg_right hYh (by positivity)
      have a4 : |(N : ℝ) * 2 ^ 64 - T| / 2 ^ 256 ≤ 2 ^ 64 / 2 ^ 256 :=
        div_le_div_of_nonneg_right a1 (by positivity)
      have a5 : |Y| / 2 ^ 191 + (|Y| / 2 ^ 120 + |Y| / 2 ^ 180) ≤ |Y| / 2 ^ 119 := by
        rw [show |Y| / 2 ^ 191 + (|Y| / 2 ^ 120 + |Y| / 2 ^ 180) =
            |Y| * (1 / 2 ^ 191 + 1 / 2 ^ 120 + 1 / 2 ^ 180) by ring,
          show |Y| / 2 ^ 119 = |Y| * (1 / 2 ^ 119) by ring]
        exact mul_le_mul_of_nonneg_left (by norm_num) hY0'
      linarith only [a2, a3, a4, a5]
    · -- `N = ⌊T/2^32⌋`, the word of `±RN(N/2^224)`
      set N := T / 2 ^ 32 with hN
      have hN1 : N * 2 ^ 32 ≤ T := Nat.div_mul_le_self T _
      have hN2 : T < N * 2 ^ 32 + 2 ^ 32 := by
        have := Nat.lt_div_mul_add (a := T) (show 0 < 2 ^ 32 by positivity); linarith
      have hTl : 2 ^ 200 ≤ T := by
        have h6 : (2 : ℝ) ^ 200 ≤ 1 / 2 ^ 55 * 2 ^ 256 - 1 / 2 ^ 55 * 2 ^ 137 := by norm_num
        have : (2 : ℝ) ^ 200 ≤ T := by linarith only [h6, hYlo, hTlo]
        exact_mod_cast this
      have hNlo : 2 ^ 162 ≤ N := by
        rw [hN, Nat.le_div_iff_mul_le (by positivity)]; exact le_trans (by norm_num) hTl
      have hNhi : N < 2 ^ 225 := by
        rw [hN, Nat.div_lt_iff_lt_mul (by positivity)]
        exact lt_of_lt_of_le (not_le.1 hbig) (by norm_num)
      obtain ⟨hf, hv⟩ := c64Bits_spec hNlo hNhi s
      refine ⟨hf, σ * ((N : ℝ) / 2 ^ 224), ?_, by rw [hv, roundAt_sgn]⟩
      have hN1' : (N : ℝ) * 2 ^ 32 ≤ T := by exact_mod_cast hN1
      have hN2' : (T : ℝ) < N * 2 ^ 32 + 2 ^ 32 := by exact_mod_cast hN2
      have e : σ * ((N : ℝ) / 2 ^ 224) - Y = σ * (((N : ℝ) * 2 ^ 32 - T) / 2 ^ 256 + ((T : ℝ) - |Y| * 2 ^ 256) / 2 ^ 256) := by
        conv_lhs => rw [hYs]
        ring
      rw [e, abs_mul, hσ1, one_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)]
      have a1 : |(N : ℝ) * 2 ^ 32 - T| ≤ 2 ^ 32 := by rw [abs_le]; constructor <;> linarith
      have a2 : (2 : ℝ) ^ 32 / 2 ^ 256 ≤ |Y| / 2 ^ 169 := by
        rw [show (2 : ℝ) ^ 32 / 2 ^ 256 = (1 / 2 ^ 55) / 2 ^ 169 by norm_num]
        exact div_le_div_of_nonneg_right hYl (by positivity)
      have a4 : |(N : ℝ) * 2 ^ 32 - T| / 2 ^ 256 ≤ 2 ^ 32 / 2 ^ 256 :=
        div_le_div_of_nonneg_right a1 (by positivity)
      have a5 : |Y| / 2 ^ 169 + (|Y| / 2 ^ 120 + |Y| / 2 ^ 180) ≤ |Y| / 2 ^ 119 := by
        rw [show |Y| / 2 ^ 169 + (|Y| / 2 ^ 120 + |Y| / 2 ^ 180) =
            |Y| * (1 / 2 ^ 169 + 1 / 2 ^ 120 + 1 / 2 ^ 180) by ring,
          show |Y| / 2 ^ 119 = |Y| * (1 / 2 ^ 119) by ring]
        exact mul_le_mul_of_nonneg_left (by norm_num) hY0'
      linarith only [a2, a3, a4, a5]

/-- **The output from `S1` and `S2`**: from `S1 - S2` within `2^-120·|Y|·2^256` of `Y·2^256`, the
word of `RN(v)` for a `v` within `2^-119·|Y|` of `Y`. -/
private theorem l64Out_spec {S1 S2 : ℕ} {Y : ℝ} (hY : |Y| ≤ 1100) (hY0 : Y = 0 ∨ 1 / 2 ^ 54 ≤ |Y|)
    (hD : |((S1 : ℝ) - S2) - Y * 2 ^ 256| ≤ |Y| * 2 ^ 256 / 2 ^ 120) :
    Fin64 (ExecFloat.Binary.ofNatBits (l64Out S1 S2) : Binary64) ∧ ∃ v : ℝ, |v - Y| ≤ |Y| / 2 ^ 119 ∧
      val (ExecFloat.Binary.ofNatBits (l64Out S1 S2) : Binary64) = Model.roundAt fmt v := by
  refine l64OutT_spec hY (hY0.imp id (le_trans (by norm_num))) (le_trans (le_of_eq ?_) (le_add_of_le_of_nonneg hD (by positivity)))
  congr 2
  by_cases h : S1 < S2
  · simp only [h, decide_true, ite_true]; rw [Nat.cast_sub h.le]; ring
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; rw [Nat.cast_sub (not_lt.1 h)]; ring

/-! ## The accurate path -/

/-- **The accurate path is `RN(log2 x)`** (axiom `Mathri.TMD.log2_tmd`), on every finite `x > 0`. -/
theorem l64Acc_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (ExecFloat.Binary.ofNatBits (l64Acc D (l64AccW x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (l64Acc D (l64AccW x)) : Binary64) =
        Model.roundAt fmt (Real.logb 2 (val x)) := by
  obtain ⟨-, -, -, -, hY0⟩ := l64Main_spec hI hx hpos
  have hYb := abs_logb2_le64 hx hpos
  obtain ⟨hf, v, hv, he⟩ := l64Out_spec (hYb.trans (by norm_num)) hY0 (l64AccKer_err hI hD hx hpos).2
  refine ⟨hf, he.trans ?_⟩
  refine round_eq_of_tmd64 (by unfold Mathri.TMD.log2B; positivity) (Mathri.TMD.log2_tmd x hx hpos)
    (hv.trans ?_)
  unfold Mathri.TMD.log2B
  have := abs_nonneg (Real.logb 2 (val x))
  gcongr <;> norm_num

/-- **What the word program of the accurate path needs**, on every finite `x > 0`: `|w|·2^128 ≤
2^120`, and `S1 = S2` or `|S1 - S2| ≥ 2^194`. -/
theorem l64AccLin_pre {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    (l64W ((l64AccRed (l64AccW x)).2.2 * D.Rn.getD (l64AccRed (l64AccW x)).2.1 0)).1 ≤ 2 ^ 120 ∧
      ((l64AccKer D (l64AccW x)).1 = (l64AccKer D (l64AccW x)).2 ∨
        2 ^ 194 + (l64AccKer D (l64AccW x)).2 ≤ (l64AccKer D (l64AccW x)).1 ∨
        2 ^ 194 + (l64AccKer D (l64AccW x)).1 ≤ (l64AccKer D (l64AccW x)).2) := by
  obtain ⟨ha, hE⟩ := l64AccKer_err hI hD hx hpos
  refine ⟨ha, ?_⟩
  obtain ⟨-, -, -, -, hY0⟩ := l64Main_spec hI hx hpos
  generalize (l64AccKer D (l64AccW x)).1 = S1 at hE ⊢
  generalize (l64AccKer D (l64AccW x)).2 = S2 at hE ⊢
  generalize Real.logb 2 (val x) = Y at hE hY0
  rcases hY0 with h0 | hYl
  · left
    simp only [h0, abs_zero, zero_mul, zero_div, sub_zero] at hE
    have : (S1 : ℝ) = S2 := by linarith only [(abs_le.1 hE).1, (abs_le.1 hE).2]
    exact_mod_cast this
  · right
    have h1 : |Y * 2 ^ 256| - |(S1 : ℝ) - S2| ≤ |Y| * 2 ^ 256 / 2 ^ 120 := by
      have := abs_sub_abs_le_abs_sub (Y * 2 ^ 256) ((S1 : ℝ) - S2)
      have e := abs_sub_comm (Y * 2 ^ 256) ((S1 : ℝ) - S2)
      exact this.trans (e.trans_le hE)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)] at h1
    have h2 : (2 : ℝ) ^ 194 ≤ |(S1 : ℝ) - S2| := by
      have h3 : (1 / 2 ^ 54 : ℝ) * (2 ^ 256 - 2 ^ 256 / 2 ^ 120) ≤ |Y| * (2 ^ 256 - 2 ^ 256 / 2 ^ 120) :=
        mul_le_mul_of_nonneg_right hYl (by norm_num)
      have h4 : (2 : ℝ) ^ 194 ≤ (1 / 2 ^ 54) * (2 ^ 256 - 2 ^ 256 / 2 ^ 120) := by norm_num
      have e : |Y| * (2 ^ 256 - 2 ^ 256 / 2 ^ 120) = |Y| * 2 ^ 256 - |Y| * 2 ^ 256 / 2 ^ 120 := by ring
      linarith only [h1, h3, h4, e]
    rcases le_total S1 S2 with h | h
    · right
      have h' : (S1 : ℝ) ≤ S2 := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith only [h'])] at h2
      have : (2 : ℝ) ^ 194 + S1 ≤ S2 := by linarith only [h2]
      exact_mod_cast this
    · left
      have h' : (S2 : ℝ) ≤ S1 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith only [h'])] at h2
      have : (2 : ℝ) ^ 194 + S2 ≤ S1 := by linarith only [h2]
      exact_mod_cast this

end Mathri.Log2
