/-
The reduction and the table reads of the double-double stage of `pow_cr` (`Mathri.Pow.F64.Dd.ddIn`):
for a normal `x > 0`, `x = 2^k·z` with `z` in the `j`-th of 256 cells, `r = z·R - 1` exactly, and
`s0 = k + Lh`, `tl = Ll`, with `s0 + tl + log2(1 + r)` within `2^-94` of `log2 x` (`ddIn_spec`). Around
`1`, `s0 = tl = 0` and `log2 x = log2(1 + r)`.
-/
module

public import Mathri.Pow.F64.CR.DdFn
public import Mathri.Pow.F64.CR.DdTable
import Mathri.Log2.F64.Red
import Mathri.Real.Log2
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pow.F64.Dd

open Mathri.F64 FloatLib.Floats
open Mathri.Log2 (wOff wAdd l2_red_word l2_bits l64_word f64_word l2_s0 l2_decomp
  wordAbs_eq)
open Mathri.Exp2 (tabW)

set_option exponentiation.threshold 2000

/-- The word arithmetic, with 256 cells and rows of four words. -/
private theorem red_word (ix : ℕ) (h2 : ix < 2047 * 2 ^ 52) :
    ∃ q j zw : ℕ, q * 2 ^ 52 ≤ ix + 7201068154180949 ∧ ix + 7201068154180949 < (q + 1) * 2 ^ 52 ∧
      j < 256 ∧ wOff + j * 2 ^ 44 ≤ zw ∧ zw < wOff + (j + 1) * 2 ^ 44 ∧
      ((BitVec.ofNat 64 ix + wAdd) >>> 52).toNat = q ∧
      (((BitVec.ofNat 64 ix + wAdd) >>> 44) &&& 255#64) <<< 2 = BitVec.ofNat 64 (4 * j) ∧
      (BitVec.ofNat 64 ix - (((BitVec.ofNat 64 ix + wAdd) >>> 52) <<< 52) +
        0x4000000000000000#64).toNat = zw ∧
      wordAbs zw * 2 ^ ((q : ℤ) - 1024) = wordAbs ix := by
  obtain ⟨q, -, zw, a1, a2, -, -, -, hq, -, hz, hv⟩ := l2_red_word ix h2
  obtain ⟨-, -, hz'⟩ := l2_bits ix h2
  rw [hz] at hz'
  have hC : wAdd.toNat = 7201068154180949 := by decide
  have hu : (BitVec.ofNat 64 ix + wAdd).toNat = ix + 7201068154180949 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hC]; omega
  refine ⟨q, (ix + 7201068154180949) % 2 ^ 52 / 2 ^ 44, zw, a1, a2, by omega, by omega, by omega, hq,
    ?_, hz, hv⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight, hu, BitVec.toNat_ofNat,
    show 255 % 2 ^ 64 = 2 ^ 8 - 1 from rfl, BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

theorem tabAt_ofNat {T : List (BitVec 64)} {N n : ℕ} (hT : T.length = N) (hn : n < N)
    (hN : N ≤ 2 ^ 32) : tabAt T (BitVec.ofNat 64 n) = tabW T n := by
  unfold tabAt tabW
  have h : ((BitVec.ofNat 64 n).setWidth 32).toNat % T.length = n := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hT, Nat.mod_eq_of_lt (a := n) (by omega),
      Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt hn]
  rw [h]

/-- `k` from its word: `3·2^51 + n`. -/
private theorem k_word {n : ℕ} (h : n < 4096) :
    Fin64 (ExecFloat.Binary.ofNatBits (4843621399236968448 + n) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (4843621399236968448 + n) : Binary64) = 6755399441055744 + n := by
  have := val_ofNatBits_normal false 1075 (2251799813685248 + n) (by norm_num) (by norm_num) (by omega)
  simp only [Bool.false_eq_true, ite_false, zero_add] at this
  rw [show 1075 * 2 ^ 52 + (2251799813685248 + n) = 4843621399236968448 + n by ring] at this
  refine ⟨this.1, this.2.trans ?_⟩
  norm_num; ring

/-- What `ddIn` gives. -/
structure In (X : ℝ) (r s0 tl : Binary64) : Prop where
  fr : Fin64 r
  fs : Fin64 s0
  ft : Fin64 tl
  hr : |val r| ≤ 3 / 1024
  gr : ∃ n : ℤ, val r = n / 2 ^ 61
  cs : (val s0 = 0 ∧ val tl = 0 ∧ Real.logb 2 X = Real.logb 2 (1 + val r)) ∨
    ((∃ n : ℤ, val s0 = n / 2 ^ 42) ∧ 1439 / 256000 ≤ |val s0| ∧ |val s0| ≤ 1100 ∧
      |val tl| ≤ 1 / 2 ^ 43 ∧ |val s0 + val tl + Real.logb 2 (1 + val r) - Real.logb 2 X| ≤ 1 / 2 ^ 94 ∧
      139 / 51200 ≤ |Real.logb 2 X|)

/-- `z·R - 1` on the grid. -/
private theorem r_grid {i : ℕ} {R Lh Ll z : Binary64} (H : Row i R Lh Ll) (fz : Fin64 z)
    (h1 : (cLo i : ℝ) ≤ val z) (hw : |val z * val R - 1| ≤ 3 / 1024) :
    ∃ n : ℤ, val z * val R - 1 = n / 2 ^ 61 ∧ |n| < 2 ^ 53 := by
  have key : ∃ n : ℤ, val z * val R - 1 = n / 2 ^ 61 := by
    rcases H.grid with ⟨h, n, hn⟩ | ⟨n, hn⟩
    · obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fz) 0 (by
        rw [zpow_zero]; exact (h.trans h1).trans (le_abs_self _))
      refine ⟨m * n - 2 ^ 61, ?_⟩
      rw [hm, hn, show (0 : ℤ) - 52 = -52 by norm_num]; push_cast
      rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]; ring
    · obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fz) (-1) (by
        refine le_trans ?_ (le_abs_self _)
        have := H.lo; norm_num; linarith only [this, h1])
      refine ⟨m * n - 2 ^ 61, ?_⟩
      rw [hm, hn, show (-1 : ℤ) - 52 = -53 by norm_num]; push_cast
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]; ring
  obtain ⟨n, hn⟩ := key
  refine ⟨n, hn, ?_⟩
  rw [hn, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 61), div_le_iff₀ (by positivity)] at hw
  have : |(n : ℝ)| < 2 ^ 53 := hw.trans_lt (by norm_num)
  rw [← Int.cast_abs] at this; exact_mod_cast this

/-- The real-number part: the cases of the row and of `k`. -/
private theorem cases {X z R lh ll s0 r : ℝ} {k : ℤ} {i : ℕ} (hz : 0 < z) (hR : 0 < R)
    (hX : z * 2 ^ k = X) (hr : r = z * R - 1) (hr' : |r| ≤ 3 / 1024) (hs : s0 = k + lh)
    (hk : |(k : ℝ)| ≤ 1024) (h1 : (cLo i : ℝ) ≤ z) (h2 : z ≤ cHi i)
    (row : (R = 1 ∧ lh = 0 ∧ ll = 0) ∨
      ((∃ n : ℤ, lh = n / 2 ^ 42) ∧ 1439 / 256000 ≤ |lh| ∧ |lh| ≤ 52 / 100 ∧
        |ll| ≤ 1 / 2 ^ 43 ∧ ((cHi i : ℝ) ≤ 1 - 1 / 512 ∨ 1 + 1 / 512 ≤ (cLo i : ℝ)) ∧
        |lh + ll - (-Real.log R / Real.log 2)| ≤ 1 / 2 ^ 94)) :
    (s0 = 0 ∧ ll = 0 ∧ Real.logb 2 X = Real.logb 2 (1 + r)) ∨
    ((∃ n : ℤ, s0 = n / 2 ^ 42) ∧ 1439 / 256000 ≤ |s0| ∧ |s0| ≤ 1100 ∧ |ll| ≤ 1 / 2 ^ 43 ∧
      |s0 + ll + Real.logb 2 (1 + r) - Real.logb 2 X| ≤ 1 / 2 ^ 94 ∧ 139 / 51200 ≤ |Real.logb 2 X|) := by
  have D := l2_decomp hz hR hX hr
  have el := Mathri.Real.abs_logb2_one_add_le (hr'.trans (by norm_num))
  set ell := Real.logb 2 (1 + r) with helld
  have hk1 : k ≠ 0 → 1 ≤ |(k : ℝ)| := fun h => by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  rcases row with ⟨r1, l0, m0⟩ | ⟨⟨n, hn⟩, b1, b2, b3, b4, b5⟩
  · rw [r1, Real.log_one, neg_zero, zero_div, add_zero] at D
    rw [l0, add_zero] at hs
    by_cases h0 : k = 0
    · left; refine ⟨by rw [hs, h0]; simp, m0, by rw [D, h0]; simp⟩
    · right
      have a1 := hk1 h0
      refine ⟨⟨k * 2 ^ 42, by rw [hs]; push_cast; field_simp; norm_num⟩, by rw [hs]; linarith only [a1],
        by rw [hs]; linarith only [hk], by rw [m0, abs_zero]; positivity, ?_, ?_⟩
      · rw [D, hs, m0, show (k : ℝ) + 0 + ell - (k + ell) = 0 by ring, abs_zero]; positivity
      · rw [D]
        have := abs_sub_abs_le_abs_sub (k : ℝ) (-ell)
        rw [sub_neg_eq_add, abs_neg] at this
        linarith only [this, a1, el, hr']
  · right
    have e : s0 + ll + ell - Real.logb 2 X = lh + ll - (-Real.log R / Real.log 2) := by
      rw [D, hs]; ring
    refine ⟨⟨k * 2 ^ 42 + n, by rw [hs, hn]; push_cast; field_simp; norm_num⟩, ?_, ?_, b3, by rw [e]; exact b5, ?_⟩
    · by_cases h0 : k = 0
      · rw [hs, h0, Int.cast_zero, zero_add]; exact b1
      · have := abs_sub_abs_le_abs_sub (k : ℝ) (-lh)
        rw [sub_neg_eq_add, abs_neg] at this
        rw [hs]; linarith only [this, hk1 h0, b2]
    · rw [hs]; have := abs_add_le (k : ℝ) lh; linarith only [this, hk, b2]
    · by_cases h0 : k = 0
      · have hzX : X = z := by rw [← hX, h0, zpow_zero, mul_one]
        rw [hzX]
        have hd : 1 / 512 ≤ |z - 1| := by
          rcases b4 with b4 | b4
          · rw [abs_sub_comm]; exact le_trans (by linarith only [b4, h2]) (le_abs_self _)
          · exact le_trans (by linarith only [b4, h1]) (le_abs_self _)
        rcases le_or_gt z (33 / 32) with h | h
        · have := Mathri.Real.logb2_near hz h; linarith only [this, hd]
        · have := Mathri.Real.logb2_far hz (by
            exact le_trans (by linarith only [h]) (le_abs_self _))
          linarith only [this]
      · have a1 := hk1 h0
        have a2 := abs_sub_abs_le_abs_sub (k : ℝ) (-lh)
        rw [sub_neg_eq_add, abs_neg, ← hs] at a2
        have e2 : s0 = Real.logb 2 X + ((lh + ll - (-Real.log R / Real.log 2)) - ll - ell) := by
          rw [← e]; ring
        have a3 := abs_add_le (Real.logb 2 X) ((lh + ll - (-Real.log R / Real.log 2)) - ll - ell)
        rw [← e2] at a3
        have a4 := abs_sub ((lh + ll - (-Real.log R / Real.log 2)) - ll) ell
        have a5 := abs_sub (lh + ll - (-Real.log R / Real.log 2)) ll
        linarith only [a1, a2, a3, a4, a5, b2, b3, b5, el, hr']

/-- `k`, as `ddIn` computes it. -/
def kOf (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (0x4338000000000000#64 +
    ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52)).toNat - d64 wK

set_option maxRecDepth 8000 in
/-- **The reduction, with its row**: `x = 2^(q - 1024)·z` in the `j`-th cell, the words that say so, and
`r`, `s0` and `ll` from the row. -/
theorem ddIn_row {T : List (BitVec 64)} (hT : ddTabOK T = true) {x : Binary64} (hx : Fin64 x)
    (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) :
    ∃ q j : ℕ, q ≤ 2048 ∧ j < 256 ∧
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52).toNat = q ∧
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45).toNat = 128 * q + j / 2 ∧
      tabAt T ((((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 44) &&& 255#64) <<< 2) =
        tabW T (4 * j) ∧
      Row j (tabW T (4 * j)) (tabW T (4 * j + 1)) (tabW T (4 * j + 2)) ∧
      ∃ z : ℝ, 0 < z ∧ (cLo j : ℝ) ≤ z ∧ z ≤ cHi j ∧ z * 2 ^ ((q : ℤ) - 1024) = val x ∧
        Fin64 (ddIn T x).1 ∧ val (ddIn T x).1 = z * val (tabW T (4 * j)) - 1 ∧
        |val (ddIn T x).1| ≤ 3 / 1024 ∧ (∃ n : ℤ, val (ddIn T x).1 = n / 2 ^ 61) ∧
        Fin64 (ddIn T x).2.1 ∧
        val (ddIn T x).2.1 = (((q : ℤ) - 1024 : ℤ) : ℝ) + val (tabW T (4 * j + 1)) ∧
        (ddIn T x).2.2 = tabW T (4 * j + 2) ∧
        tabAt T ((((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 44) &&& 255#64) <<< 2 + 3#64) =
          tabW T (4 * j + 3) ∧ Fin64 (kOf x) ∧ val (kOf x) = (((q : ℤ) - 1024 : ℤ) : ℝ) := by
  obtain ⟨hlen, hrow⟩ := ddTab_spec hT
  obtain ⟨w1, w2, hval⟩ := l64_word hx h
  obtain ⟨q, j, zw, q1, q2, hj, z1, z2, hq, hi, hzw, hv⟩ := red_word _ w2
  have H := hrow j hj
  have hq48 : q ≤ 2048 := by omega
  have h45 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45).toNat = 128 * q + j / 2 := by
    have a1 := congrArg BitVec.toNat hi
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      show 255 % 2 ^ 64 = 2 ^ 8 - 1 from rfl, BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at a1
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hq ⊢
    omega
  have hoff : wOff = 4604484950273206955 := rfl
  obtain ⟨fz, vz⟩ := f64_word (a := zw) (by omega) (by omega)
  unfold ddIn kOf
  simp only [hzw, hi]
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, tabAt_ofNat hlen (by omega) (by norm_num),
    tabAt_ofNat hlen (by omega) (by norm_num), tabAt_ofNat hlen (by omega) (by norm_num),
    tabAt_ofNat hlen (by omega) (by norm_num)]
  set z : Binary64 := ExecFloat.Binary.ofNatBits zw with hzd
  have c1 : (cLo j : ℝ) ≤ val z := by
    rw [vz, cLo, ← wordAbs_eq]
    rcases Nat.lt_or_eq_of_le z1 with g | g
    · exact (wordAbs_lt (by omega) g).le
    · rw [g]
  have c2 : val z ≤ (cHi j : ℝ) := by
    rw [vz, cHi, ← wordAbs_eq]; exact (wordAbs_lt (by omega) z2).le
  have hz0 : 0 < val z := by have := H.lo; linarith only [this, c1]
  have hw := H.red _ c1 c2
  obtain ⟨n, hn, hnb⟩ := r_grid H fz c1 hw
  have fM : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
    have := of_decodes (w := wM1) (q := -1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have er : val z * val (tabW T (4 * j)) + val (d64 wM1) = val z * val (tabW T (4 * j)) - 1 := by
    rw [fM.2]; ring
  have fr := fma_fin fz H.fR fM.1 (by rw [er]; exact hw.trans (by norm_num))
  have vr : val (ExecFloat.Binary.fma z (tabW T (4 * j)) (d64 wM1)) =
      val z * val (tabW T (4 * j)) - 1 := by
    rw [fma_exact fr ?_, er]
    rw [er, hn]
    have := onGrid_of_int n (-61) hnb (by norm_num)
    rwa [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 61 by norm_num, ← mul_div_assoc, mul_one] at this
  -- `k`
  have hkw : (0x4338000000000000#64 + ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52)).toNat =
      4843621399236968448 + q := by
    rw [BitVec.toNat_add, hq, show (0x4338000000000000#64).toNat = 4843621399236968448 from rfl]; omega
  rw [hkw]
  obtain ⟨fc, vc⟩ := k_word (n := q) (by omega)
  obtain ⟨fa, va⟩ := of_decodes (w := wK) (q := 6755399441056768) (by decide +kernel)
  push_cast at va
  have eA : val (ExecFloat.Binary.ofNatBits (4843621399236968448 + q) : Binary64) - val (d64 wK) =
      (((q : ℤ) - 1024 : ℤ) : ℝ) := by rw [vc, va]; push_cast; ring
  have hk : |((((q : ℤ) - 1024 : ℤ)) : ℝ)| ≤ 1024 := by
    rw [← Int.cast_abs]
    have : |(q : ℤ) - 1024| ≤ 1024 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  have fA := sub_fin fc fa (by rw [eA]; exact hk.trans (by norm_num))
  have vA := sub_exact fA (by
    rw [eA]
    have := onGrid_of_int ((q : ℤ) - 1024) 0 (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    rwa [zpow_zero, mul_one] at this)
  rw [eA] at vA
  have hlh : ∃ nl : ℤ, val (tabW T (4 * j + 1)) = (((nl : ℚ) / 2 ^ 42 : ℚ) : ℝ) ∧
      |((((nl : ℚ) / 2 ^ 42 : ℚ)) : ℝ)| ≤ 52 / 100 := by
    rcases H.row with ⟨-, g, -⟩ | ⟨⟨nl, g⟩, -, g2, -⟩
    · exact ⟨0, by rw [g]; norm_num, by norm_num⟩
    · refine ⟨nl, by rw [g]; push_cast; rfl, ?_⟩
      rw [g] at g2; push_cast; exact g2
  obtain ⟨nl, hnl, hnl2⟩ := hlh
  obtain ⟨fs, vs⟩ := l2_s0 (K := 1024) (G := 42) fA vA hk (by norm_num) H.fh hnl hnl2
    (nl := nl) (by push_cast; rfl)
  rw [← hnl] at vs
  refine ⟨q, j, hq48, hj, hq, h45, rfl, H, val z, hz0, c1, c2, by rw [vz, hv, hval], fr, vr,
    by rw [vr]; exact hw, ⟨n, by rw [vr, hn]⟩, fs, vs, rfl, rfl, fA, vA⟩

/-- `z`, as `ddIn` computes it. -/
def zOf (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) -
    (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52) <<< 52) + 0x4000000000000000#64).toNat

/-- `R`, as `ddIn` reads it. -/
def rowOf (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  tabAt T ((((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 44) &&& 255#64) <<< 2)

/-- The factors of `r`: `R` has 9 bits after the point, so `z·R` is exact in two parts without FMA. -/
theorem ddIn_z {T : List (BitVec 64)} (hT : ddTabOK T = true) {x : Binary64} (hx : Fin64 x)
    (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) : Fin64 (zOf x) ∧ Fin64 (rowOf T x) ∧ 7 / 10 ≤ val (zOf x) ∧
      val (zOf x) ≤ 141 / 100 ∧ |val (zOf x) * val (rowOf T x) - 1| ≤ 3 / 1024 ∧
      OnGrid (val (zOf x) * val (rowOf T x) - 1) ∧
      ∃ N : ℤ, val (rowOf T x) = N / 2 ^ 9 ∧ |N| < 2 ^ 10 := by
  obtain ⟨hlen, hrow⟩ := ddTab_spec hT
  obtain ⟨w1, w2, -⟩ := l64_word hx h
  obtain ⟨q, j, zw, -, -, hj, z1, z2, -, hi, hzw, -⟩ := red_word _ w2
  have H := hrow j hj
  have hoff : wOff = 4604484950273206955 := rfl
  obtain ⟨fz, vz⟩ := f64_word (a := zw) (by omega) (by omega)
  unfold zOf rowOf
  rw [hzw, hi, tabAt_ofNat hlen (by omega) (by norm_num)]
  have c1 : (cLo j : ℝ) ≤ val (ExecFloat.Binary.ofNatBits zw : Binary64) := by
    rw [vz, cLo, ← wordAbs_eq]
    rcases Nat.lt_or_eq_of_le z1 with g | g
    · exact (wordAbs_lt (by omega) g).le
    · rw [g]
  have c2 : val (ExecFloat.Binary.ofNatBits zw : Binary64) ≤ (cHi j : ℝ) := by
    rw [vz, cHi, ← wordAbs_eq]; exact (wordAbs_lt (by omega) z2).le
  have hw := H.red _ c1 c2
  have lo := H.lo.trans c1
  obtain ⟨n, hn, hnb⟩ := r_grid H fz c1 hw
  refine ⟨fz, H.fR, lo, c2.trans H.hi, hw, ?_, ?_⟩
  · have := onGrid_of_int n (-61) hnb (by norm_num)
    rwa [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 61 by norm_num, ← mul_div_assoc, mul_one, ← hn] at this
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val (tabW T (4 * j)) = N / 2 ^ 9 := by
    rcases H.grid with ⟨-, n, hn⟩ | ⟨n, hn⟩
    · exact ⟨n, hn⟩
    · exact ⟨2 * n, by rw [hn]; push_cast; ring⟩
  refine ⟨N, hN, ?_⟩
  have R0 := H.pos
  have a := mul_le_mul_of_nonneg_right lo R0.le
  have b := (abs_le.1 hw).2
  have c : val (tabW T (4 * j)) < 2 := by linarith only [a, b]
  rw [hN] at R0 c
  have N0 : (0 : ℝ) < N := by linarith only [R0]
  have N1 : (N : ℝ) < 1024 := by linarith only [c]
  have N0 : 0 < N := by exact_mod_cast N0
  have N1 : N < 1024 := by exact_mod_cast N1
  rw [abs_of_pos N0]; exact N1

/-- **The reduction.** -/
theorem ddIn_spec {T : List (BitVec 64)} (hT : ddTabOK T = true) {x : Binary64} (hx : Fin64 x)
    (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) :
    In (val x) (ddIn T x).1 (ddIn T x).2.1 (ddIn T x).2.2 := by
  obtain ⟨q, j, hq, hj, -, -, -, H, z, z0, c1, c2, hz, fr, vr, hr, gr, fs, vs, e, -⟩ := ddIn_row hT hx h
  have hk : |((((q : ℤ) - 1024 : ℤ)) : ℝ)| ≤ 1024 := by
    rw [← Int.cast_abs]
    have : |(q : ℤ) - 1024| ≤ 1024 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  refine ⟨fr, fs, by rw [e]; exact H.fl, hr, gr, ?_⟩
  rw [e]
  exact cases z0 H.pos hz vr hr vs hk c1 c2 H.row

/-- The cells around `1` are the `152`nd and the `153`rd: the rows with `Lh = 0`. -/
theorem one_row {j : ℕ} (hj : j < 256) {R Lh Ll : Binary64} (H : Row j R Lh Ll) :
    (j = 152 ∨ j = 153 → val R = 1 ∧ val Lh = 0 ∧ val Ll = 0) ∧ (val Lh = 0 → j = 152 ∨ j = 153) := by
  have hoff : wOff = 4604484950273206955 := rfl
  have b : ∀ i : ℕ, (cLo i : ℝ) = wordAbs (wOff + i * 2 ^ 44) ∧
      (cHi i : ℝ) = wordAbs (wOff + (i + 1) * 2 ^ 44) := fun i => by
    rw [cLo, cHi, ← wordAbs_eq, ← wordAbs_eq]; exact ⟨rfl, rfl⟩
  have m : ∀ a c : ℕ, a ≤ c → c ≤ 256 → wordAbs (wOff + a * 2 ^ 44) ≤ wordAbs (wOff + c * 2 ^ 44) :=
    fun a c h h' => by
      rcases Nat.lt_or_eq_of_le h with g | g
      · exact (wordAbs_lt (by omega) (by omega)).le
      · rw [g]
  have v151 : wordAbs (wOff + 151 * 2 ^ 44) < 1 - 3 / 1024 := by rw [hoff]; unfold wordAbs; norm_num
  have v153 : 1 - 1 / 512 < wordAbs (wOff + 153 * 2 ^ 44) ∧ wordAbs (wOff + 153 * 2 ^ 44) < 1 := by
    rw [hoff]; unfold wordAbs; norm_num
  have v154 : 1 < wordAbs (wOff + 154 * 2 ^ 44) := by rw [hoff]; unfold wordAbs; norm_num
  have v155 : 1 + 3 / 1024 < wordAbs (wOff + 155 * 2 ^ 44) := by rw [hoff]; unfold wordAbs; norm_num
  obtain ⟨bl, bh⟩ := b j
  constructor
  · intro h
    rcases H.row with g | ⟨-, -, -, -, g | g, -⟩
    · exact g
    · exfalso
      rw [bh] at g
      have := m 153 (j + 1) (by omega) (by omega)
      exact absurd g (not_le.2 (v153.1.trans_le this))
    · exfalso
      rw [bl] at g
      have := m j 153 (by omega) (by omega)
      exact absurd (g.trans this) (not_le.2 (v153.2.trans (by norm_num)))
  · intro h
    rcases H.row with ⟨g, -, -⟩ | ⟨-, g, -⟩
    swap
    · rw [h, abs_zero] at g; norm_num at g
    have hlh := m j (j + 1) (by omega) (by omega)
    rw [← bl, ← bh] at hlh
    have r1 := H.red _ le_rfl hlh
    have r2 := H.red _ hlh le_rfl
    rw [g, mul_one] at r1 r2
    by_contra hc
    rcases (by omega : j ≤ 151 ∨ 154 ≤ j) with h1 | h1
    · have := m j 151 h1 (by norm_num)
      rw [← bl] at this
      have t := this.trans_lt v151
      linarith only [(abs_le.1 r1).1, t]
    · have := m 155 (j + 1) (by omega) (by omega)
      rw [← bh] at this
      have t := v155.trans_le this
      linarith only [(abs_le.1 r2).2, t]

/-- The cells around `1` end well inside `3/1024`. -/
theorem one_cell {j : ℕ} (h : j = 152 ∨ j = 153) {z : ℝ} (h1 : (cLo j : ℝ) ≤ z) (h2 : z ≤ cHi j) :
    |z - 1| ≤ 27 / 10000 := by
  rw [cLo, ← wordAbs_eq] at h1
  rw [cHi, ← wordAbs_eq] at h2
  have hoff : wOff = 4604484950273206955 := rfl
  rcases h with rfl | rfl <;> rw [hoff] at h1 h2 <;> unfold wordAbs at h1 h2 <;> norm_num at h1 h2 <;>
    rw [abs_le] <;> constructor <;> linarith only [h1, h2]

end Mathri.Pow.F64.Dd
