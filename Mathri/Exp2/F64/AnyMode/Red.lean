/-
The reduction and the table lookup of the binary64 `exp2` program of every rounding mode
(`Mathri.Exp2.anyTQ`): for a finite binary64 `x` with `|x| < 1000` and any mode `m`,

    s = x + SH  is  SH + n/512  with  |x - n/512| ≤ 2^-9  (`SH = 1.5·2^43`)
    r = x - (s - SH)  is  x - n/512  rounded in `m`, so `|r| ≤ 2^-9`

(`any_red`; `x - n/512` is not a binary64 for tiny `x` and `n = ±1`), and the word of `s` gives
`t = 2^k·Th[j]` and `tr = Trel[j]` for `n = 512·k + j` (`anyT_spec`).
-/
module

public import Mathri.Exp2.F64.AnyMode.Fn
public import Mathri.Exp2.F64.AnyMode.Table
public import Mathri.F64.Mode
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

theorem wSH43_spec : Fin64 (d64 wSH43) ∧ val (d64 wSH43) = 13194139533312 := by
  have := of_decodes (w := wSH43) (q := 13194139533312) (by decide +kernel)
  exact_mod_cast this

private theorem grid512 (a : ℤ) (ha : |a| < 2 ^ 53) : OnGrid ((a : ℝ) / 512) :=
  ⟨a, -9, by rw [show (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 by norm_num]; ring, ha, by norm_num⟩

set_option maxHeartbeats 1000000 in
/-- **The reduction**, in any mode. -/
theorem any_red (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1000) :
    ∃ n : ℤ, -512000 ≤ n ∧ n ≤ 512000 ∧ |val x - n / 512| ≤ 1 / 512 ∧
      Fin64 (anyR m x) ∧ |val (anyR m x)| ≤ 1 / 512 ∧
      |val (anyR m x) - (val x - n / 512)| ≤ 2 * u * (1 / 512) + 2 * η ∧
      (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add x (d64 wSH43) m) : ℤ) % 4503599627370496 =
        2251799813685248 + n := by
  set X := val x with hXd
  obtain ⟨hX1, hX2⟩ := abs_lt.1 hxa
  obtain ⟨hSf, hSv⟩ := wSH43_spec
  have h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) := by norm_cast
  -- s
  obtain ⟨hsf, hsv⟩ := addM_spec m hx hSf (by
    rw [hSv, abs_of_nonneg (by linarith only [hX1]), h1023]; norm_num; linarith only [hX2])
  rw [hSv] at hsv
  set s := ExecFloat.Binary.add x (d64 wSH43) m
  -- the neighbours of `X` in the grid of `1/512`
  set n0 : ℤ := ⌊512 * X⌋ with hn0
  have hn0a : (n0 : ℝ) ≤ 512 * X := Int.floor_le _
  have hn0b : 512 * X < n0 + 1 := Int.lt_floor_add_one _
  have hn0lo : -512001 < n0 := by
    have : (-512001 : ℝ) < n0 := by linarith only [hn0b, hX1]
    exact_mod_cast this
  have hn0hi : n0 < 512000 := by
    have : (n0 : ℝ) < 512000 := by linarith only [hn0a, hX2]
    exact_mod_cast this
  have hSH : (13194139533312 : ℝ) = (6755399441055744 : ℤ) / 512 := by norm_num
  have g0 : OnGrid (13194139533312 + (n0 : ℝ) / 512) := by
    have := grid512 (6755399441055744 + n0) (by rw [abs_lt]; constructor <;> omega)
    convert this using 1; push_cast; ring
  have g1 : OnGrid (13194139533312 + ((n0 + 1 : ℤ) : ℝ) / 512) := by
    have := grid512 (6755399441055744 + (n0 + 1)) (by rw [abs_lt]; constructor <;> omega)
    convert this using 1; push_cast; ring
  obtain ⟨hs0, hs1⟩ := roundAtM_between m g0 g1
    (by linarith only [hn0a] : 13194139533312 + (n0 : ℝ) / 512 ≤ X + 13194139533312)
    (by push_cast; linarith only [hn0b])
  rw [← hsv] at hs0 hs1
  -- `s` is a multiple of `1/512`
  have hsbig : (2 : ℝ) ^ (43 : ℤ) ≤ |val s| := by
    have : (-512001 : ℝ) < n0 := by exact_mod_cast hn0lo
    rw [abs_of_nonneg (by linarith only [hs0, this])]
    norm_num; linarith only [hs0, this]
  obtain ⟨M, hM⟩ := exists_int_of_le (onGrid_val hsf) 43 hsbig
  rw [show (43 : ℤ) - 52 = -9 by norm_num, show (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 by norm_num] at hM
  set n : ℤ := M - 6755399441055744 with hnd
  have hsn : val s = 13194139533312 + n / 512 := by rw [hM, hnd]; push_cast; ring
  have hn0n : n0 ≤ n := by
    have : (n0 : ℝ) ≤ n := by rw [hsn] at hs0; linarith only [hs0]
    exact_mod_cast this
  have hnn0 : n ≤ n0 + 1 := by
    have : (n : ℝ) ≤ n0 + 1 := by rw [hsn] at hs1; push_cast at hs1; linarith only [hs1]
    exact_mod_cast this
  have hnX : |X - n / 512| ≤ 1 / 512 := by
    have a1 : (n0 : ℝ) ≤ n := by exact_mod_cast hn0n
    have a2 : (n : ℝ) ≤ n0 + 1 := by exact_mod_cast hnn0
    rw [abs_le]; constructor <;> linarith only [a1, a2, hn0a, hn0b]
  have hn1 : -512000 ≤ n := by omega
  have hn2 : n ≤ 512000 := by omega
  have hn1r : (-512000 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn2r : (n : ℝ) ≤ 512000 := by exact_mod_cast hn2
  -- s - SH = n/512, exactly
  obtain ⟨hdf, hdv⟩ := subM_exact m hsf hSf (by
    rw [hsn, hSv, show (13194139533312 : ℝ) + n / 512 - 13194139533312 = n / 512 by ring, h1023,
      abs_le]
    constructor <;> norm_num <;> linarith only [hn1r, hn2r])
    (by rw [hsn, hSv, show (13194139533312 : ℝ) + n / 512 - 13194139533312 = n / 512 by ring]
        exact grid512 n (by rw [abs_lt]; constructor <;> omega))
  rw [hsn, hSv, show (13194139533312 : ℝ) + n / 512 - 13194139533312 = n / 512 by ring] at hdv
  -- r = x - n/512, rounded
  have hb : |X - val (ExecFloat.Binary.sub s (d64 wSH43) m)| ≤ 2 ^ (1023 : ℤ) := by
    rw [hdv]; refine hnX.trans ?_; rw [h1023]; norm_num
  obtain ⟨hrf, hrv⟩ := subM_spec m hx hdf hb
  rw [hdv] at hrv
  have hrf' : Fin64 (anyR m x) := hrf
  have hrv' : val (anyR m x) = Model.roundAt fmt (X - n / 512) m := hrv
  have gm : OnGrid (-(1 / 512 : ℝ)) := by
    have := grid512 (-1) (by norm_num); convert this using 1; push_cast; ring
  have gp : OnGrid (1 / 512 : ℝ) := by
    have := grid512 1 (by norm_num); convert this using 1; push_cast; ring
  obtain ⟨hr0, hr1⟩ := roundAtM_between m gm gp (abs_le.1 hnX).1 (abs_le.1 hnX).2
  have hre := roundAtM_err m (X - n / 512)
  have hu0 : 0 ≤ 2 * u := by unfold u; positivity
  -- the low bits of s
  have hbits := toNatBits_mod_normal s hsf (6755399441055744 + n) (-9)
    (by rw [hsn, show (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 by norm_num]; push_cast; ring)
    (by omega) (by omega) (by norm_num)
  refine ⟨n, hn1, hn2, hnX, hrf', ?_, ?_, ?_⟩
  · rw [hrv', abs_le]; exact ⟨hr0, hr1⟩
  · rw [hrv']
    exact hre.trans (by linarith only [mul_le_mul_of_nonneg_left hnX hu0])
  · rw [hbits]; ring

set_option maxHeartbeats 1000000 in
/-- The reduction of a real `X`: `s = X + SH` rounded in any mode is `SH + n/512` with
`|X - n/512| ≤ 2^-9`, and `s - SH = n/512` exactly (`exp`'s program of every mode, where `X` is
`x/log 2` rounded). -/
theorem grid_red (m : Mode) {X : ℝ} (hxa : |X| < 1000) {s : Binary64} (hsf : Fin64 s)
    (hsv : val s = Model.roundAt fmt (X + 13194139533312) m) :
    ∃ n : ℤ, -512000 ≤ n ∧ n ≤ 512000 ∧ |X - n / 512| ≤ 1 / 512 ∧
      Fin64 (ExecFloat.Binary.sub s (d64 wSH43) m) ∧
      val (ExecFloat.Binary.sub s (d64 wSH43) m) = n / 512 ∧
      (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + n := by
  obtain ⟨hX1, hX2⟩ := abs_lt.1 hxa
  obtain ⟨hSf, hSv⟩ := wSH43_spec
  have h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) := by norm_cast
  set n0 : ℤ := ⌊512 * X⌋ with hn0
  have hn0a : (n0 : ℝ) ≤ 512 * X := Int.floor_le _
  have hn0b : 512 * X < n0 + 1 := Int.lt_floor_add_one _
  have hn0lo : -512001 < n0 := by
    have : (-512001 : ℝ) < n0 := by linarith only [hn0b, hX1]
    exact_mod_cast this
  have hn0hi : n0 < 512000 := by
    have : (n0 : ℝ) < 512000 := by linarith only [hn0a, hX2]
    exact_mod_cast this
  have g0 : OnGrid (13194139533312 + (n0 : ℝ) / 512) := by
    have := grid512 (6755399441055744 + n0) (by rw [abs_lt]; constructor <;> omega)
    convert this using 1; push_cast; ring
  have g1 : OnGrid (13194139533312 + ((n0 + 1 : ℤ) : ℝ) / 512) := by
    have := grid512 (6755399441055744 + (n0 + 1)) (by rw [abs_lt]; constructor <;> omega)
    convert this using 1; push_cast; ring
  obtain ⟨hs0, hs1⟩ := roundAtM_between m g0 g1
    (by linarith only [hn0a] : 13194139533312 + (n0 : ℝ) / 512 ≤ X + 13194139533312)
    (by push_cast; linarith only [hn0b])
  rw [← hsv] at hs0 hs1
  have hsbig : (2 : ℝ) ^ (43 : ℤ) ≤ |val s| := by
    have : (-512001 : ℝ) < n0 := by exact_mod_cast hn0lo
    rw [abs_of_nonneg (by linarith only [hs0, this])]
    norm_num; linarith only [hs0, this]
  obtain ⟨M, hM⟩ := exists_int_of_le (onGrid_val hsf) 43 hsbig
  rw [show (43 : ℤ) - 52 = -9 by norm_num, show (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 by norm_num] at hM
  set n : ℤ := M - 6755399441055744 with hnd
  have hsn : val s = 13194139533312 + n / 512 := by rw [hM, hnd]; push_cast; ring
  have hn0n : n0 ≤ n := by
    have : (n0 : ℝ) ≤ n := by rw [hsn] at hs0; linarith only [hs0]
    exact_mod_cast this
  have hnn0 : n ≤ n0 + 1 := by
    have : (n : ℝ) ≤ n0 + 1 := by rw [hsn] at hs1; push_cast at hs1; linarith only [hs1]
    exact_mod_cast this
  have hnX : |X - n / 512| ≤ 1 / 512 := by
    have a1 : (n0 : ℝ) ≤ n := by exact_mod_cast hn0n
    have a2 : (n : ℝ) ≤ n0 + 1 := by exact_mod_cast hnn0
    rw [abs_le]; constructor <;> linarith only [a1, a2, hn0a, hn0b]
  have hn1 : -512000 ≤ n := by omega
  have hn2 : n ≤ 512000 := by omega
  have hn1r : (-512000 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn2r : (n : ℝ) ≤ 512000 := by exact_mod_cast hn2
  obtain ⟨hdf, hdv⟩ := subM_exact m hsf hSf (by
    rw [hsn, hSv, show (13194139533312 : ℝ) + n / 512 - 13194139533312 = n / 512 by ring, h1023,
      abs_le]
    constructor <;> norm_num <;> linarith only [hn1r, hn2r])
    (by rw [hsn, hSv, show (13194139533312 : ℝ) + n / 512 - 13194139533312 = n / 512 by ring]
        exact grid512 n (by rw [abs_lt]; constructor <;> omega))
  rw [hsn, hSv, show (13194139533312 : ℝ) + n / 512 - 13194139533312 = n / 512 by ring] at hdv
  have hbits := toNatBits_mod_normal s hsf (6755399441055744 + n) (-9)
    (by rw [hsn, show (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 by norm_num]; push_cast; ring)
    (by omega) (by omega) (by norm_num)
  refine ⟨n, hn1, hn2, hnX, hdf, hdv, ?_⟩
  rw [hbits]; ring

/-- The index and the power of two read off the word `w` of `s`: `n = 512·k + j`. -/
theorem any_bits (w : ℕ) (hw : w < 2 ^ 64) (n : ℤ)
    (hmod : (w : ℤ) % 4503599627370496 = 2251799813685248 + n) :
    ∃ k : ℤ, ∃ j : ℕ, j < 512 ∧ n = 512 * k + j ∧ w % 512 = j ∧
      ((BitVec.ofNat 64 w) >>> 9) <<< 52 = BitVec.ofInt 64 (k * 2 ^ 52) := by
  have ha : (((BitVec.ofNat 64 w) >>> 9) <<< 52).toNat = (w / 512 % 4096) * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      show 2 ^ 64 = 4096 * 2 ^ 52 by norm_num, Nat.mul_mod_mul_right]
  refine ⟨(n - (w % 512 : ℕ)) / 512, w % 512, Nat.mod_lt _ (by norm_num), by omega, rfl, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [ha, BitVec.toNat_ofInt]
  push_cast
  omega

private theorem any_idx_nat (w : ℕ) :
    (((BitVec.ofNat 64 w &&& 511#64) <<< 1).setWidth 32).toNat % 1024 = 2 * (w % 512) := by
  have h1 : (BitVec.ofNat 64 w &&& 511#64).toNat = w % 512 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    have : (511#64).toNat = 2 ^ 9 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have h2 : ((BitVec.ofNat 64 w &&& 511#64) <<< 1).toNat = 2 * (w % 512) := by
    rw [BitVec.toNat_shiftLeft, h1]
    simp only [Nat.shiftLeft_eq]
    omega
  rw [BitVec.toNat_setWidth, h2]
  omega

private theorem any_idx1_nat (w : ℕ) :
    ((((BitVec.ofNat 64 w &&& 511#64) <<< 1) + 1#64).setWidth 32).toNat % 1024 =
      2 * (w % 512) + 1 := by
  have h1 : (BitVec.ofNat 64 w &&& 511#64).toNat = w % 512 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    have : (511#64).toNat = 2 ^ 9 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have h2 : (((BitVec.ofNat 64 w &&& 511#64) <<< 1) + 1#64).toNat = 2 * (w % 512) + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, h1]
    simp only [Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_setWidth, h2]
  omega

set_option maxRecDepth 100000 in
/-- Table lookup `t = 2^k·Th[j]` and `tr = Trel[j]` from the word `w` of `s`. -/
theorem anyT_spec {T : List (BitVec 64)} (htab : anyTabOK T = true) (w : ℕ) (hw : w < 2 ^ 64)
    (n : ℤ) (hn1 : -512000 ≤ n) (hn2 : n ≤ 512000)
    (hmod : (w : ℤ) % 4503599627370496 = 2251799813685248 + n) :
    ∃ k : ℤ, ∃ j : ℕ, j < 512 ∧ n = 512 * k + j ∧ -1000 ≤ k ∧ k ≤ 1000 ∧
      Fin64 (anyTF T (BitVec.ofNat 64 w)) ∧ Fin64 (anyTrF T (BitVec.ofNat 64 w)) ∧
      val (anyTF T (BitVec.ofNat 64 w)) = val (tabW T (2 * j)) * 2 ^ k ∧
      anyTrF T (BitVec.ofNat 64 w) = tabW T (2 * j + 1) ∧
      1 ≤ val (tabW T (2 * j)) ∧ val (tabW T (2 * j)) ≤ 1998 / 1000 ∧
      |val (tabW T (2 * j + 1))| ≤ 1 / 2 ^ 53 ∧
      |val (tabW T (2 * j)) * (1 + val (tabW T (2 * j + 1))) - (2 : ℝ) ^ ((j : ℝ) / 512)| ≤
        val (tabW T (2 * j)) * (1 + val (tabW T (2 * j + 1))) / 2 ^ 64 := by
  obtain ⟨k, j, hj, hn, hjw, hsc⟩ := any_bits w hw n hmod
  obtain ⟨hlen, hT⟩ := anyTab_spec htab
  obtain ⟨fh, fr, h1, h2, h3, -, hTj⟩ := hT j hj
  have hk1 : -1000 ≤ k := by omega
  have hk2 : k ≤ 1000 := by omega
  have htw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tabW T (2 * j))) = T.getD (2 * j) 0 := by
    unfold tabW
    rw [toNatBits_ofNatBits_lt _ (BitVec.isLt _)]
    apply BitVec.eq_of_toNat_eq
    simp
  have ht : anyTF T (BitVec.ofNat 64 w) = ExecFloat.Binary.ofNatBits (BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits (tabW T (2 * j))) + BitVec.ofInt 64 (k * 2 ^ 52)).toNat := by
    simp only [anyTF, hlen, any_idx_nat, hjw, hsc, htw]
  have htr : anyTrF T (BitVec.ofNat 64 w) = tabW T (2 * j + 1) := by
    simp only [anyTrF, tabW, hlen, any_idx1_nat, hjw]
  have hk0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hkp := two_zpow_pos k
  have hk3 : (2 : ℝ) * 2 ^ k < 2 ^ (1024 : ℤ) := by
    have : (2 : ℝ) ^ (k + 1) < 2 ^ (1024 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
    rwa [zpow_add₀ (by norm_num), zpow_one, mul_comm] at this
  obtain ⟨ft, vt⟩ := scale_word fh k (le_trans m1022_le (by linarith only [h1]))
    (le_trans hk0 (le_mul_of_one_le_left hkp.le h1))
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [h2]) hkp.le) hk3)
  rw [← ht] at ft vt
  exact ⟨k, j, hj, hn, hk1, hk2, ft, htr ▸ fr, vt, htr, h1, h2, h3, hTj⟩

end Mathri.Exp2
