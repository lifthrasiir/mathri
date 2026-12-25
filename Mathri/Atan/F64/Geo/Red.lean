/-
The cell the binary64 programs on `x·S(x²)` read (`Mathri.Atan.Geo.rowJ`), and the reduced argument:
the row is that of a cell of `x²` (`red_spec`), `t = fma(x, x, -w)` rounds `x² - w` once (`red_t`).
-/
module

public import Mathri.Atan.F64.Geo.Fn
public import Mathri.Atan.Geo.Cells
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The number of rows: a row is the exponent of `u` and its 4 leading bits, modulo this. -/
def nR (asn : Bool) : ℕ := if asn then 128 else 256

/-- The row of the cell `p`. -/
def rowOf (asn : Bool) (p : ℕ) : ℕ :=
  if asn then ((1022 - p / 16) * 16 + (15 - p % 16)) % 128 else ((1023 + p / 16) * 16 + p % 16) % 256

private theorem rowJ_toNat (asn : Bool) (y : Binary64) :
    (rowJ asn y).toNat = ExecFloat.Binary.toNatBits y / 2 ^ 48 % nR asn := by
  unfold rowJ
  cases asn
  · rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (toNatBits_lt64 y), Nat.shiftRight_eq_div_pow,
      show (mask false).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [nR, Bool.false_eq_true, ↓reduceIte]; omega
  · rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (toNatBits_lt64 y), Nat.shiftRight_eq_div_pow,
      show (mask true).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [nR, ↓reduceIte]; omega

private theorem w_one : Fin64 (SL.word 0x3ff0000000000000) ∧ val (SL.word 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [show SL.word _ = _ from rfl, this.2]; norm_num⟩

private theorem w_pred : Fin64 (SL.word 0x3fefffffffffffff) ∧
    val (SL.word 0x3fefffffffffffff) = 1 - 1 / 2 ^ 53 := by
  have := of_decodes (w := 0x3fefffffffffffff) (q := 1 - 1 / 2 ^ 53) (by decide +kernel)
  exact ⟨this.1, by rw [show SL.word _ = _ from rfl, this.2]; norm_num⟩

/-- The word of a `y` in a binade `[2^e, 2^(e+1))`, taken apart. -/
private theorem word_parts {y : Binary64} (fy : Fin64 y) {e : ℤ} (he : -100 ≤ e) (he2 : e ≤ 100)
    (h1 : (2 : ℝ) ^ e ≤ val y) (h2 : val y < 2 ^ (e + 1)) :
    ∃ i : ℕ, ∃ f : ℝ, i < 16 ∧ 0 ≤ f ∧ f < 1 ∧ val y = 2 ^ e * (16 + i + f) / 16 ∧
      ((ExecFloat.Binary.toNatBits y / 2 ^ 48 : ℕ) : ℤ) = (e + 1023) * 16 + i := by
  obtain ⟨n1, n2, hv⟩ := pos_word fy (le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) h1)
  set n := ExecFloat.Binary.toNatBits y
  obtain ⟨b1, b2⟩ := wordAbs_bounds n
  rw [← hv] at b1 b2
  have g1 : e < ((n / 2 ^ 52 : ℕ) : ℤ) - 1022 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h1.trans_lt b2)
  have g2 : ((n / 2 ^ 52 : ℕ) : ℤ) - 1023 < e + 1 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (b1.trans_lt h2)
  have hE : ((n / 2 ^ 52 : ℕ) : ℤ) = e + 1023 := by omega
  refine ⟨n % 2 ^ 52 / 2 ^ 48, ((n % 2 ^ 48 : ℕ) : ℝ) / 2 ^ 48, by omega, by positivity, ?_, ?_, by omega⟩
  · rw [div_lt_one (by positivity)]; exact_mod_cast Nat.mod_lt n (by norm_num)
  · rw [hv]; unfold wordAbs
    have hF : n % 2 ^ 52 = n % 2 ^ 52 / 2 ^ 48 * 2 ^ 48 + n % 2 ^ 48 := by omega
    rw [hE, show e + 1023 - 1075 = e + (-52) by ring, zpow_add₀ (by norm_num)]
    generalize n % 2 ^ 52 / 2 ^ 48 = i at hF
    rw [hF]; push_cast
    rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]
    field_simp; ring

/-- The cells of the binary64 programs. -/
structure Std (A : Anch) : Prop where
  b : A.b = 4
  nb : A.nb = if A.asn then 8 else 16

theorem Std.N {A : Anch} (h : Std A) : A.N = nR A.asn := by
  unfold Anch.N nR; rw [h.b, h.nb]; split_ifs <;> norm_num

theorem Std.le {A : Anch} (h : Std A) : A.N ≤ 256 := by rw [h.N]; unfold nR; split_ifs <;> norm_num

/-- The upper end of the range, on `x²`. -/
noncomputable def xMax (asn : Bool) : ℝ := if asn then 1 - 1 / 2 ^ 8 - 1 / 2 ^ 20 else 65535 - 1 / 2

/-- The cell of an `atan` input, from a `y` close to `1 + x²`. -/
theorem cell_atan {A : Anch} (hA : Std A) (has : A.asn = false) {x : ℝ} (hx : x ^ 2 ≤ 65535 - 1 / 2)
    {y : Binary64} (fy : Fin64 y) (hy1 : 1 ≤ val y) (e1 : -((1 + x ^ 2) / 2 ^ 50) ≤ val y - (1 + x ^ 2))
    (e2 : val y - (1 + x ^ 2) ≤ (1 + x ^ 2) / 2 ^ 50) :
    ∃ p < A.N, A.In p (x ^ 2) ∧ (rowJ A.asn y).toNat = rowOf A.asn p := by
  have hsq := sq_nonneg x
  have hy2 : val y < 65536 := by linarith only [e2, hx, hsq]
  obtain ⟨e, he1, he2⟩ : ∃ e : ℤ, (2 : ℝ) ^ e ≤ val y ∧ val y < 2 ^ (e + 1) :=
    exists_mem_Ico_zpow (by linarith only [hy1]) (by norm_num : (1 : ℝ) < 2)
  have g1 : 0 < e + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
    (by rw [zpow_zero]; exact hy1.trans_lt he2)
  have g2 : e < 16 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
    (by refine he1.trans_lt (hy2.trans_le ?_); norm_num)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = k := ⟨e.toNat, by omega⟩
  obtain ⟨i, f, hi, f0, f1', hyv, hw⟩ := word_parts fy (by omega) (by omega) he1 he2
  have hk : k < 16 := by omega
  have hd : (16 * k + i) / 16 = k := by omega
  have hm : (16 * k + i) % 16 = i := by omega
  refine ⟨16 * k + i, by rw [hA.N, has]; simp only [nR, Bool.false_eq_true, ↓reduceIte]; omega, ?_, ?_⟩
  · have hC : (A.C (16 * k + i) : ℝ) / 2 ^ A.S = (2 ^ k * (33 + 2 * i) - 32) / 32 := by
      have h32 : 32 ≤ 2 ^ k * (33 + 2 * i) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
      unfold Anch.C Anch.C0 Anch.S Anch.s0 Anch.H0
      simp only [has, hA.b, Bool.false_eq_true, ↓reduceIte]
      norm_num only [hd, hm]
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_sub h32]
      push_cast; ring
    have hH : (A.H (16 * k + i) : ℝ) / 2 ^ A.S = 2 ^ k / 32 * (1 + 1 / 1024) := by
      unfold Anch.H Anch.S Anch.s0 Anch.H0
      simp only [has, hA.b, Bool.false_eq_true, ↓reduceIte]
      norm_num only [hd, hm]
      push_cast; ring
    unfold Anch.In
    rw [hC, hH]
    rw [zpow_natCast] at hyv
    have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have c1 := mul_le_mul_of_nonneg_left f1'.le (by positivity : (0 : ℝ) ≤ 2 ^ k)
    have c2 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ k) f0
    have e' : (2 : ℝ) ^ k * (16 + i + f) / 16 = 2 ^ k + 2 ^ k * i / 16 + 2 ^ k * f / 16 := by ring
    rw [e'] at hyv
    rw [abs_le]
    constructor <;> linarith only [e1, e2, hyv, c1, c2, hk1, hx]
  · rw [rowJ_toNat]
    simp only [rowOf, nR, has, Bool.false_eq_true, ↓reduceIte, hd, hm]
    omega

/-- The cell of an `asin` input, from a `y < 1` close to `1 - x²`. -/
theorem cell_asin {A : Anch} (hA : Std A) (has : A.asn = true) {x : ℝ} (hx : x ^ 2 ≤ 1 - 1 / 2 ^ 8 - 1 / 2 ^ 20)
    {y : Binary64} (fy : Fin64 y) (hy1 : val y < 1) (e1 : -(1 / 2 ^ 50) ≤ val y - (1 - x ^ 2))
    (e2 : val y - (1 - x ^ 2) ≤ 1 / 2 ^ 50) :
    ∃ p < A.N, A.In p (x ^ 2) ∧ (rowJ A.asn y).toNat = rowOf A.asn p := by
  have hsq := sq_nonneg x
  have hnb : A.nb = 8 := by have := hA.nb; rwa [has] at this
  have hy2 : 1 / 2 ^ 8 ≤ val y := by linarith only [e1, hx, hsq]
  obtain ⟨e, he1, he2⟩ : ∃ e : ℤ, (2 : ℝ) ^ e ≤ val y ∧ val y < 2 ^ (e + 1) :=
    exists_mem_Ico_zpow (by linarith only [hy2]) (by norm_num : (1 : ℝ) < 2)
  have g1 : -8 < e + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
    (by refine lt_of_le_of_lt ?_ (hy2.trans_lt he2); norm_num)
  have g2 : e < 0 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
    (by rw [zpow_zero]; exact he1.trans_lt hy1)
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < 8 ∧ e = (k : ℤ) - 8 := ⟨(e + 8).toNat, by omega, by omega⟩
  obtain ⟨i, f, hi, f0, f1', hyv, hw⟩ := word_parts fy (by omega) (by omega) he1 he2
  have hd : (16 * (7 - k) + (15 - i)) / 16 = 7 - k := by omega
  have hm : (16 * (7 - k) + (15 - i)) % 16 = 15 - i := by omega
  have h7 : 7 - (7 - k) = k := by omega
  refine ⟨16 * (7 - k) + (15 - i), by rw [hA.N, has]; simp only [nR, ↓reduceIte]; omega, ?_, ?_⟩
  · have h63 : 63 - 2 * (15 - i) = 33 + 2 * i := by omega
    have hk2 : 2 ^ k * (33 + 2 * i) ≤ 8192 := by
      calc 2 ^ k * (33 + 2 * i) ≤ 2 ^ 7 * 64 :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) (by omega)
        _ = 8192 := by norm_num
    have hC : (A.C (16 * (7 - k) + (15 - i)) : ℝ) / 2 ^ A.S = 1 - 2 ^ k * (33 + 2 * i) / 8192 := by
      unfold Anch.C Anch.C0 Anch.S Anch.s0 Anch.H0
      simp only [has, hA.b, hnb, ↓reduceIte]
      norm_num only [hd, hm, h7, h63]
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_sub hk2]
      push_cast; ring
    have hH : (A.H (16 * (7 - k) + (15 - i)) : ℝ) / 2 ^ A.S = 2 ^ k / 8192 * (1 + 1 / 1024) := by
      unfold Anch.H Anch.S Anch.s0 Anch.H0
      simp only [has, hA.b, hnb, ↓reduceIte]
      norm_num only [hd, hm, h7]
      push_cast; ring
    unfold Anch.In
    rw [hC, hH]
    rw [zpow_sub₀ (by norm_num), zpow_natCast] at hyv
    have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have c1 := mul_le_mul_of_nonneg_left f1'.le (by positivity : (0 : ℝ) ≤ 2 ^ k)
    have c2 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ k) f0
    have e' : (2 : ℝ) ^ k / 2 ^ (8 : ℤ) * (16 + i + f) / 16 =
        (16 * 2 ^ k + 2 ^ k * i + 2 ^ k * f) / 4096 := by norm_num; ring
    rw [e'] at hyv
    rw [abs_le]
    constructor <;> linarith only [e1, e2, hyv, c1, c2, hk1, hx, hsq]
  · rw [rowJ_toNat]
    simp only [rowOf, nR, has, ↓reduceIte, hd, hm]
    omega

/-- **The reduction**: the row read is that of a cell of `x²`. -/
theorem red_spec {A : Anch} (hA : Std A) {x : Binary64} (fx : Fin64 x) (hx : val x ^ 2 ≤ xMax A.asn) :
    ∃ p < A.N, A.In p (val x ^ 2) ∧ (rowJ A.asn (uF A.asn x)).toNat = rowOf A.asn p := by
  have hsq := sq_nonneg (val x)
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : η ≤ 1 / 2 ^ 60 := by norm_num [η]
  have hbig : (65536 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    calc (65536 : ℝ) = 2 ^ (16 : ℤ) := by norm_num
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  cases has : A.asn with
  | false =>
    rw [has] at hx
    simp only [xMax, Bool.false_eq_true, ↓reduceIte] at hx
    obtain ⟨f1, v1⟩ := w_one
    have hR : val x * val x + val (SL.word 0x3ff0000000000000) = 1 + val x ^ 2 := by rw [v1]; ring
    have fu : Fin64 (uF false x) := by
      simp only [uF, Bool.false_eq_true, ↓reduceIte]
      exact fma_fin fx fx f1 (by
        rw [hR, abs_of_nonneg (by positivity)]; linarith only [hx, hbig])
    have vu : val (uF false x) = Model.roundAt fmt (1 + val x ^ 2) := by
      rw [← hR]; exact fma_val fu
    have eu := roundAt_err (1 + val x ^ 2)
    have lu := round_nearest (v1 ▸ onGrid_val f1 : OnGrid 1) (1 + val x ^ 2)
    rw [← vu] at eu lu
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + val x ^ 2), hu] at eu
    set y := uF false x
    obtain ⟨e1, e2⟩ := abs_le.1 eu
    have hy1 : 1 ≤ val y := by
      by_contra hc
      rw [abs_of_neg (by linarith only [hc, hsq]), abs_of_nonpos (by linarith only [hsq])] at lu
      linarith only [lu, hc]
    exact has ▸ cell_atan hA has hx fu hy1 (by linarith only [e1, hsq, hη]) (by linarith only [e2, hsq, hη])
  | true =>
    rw [has] at hx
    simp only [xMax, ↓reduceIte] at hx
    obtain ⟨f1, v1⟩ := w_pred
    have hR : val (-x) * val x + val (SL.word 0x3fefffffffffffff) = 1 - 1 / 2 ^ 53 - val x ^ 2 := by
      rw [v1, val_neg fx]; ring
    have hR0 : 0 ≤ 1 - 1 / 2 ^ 53 - val x ^ 2 := by linarith only [hx]
    have fu : Fin64 (uF true x) := by
      simp only [uF, ↓reduceIte]
      exact fma_fin (neg_fin fx) fx f1 (by
        rw [hR, abs_of_nonneg hR0]; linarith only [hsq, hbig])
    have vu : val (uF true x) = Model.roundAt fmt (1 - 1 / 2 ^ 53 - val x ^ 2) := by
      rw [← hR]; exact fma_val fu
    have eu := roundAt_err (1 - 1 / 2 ^ 53 - val x ^ 2)
    have lu := round_nearest (onGrid_val f1) (1 - 1 / 2 ^ 53 - val x ^ 2)
    rw [← vu] at eu lu
    rw [v1] at lu
    rw [abs_of_nonneg hR0, hu] at eu
    set y := uF true x
    obtain ⟨e1, e2⟩ := abs_le.1 eu
    have hy1 : val y < 1 := by
      by_contra hc
      rw [abs_of_nonneg (by linarith only [hc, hsq]), abs_of_nonneg (by linarith only [hsq])] at lu
      linarith only [lu, hc]
    exact has ▸ cell_asin hA has hx fu hy1 (by linarith only [e1, hsq, hη, hx]) (by linarith only [e2, hsq, hη, hx])

/-- **The reduced argument** rounds once. -/
theorem red_t {x : Binary64} (fx : Fin64 x) (hx : val x ^ 2 ≤ 65536) {w : Binary64} (fw : Fin64 w)
    (hw : |val w| ≤ 65536) :
    Fin64 (ExecFloat.Binary.fma x x (-w)) ∧
      |val (ExecFloat.Binary.fma x x (-w)) - (val x ^ 2 - val w)| ≤ u * |val x ^ 2 - val w| + η := by
  have e : val x * val x + val (-w) = val x ^ 2 - val w := by rw [val_neg fw]; ring
  have f : Fin64 (ExecFloat.Binary.fma x x (-w)) := fma_fin fx fx (neg_fin fw) (by
    rw [e]
    have h2 : (131072 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
      calc (131072 : ℝ) = 2 ^ (17 : ℤ) := by norm_num
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have := abs_sub (val x ^ 2) (val w)
    rw [abs_of_nonneg (sq_nonneg (val x))] at this
    linarith only [this, hx, hw, h2])
  refine ⟨f, ?_⟩
  rw [fma_val f, e]
  exact roundAt_err _

end Mathri.Atan.Geo
