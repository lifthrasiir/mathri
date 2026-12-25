/-
The cell the binary32 programs on `x·S(x²)` read (`Mathri.Atan.Geo32.rowJ`), and the reduced argument:
the row is that of a cell of `x²` (`red_spec`), `t = fma(x, x, -w)` rounds `x² - w` once (`red_t`).
As `Mathri.Atan.F64.Geo.Red`, with 16 cells for each of 16 binades of `1 + x²`, or of 8 of `1 - x²`.
-/
module

public import Mathri.Atan.F32.Geo.Fn
public import Mathri.Atan.Geo.Cells
public import Mathri.F32.EFT
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Atan.Geo32

open Mathri.F32 Mathri.Atan.Geo FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The number of rows: a row is the exponent of `u` and its 4 leading bits, modulo this. -/
def nR (asn : Bool) : ℕ := if asn then 128 else 256

/-- The row of the cell `p`. -/
def rowOf (asn : Bool) (p : ℕ) : ℕ := if asn then (111 + 128 - p) % 128 else (240 + p) % 256

/-- The cell of a row. -/
def cellOf (asn : Bool) (r : ℕ) : ℕ := if asn then (111 + 128 - r) % 128 else (r + 16) % 256

theorem cellOf_rowOf (asn : Bool) {p : ℕ} (hp : p < nR asn) :
    rowOf asn p < nR asn ∧ cellOf asn (rowOf asn p) = p := by
  unfold nR at *; unfold rowOf cellOf
  cases asn <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢ <;> omega

theorem rowJ_toNat (asn : Bool) (y : Binary32) :
    (rowJ asn y).toNat = ExecFloat.Binary.toNatBits y / 2 ^ 19 % nR asn := by
  unfold rowJ
  cases asn
  · rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, wordOf_toNat, Nat.shiftRight_eq_div_pow,
      show (mask false).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rfl
  · rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, wordOf_toNat, Nat.shiftRight_eq_div_pow,
      show (mask true).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rfl

private theorem w_one : Fin32 (word 0x3f800000) ∧ val (word 0x3f800000) = 1 := by
  have := of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem w_pred : Fin32 (word 0x3f7fffff) ∧ val (word 0x3f7fffff) = 1 - 1 / 2 ^ 24 := by
  have := of_decodes (w := 0x3f7fffff) (q := 1 - 1 / 2 ^ 24) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

/-- A positive value and its word. -/
private theorem pos_word {y : Binary32} (fy : Fin32 y) (h : (2 : ℝ) ^ (-100 : ℤ) ≤ val y) :
    val y = wordAbs32 (ExecFloat.Binary.toNatBits y) := by
  have hp : 0 < val y := (two_zpow_pos _).trans_le h
  have hs : ExecFloat.Binary.toNatBits y < 2 ^ 31 := by
    by_contra hc
    have := (val_word_sign y fy).2.1 (by omega)
    linarith only [this, hp]
  have hn : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 31 := by
    by_contra hc
    have h1 := abs_val_lt_of_word32 (x := y) (by omega)
    have h2 : (2 : ℝ) ^ (-126 : ℤ) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, h2, h, le_abs_self (val y)]
  rw [← abs_of_pos hp, abs_val_word fy hn, Nat.mod_eq_of_lt hs]

/-- The word of a `y` in a binade `[2^e, 2^(e+1))`, taken apart. -/
private theorem word_parts {y : Binary32} (fy : Fin32 y) {e : ℤ}
    (he : -20 ≤ e) (he2 : e ≤ 20) (h1 : (2 : ℝ) ^ e ≤ val y) (h2 : val y < 2 ^ (e + 1)) :
    ∃ i : ℕ, ∃ f : ℝ, i < 16 ∧ 0 ≤ f ∧ f < 1 ∧ val y = 2 ^ e * (16 + i + f) / 16 ∧
      ((ExecFloat.Binary.toNatBits y / 2 ^ 19 : ℕ) : ℤ) = (e + 127) * 16 + i := by
  have hv := pos_word fy (le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) h1)
  set n := ExecFloat.Binary.toNatBits y
  obtain ⟨b1, b2⟩ := wordAbs32_bounds n
  rw [← hv] at b1 b2
  have g1 : e < ((n / 2 ^ 23 : ℕ) : ℤ) - 126 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h1.trans_lt b2)
  have g2 : ((n / 2 ^ 23 : ℕ) : ℤ) - 127 < e + 1 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (b1.trans_lt h2)
  have hE : ((n / 2 ^ 23 : ℕ) : ℤ) = e + 127 := by omega
  have hval : val y = 2 ^ e * (2 ^ 23 + ((n % 2 ^ 23 : ℕ) : ℝ)) / 2 ^ 23 := by
    rw [hv]; unfold wordAbs32
    rw [hE, show e + 127 - 150 = e + (-23) by ring, zpow_add₀ (by norm_num),
      show (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 by norm_num]
    push_cast; ring
  refine ⟨n % 2 ^ 23 / 2 ^ 19, ((n % 2 ^ 19 : ℕ) : ℝ) / 2 ^ 19, by omega, by positivity, ?_, ?_,
    by norm_num only; omega⟩
  · rw [div_lt_one (by positivity)]; exact_mod_cast Nat.mod_lt n (by norm_num)
  · have hF : n % 2 ^ 23 = n % 2 ^ 23 / 2 ^ 19 * 2 ^ 19 + n % 2 ^ 19 := by omega
    rw [hval]
    generalize n % 2 ^ 23 / 2 ^ 19 = i at hF
    rw [hF]; push_cast
    field_simp; ring

/-- The cells of the binary32 programs. -/
structure Std (A : Anch) : Prop where
  b : A.b = 4
  nb : A.nb = if A.asn then 8 else 16

theorem Std.N {A : Anch} (h : Std A) : A.N = nR A.asn := by
  unfold Anch.N nR; rw [h.b, h.nb]; split_ifs <;> norm_num

theorem Std.le {A : Anch} (h : Std A) : A.N ≤ 256 := by rw [h.N]; unfold nR; split_ifs <;> norm_num

/-- The upper end of the range, on `x²`. -/
noncomputable def xMax (asn : Bool) : ℝ := if asn then 1 - 1 / 2 ^ 8 - 1 / 2 ^ 15 else 65536 - 32

private theorem red_atan {A : Anch} (hA : Std A) (has : A.asn = false) {x : Binary32}
    (fx : Fin32 x) (hx : val x ^ 2 ≤ xMax false) :
    ∃ p < nR false, A.In p (val x ^ 2) ∧ (rowJ false (uF false x)).toNat = rowOf false p := by
  have hsq := sq_nonneg (val x)
  have hu : u = 1 / 2 ^ 24 := by norm_num [u]
  have hη : η ≤ 1 / 2 ^ 60 := by norm_num [η]
  have hbig : (65536 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  simp only [xMax, Bool.false_eq_true, ↓reduceIte] at hx
  obtain ⟨f1, v1⟩ := w_one
  have hR : val x * val x + val (word 0x3f800000) = 1 + val x ^ 2 := by rw [v1]; ring
  have fu : Fin32 (uF false x) := by
    simp only [uF, Bool.false_eq_true, ↓reduceIte]
    exact fma_fin fx fx f1 (by
      rw [hR, abs_of_nonneg (by positivity)]; linarith only [hx, hbig])
  have vu : val (uF false x) = Model.roundAt fmt (1 + val x ^ 2) := by
    rw [← hR]; exact fma_val fu
  have eu := round_err (1 + val x ^ 2)
  have lu := round_nearest (v1 ▸ onGrid_val f1 : OnGrid 1) (1 + val x ^ 2)
  rw [← vu] at eu lu
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + val x ^ 2), hu] at eu
  set y := uF false x
  obtain ⟨e1, e2⟩ := abs_le.1 eu
  have hy1 : 1 ≤ val y := by
    by_contra hc
    rw [abs_of_neg (by linarith only [hc, hsq]), abs_of_nonpos (by linarith only [hsq])] at lu
    linarith only [lu, hc]
  have hy2 : val y < 65536 := by linarith only [e2, hx, hη]
  obtain ⟨e, he1, he2⟩ : ∃ e : ℤ, (2 : ℝ) ^ e ≤ val y ∧ val y < 2 ^ (e + 1) :=
    exists_mem_Ico_zpow (by linarith only [hy1]) (by norm_num : (1 : ℝ) < 2)
  have g1 : 0 < e + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
    (by rw [zpow_zero]; exact hy1.trans_lt he2)
  have g2 : e < 16 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
    (by refine he1.trans_lt (hy2.trans_le ?_); norm_num)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = k := ⟨e.toNat, by omega⟩
  obtain ⟨i, f, hi, f0, f1', hyv, hw⟩ := word_parts fu (by omega) (by omega) he1 he2
  have hk : k < 16 := by omega
  have hd : (16 * k + i) / 16 = k := by omega
  have hm : (16 * k + i) % 16 = i := by omega
  refine ⟨16 * k + i, by simp only [nR, Bool.false_eq_true, ↓reduceIte]; omega, ?_, ?_⟩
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
    have he3 : val y < 2 * 2 ^ k := by
      rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_one] at he2; linarith only [he2]
    have e' : (2 : ℝ) ^ k * (16 + i + f) / 16 = 2 ^ k + 2 ^ k * i / 16 + 2 ^ k * f / 16 := by ring
    rw [e'] at hyv
    rw [abs_le]
    constructor <;> linarith only [e1, e2, hyv, c1, c2, hk1, he3, hη]
  · rw [rowJ_toNat]
    simp only [rowOf, nR, Bool.false_eq_true, ↓reduceIte]
    norm_num only
    omega

private theorem red_asin {A : Anch} (hA : Std A) (has : A.asn = true) {x : Binary32}
    (fx : Fin32 x) (hx : val x ^ 2 ≤ xMax true) :
    ∃ p < nR true, A.In p (val x ^ 2) ∧ (rowJ true (uF true x)).toNat = rowOf true p := by
  have hnb : A.nb = 8 := by have := hA.nb; rwa [has] at this
  have hsq := sq_nonneg (val x)
  have hu : u = 1 / 2 ^ 24 := by norm_num [u]
  have hη : η ≤ 1 / 2 ^ 60 := by norm_num [η]
  have hbig : (256 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  simp only [xMax, ↓reduceIte] at hx
  obtain ⟨f1, v1⟩ := w_pred
  have hR : val (-x) * val x + val (word 0x3f7fffff) = 1 - 1 / 2 ^ 24 - val x ^ 2 := by
    rw [v1, val_neg fx]; ring
  have hR0 : 0 ≤ 1 - 1 / 2 ^ 24 - val x ^ 2 := by linarith only [hx]
  have fu : Fin32 (uF true x) := by
    simp only [uF, ↓reduceIte]
    exact fma_fin (neg_fin fx) fx f1 (by
      rw [hR, abs_of_nonneg hR0]; linarith only [hsq, hbig])
  have vu : val (uF true x) = Model.roundAt fmt (1 - 1 / 2 ^ 24 - val x ^ 2) := by
    rw [← hR]; exact fma_val fu
  have eu := round_err (1 - 1 / 2 ^ 24 - val x ^ 2)
  have lu := round_nearest (onGrid_val f1) (1 - 1 / 2 ^ 24 - val x ^ 2)
  rw [← vu] at eu lu
  rw [v1] at lu
  rw [abs_of_nonneg hR0, hu] at eu
  set y := uF true x
  obtain ⟨e1, e2⟩ := abs_le.1 eu
  have hy1 : val y < 1 := by
    by_contra hc
    rw [abs_of_nonneg (by linarith only [hc, hsq]), abs_of_nonneg (by linarith only [hsq])] at lu
    linarith only [lu, hc]
  have hy2 : 1 / 2 ^ 8 ≤ val y := by linarith only [e1, hx, hη, hsq]
  obtain ⟨e, he1, he2⟩ : ∃ e : ℤ, (2 : ℝ) ^ e ≤ val y ∧ val y < 2 ^ (e + 1) :=
    exists_mem_Ico_zpow (by linarith only [hy2]) (by norm_num : (1 : ℝ) < 2)
  have g1 : -8 < e + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
    (by refine lt_of_le_of_lt ?_ (hy2.trans_lt he2); norm_num)
  have g2 : e < 0 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
    (by rw [zpow_zero]; exact he1.trans_lt hy1)
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < 8 ∧ e = (k : ℤ) - 8 := ⟨(e + 8).toNat, by omega, by omega⟩
  obtain ⟨i, f, hi, f0, f1', hyv, hw⟩ := word_parts fu (by omega) (by omega) he1 he2
  have hd : (16 * (7 - k) + (15 - i)) / 16 = 7 - k := by omega
  have hm : (16 * (7 - k) + (15 - i)) % 16 = 15 - i := by omega
  have h7 : 7 - (7 - k) = k := by omega
  refine ⟨16 * (7 - k) + (15 - i), by simp only [nR, ↓reduceIte]; omega, ?_, ?_⟩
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
    constructor <;> linarith only [e1, e2, hyv, c1, c2, hk1, hx, hη, hsq]
  · rw [rowJ_toNat]
    simp only [rowOf, nR, ↓reduceIte]
    norm_num only
    omega

/-- **The reduction**: the row read is that of a cell of `x²`. -/
theorem red_spec {A : Anch} (hA : Std A) {x : Binary32} (fx : Fin32 x)
    (hx : val x ^ 2 ≤ xMax A.asn) :
    ∃ p < nR A.asn, A.In p (val x ^ 2) ∧ (rowJ A.asn (uF A.asn x)).toNat = rowOf A.asn p := by
  cases has : A.asn
  · exact red_atan hA has fx (has ▸ hx)
  · exact red_asin hA has fx (has ▸ hx)

/-- **The reduced argument** rounds once. -/
theorem red_t {x : Binary32} (fx : Fin32 x) (hx : val x ^ 2 ≤ 65536) {w : Binary32} (fw : Fin32 w)
    (hw : |val w| ≤ 65536) :
    Fin32 (ExecFloat.Binary.fma x x (-w)) ∧
      |val (ExecFloat.Binary.fma x x (-w)) - (val x ^ 2 - val w)| ≤ u * |val x ^ 2 - val w| + η := by
  have e : val x * val x + val (-w) = val x ^ 2 - val w := by rw [val_neg fw]; ring
  have f : Fin32 (ExecFloat.Binary.fma x x (-w)) := fma_fin fx fx (neg_fin fw) (by
    rw [e]
    have h2 : (131072 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    have := abs_sub (val x ^ 2) (val w)
    rw [abs_of_nonneg (sq_nonneg (val x))] at this
    linarith only [this, hx, hw, h2])
  refine ⟨f, ?_⟩
  rw [fma_val f, e]
  exact round_err _

end Mathri.Atan.Geo32
