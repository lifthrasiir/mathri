/-
The binary64 `erf_cr` keeps its promise in every rounding mode `m` (`ecr_round`): on a finite
nonzero `x` it returns `erf x` rounded in `m`, on the axiom `Mathri.TMD.erf_tmd`.

* The accurate path (`acc_round`): by the axiom, the word programs decide the cell `n ≥ 2` of the
  54-bit grid holding `|erf x|` (`ea_cell`), and the output rounds it (`Mathri.Erf.eaOut_round`).
* Ziv's test (`fast_round`): the kernel's error bounds (`Mathri.Erf.e64Ker_specLE`) and the checked
  bounds `zE`, `Ks` (`FastCert`) meet `Mathri.Erf.ziv_spec`.
* Past `95/16`, `±(1 - 2^-60)` lies in the cell `(1 - 2^-54, 1)` of `|erf x|` (`big_round`).
-/
module

public import Mathri.Erf.F64.CR.Fn
public import Mathri.Erf.F64.CR.TMD
public import Mathri.Erf.Spec
public import Mathri.F64.Directed
import Mathri.Erf.F64.CR.AccCert
import Mathri.Erf.F64.CR.FastCert
import Mathri.Erf.F64.Kernel
import Mathri.Erf.F64.Range
import Mathri.F64.Bits
import Mathri.F64.CellSigned
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Abs
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erf_neg erf_nonneg erf_neg_iff erf_lt_one erf_pos erf_zero)
open Mathri.Erf.F64.CR (FastData.zE FastData.Ks AccData.C AccData.D)

set_option exponentiation.threshold 2000

/-! ## The cell of `|erf x|` -/

private theorem cellsOK : EACellsOK AccData.D := by
  intro i h1 h2
  have hl := F64.CR.AccCert.layout
  have hok := F64.CR.AccCert.cells_ok
  rw [List.all_eq_true] at hl hok
  have hi := hl.2 i (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  have hlen : i < F64.CR.AccData.cells.length := by rw [hl.1]; omega
  refine ⟨F64.CR.AccData.cells.getD i ⟨0, [], 1, 1, 1⟩,
    hok i (List.mem_range'_1.2 ⟨h1, by omega⟩), hi.1, ?_⟩
  simp only [AccData.D, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen]
  rfl

theorem abs_erf (v : ℝ) : erf |v| = |erf v| := by
  rcases le_or_gt 0 v with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (erf_nonneg h)]
  · rw [abs_of_neg h, erf_neg, abs_of_neg (erf_neg_iff.2 h)]

private theorem g54_ge_two {n : ℕ} (h : 2 ^ 63 ≤ n) : 2 ≤ g54 n := by
  unfold g54
  rw [ite_eq_right (by omega)]
  have h1 : (2 : ℝ) ^ 53 ≤ ((2 ^ 53 + n % 2 ^ 53 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg (n % 2 ^ 53) : (0 : ℝ) ≤ _)]
  have h2 : (2 : ℝ) ^ (-52 : ℤ) ≤ 2 ^ (((n / 2 ^ 53 : ℕ) : ℤ) - 1076) :=
    zpow_le_zpow_right₀ (by norm_num) (by have : 2 ^ 10 ≤ n / 2 ^ 53 := by omega
                                          omega)
  calc (2 : ℝ) = 2 ^ 53 * 2 ^ (-52 : ℤ) := by norm_num
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)

theorem x_lt_six {x : Binary64} (hx : Fin64 x)
    (hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) : |val x| < 6 := by
  have := (word_cmp hx (c := wBig64) (by unfold wBig64; norm_num)).1 hb
  have e : wordAbs wBig64 = 95 / 16 := by unfold wordAbs wBig64; norm_num
  rw [e] at this
  linarith only [this]

/-- **The cell of `|erf x|`**, decided by the word programs (on the axiom). -/
theorem ea_cell {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0)
    (hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    2 ≤ eaN AccData.D (ExecFloat.Binary.toNatBits x) ∧ eaN AccData.D (ExecFloat.Binary.toNatBits x) < 2 ^ 63 ∧
      g54 (eaN AccData.D (ExecFloat.Binary.toNatBits x)) < erf |val x| ∧
      erf |val x| < g54 (eaN AccData.D (ExecFloat.Binary.toNatBits x) + 1) := by
  have hT : ∀ n : ℕ, erf |val x| / 2 ^ 119 < abs (g54 n - erf |val x|) := by
    intro n; rw [abs_erf]; exact TMD.erf_tmd x hx h0 (x_lt_six hx hb) n
  have hc : 2 ≤ eaN AccData.D (ExecFloat.Binary.toNatBits x) ∧
      g54 (eaN AccData.D (ExecFloat.Binary.toNatBits x)) < erf |val x| ∧
      erf |val x| < g54 (eaN AccData.D (ExecFloat.Binary.toNatBits x) + 1) := by
    unfold eaN
    by_cases hs : eaIsSmall (ExecFloat.Binary.toNatBits x)
    · rw [ite_eq_left hs]
      have hn := eaSmall_ne F64.CR.AccCert.small_ok hx h0 hs hT
      exact ⟨eaSmall_two F64.CR.AccCert.small_ok hx h0 hs hn,
        eaSmall_spec F64.CR.AccCert.small_ok hx h0 hs hn⟩
    · rw [ite_eq_right hs]
      have h1 : 0x3fb0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
        unfold eaIsSmall at hs; omega
      have h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4017c00000000000 := hb
      have hn := eaCell_ne cellsOK hx h1 h2 hT
      refine ⟨?_, eaCell_spec cellsOK hx h1 h2 hn⟩
      revert hn
      unfold eaCell
      dsimp only
      generalize eaY AccData.D (ExecFloat.Binary.toNatBits x) = Y
      generalize Y / 2 ^ (69 + eaQ Y) = e
      split_ifs <;> omega
  refine ⟨hc.1, ?_, hc.2⟩
  by_contra hlt
  have := g54_ge_two (not_lt.1 hlt)
  have := erf_lt_one |val x|
  linarith only [hc.2.1, this, ‹(2 : ℝ) ≤ _›]

private theorem sign_mask (x : Binary64) : (bits64 x &&& 0x8000000000000000#64) =
    sgw (decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x)) := by
  rw [sp64_sign_mask _ (toNatBits_lt64 x)]
  unfold sgw
  by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left h, decide_eq_false (by omega)]; rfl
  · rw [ite_eq_right h, decide_eq_true (by omega)]; rfl

/-- The sign of `erf x` is the sign bit of `x`. -/
theorem erf_sign {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) :
    erf (val x) < 0 ↔ decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x) = true := by
  obtain ⟨p, n, -, -⟩ := val_word_sign x hx
  rw [erf_neg_iff, decide_eq_true_eq]
  constructor
  · intro h; by_contra h'; exact absurd (p (by omega)) (not_le.2 h)
  · intro h; exact lt_of_le_of_ne (n h) h0

/-- **The accurate path** returns `erf x` rounded in the mode `m` (on the axiom). -/
theorem acc_round (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0)
    (hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    Fin64 (eaAccR m x) ∧ val (eaAccR m x) = Model.roundAt fmt (erf (val x)) m := by
  obtain ⟨n2, n63, c1, c2⟩ := ea_cell hx h0 hb
  have hW := sp64_bits x
  unfold eaAccR
  rw [eaAccBody_evalM m _ x hb]
  unfold eaAccM
  rw [hW]
  set n := eaN AccData.D (ExecFloat.Binary.toNatBits x)
  have hn0 : ow n ≠ 0#64 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [ow_toNat (by omega)] at this
    simp at this; omega
  rw [ite_eq_right hn0]
  rw [sign_mask]
  rw [abs_erf] at c1 c2
  exact eaOut_round m _ n2 n63 c1 c2 (erf_sign hx h0)

/-! ## Past `95/16` -/

/-- The cell `(1 - 2^-54, 1)`. -/
def nOne : ℕ := 0x7fdfffffffffffff

private theorem g54_nOne : g54 nOne = 1 - 1 / 2 ^ 54 ∧ g54 (nOne + 1) = 1 := by
  unfold g54 nOne
  constructor <;> norm_num

private theorem w_one : Fin64 (f64w 0x3ff0000000000000) ∧ val (f64w 0x3ff0000000000000) = 1 := by
  have h := val_ofNatBits_normal false 1023 0 (by norm_num) (by norm_num) (by norm_num)
  have e : (0x3ff0000000000000 : ℕ) = (if false = true then 2 ^ 63 else 0) + 1023 * 2 ^ 52 + 0 := by
    norm_num
  rw [e]
  exact ⟨h.1, by rw [h.2]; norm_num⟩

private theorem w_mone : Fin64 (f64w 0xbff0000000000000) ∧ val (f64w 0xbff0000000000000) = -1 := by
  have h := val_ofNatBits_normal true 1023 0 (by norm_num) (by norm_num) (by norm_num)
  have e : (0xbff0000000000000 : ℕ) = (if true = true then 2 ^ 63 else 0) + 1023 * 2 ^ 52 + 0 := by
    norm_num
  rw [e]
  exact ⟨h.1, by rw [h.2]; norm_num⟩

private theorem w_t : Fin64 (f64w 0x3c30000000000000) ∧ val (f64w 0x3c30000000000000) = 1 / 2 ^ 60 := by
  have h := val_ofNatBits_normal false 963 0 (by norm_num) (by norm_num) (by norm_num)
  have e : (0x3c30000000000000 : ℕ) = (if false = true then 2 ^ 63 else 0) + 963 * 2 ^ 52 + 0 := by
    norm_num
  rw [e]
  exact ⟨h.1, by rw [h.2]; norm_num⟩

private theorem w_mt : Fin64 (f64w 0xbc30000000000000) ∧ val (f64w 0xbc30000000000000) = -(1 / 2 ^ 60) := by
  have h := val_ofNatBits_normal true 963 0 (by norm_num) (by norm_num) (by norm_num)
  have e : (0xbc30000000000000 : ℕ) = (if true = true then 2 ^ 63 else 0) + 963 * 2 ^ 52 + 0 := by
    norm_num
  rw [e]
  exact ⟨h.1, by rw [h.2]; norm_num⟩

private theorem big_core (m : Mode) {y t : Binary64} {v : ℝ} (sg : ℝ) (hsg : sg = 1 ∨ sg = -1)
    (fy : Fin64 y) (ft : Fin64 t) (vy : val y = sg) (vt : val t = sg * (1 / 2 ^ 60))
    (h1 : g54 nOne < |v|) (h2 : |v| < g54 (nOne + 1)) (hs : sg * (1 - 1 / 2 ^ 60) < 0 ↔ v < 0) :
    Fin64 (sub64M m y t) ∧ val (sub64M m y t) = Model.roundAt fmt v m := by
  obtain ⟨g1, g2⟩ := g54_nOne
  have e : val y - val t = sg * (1 - 1 / 2 ^ 60) := by rw [vy, vt]; ring
  have ha : |sg * (1 - 1 / 2 ^ 60)| = 1 - 1 / 2 ^ 60 := by
    rcases hsg with h | h <;> rw [h] <;> norm_num
  obtain ⟨f, hv⟩ := subM_spec m fy ft (by rw [e, ha]; norm_num)
  refine ⟨f, ?_⟩
  rw [hv, e]
  exact roundAt_eq_of_cell_signed m nOne hs (by rw [ha, g1]; norm_num) (by rw [ha, g2]; norm_num)
    h1 h2

/-- **Past `95/16`**, `±1 ∓ 2^-60` rounded in the mode `m` is `erf x` rounded. -/
theorem big_round (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hb : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    let y := sub64M m (ExecFloat.Binary.ofNatBits ((bits64 x &&& 0x8000000000000000#64) |||
        0x3ff0000000000000#64).toNat)
      (ExecFloat.Binary.ofNatBits ((bits64 x &&& 0x8000000000000000#64) ||| 0x3c30000000000000#64).toNat)
    Fin64 y ∧ val y = Model.roundAt fmt (erf (val x)) m ∧ g54 nOne < |erf (val x)| ∧
      |erf (val x)| < g54 (nOne + 1) := by
  intro y
  have hax : (95 : ℝ) / 16 ≤ |val x| := by
    have := word_ge hx (c := wBig64) (by unfold wBig64; norm_num) hb
    have e : wordAbs wBig64 = 95 / 16 := by unfold wordAbs wBig64; norm_num
    rwa [e] at this
  obtain ⟨e1, e2⟩ := erf_big64 hax
  rw [abs_erf] at e1 e2
  have h0 : val x ≠ 0 := fun h => by rw [h, abs_zero] at hax; norm_num at hax
  obtain ⟨g1, g2⟩ := g54_nOne
  have h1 : g54 nOne < |erf (val x)| := by rw [g1]; exact e1
  have h2 : |erf (val x)| < g54 (nOne + 1) := by rw [g2]; exact e2
  refine ⟨?_, ?_, h1, h2⟩ <;> simp only [y] <;> rw [sp64_sign_mask _ (toNatBits_lt64 x)] <;>
    by_cases hsg : ExecFloat.Binary.toNatBits x < 2 ^ 63
  all_goals first
    | (rw [ite_eq_left hsg]
       have ey : ((0#64) ||| 0x3ff0000000000000#64).toNat = 0x3ff0000000000000 := by decide
       have et : ((0#64) ||| 0x3c30000000000000#64).toNat = 0x3c30000000000000 := by decide
       simp only [ey, et]
       have := big_core m (v := erf (val x)) 1 (Or.inl rfl) w_one.1 w_t.1 w_one.2
         (by rw [w_t.2]; ring) h1 h2 (by
           rw [erf_neg_iff]; constructor
           · intro h; norm_num at h
           · intro h; exact absurd (val_word_sign x hx).1 (fun k => not_le.2 h (k hsg)))
       first | exact this.1 | exact this.2)
    | (rw [ite_eq_right hsg]
       have ey : ((0x8000000000000000#64) ||| 0x3ff0000000000000#64).toNat = 0xbff0000000000000 := by
         decide
       have et : ((0x8000000000000000#64) ||| 0x3c30000000000000#64).toNat = 0xbc30000000000000 := by
         decide
       simp only [ey, et]
       have := big_core m (v := erf (val x)) (-1) (Or.inr rfl) w_mone.1 w_mt.1 w_mone.2
         (by rw [w_mt.2]; ring) h1 h2 (by
           rw [erf_neg_iff]; constructor
           · intro _; exact lt_of_le_of_ne ((val_word_sign x hx).2.1 (by omega)) h0
           · intro _; norm_num)
       first | exact this.1 | exact this.2)

/-! ## Ziv's test -/

/-- The small path's bound `e = |x|·K` rounded, on real numbers. -/
theorem e_small {X K S e : ℝ} (hX : 2 ^ (-30 : ℤ) ≤ X) (hX6 : X ≤ 6) (hK0 : 0 ≤ K) (hK1 : K ≤ 1)
    (hXS : 0 ≤ X * S)
    (hK : S + 1 / 2 ^ 59 + 1 / 2 ^ 1000 ≤ K * (1 - 1 / 2 ^ 52) ^ 2)
    (he : |e - X * K| ≤ 2 * u * |X * K| + 2 * η) :
    0 ≤ e ∧ X * S + X / 2 ^ 7 / 2 ^ 52 + 1 / 2 ^ 1074 ≤ e * (1 - 1 / 2 ^ 52) ∧ e ≤ 2 ^ 1000 := by
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  have hη : 2 * η = 1 / 2 ^ 1074 := by norm_num
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  have hXK : |X * K| = X * K := abs_of_nonneg (mul_nonneg hX0 hK0)
  rw [hu, hη, hXK] at he
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have hX' : 1 / 2 ^ 1030 ≤ X / 2 ^ 1000 := by
    rw [show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num] at hX
    rw [show (1 : ℝ) / 2 ^ 1030 = 1 / 2 ^ 30 / 2 ^ 1000 by norm_num]
    exact div_le_div_of_nonneg_right hX (by norm_num)
  have hXk := mul_le_mul_of_nonneg_left hK hX0
  set c : ℝ := 1 - 1 / 2 ^ 52 with hc
  have hc0 : 0 ≤ c := by rw [hc]; norm_num
  have hc1 : c ≤ 1 := by rw [hc]; norm_num
  have hlo : X * K * c - 1 / 2 ^ 1074 ≤ e := by
    have : X * K * c = X * K - 1 / 2 ^ 52 * (X * K) := by rw [hc]; ring
    linarith only [e1, this]
  have hp := mul_le_mul_of_nonneg_right hlo hc0
  have hq : X * K * c * c = X * (K * c ^ 2) := by ring
  have h1074 : 1 / 2 ^ 1074 * c ≤ 1 / 2 ^ 1074 := by
    have := mul_le_mul_of_nonneg_left hc1 (show (0 : ℝ) ≤ 1 / 2 ^ 1074 by norm_num)
    linarith only [this]
  have hS : X * (S + 1 / 2 ^ 59 + 1 / 2 ^ 1000) = X * S + X / 2 ^ 7 / 2 ^ 52 + X / 2 ^ 1000 := by ring
  have hKc : 0 ≤ X * K * c := mul_nonneg (mul_nonneg hX0 hK0) hc0
  have hmain : X * S + X / 2 ^ 7 / 2 ^ 52 + 1 / 2 ^ 1074 ≤ e * c := by
    have hsub : (X * K * c - 1 / 2 ^ 1074) * c = X * K * c * c - 1 / 2 ^ 1074 * c := by ring
    linarith only [hp, hsub, hq, h1074, hXk, hS, hX']
  refine ⟨?_, hmain, ?_⟩
  · have hcp : 0 < c := by rw [hc]; norm_num
    have : 0 * c ≤ e * c := by
      rw [zero_mul]
      have h7 : (0 : ℝ) ≤ X / 2 ^ 7 / 2 ^ 52 := by positivity
      exact le_trans (add_nonneg (add_nonneg hXS h7) (by norm_num)) hmain
    exact le_of_mul_le_mul_right this hcp
  · have hXK6 : X * K ≤ 6 := by
      have := mul_le_mul hX6 hK1 hK0 (by norm_num); linarith only [this]
    have hXK0 : 0 ≤ X * K := mul_nonneg hX0 hK0
    have : 1 / 2 ^ 52 * (X * K) ≤ 6 := by
      have := mul_le_mul_of_nonneg_left hXK6 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by norm_num)
      linarith only [this]
    have h2 : (6 : ℝ) + 6 + 1 / 2 ^ 1074 ≤ 2 ^ 1000 := by norm_num
    linarith only [e2, hXK6, this, h2]

private theorem fin_dq {w : ℕ} (h : isFinW w = true) :
    Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧ val (ExecFloat.Binary.ofNatBits w : Binary64) = dq w :=
  of_decodes (decodes_dq h)

theorem eq_of_bits {a b : Binary64} (h : bits64 a = bits64 b) : a = b := by
  have hn : ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits b := by
    have := congrArg BitVec.toNat h
    rwa [sp64_bits, sp64_bits] at this
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, hn, ExecFloat.Binary.ofNatBits_toNatBits]

/-- The bound `e` of Ziv's test is past the kernel's error and the roundings. -/
theorem ecrE_spec (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64)
    (hT0 : 0 ≤ e64KerET (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x|) :
    Fin64 (ecrE FastData.zE FastData.Ks m x) ∧ 0 ≤ val (ecrE FastData.zE FastData.Ks m x) ∧
      e64KerET (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| +
        e64KerL (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| / 2 ^ 52 + 1 / 2 ^ 1074 ≤
        val (ecrE FastData.zE FastData.Ks m x) * (1 - 1 / 2 ^ 52) ∧
      val (ecrE FastData.zE FastData.Ks m x) ≤ 2 ^ 1000 := by
  set A := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hAd
  have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = A := word64_abs_toNat x
  unfold ecrE e64KerET e64KerL
  unfold e64KerET at hT0
  rw [hax]
  by_cases hs : A < wSmall64
  · rw [ite_eq_left hs] at hT0
    simp only [hs, ↓reduceIte]
    have hok := F64.CR.FastCert.small_ok
    unfold zivSmallOK at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hf, hK0⟩, hK1⟩, hK⟩ := hok
    obtain ⟨fK, vK⟩ := fin_dq hf
    have ha : (ExecFloat.Binary.ofNatBits A : Binary64) = ExecFloat.Binary.abs x := by
      rw [abs_eq_word]
    rw [ha]
    have fa := abs_fin hx
    have va := val_abs hx
    have hX : (2 : ℝ) ^ (-30 : ℤ) ≤ |val x| := by
      have := word_ge hx (c := wTiny64) (by unfold wTiny64; norm_num) h1
      have e : wordAbs wTiny64 = 2 ^ (-30 : ℤ) := by unfold wordAbs wTiny64; norm_num
      rwa [e] at this
    have hX6 : |val x| ≤ 6 := (x_lt_six hx h2).le
    have hb : |val (ExecFloat.Binary.abs x) * val (f64w FastData.Ks)| ≤ 2 ^ (1023 : ℤ) := by
      rw [va, vK, abs_mul, abs_abs]
      have : |((dq FastData.Ks : ℚ) : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor
        · have : (0 : ℝ) ≤ (dq FastData.Ks : ℝ) := by exact_mod_cast hK0
          linarith only [this]
        · exact_mod_cast hK1
      calc |val x| * |((dq FastData.Ks : ℚ) : ℝ)| ≤ 6 * 1 :=
            mul_le_mul hX6 this (abs_nonneg _) (by norm_num)
        _ ≤ 2 ^ (1023 : ℤ) := by norm_num
    obtain ⟨fe, ee⟩ := mulM_err m fa fK hb
    rw [va, vK] at ee
    have hKr : ((smE F64.Data.smallS F64.Data.smallN F64.Data.smallP F64.Data.smallM : ℚ) : ℝ) +
        1 / 2 ^ 59 + 1 / 2 ^ 1000 ≤ ((dq FastData.Ks : ℚ) : ℝ) * (1 - 1 / 2 ^ 52) ^ 2 := by
      have h' : ((smE F64.Data.smallS F64.Data.smallN F64.Data.smallP F64.Data.smallM + 1 / 2 ^ 59 +
          1 / 2 ^ 1000 : ℚ) : ℝ) ≤ ((dq FastData.Ks * (1 - 1 / 2 ^ 52) ^ 2 : ℚ) : ℝ) := by
        exact_mod_cast hK
      push_cast at h'
      exact h'
    obtain ⟨r1, r2, r3⟩ := e_small hX hX6 (by exact_mod_cast hK0) (by exact_mod_cast hK1) hT0 hKr ee
    exact ⟨fe, r1, r2, r3⟩
  · simp only [hs, ↓reduceIte]
    have h16 : 0x3fb0000000000000 ≤ A := by unfold wSmall64 at hs; omega
    obtain ⟨i1, i94, -⟩ := cell_split h16 h2
    have hidx : (e64Idx (BitVec.ofNat 64 A)).toNat % FastData.zE.length =
        (A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) := by
      rw [e64Idx_toNat h16 (by unfold wBig64 at h2; omega), F64.CR.FastCert.length]
      exact Nat.mod_eq_of_lt (by omega)
    have hBA : (bits64 x &&& 0x7fffffffffffffff#64) = BitVec.ofNat 64 A := by
      apply BitVec.eq_of_toNat_eq; rw [hax, BitVec.toNat_ofNat]; omega
    rw [hBA, hidx]
    set i := (A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52)
    have hok := F64.CR.FastCert.cells_ok
    rw [List.all_eq_true] at hok
    have hz := hok i (List.mem_range'_1.2 ⟨i1, by omega⟩)
    unfold zivCellOK at hz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
    obtain ⟨⟨⟨hf, h0⟩, hle⟩, hET⟩ := hz
    obtain ⟨fz, vz⟩ := fin_dq hf
    refine ⟨fz, ?_, ?_, ?_⟩
    · rw [vz]; exact_mod_cast h0
    · rw [vz]
      have : ((e64CellET A + 1 / 2 ^ 63 + 1 / 2 ^ 1074 : ℚ) : ℝ) ≤
          ((dq (FastData.zE.getD i 0).toNat * (1 - 1 / 2 ^ 52) : ℚ) : ℝ) := by
        exact_mod_cast hET
      push_cast at this
      have e : (1 : ℝ) / 2 ^ 11 / 2 ^ 52 = 1 / 2 ^ 63 := by norm_num
      rw [e]; exact this
    · rw [vz]
      have : ((dq (FastData.zE.getD i 0).toNat : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hle
      linarith only [this, show (1 : ℝ) ≤ 2 ^ 1000 by norm_num]

/-- A kernel family `K` meets the bounds of `e64Ker_specLE`: the pair, its low part below `2^-11`
and `e64KerL`, its error below `e64KerET`. -/
def KerLE (K : Mode → Binary64 → Binary64 × Binary64) : Prop :=
  ∀ (m : Mode) {x : Binary64}, Fin64 x → ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64 →
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64 →
    PairOK (val x) (K m x) ∧ |val (K m x).2| ≤ 1 / 2 ^ 11 ∧
      |val (K m x).2| ≤ e64KerL (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| ∧
      |val (K m x).1 + val (K m x).2 - erf (val x)| ≤
        e64KerET (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x|

/-- **Ziv's test in the mode `m`** on the kernel `K`: when its two ends agree, the result is
`erf x` rounded. -/
theorem fastG_round {K : Mode → Binary64 → Binary64 × Binary64} (hK : KerLE K) (m : Mode)
    {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64)
    (heq : bits64 (zivUb m (K m x).1 (K m x).2 (ecrE FastData.zE FastData.Ks m x)) =
      bits64 (zivLb m (K m x).1 (K m x).2 (ecrE FastData.zE FastData.Ks m x))) :
    Fin64 (zivLb m (K m x).1 (K m x).2 (ecrE FastData.zE FastData.Ks m x)) ∧
      val (zivLb m (K m x).1 (K m x).2 (ecrE FastData.zE FastData.Ks m x)) =
        Model.roundAt fmt (erf (val x)) m := by
  obtain ⟨⟨fs, fl, -, -, -, hs⟩, hl11, hlL, hET⟩ := hK m hx h1 h2
  obtain ⟨fe, e0, he, eb⟩ := ecrE_spec m hx h1 h2 ((abs_nonneg _).trans hET)
  have hL : e64KerL (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| ≤ 2 ^ 1000 := by
    unfold e64KerL; split_ifs
    · have := (x_lt_six hx h2).le
      have h7 : |val x| / 2 ^ 7 ≤ 6 := by
        have : |val x| / 2 ^ 7 ≤ |val x| := div_le_self (abs_nonneg _) (by norm_num)
        linarith only [this, ‹|val x| ≤ 6›]
      linarith only [h7, show (6 : ℝ) ≤ 2 ^ 1000 by norm_num]
    · norm_num
  have hs' : |val (K m x).1| ≤ 2 ^ 1000 := by
    have : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 := by norm_num
    rw [← this]; exact hs
  exact ziv_spec m fs fl fe hET hlL e0 he hs' hL eb (eq_of_bits heq).symm

/-! ## The program -/

/-- **`erf_cr` in the mode `m`** on a finite nonzero `x`, on the kernel `K`: `erf x` rounded in
`m`, and the cell of the 54-bit grid holding `|erf x|`. -/
theorem ecrMG_round {K : Mode → Binary64 → Binary64 × Binary64} (hK : KerLE K) (m : Mode)
    {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) :
    Fin64 (ecrMG (K m) (eaAccR m) FastData.zE FastData.Ks m x) ∧
      val (ecrMG (K m) (eaAccR m) FastData.zE FastData.Ks m x) =
        Model.roundAt fmt (erf (val x)) m ∧
      ∃ n, 2 ≤ n ∧ g54 n < |erf (val x)| ∧ |erf (val x)| < g54 (n + 1) := by
  have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    word64_abs_toNat x
  have hf := sp64_fin_lt hx
  have hnz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 :=
    fun h => h0 ((val_word_sign x hx).2.2.2 h)
  have hcell : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64 →
      ∃ n, 2 ≤ n ∧ g54 n < |erf (val x)| ∧ |erf (val x)| < g54 (n + 1) := fun hb => by
    obtain ⟨a, -, c, d⟩ := ea_cell hx h0 hb
    rw [abs_erf] at c d
    exact ⟨_, a, c, d⟩
  have hacc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64 →
      Fin64 (eaAccR m x) ∧ val (eaAccR m x) = Model.roundAt fmt (erf (val x)) m ∧
      ∃ n, 2 ≤ n ∧ g54 n < |erf (val x)| ∧ |erf (val x)| < g54 (n + 1) := fun hb =>
    ⟨(acc_round m hx h0 hb).1, (acc_round m hx h0 hb).2, hcell hb⟩
  unfold ecrMG
  dsimp only
  rw [hax, ite_eq_left (show ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 by
    norm_num at hf ⊢; omega)]
  by_cases hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64
  · rw [ite_eq_left hb]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64
    · rw [ite_eq_left ht, ite_eq_right (fun e => hnz (by rw [← hax, e]; rfl))]
      exact hacc hb
    · rw [ite_eq_right ht]
      split_ifs with heq
      · have := fastG_round hK m hx ht hb heq
        exact ⟨this.1, this.2, hcell hb⟩
      · exact hacc hb
  · rw [ite_eq_right hb]
    obtain ⟨f, v, c1, c2⟩ := big_round m hx hb
    exact ⟨f, v, nOne, by unfold nOne; norm_num, c1, c2⟩

/-- The ends, in every mode, whatever the kernel. -/
theorem ecrMG_ends (kp : Binary64 → Binary64 × Binary64) (acc : Binary64 →
    Binary64) (m : Mode) :
    ErfEnds64 (ecrMG kp acc FastData.zE FastData.Ks m) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h := sp64_nan_word hx
    unfold ecrMG
    dsimp only
    rw [word64_abs_toNat, ite_eq_right
        (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000),
      ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000)]
    decide
  · unfold ecrMG
    dsimp only
    rw [word64_abs_toNat, sp64_bits, sp64_inf_val]
    rfl
  · unfold ecrMG
    dsimp only
    rw [word64_abs_toNat, sp64_bits, sp64_ninf_val]
    rfl
  · have hz := sp64_zero hx h0
    have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = 0 := by rw [word64_abs_toNat, hz]
    unfold ecrMG
    dsimp only
    rw [hax, ite_eq_left (by norm_num), ite_eq_left (by unfold wBig64; norm_num),
      ite_eq_left (by unfold wTiny64; norm_num), ite_eq_left (BitVec.eq_of_toNat_eq hax)]

/-- **The directed modes**: a program `fn` running `ecrMG` on the kernels `K` returns `erf x`
rounded in `m`, as `Mathri.CRMode64` asks. -/
theorem ecrFn_isRound_of {K : Mode → Binary64 → Binary64 × Binary64} (hK : KerLE K) (fn : Fn1D)
    (hrun : ∀ m x, fn.runM m x = ecrMG (K m) (eaAccR m) FastData.zE FastData.Ks m x) (m : Mode)
    {x : Binary64} (hx : Fin64 x) (h0 : erf (val x) ≠ 0) :
    IsRound m (erf (val x)) (fn.runM m x) := by
  have hv : val x ≠ 0 := fun h => h0 (by rw [h, erf_zero])
  rw [hrun]
  obtain ⟨f, v, n, hn, h1, h2⟩ := ecrMG_round hK m hx hv
  exact isRound_of_cell m hn f v Iff.rfl h1 h2 h1 h2

/-- **Round-to-nearest**: `erf x` correctly rounded, for a program `fn` running `ecrMG` on the
kernels `K`, on the axiom `Mathri.TMD.erf_tmd`. -/
theorem ecrFn_spec_of {K : Mode → Binary64 → Binary64 × Binary64} (hK : KerLE K) (fn : Fn1D)
    (hrun : ∀ m x, fn.runM m x = ecrMG (K m) (eaAccR m) FastData.zE FastData.Ks m x) :
    ErfSpec64CR fn.run := by
  have e : fn.run = ecrMG (K .nearest) (eaAccR .nearest) FastData.zE FastData.Ks .nearest :=
    funext fun x => by rw [← Fn1D.runM_nearest, hrun]
  have hends := ecrMG_ends (K .nearest) (eaAccR .nearest) .nearest
  rw [e]
  refine ⟨fun x hx => ?_, hends⟩
  by_cases h0 : val x = 0
  · rw [hends.2.2.2 x hx h0, h0, erf_zero, Model.roundAt_zero]
    exact ⟨hx, rfl⟩
  · exact ⟨(ecrMG_round hK .nearest hx h0).1, (ecrMG_round hK .nearest hx h0).2.1⟩

/-- **No run fails**, for a program whose only failure is the accurate path's, on the axiom
`Mathri.TMD.erf_tmd`. -/
theorem ecrFn_noFail_of (fn : Fn1D)
    (hf : ∀ x, fn.fails x = true →
      (bits64 x &&& 0x7fffffffffffffff#64).toNat < wBig64 ∧
        bits64 x &&& 0x7fffffffffffffff#64 ≠ 0#64 ∧
        ow (eaN AccData.D (bits64 x).toNat) = 0#64) (x : Binary64) : fn.fails x = false := by
  by_contra hc
  obtain ⟨h1, h2, h3⟩ := hf x (by simpa using hc)
  have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    word64_abs_toNat x
  rw [hax] at h1
  have hx : Fin64 x := by
    rw [Fin64, fin_iff_word64]
    unfold wBig64 at h1
    omega
  have h0 : val x ≠ 0 := fun h => h2 (BitVec.eq_of_toNat_eq (by rw [hax, sp64_zero hx h]; rfl))
  obtain ⟨n2, n63, -⟩ := ea_cell hx h0 h1
  rw [sp64_bits] at h3
  have := congrArg BitVec.toNat h3
  rw [ow_toNat (by omega), BitVec.toNat_ofNat] at this
  omega

theorem e64Ker_LE : KerLE (fun m => e64KerM m F64.Data.words) :=
  fun m _ hx h1 h2 => e64Ker_specLE m hx h1 h2

/-- **Ziv's test in the mode `m`**: when its two ends agree, the result is `erf x` rounded. -/
theorem fast_round (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64)
    (heq : bits64 (zivUb m (e64KerM m F64.Data.words x).1 (e64KerM m F64.Data.words x).2
        (ecrE FastData.zE FastData.Ks m x)) =
      bits64 (zivLb m (e64KerM m F64.Data.words x).1 (e64KerM m F64.Data.words x).2
        (ecrE FastData.zE FastData.Ks m x))) :
    Fin64 (zivLb m (e64KerM m F64.Data.words x).1 (e64KerM m F64.Data.words x).2
        (ecrE FastData.zE FastData.Ks m x)) ∧
      val (zivLb m (e64KerM m F64.Data.words x).1 (e64KerM m F64.Data.words x).2
        (ecrE FastData.zE FastData.Ks m x)) = Model.roundAt fmt (erf (val x)) m :=
  fastG_round e64Ker_LE m hx h1 h2 heq

/-- **`erf_cr` in the mode `m`** on a finite nonzero `x`: `erf x` rounded in `m`, and the cell of
the 54-bit grid holding `|erf x|`. -/
theorem ecr_round (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) :
    Fin64 (ecrM m x) ∧ val (ecrM m x) = Model.roundAt fmt (erf (val x)) m ∧
      ∃ n, 2 ≤ n ∧ g54 n < |erf (val x)| ∧ |erf (val x)| < g54 (n + 1) :=
  ecrMG_round e64Ker_LE m hx h0

/-- **The directed modes**: `erf x` rounded in `m`, as `Mathri.CRMode64` asks. -/
theorem ecr_isRound (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : erf (val x) ≠ 0) :
    IsRound m (erf (val x)) (ecrFn.runM m x) :=
  ecrFn_isRound_of e64Ker_LE ecrFn (fun m x => ecrFn_runM m x) m hx h0

/-- The ends, in every mode. -/
theorem ecr_ends (m : Mode) : ErfEnds64 (ecrFn.runM m) := by
  have e : ecrFn.runM m = ecrM m := funext (ecrFn_runM m)
  rw [e]; exact ecrMG_ends _ _ m

/-- **Round-to-nearest**: `erf x` correctly rounded, on the axiom `Mathri.TMD.erf_tmd`. -/
theorem ecr_spec : ErfSpec64CR ecrFn.run :=
  ecrFn_spec_of e64Ker_LE ecrFn (fun m x => ecrFn_runM m x)

/-- **No run fails**, on the axiom `Mathri.TMD.erf_tmd`. -/
theorem ecr_noFail (x : Binary64) : ecrFn.fails x = false :=
  ecrFn_noFail_of ecrFn ecrFn_fails x

end Mathri.Erf
