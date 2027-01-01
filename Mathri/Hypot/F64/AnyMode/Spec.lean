/-
The programs of `Mathri.Hypot.F64.AnyMode.Fn` in the directed modes: `anF` requests the fallback or is faithful
(`anF_spec`), and `anCR` is NaN or the norm rounded in the mode (`anCR_spec`), of finite inputs.

The kernel's `h + l` is within `2^-88` of the norm relatively
(`Mathri.Hypot.F64.AnyMode.Kernel`). On the separated path, `b < 2^-27·a` and
the norm and `a + min(b, 2^-1074)` lie between `a` and the next binary64, or are both `a`, so they
round alike (`round_above`).
-/
module

public import Mathri.Hypot.F64.AnyMode.Fn
import Mathri.Hypot.F64.AnyMode.Kernel
public import Mathri.Hypot.Spec
import Mathri.F64.ModeZiv
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Err
import Mathri.F64.Interval
import Mathri.F64.Ovf
import Mathri.F64.Scale
import Mathri.F64.Word
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Hypot.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The words -/

/-- A word below `+∞`'s is a finite nonnegative binary64. -/
theorem word_val {w : BitVec 64} (h : w.toNat < 2047 * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits w.toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w.toNat : Binary64) = wordVal w.toNat ∧
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w.toNat : Binary64) = w.toNat := by
  have t := toNatBits_ofNatBits64 w.toNat w.isLt
  have f : Fin64 (ExecFloat.Binary.ofNatBits w.toNat : Binary64) := by
    unfold Fin64
    rw [fin_iff_word64, t]; omega
  refine ⟨f, ?_, t⟩
  rw [val_eq_wordVal f (by rw [t]; omega), t]

theorem wordVal_nn (n : ℕ) : 0 ≤ wordVal n := by
  have h0 : wordVal 0 = 0 := by unfold wordVal; norm_num
  rw [← h0]; exact wordVal_le (Nat.zero_le n)

theorem anW_toNat (x : Binary64) : (anW x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
  word64_abs_toNat x

theorem anW_val {x : Binary64} (h : (anW x).toNat < 2047 * 2 ^ 52) :
    Fin64 x ∧ wordVal (anW x).toNat = |val x| := by
  have h' := h
  rw [anW_toNat] at h'
  have hx : Fin64 x := by
    unfold Fin64
    rw [fin_iff_word64]
    have := toNatBits_lt64 x
    omega
  refine ⟨hx, ?_⟩
  rw [← val_abs hx, val_eq_wordVal (abs_fin hx) (by rw [toNatBits_abs64]; omega), toNatBits_abs64,
    anW_toNat]

/-- The magnitude words of a finite pair. -/
theorem finite_words {x y : Binary64} (h : (anHi x y).toNat < 2047 * 2 ^ 52) :
    (anLo x y).toNat ≤ (anHi x y).toNat ∧ Fin64 x ∧ Fin64 y ∧
      Hypot.norm (val x) (val y) =
        Real.sqrt (wordVal (anHi x y).toNat ^ 2 + wordVal (anLo x y).toNat ^ 2) := by
  have key : (anLo x y).toNat ≤ (anHi x y).toNat ∧ (anW x).toNat ≤ (anHi x y).toNat ∧
      (anW y).toNat ≤ (anHi x y).toNat ∧
      ((anHi x y = anW x ∧ anLo x y = anW y) ∨ (anHi x y = anW y ∧ anLo x y = anW x)) := by
    unfold anHi anLo
    split_ifs with c
    · exact ⟨c.le, c.le, le_rfl, .inr ⟨rfl, rfl⟩⟩
    · exact ⟨not_lt.1 c, le_rfl, not_lt.1 c, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨k1, k2, k3, k4⟩ := key
  obtain ⟨fx, vx⟩ := anW_val (x := x) (by omega)
  obtain ⟨fy, vy⟩ := anW_val (x := y) (by omega)
  refine ⟨k1, fx, fy, ?_⟩
  unfold Hypot.norm
  rcases k4 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, vx, vy, sq_abs, sq_abs]
  rw [add_comm]

/-- The words of a pair in the range of the programs. -/
theorem words {x y : Binary64}
    (h : (anHi x y - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat) :
    61 * 2 ^ 52 ≤ (anHi x y).toNat ∧ (anHi x y).toNat < 2045 * 2 ^ 52 ∧
      (anLo x y).toNat ≤ (anHi x y).toNat ∧ Fin64 x ∧ Fin64 y ∧
      Hypot.norm (val x) (val y) =
        Real.sqrt (wordVal (anHi x y).toNat ^ 2 + wordVal (anLo x y).toNat ^ 2) := by
  rw [BitVec.toNat_sub, show (0x03d0000000000000#64).toNat = 61 * 2 ^ 52 from rfl,
    show (0x7c00000000000000#64).toNat = 1984 * 2 ^ 52 from rfl] at h
  have hlt := (anHi x y).isLt
  have hr : 61 * 2 ^ 52 ≤ (anHi x y).toNat ∧ (anHi x y).toNat < 2045 * 2 ^ 52 := by omega
  exact ⟨hr.1, hr.2, finite_words (by omega)⟩

/-! ## A small `b` -/

/-- Reals just above a positive grid point, below the next one, round alike in a directed mode. -/
theorem round_above {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {A z w : ℝ}
    (gA : OnGrid A) (A0 : 0 < A) (hz : A < z) (hz' : z < A + 1 / 2 ^ 53 * A) (hw : A < w)
    (hw' : w < A + 1 / 2 ^ 53 * A) : Model.roundAt fmt z m = Model.roundAt fmt w m := by
  -- no grid point in `(A, A + 2^-53·A)`
  have gap : ∀ g, OnGrid g → A < g → A + 1 / 2 ^ 53 * A ≤ g := by
    intro g gg hg
    set E := Int.log 2 A with hE
    have h1 : (2 : ℝ) ^ E ≤ A := Int.zpow_log_le_self (by norm_num) A0
    have h2 : A < (2 : ℝ) ^ (E + 1) := Int.lt_zpow_succ_log_self (by norm_num) A
    obtain ⟨na, hna⟩ := exists_int_of_le gA E (by rwa [abs_of_pos A0])
    obtain ⟨nb, hnb⟩ := exists_int_of_le gg E
      (by rw [abs_of_pos (A0.trans hg)]; exact h1.trans hg.le)
    have hp := two_zpow_pos (E - 52)
    have hn : na < nb := by
      rw [hna, hnb] at hg
      exact_mod_cast lt_of_mul_lt_mul_right hg hp.le
    have hn1 : (1 : ℝ) ≤ (nb : ℝ) - na := by
      have : 1 ≤ nb - na := by omega
      exact_mod_cast this
    have e : (2 : ℝ) ^ (E + 1) = 2 ^ 53 * 2 ^ (E - 52) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    rw [e] at h2
    have k := mul_le_mul_of_nonneg_right hn1 hp.le
    have : g - A = ((nb : ℝ) - na) * 2 ^ (E - 52) := by rw [hna, hnb]; ring
    linarith only [k, h2, this]
  have down : ∀ t, A < t → t < A + 1 / 2 ^ 53 * A → Model.roundAt fmt t .down = A := by
    intro t t0 t1
    have P := round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) t
    have g1 : OnGrid (Model.roundAt fmt t .down) := (onGrid_iff _).1 P.1
    have l : A ≤ Model.roundAt fmt t .down := P.2.2 A ((onGrid_iff _).2 gA) t0.le
    have r : Model.roundAt fmt t .down ≤ t := P.2.1
    rcases l.lt_or_eq with c | c
    · have := gap _ g1 c
      linarith only [this, r, t1]
    · exact c.symm
  have up : ∀ s t, A < s → A < t → t < A + 1 / 2 ^ 53 * A →
      Model.roundAt fmt t .up ≤ Model.roundAt fmt s .up := by
    intro s t s0 t0 t1
    have P := round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) s
    have Q := round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) t
    have g1 : OnGrid (Model.roundAt fmt s .up) := (onGrid_iff _).1 P.1
    have l : s ≤ Model.roundAt fmt s .up := P.2.1
    have := gap _ g1 (s0.trans_le l)
    exact Q.2.2 _ P.1 (t1.le.trans this)
  rcases hm with rfl | rfl | rfl
  · rw [down z hz hz', down w hw hw']
  · exact le_antisymm (up w z hw hz hz') (up z w hz hw hw')
  · rw [Model.roundAt_of_nonneg fmt (by decide) (by decide) (A0.trans hz).le,
      Model.roundAt_of_nonneg fmt (by decide) (by decide) (A0.trans hw).le]
    change Model.roundAt fmt z .down = Model.roundAt fmt w .down
    rw [down z hz hz', down w hw hw']

/-- The common bound for separated magnitudes, including a subnormal lower operand. -/
theorem far_bounds {wa wb : BitVec 64} (h2 : wa.toNat < 2047 * 2 ^ 52)
    (h3 : wb.toNat ≤ wa.toNat) (hf : (0x01bfffffffffffff#64).toNat < (wa - wb).toNat) :
    let A := wordVal wa.toNat
    let B := wordVal wb.toNat
    (2 : ℝ) ^ (-995 : ℤ) ≤ A ∧ Real.sqrt (A ^ 2 + B ^ 2) < A + 1 / 2 ^ 53 * A := by
  rw [show (0x01bfffffffffffff#64).toNat = 28 * 2 ^ 52 - 1 from rfl,
    BitVec.toNat_sub_of_le (BitVec.le_def.2 h3)] at hf
  obtain ⟨fa, va, ta⟩ := word_val (w := wa) (by omega)
  obtain ⟨fb, vb, tb⟩ := word_val (w := wb) (by omega)
  set A := wordVal wa.toNat with hA
  set B := wordVal wb.toNat with hB
  have hAlo : 2 ^ (((wa.toNat / 2 ^ 52 : ℕ) : ℤ) - 1023) ≤ A := by
    have := (le_abs_of_word fa (T := wa.toNat / 2 ^ 52) (by omega) (by rw [ta]; omega)).1
    rwa [va, abs_of_nonneg (wordVal_nn _)] at this
  have A995 : (2 : ℝ) ^ (-995 : ℤ) ≤ A :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) hAlo
  have A0 : 0 < A := (two_zpow_pos _).trans_le A995
  have B0 : 0 ≤ B := wordVal_nn _
  have hBA : B ≤ A / 2 ^ 27 := by
    have := abs_lt_of_word fb (T := wb.toNat / 2 ^ 52 + 1) (by omega) (by rw [tb]; omega)
    rw [vb, abs_of_nonneg (wordVal_nn _)] at this
    refine this.le.trans (le_trans (zpow_le_zpow_right₀ (by norm_num)
      (show ((wb.toNat / 2 ^ 52 + 1 : ℕ) : ℤ) - 1023 ≤ ((wa.toNat / 2 ^ 52 : ℕ) : ℤ) - 1023 - 27 by
        omega)) ?_)
    rw [zpow_sub₀ (by norm_num)]
    exact div_le_div_of_nonneg_right hAlo (by positivity)
  set N := Real.sqrt (A ^ 2 + B ^ 2)
  have N2 : N ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have NA : N < A + 1 / 2 ^ 53 * A := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [N2]
    have hb2 : B ^ 2 ≤ A ^ 2 / 2 ^ 54 := by
      have := pow_le_pow_left₀ B0 hBA 2
      rwa [div_pow, ← pow_mul] at this
    have e : (A + 1 / 2 ^ 53 * A) ^ 2 = A ^ 2 + A ^ 2 / 2 ^ 52 + (A / 2 ^ 53) ^ 2 := by ring
    rw [e]
    have A2 : 0 < A ^ 2 := pow_pos A0 2
    linarith only [hb2, A2, sq_nonneg (A / 2 ^ 53)]
  exact ⟨A995, NA⟩

/-- **The small `b`**: `a + min(b, 2^-1074)` rounds as the norm. -/
private theorem far_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {wa wb : BitVec 64}
    (h2 : wa.toNat < 0x7fefffffffffffff) (h3 : wb.toNat ≤ wa.toNat)
    (hf : (0x01bfffffffffffff#64).toNat < (wa - wb).toNat) :
    Fin64 (ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits wa.toNat)
        (ExecFloat.Binary.ofNatBits (anC wb).toNat) m) ∧
      val (ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits wa.toNat)
        (ExecFloat.Binary.ofNatBits (anC wb).toNat) m) =
        Model.roundAt fmt (Real.sqrt (wordVal wa.toNat ^ 2 + wordVal wb.toNat ^ 2)) m := by
  obtain ⟨A995, NA⟩ := far_bounds (by omega) h3 hf
  obtain ⟨fa, va, -⟩ := word_val (w := wa) (by omega)
  set A := wordVal wa.toNat
  set B := wordVal wb.toNat with hB
  have A0 : 0 < A := (two_zpow_pos _).trans_le A995
  have B0 : 0 ≤ B := wordVal_nn _
  have hC : Fin64 (ExecFloat.Binary.ofNatBits (anC wb).toNat : Binary64) ∧
      0 ≤ val (ExecFloat.Binary.ofNatBits (anC wb).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (anC wb).toNat : Binary64) ≤ A * 2 ^ (-60 : ℤ) ∧
      (B = 0 → val (ExecFloat.Binary.ofNatBits (anC wb).toNat : Binary64) = 0) ∧
      (0 < B → 0 < val (ExecFloat.Binary.ofNatBits (anC wb).toNat : Binary64)) := by
    have z : wordVal 0 = 0 := by norm_num [wordVal]
    unfold anC
    split_ifs with h
    · obtain ⟨f, v, -⟩ := word_val (w := 1#64) (by decide)
      have vv : wordVal (1#64).toNat = 2 ^ (-1074 : ℤ) := by norm_num [wordVal]
      have bp : 0 < B := by rw [← z]; exact wordVal_lt h
      have b : (2 : ℝ) ^ (-1074 : ℤ) ≤ A * 2 ^ (-60 : ℤ) :=
        le_trans (by norm_num) (mul_le_mul_of_nonneg_right A995 (two_zpow_pos (-60)).le)
      rw [v, vv]
      exact ⟨f, (two_zpow_pos _).le, b, fun h => absurd h bp.ne', fun _ => two_zpow_pos _⟩
    · obtain ⟨f, v, -⟩ := word_val (w := 0#64) (by decide)
      have w0 : wb.toNat = 0 := by rw [show (0#64).toNat = 0 from rfl] at h; omega
      have b0 : B = 0 := by rw [hB, w0, z]
      rw [v, show (0#64).toNat = 0 from rfl, z]
      exact ⟨f, le_rfl, (mul_pos A0 (two_zpow_pos _)).le, fun _ => rfl, fun h => absurd b0 h.ne'⟩
  obtain ⟨fc, c0, c1, c2, c3⟩ := hC
  set C := val (ExecFloat.Binary.ofNatBits (anC wb).toNat : Binary64) with hCd
  -- Even round-up has a finite successor. The word of maxFinite is excluded.
  have hmax : A ≤ 9007199254740990 * 2 ^ (971 : ℤ) :=
    le_trans (wordVal_le (by omega : wa.toNat ≤ 0x7feffffffffffffe))
      (by norm_num [wordVal, wordAbs])
  have big : |val (ExecFloat.Binary.ofNatBits wa.toNat : Binary64) +
      val (ExecFloat.Binary.ofNatBits (anC wb).toNat : Binary64)| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [va, ← hCd, abs_of_nonneg (add_nonneg A0.le c0), posMax_eq]
    norm_num at c1 hmax ⊢
    linarith only [c1, hmax]
  obtain ⟨fr, vr⟩ : Fin64 (ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits wa.toNat)
      (ExecFloat.Binary.ofNatBits (anC wb).toNat) m) ∧
      val (ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits wa.toNat)
        (ExecFloat.Binary.ofNatBits (anC wb).toNat) m) =
        Model.roundAt fmt (val (ExecFloat.Binary.ofNatBits wa.toNat : Binary64) + C) m := by
    unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    change (ExecFloat.Binary.toModel (ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits wa.toNat)
      (ExecFloat.Binary.ofNatBits (anC wb).toNat) m)).isFinite = true ∧ _
    rw [ExecFloat.Binary.toModel_add]
    exact Model.add_finite_roundAt fmt_ieee fa fc big
  rw [va] at vr
  refine ⟨fr, vr.trans ?_⟩
  rcases B0.lt_or_eq with hb | hb
  swap
  · rw [c2 hb.symm, ← hb]
    rw [add_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq A0.le]
  have gA : OnGrid A := by rw [← va]; exact onGrid_val fa
  set N := Real.sqrt (A ^ 2 + B ^ 2) with hN
  have N2 : N ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have N0 : 0 ≤ N := Real.sqrt_nonneg _
  have AN : A < N := by
    refine lt_of_pow_lt_pow_left₀ 2 N0 ?_
    rw [N2]; exact lt_add_of_pos_right _ (pow_pos hb 2)
  refine round_above hm gA A0 (lt_add_of_pos_right _ (c3 hb)) ?_ AN NA
  have : A * 2 ^ (-60 : ℤ) < 1 / 2 ^ 53 * A := by
    rw [mul_comm (1 / 2 ^ 53 : ℝ)]
    exact mul_lt_mul_of_pos_left (by norm_num) A0
  exact (add_lt_add_iff_left A).2 (c1.trans_lt this)

/-! ## The scale -/

theorem scale_spec {wa : BitVec 64} (h1 : 61 * 2 ^ 52 ≤ wa.toNat) (h2 : wa.toNat < 2045 * 2
    ^ 52) :
    ∃ n : ℤ, -600 ≤ n ∧ n ≤ 600 ∧ Fin64 (anK wa) ∧ val (anK wa) = 2 ^ n ∧ Fin64 (anKi wa) ∧
      val (anKi wa) = 2 ^ (-n) ∧ 1 / 2 ^ 400 ≤ wordVal wa.toNat * 2 ^ n ∧
      wordVal wa.toNat * 2 ^ n ≤ 2 ^ 500 := by
  obtain ⟨fa, va, ta⟩ := word_val (w := wa) (by omega)
  have lo : ∀ T : ℕ, 1 ≤ T → T * 2 ^ 52 ≤ wa.toNat → 2 ^ ((T : ℤ) - 1023) ≤ wordVal wa.toNat := by
    intro T hT h
    have := (le_abs_of_word fa hT (by rw [ta]; omega)).1
    rwa [va, abs_of_nonneg (wordVal_nn _)] at this
  have hi : ∀ T : ℕ, 1 ≤ T → T ≤ 2047 → wa.toNat < T * 2 ^ 52 →
      wordVal wa.toNat ≤ 2 ^ ((T : ℤ) - 1023) := by
    intro T hT hT' h
    have := abs_lt_of_word fa hT (by rw [ta]; omega)
    rw [va, abs_of_nonneg (wordVal_nn _)] at this
    exact this.le
  have w0 : (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) =
      ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := rfl
  have c1 : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 2 ^ (0 : ℤ) := by
    have h := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨h.1, by rw [h.2]; norm_num⟩
  have c2 : Fin64 (ExecFloat.Binary.ofNatBits 0x6570000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x6570000000000000 : Binary64) = 2 ^ (600 : ℤ) := by
    have h := of_decodes (w := 0x6570000000000000) (q := 2 ^ 600) (by decide +kernel)
    exact ⟨h.1, by rw [h.2]; push_cast; norm_num⟩
  have c3 : Fin64 (ExecFloat.Binary.ofNatBits 0x1a70000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x1a70000000000000 : Binary64) = 2 ^ (-600 : ℤ) := by
    have h := of_decodes (w := 0x1a70000000000000) (q := 1 / 2 ^ 600) (by decide +kernel)
    exact ⟨h.1, by rw [h.2]; push_cast; rw [zpow_neg]; norm_num⟩
  have e400 : (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) := by rw [zpow_neg, one_div]; norm_num
  have e500 : (2 : ℝ) ^ 500 = 2 ^ (500 : ℤ) := by norm_num
  have fin : ∀ (n a b : ℤ), 2 ^ a ≤ wordVal wa.toNat → wordVal wa.toNat ≤ 2 ^ b → -400 ≤ a + n →
      b + n ≤ 500 → 1 / 2 ^ 400 ≤ wordVal wa.toNat * 2 ^ n ∧ wordVal wa.toNat * 2 ^ n ≤ 2 ^ 500 :=
          by
    intro n a b ha hb h3 h4
    rw [e400, e500]
    constructor
    · refine le_trans (zpow_le_zpow_right₀ (by norm_num) h3) ?_
      rw [zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_right ha (two_zpow_pos n).le
    · refine le_trans (mul_le_mul_of_nonneg_right hb (two_zpow_pos n).le) ?_
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) h4
  unfold anK anKi
  rw [show (0x5f30000000000000#64).toNat = 1523 * 2 ^ 52 from rfl,
    show (0x26f0000000000000#64).toNat = 623 * 2 ^ 52 from rfl]
  split_ifs with a b
  · refine ⟨600, by norm_num, le_rfl, c2.1, c2.2, c3.1, c3.2, ?_⟩
    exact fin 600 _ _ (lo 61 (by norm_num) h1) (hi 623 (by norm_num) (by norm_num) b) (by norm_num)
      (by norm_num)
  · refine ⟨0, by norm_num, by norm_num, c1.1, c1.2, c1.1, by rw [neg_zero]; exact c1.2, ?_⟩
    exact fin 0 _ _ (lo 623 (by norm_num) (not_lt.1 b)) (hi 1523 (by norm_num) (by norm_num) a) (by
        norm_num)
      (by norm_num)
  · refine ⟨-600, le_rfl, by norm_num, c3.1, c3.2, c2.1, by rw [neg_neg]; exact c2.2, ?_⟩
    exact fin (-600) _ _ (lo 1523 (by norm_num) (not_lt.1 a)) (hi 2045 (by norm_num) (by norm_num)
        h2)
      (by norm_num) (by norm_num)

/-! ## The function -/

/-- `anKer_near`, at the bound `anG_cases` asks. -/
theorem anKer_near70 (m : Mode) {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B)
    (ha0 : 1 / 2 ^ 400 ≤ val A) (ha1 : val A ≤ 2 ^ 500) (hb0 : val A / 2 ^ 29 ≤ val B)
    (hb1 : val B ≤ val A) :
    Fin64 (anKer m A B).1 ∧ Fin64 (anKer m A B).2 ∧
      |val (anKer m A B).1 + val (anKer m A B).2 - Real.sqrt (val A ^ 2 + val B ^ 2)| ≤
        1 / 2 ^ 70 * Real.sqrt (val A ^ 2 + val B ^ 2) ∧
      |val (anKer m A B).2| ≤ 1 / 2 ^ 40 * Real.sqrt (val A ^ 2 + val B ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := anKer_near m fA fB ha0 ha1 hb0 hb1
  exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)), h4⟩

/-- Bounds shared by the fixed-scale and binade-scale kernels. -/
theorem near_bounds {x y : Binary64}
    (hd : (anHi x y - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat)
    (hf : ¬ (0x01bfffffffffffff#64).toNat < (anHi x y - anLo x y).toNat) :
    let A := wordVal (anHi x y).toNat
    let B := wordVal (anLo x y).toNat
    let N := Hypot.norm (val x) (val y)
    2 ^ (-962 : ℤ) ≤ A ∧ A < 2 ^ (1022 : ℤ) ∧ N ^ 2 = A ^ 2 + B ^ 2 ∧
      0 ≤ N ∧ A ≤ N ∧ N ≤ 3 / 2 * A ∧ A / 2 ^ 29 ≤ B := by
  obtain ⟨h1, h2, h3, -, -, hN⟩ := words hd
  obtain ⟨fa, va, ta⟩ := word_val (w := anHi x y) (by omega)
  obtain ⟨fb, vb, tb⟩ := word_val (w := anLo x y) (by omega)
  set wa := anHi x y
  set wb := anLo x y
  set A := wordVal wa.toNat with hA
  set B := wordVal wb.toNat with hB
  have A962 : (2 : ℝ) ^ (-962 : ℤ) ≤ A := by
    have := (le_abs_of_word fa (T := 61) (by norm_num) (by rw [ta]; omega)).1
    rwa [va, abs_of_nonneg (wordVal_nn _)] at this
  have Ahi : A < 2 ^ (1022 : ℤ) := by
    have := abs_lt_of_word fa (T := 2045) (by norm_num) (by rw [ta]; omega)
    rw [va, abs_of_nonneg (wordVal_nn _)] at this
    simpa using this
  have A0 : 0 < A := (two_zpow_pos _).trans_le A962
  have B0 : 0 ≤ B := wordVal_nn _
  have BA : B ≤ A := wordVal_le h3
  set N := Hypot.norm (val x) (val y)
  have N2 : N ^ 2 = A ^ 2 + B ^ 2 := by
    rw [hN]; exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have N0 : 0 ≤ N := by rw [hN]; exact Real.sqrt_nonneg _
  have AN : A ≤ N := by
    refine le_of_pow_le_pow_left₀ two_ne_zero N0 ?_
    rw [N2]; exact le_add_of_nonneg_right (sq_nonneg _)
  have NA : N ≤ 3 / 2 * A := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [N2, mul_pow]
    have := pow_le_pow_left₀ B0 BA 2
    linarith only [this, sq_nonneg A]
  rw [show (0x01bfffffffffffff#64).toNat = 28 * 2 ^ 52 - 1 from rfl,
    BitVec.toNat_sub_of_le (BitVec.le_def.2 h3)] at hf
  have hAB : A / 2 ^ 29 ≤ B := by
    have c1 := (le_abs_of_word fb (T := wb.toNat / 2 ^ 52) (by omega) (by rw [tb]; omega)).1
    rw [vb, abs_of_nonneg (wordVal_nn _)] at c1
    have c2 := abs_lt_of_word fa (T := wa.toNat / 2 ^ 52 + 1) (by omega) (by rw [ta]; omega)
    rw [va, abs_of_nonneg (wordVal_nn _)] at c2
    refine le_trans ?_ c1
    rw [div_le_iff₀ (by positivity), show (2 : ℝ) ^ 29 = 2 ^ (29 : ℤ) by norm_num,
      ← zpow_add₀ (by norm_num)]
    exact c2.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  exact ⟨A962, Ahi, N2, N0, AN, NA, hAB⟩

/-- The scaled words of two operands of like size in the range: what a kernel is given. -/
theorem near_args (m : Mode) (x y : Binary64)
    (hd : (anHi x y - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat)
    (hf : ¬ (0x01bfffffffffffff#64).toNat < (anHi x y - anLo x y).toNat) :
    Fin64 x ∧ Fin64 y ∧ 2 ^ (-962 : ℤ) ≤ Hypot.norm (val x) (val y) ∧
      Hypot.norm (val x) (val y) ≤ 3 / 2 * 2 ^ (1022 : ℤ) ∧
      ∃ n : ℤ,
        let A := ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits (anHi x y).toNat) (anK (anHi x y)) m
        let B := ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits (anLo x y).toNat) (anK (anHi x y)) m
        Fin64 A ∧ Fin64 B ∧ Fin64 (anKi (anHi x y)) ∧ val (anKi (anHi x y)) = 2 ^ (-n) ∧
          1 / 2 ^ 400 ≤ val A ∧ val A ≤ 2 ^ 500 ∧ val A / 2 ^ 29 ≤ val B ∧ val B ≤ val A ∧
          Real.sqrt (val A ^ 2 + val B ^ 2) = Hypot.norm (val x) (val y) * 2 ^ n ∧
          1 / 2 ^ 400 ≤ Hypot.norm (val x) (val y) * 2 ^ n ∧
          Hypot.norm (val x) (val y) * 2 ^ n ≤ 2 ^ 501 := by
  obtain ⟨h1, h2, h3, fx, fy, -⟩ := words hd
  obtain ⟨fa, va, -⟩ := word_val (w := anHi x y) (by omega)
  obtain ⟨fb, vb, -⟩ := word_val (w := anLo x y) (by omega)
  set wa := anHi x y
  set wb := anLo x y
  set A := wordVal wa.toNat with hA
  set B := wordVal wb.toNat with hB
  set N := Hypot.norm (val x) (val y)
  obtain ⟨A962, Ahi, N2, N0, AN, NA, hAB⟩ := near_bounds hd hf
  have A0 : 0 < A := (two_zpow_pos _).trans_le A962
  have BA : B ≤ A := wordVal_le h3
  refine ⟨fx, fy, A962.trans AN, NA.trans (mul_le_mul_of_nonneg_left Ahi.le (by norm_num)), ?_⟩
  obtain ⟨n, n1, n2, fk, vk, fki, vki, s1, s2⟩ := scale_spec h1 h2
  rw [← hA] at s1 s2
  have pn := two_zpow_pos n
  have B429 : (2 : ℝ) ^ (-1022 : ℤ) ≤ B * 2 ^ n := by
    have h := mul_le_mul_of_nonneg_right hAB pn.le
    refine le_trans ?_ h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ s1
    rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by rw [zpow_neg, one_div]; norm_num,
      show (2 : ℝ) ^ 29 = 2 ^ (29 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have scaled : ∀ {X : Binary64} {v : ℝ}, Fin64 X → val X = v → (2 : ℝ) ^ (-1022 : ℤ) ≤ v →
      (2 : ℝ) ^ (-1022 : ℤ) ≤ v * 2 ^ n → v * 2 ^ n ≤ 2 ^ 500 →
      Fin64 (ExecFloat.Binary.mul X (anK wa) m) ∧
        val (ExecFloat.Binary.mul X (anK wa) m) = v * 2 ^ n := by
    intro X v fX vX v0 v1 v2
    have pv : 0 < v := (two_zpow_pos _).trans_le v0
    obtain ⟨f, w⟩ := mulM_spec m fX fk (by
      rw [vX, vk, abs_of_pos (mul_pos pv pn)]
      refine v2.trans ?_
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast 2 1023]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num))
    refine ⟨f, ?_⟩
    rw [w, vX, vk, roundAtM_mul_two_zpow m n (by rwa [abs_of_pos pv])
      (by rwa [abs_of_pos (mul_pos pv pn)]), roundAtM_of_onGrid m (vX ▸ onGrid_val fX)]
  have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 400 := by
    rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by rw [zpow_neg, one_div]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have A1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ A :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) A962
  have B1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ B := by
    refine le_trans ?_ hAB
    rw [le_div_iff₀ (by positivity), show (2 : ℝ) ^ 29 = 2 ^ (29 : ℤ) by norm_num,
      ← zpow_add₀ (by norm_num)]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) A962
  have Bn : B * 2 ^ n ≤ A * 2 ^ n := mul_le_mul_of_nonneg_right BA pn.le
  obtain ⟨fA', vA'⟩ := scaled fa va A1022 (low.trans s1) s2
  obtain ⟨fB', vB'⟩ := scaled fb vb B1022 B429 (Bn.trans s2)
  have eN : Real.sqrt (val (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wa.toNat) (anK wa)
      m) ^ 2 +
      val (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wb.toNat) (anK wa) m) ^ 2) = N * 2 ^
          n := by
    rw [vA', vB', show (A * 2 ^ n) ^ 2 + (B * 2 ^ n) ^ 2 = (N * 2 ^ n) ^ 2 by
      rw [mul_pow N, N2]; ring, Real.sqrt_sq (mul_nonneg N0 pn.le)]
  refine ⟨n, fA', fB', fki, vki, by rw [vA']; exact s1, by rw [vA']; exact s2, ?_, by rw [vA', vB']; exact Bn,
    eN, s1.trans (mul_le_mul_of_nonneg_right AN pn.le), ?_⟩
  · rw [vA', vB']
    have := mul_le_mul_of_nonneg_right hAB pn.le
    exact le_of_eq_of_le (by ring) this
  refine (mul_le_mul_of_nonneg_right NA pn.le).trans ?_
  rw [mul_assoc, pow_succ']
  exact mul_le_mul (by norm_num) s2 (mul_pos A0 pn).le (by norm_num)

/-- **Two operands of like size in the range**, in any mode: the kernel on the scaled words. -/
theorem near_spec (k : Mode → Binary64 → Binary64 → Binary64 × Binary64) {δ ε : ℝ}
    (hk : ∀ (m : Mode) {A B : Binary64}, Fin64 A → Fin64 B → 1 / 2 ^ 400 ≤ val A → val A ≤ 2 ^ 500 →
      val A / 2 ^ 29 ≤ val B → val B ≤ val A →
      Fin64 (k m A B).1 ∧ Fin64 (k m A B).2 ∧
        |val (k m A B).1 + val (k m A B).2 - Real.sqrt (val A ^ 2 + val B ^ 2)| ≤
          δ * Real.sqrt (val A ^ 2 + val B ^ 2) ∧
        |val (k m A B).2| ≤ ε * Real.sqrt (val A ^ 2 + val B ^ 2))
    (m : Mode) (x y : Binary64)
    (hd : (anHi x y - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat)
    (hf : ¬ (0x01bfffffffffffff#64).toNat < (anHi x y - anLo x y).toNat) :
    Fin64 x ∧ Fin64 y ∧ 2 ^ (-962 : ℤ) ≤ Hypot.norm (val x) (val y) ∧
      Hypot.norm (val x) (val y) ≤ 3 / 2 * 2 ^ (1022 : ℤ) ∧
      ∃ n : ℤ,
        let hl := k m (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits (anHi x y).toNat)
            (anK (anHi x y)) m)
          (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits (anLo x y).toNat) (anK (anHi x y)) m)
        Fin64 hl.1 ∧ Fin64 hl.2 ∧ Fin64 (anKi (anHi x y)) ∧ val (anKi (anHi x y)) = 2 ^ (-n) ∧
          |val hl.1 + val hl.2 - Hypot.norm (val x) (val y) * 2 ^ n| ≤
            δ * (Hypot.norm (val x) (val y) * 2 ^ n) ∧
          |val hl.2| ≤ ε * (Hypot.norm (val x) (val y) * 2 ^ n) ∧
          1 / 2 ^ 400 ≤ Hypot.norm (val x) (val y) * 2 ^ n ∧
          Hypot.norm (val x) (val y) * 2 ^ n ≤ 2 ^ 501 := by
  obtain ⟨fx, fy, N0, N1, n, fA, fB, fki, vki, a1, a2, a3, a4, eN, s1, s2⟩ := near_args m x y hd hf
  obtain ⟨fh, fl, k1, k2⟩ := hk m fA fB a1 a2 a3 a4
  rw [eN] at k1 k2
  exact ⟨fx, fy, N0, N1, n, fh, fl, fki, vki, k1, k2, s1, s2⟩

/-- **The cases of a program with the ending `e`** in a directed mode: NaN; or the norm `N` of
finite
inputs, in the normal range, with the result `N` rounded in the mode, or `e` of a double-double near
`N·2^n` scaled back. -/
theorem anG_cases (k : Mode → Binary64 → Binary64 → Binary64 × Binary64) {δ ε : ℝ}
    (hk : ∀ (m : Mode) {A B : Binary64}, Fin64 A → Fin64 B → 1 / 2 ^ 400 ≤ val A → val A ≤ 2 ^ 500 →
      val A / 2 ^ 29 ≤ val B → val B ≤ val A →
      Fin64 (k m A B).1 ∧ Fin64 (k m A B).2 ∧
        |val (k m A B).1 + val (k m A B).2 - Real.sqrt (val A ^ 2 + val B ^ 2)| ≤
          δ * Real.sqrt (val A ^ 2 + val B ^ 2) ∧
        |val (k m A B).2| ≤ ε * Real.sqrt (val A ^ 2 + val B ^ 2))
    (e : Mode → Binary64 → Binary64 → Binary64) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x y : Binary64) :
    anG k e m x y = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      Fin64 x ∧ Fin64 y ∧ 2 ^ (-995 : ℤ) ≤ Hypot.norm (val x) (val y) ∧
        ((Fin64 (anG k e m x y) ∧
            val (anG k e m x y) = Model.roundAt fmt (Hypot.norm (val x) (val y)) m) ∨
          2 ^ (-962 : ℤ) ≤ Hypot.norm (val x) (val y) ∧
          Hypot.norm (val x) (val y) ≤ 3 / 2 * 2 ^ (1022 : ℤ) ∧
          ∃ (h l ki : Binary64) (n : ℤ), anG k e m x y = ExecFloat.Binary.mul (e m h l) ki m ∧
            Fin64 h ∧ Fin64 l ∧ Fin64 ki ∧ val ki = 2 ^ (-n) ∧
            |val h + val l - Hypot.norm (val x) (val y) * 2 ^ n| ≤
              δ * (Hypot.norm (val x) (val y) * 2 ^ n) ∧
            |val l| ≤ ε * (Hypot.norm (val x) (val y) * 2 ^ n) ∧
            1 / 2 ^ 400 ≤ Hypot.norm (val x) (val y) * 2 ^ n ∧
            Hypot.norm (val x) (val y) * 2 ^ n ≤ 2 ^ 501) := by
  unfold anG
  dsimp only
  split_ifs with far hd
  · have hh : (0x01bfffffffffffff#64).toNat < (anHi x y - anLo x y).toNat ∧
        (anHi x y).toNat < 0x7fefffffffffffff := by
      unfold anFar at far
      split at far
      · exact ⟨by assumption, of_decide_eq_true far⟩
      · contradiction
    obtain ⟨gap, h2⟩ := hh
    obtain ⟨h3, fx, fy, hN⟩ := finite_words (x := x) (y := y) (by omega)
    have f := far_spec hm h2 h3 gap
    rw [← hN] at f
    refine .inr ⟨fx, fy, ?_, .inl f⟩
    rw [hN]
    obtain ⟨fa, va, ta⟩ := word_val (w := anHi x y) (by omega)
    have lower : 28 * 2 ^ 52 ≤ (anHi x y).toNat := by
      rw [BitVec.toNat_sub_of_le (show anLo x y ≤ anHi x y from BitVec.le_def.mpr h3)] at gap
      norm_num at gap
      omega
    have := (le_abs_of_word fa (T := 28) (by norm_num) (by rw [ta]; omega)).1
    rw [va, abs_of_nonneg (wordVal_nn _)] at this
    exact this.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
  · right
    obtain ⟨h1, h2, h3, fx, fy, hN⟩ := words hd
    have hf : ¬ (0x01bfffffffffffff#64).toNat < (anHi x y - anLo x y).toNat := by
      intro h
      apply far
      unfold anFar
      rw [ite_eq_left h]
      apply decide_eq_true
      norm_num
      omega
    obtain ⟨fa, va, ta⟩ := word_val (w := anHi x y) (by omega)
    obtain ⟨fb, vb, tb⟩ := word_val (w := anLo x y) (by omega)
    set wa := anHi x y
    set wb := anLo x y
    set A := wordVal wa.toNat with hA
    set B := wordVal wb.toNat with hB
    have A962 : (2 : ℝ) ^ (-962 : ℤ) ≤ A := by
      have := (le_abs_of_word fa (T := 61) (by norm_num) (by rw [ta]; omega)).1
      rwa [va, abs_of_nonneg (wordVal_nn _)] at this
    have Ahi : A < 2 ^ (1022 : ℤ) := by
      have := abs_lt_of_word fa (T := 2045) (by norm_num) (by rw [ta]; omega)
      rw [va, abs_of_nonneg (wordVal_nn _)] at this
      simpa using this
    have A0 : 0 < A := (two_zpow_pos _).trans_le A962
    have B0 : 0 ≤ B := wordVal_nn _
    have BA : B ≤ A := wordVal_le h3
    set N := Hypot.norm (val x) (val y)
    have N2 : N ^ 2 = A ^ 2 + B ^ 2 := by
      rw [hN]; exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have N0 : 0 ≤ N := by rw [hN]; exact Real.sqrt_nonneg _
    have AN : A ≤ N := by
      refine le_of_pow_le_pow_left₀ two_ne_zero N0 ?_
      rw [N2]; exact le_add_of_nonneg_right (sq_nonneg _)
    have NA : N ≤ 3 / 2 * A := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [N2, mul_pow]
      have := pow_le_pow_left₀ B0 BA 2
      linarith only [this, sq_nonneg A]
    have N962 := A962.trans AN
    refine ⟨fx, fy, le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) N962,
      .inr ⟨N962, NA.trans (mul_le_mul_of_nonneg_left Ahi.le (by norm_num)), ?_⟩⟩
    obtain ⟨-, -, -, -, n, fh, fl, fki, vki, k1, k2, s1, s2⟩ := near_spec k hk m x y hd hf
    exact ⟨_, _, anKi (anHi x y), n, rfl, fh, fl, fki, vki, k1, k2, s1, s2⟩
  · exact .inl rfl

/-- A result near `N·2^n`, scaled back by `2^-n`: exact. -/
theorem unscale {m : Mode} {r ki : Binary64} {N : ℝ} {n : ℤ} (fr : Fin64 r) (fk : Fin64 ki)
    (vk : val ki = 2 ^ (-n)) (N0 : 2 ^ (-962 : ℤ) ≤ N) (N1 : N ≤ 3 / 2 * 2 ^ (1022 : ℤ))
    (s1 : 1 / 2 ^ 400 ≤ N * 2 ^ n) (hr : |val r - N * 2 ^ n| ≤ 1 / 2 ^ 40 * (N * 2 ^ n)) :
    Fin64 (ExecFloat.Binary.mul r ki m) ∧ val (ExecFloat.Binary.mul r ki m) = val r * 2 ^ (-n) := by
  have pn := two_zpow_pos (-n)
  have Np : 0 < N := (two_zpow_pos _).trans_le N0
  have P0 : 0 < N * 2 ^ n := lt_of_lt_of_le (by positivity) s1
  have eN : N * 2 ^ n * 2 ^ (-n) = N := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  obtain ⟨d1, d2⟩ := abs_le.1 hr
  have r0 : 0 < val r := by linarith only [d1, P0]
  have r1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val r| := by
    rw [abs_of_pos r0]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 401 := by
      rw [show (1 : ℝ) / 2 ^ 401 = 2 ^ (-401 : ℤ) by rw [zpow_neg, one_div]; norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine this.trans ?_
    rw [show (1 : ℝ) / 2 ^ 401 = 1 / 2 ^ 400 / 2 by rw [pow_succ]; ring]
    linarith only [s1, d1, P0]
  have lo : (99 / 100 : ℝ) * N ≤ val r * 2 ^ (-n) := by
    have h := mul_le_mul_of_nonneg_right (show 99 / 100 * (N * 2 ^ n) ≤ val r by linarith only [d1,
        P0]) pn.le
    rwa [mul_assoc, eN] at h
  have hi : val r * 2 ^ (-n) ≤ 101 / 100 * N := by
    have h := mul_le_mul_of_nonneg_right (show val r ≤ 101 / 100 * (N * 2 ^ n) by linarith only
        [d2, P0]) pn.le
    rwa [mul_assoc, eN] at h
  have r2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val r * 2 ^ (-n)| := by
    rw [abs_of_pos (mul_pos r0 pn)]
    refine le_trans ?_ lo
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 99 / 100 * 2 ^ (-962 : ℤ) := by
      rw [show (-962 : ℤ) = -1022 + 60 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (-1022)]
      have := two_zpow_pos (-1022)
      have h60 : (1 : ℝ) ≤ 99 / 100 * 2 ^ (60 : ℤ) := by norm_num
      have := mul_le_mul_of_nonneg_left h60 this.le
      linarith only [this]
    exact this.trans (mul_le_mul_of_nonneg_left N0 (by norm_num))
  obtain ⟨f, w⟩ := mulM_spec m fr fk (by
    rw [vk, abs_of_pos (mul_pos r0 pn)]
    refine hi.trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 * 2 ^ (1022 : ℤ) by
      rw [show (1023 : ℤ) = 1 + 1022 by norm_num, zpow_add₀ (by norm_num), zpow_one]]
    have p := two_zpow_pos 1022
    generalize (2 : ℝ) ^ (1022 : ℤ) = T at N1 p ⊢
    linarith only [N1, p])
  refine ⟨f, ?_⟩
  rw [w, vk, roundAtM_mul_two_zpow m (-n) r1 r2, roundAtM_of_onGrid m (onGrid_val fr)]

private theorem nan_mul (a b : Binary64) (h : ExecFloat.Binary.isNaN a = true) (m : Mode) :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.mul a b m) = true := by
  unfold ExecFloat.Binary.isNaN at h ⊢
  rw [ExecFloat.Binary.toModel_mul]
  exact Model.isNaN_mul_of_isNaN (Or.inl h) _

private theorem isNaN_const :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) =
        true :=
  sp64_isNaN_nan

/-- **The faithful ending in a directed mode**, around any kernel near enough. -/
theorem anG_fix_spec (k : Mode → Binary64 → Binary64 → Binary64 × Binary64)
    (hk : ∀ (m : Mode) {A B : Binary64}, Fin64 A → Fin64 B → 1 / 2 ^ 400 ≤ val A → val A ≤ 2 ^ 500 →
      val A / 2 ^ 29 ≤ val B → val B ≤ val A →
      Fin64 (k m A B).1 ∧ Fin64 (k m A B).2 ∧
        |val (k m A B).1 + val (k m A B).2 - Real.sqrt (val A ^ 2 + val B ^ 2)| ≤
          1 / 2 ^ 70 * Real.sqrt (val A ^ 2 + val B ^ 2) ∧
        |val (k m A B).2| ≤ 1 / 2 ^ 40 * Real.sqrt (val A ^ 2 + val B ^ 2))
    {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x y : Binary64) :
    ExecFloat.Binary.isNaN (anG k fixDD m x y) = true ∨
      Fin64 x ∧ Fin64 y ∧ 0 < Hypot.norm (val x) (val y) ∧ Fin64 (anG k fixDD m x y) ∧
        |val (anG k fixDD m x y) - Hypot.norm (val x) (val y)| ≤ ulp (Hypot.norm (val x) (val y)) := by
  rcases anG_cases k hk fixDD hm x y with h | ⟨fx, fy, w0, h⟩
  · rw [h]; exact .inl isNaN_const
  right
  refine ⟨fx, fy, (two_zpow_pos _).trans_le w0, ?_⟩
  rcases h with ⟨fr, vr⟩ | ⟨N0, N1, h, l, ki, n, er, fh, fl, fk, vk, k1, k2, s1, s2⟩
  · refine ⟨fr, ?_⟩
    rw [vr, Model.roundAt_eq_round]
    exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ _
  set N := Hypot.norm (val x) (val y)
  have pn := two_zpow_pos n
  have Np : 0 < N := (two_zpow_pos _).trans_le N0
  set P := N * 2 ^ n with hP
  have P0 : 0 < P := mul_pos Np pn
  have e1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 401 := by
    rw [show (1 : ℝ) / 2 ^ 401 = 2 ^ (-401 : ℤ) by rw [zpow_neg, one_div]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have P401 : (2 : ℝ) ^ (-1000 : ℤ) ≤ P / 2 := by
    refine e1000.trans ?_
    rw [show (1 : ℝ) / 2 ^ 401 = 1 / 2 ^ 400 / 2 by rw [pow_succ]; ring]
    exact div_le_div_of_nonneg_right s1 (by norm_num)
  obtain ⟨d1, d2⟩ := abs_le.1 k1
  obtain ⟨l1, l2⟩ := abs_le.1 k2
  have hh : P / 2 ≤ val h := by linarith only [d1, l2, P0]
  have hh' : val h ≤ 2 * P := by linarith only [d2, l1, P0]
  have h0 : 0 < val h := lt_of_lt_of_le (by positivity) hh
  have h1000 : (2 : ℝ) * 2 ^ 501 ≤ 2 ^ (1000 : ℤ) := by
    rw [← pow_succ', show (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 from zpow_natCast 2 1000]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have ff := fixDD_faithful hm fh fl (by rw [abs_of_pos h0]; exact P401.trans hh)
    (by rw [abs_of_pos h0]; exact hh'.trans (le_trans (mul_le_mul_of_nonneg_left s2 (by norm_num))
        h1000))
    (by rw [abs_of_pos h0]; exact k2.trans (by linarith only [hh, P0])) (v := P)
    (by rw [abs_of_pos P0]; exact P401.trans (by linarith only [P0]))
    (by rw [abs_of_pos P0]; exact k1.trans (mul_le_mul_of_nonneg_right (by norm_num) P0.le))
  obtain ⟨fr, er'⟩ := ff
  have up : ulp P ≤ 1 / 2 ^ 41 * P := by
    have hu : ulp P = ulp N * 2 ^ n := by
      rw [hP]
      refine ulp_mul_two_zpow n (by
        rw [abs_of_pos Np]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) N0) (by
        rw [← hP, abs_of_pos P0]
        refine le_trans ?_ (P401.trans (by linarith only [P0]))
        exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -1000))
            le_rfl)
    obtain ⟨E, h1, h2⟩ := exists_binade P0.ne'
    rw [abs_of_pos P0] at h1 h2
    have hE : -1021 ≤ E + 1 := by
      by_contra c
      have c1 : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact absurd (h2.trans_le (c1.trans P401)) (not_lt.2 (half_le_self P0.le))
    refine (ulp_le_of_lt P0.ne' hE (by rwa [abs_of_pos P0])).trans ?_
    rw [show E + 1 - 53 = E + (-52) by ring, zpow_add₀ (by norm_num),
      show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by rw [zpow_neg, one_div]; norm_num]
    have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    linarith only [this, P0]
  have un := unscale (m := m) fr fk vk N0 N1 s1 (by
    rw [← hP]; exact er'.trans (up.trans (mul_le_mul_of_nonneg_right (by norm_num) P0.le)))
  rw [er]
  refine ⟨un.1, ?_⟩
  have eN : P * 2 ^ (-n) = N := by
    rw [hP, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  have pn' := two_zpow_pos (-n)
  have eu : ulp N = ulp P * 2 ^ (-n) := by
    have h := ulp_mul_two_zpow (v := P) (-n) (by
      rw [abs_of_pos P0]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -1000))
        (P401.trans (by linarith only [P0]))) (by
      rw [eN, abs_of_pos Np]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) N0)
    rwa [eN] at h
  have e : val (ExecFloat.Binary.mul (fixDD m h l) ki m) - N = (val (fixDD m h l) - P) * 2 ^ (-n)
      := by
    rw [un.2, sub_mul, eN]
  rw [e, abs_mul, abs_of_pos pn', eu]
  exact mul_le_mul_of_nonneg_right er' pn'.le

/-- Point programs may also return the larger magnitude, including positive infinity. -/
def PointOK (p : ℤ) (x y r : Binary64) : Prop :=
  ExecFloat.Binary.isNaN r = true ∨
  ((IsInf64 x ∨ IsInf64 y) ∧ r = inf64) ∨
  Fin64 x ∧ Fin64 y ∧ 0 < Hypot.norm (val x) (val y) ∧ Fin64 r ∧
    |val r - Hypot.norm (val x) (val y)| ≤ 2 ^ p * ulp (Hypot.norm (val x) (val y))

theorem pointFar_spec {p : ℤ} (hp : 0 ≤ p) {x y : Binary64}
    (gap : (0x01bfffffffffffff#64).toNat < (anHi x y - anLo x y).toNat) :
    PointOK p x y (ExecFloat.Binary.ofNatBits (anHi x y).toNat) := by
  unfold PointOK
  by_cases hf : (anHi x y).toNat < 2047 * 2 ^ 52
  · obtain ⟨h3, fx, fy, hn⟩ := finite_words hf
    obtain ⟨fa, va, -⟩ := word_val hf
    obtain ⟨alo, nhi⟩ := far_bounds hf h3 gap
    set A := wordVal (anHi x y).toNat
    set N := Hypot.norm (val x) (val y)
    have pa : 0 < A := (two_zpow_pos _).trans_le alo
    have an : A ≤ N := by
      rw [hn]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have pn := pa.trans_le an
    rw [← hn] at nhi
    refine .inr (.inr ⟨fx, fy, pn, fa, ?_⟩)
    rw [va, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 an)]
    have u := ulp_ge N
    rw [abs_of_pos pn, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
    refine le_trans ?_ (le_mul_of_one_le_left (le_trans (by positivity) u)
      (one_le_zpow₀ (by norm_num) hp))
    linarith only [an, nhi, u]
  by_cases hn : ExecFloat.Binary.isNaN
      (ExecFloat.Binary.ofNatBits (anHi x y).toNat : Binary64) = true
  · exact .inl hn
  have hi := word_not_nan (Bool.eq_false_iff.2 hn)
  have mag : (anHi x y).toNat < 2 ^ 63 := by
    unfold anHi
    split_ifs <;> rw [anW_toNat] <;> omega
  rw [toNatBits_ofNatBits64 _ (anHi x y).isLt, Nat.mod_eq_of_lt mag] at hi
  have eq : (anHi x y).toNat = 0x7ff0000000000000 := by omega
  refine .inr (.inl ⟨?_, by rw [eq]; rfl⟩)
  have infOf : ∀ z : Binary64, (anW z).toNat = 0x7ff0000000000000 → IsInf64 z := by
    intro z hz
    rw [anW_toNat] at hz
    have lt := toNatBits_lt64 z
    have : ExecFloat.Binary.toNatBits z = 0x7ff0000000000000 ∨
        ExecFloat.Binary.toNatBits z = 0xfff0000000000000 := by omega
    rcases this with e | e
    · exact .inl (by rw [← ExecFloat.Binary.ofNatBits_toNatBits z, e]; rfl)
    · exact .inr (by rw [← ExecFloat.Binary.ofNatBits_toNatBits z, e]; rfl)
  unfold anHi at eq
  split at eq
  · exact .inr (infOf _ eq)
  · exact .inl (infOf _ eq)

theorem pointG_spec {p : ℤ} (hp : 0 ≤ p)
    {k : Mode → Binary64 → Binary64 → Binary64 × Binary64} {e : Mode → Binary64 → Binary64 → Binary64}
    {m : Mode} {x y : Binary64}
    (h : ExecFloat.Binary.isNaN (anG k e m x y) = true ∨
      Fin64 x ∧ Fin64 y ∧ 0 < Hypot.norm (val x) (val y) ∧ Fin64 (anG k e m x y) ∧
        |val (anG k e m x y) - Hypot.norm (val x) (val y)| ≤
          2 ^ p * ulp (Hypot.norm (val x) (val y))) :
    PointOK p x y (pointG k e m x y) := by
  unfold PointOK pointG
  split_ifs with gap
  · exact pointFar_spec hp gap
  · exact h.imp_right Or.inr

/-- A finite result with the value of a positive normal `v` rounded. -/
theorem isRound_of {m : Mode} {v : ℝ} {z : Binary64} (fz : Fin64 z)
    (vz : val z = Model.roundAt fmt v m) (h1 : (2 : ℝ) ^ (-995 : ℤ) ≤ v) :
    IsRound m v z := by
  have p : 0 < v := (two_zpow_pos _).trans_le h1
  have e := roundAtM_relErr m (z := v) (by
    rw [abs_of_pos p]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h1)
  rw [u_eq, abs_of_pos p] at e
  have p1 : 0 < Model.roundAt fmt v m := by linarith only [(abs_le.1 e).1, p]
  have key : |Model.roundAt fmt v m| ≤ maxR := by
    rw [← vz]
    exact abs_val_le_max fz
  unfold IsRound
  rw [ite_eq_left key]
  exact ⟨fz, vz, fun h => absurd h p1.ne'⟩

/-- **The rounding test in a directed mode**, around any kernel near enough. -/
theorem anG_test_spec (e : Mode → Binary64 → Binary64 → Binary64)
    (he : ∀ (m : Mode) {h l : Binary64} {v : ℝ}, Fin64 h → Fin64 l → 1 / 2 ^ 400 ≤ v → v ≤ 2 ^ 501 →
      |val h + val l - v| ≤ 1 / 2 ^ 70 * v → |val l| ≤ 1 / 2 ^ 40 * v →
      e m h l = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨ IsRound m v (e m h l))
    (k : Mode → Binary64 → Binary64 → Binary64 × Binary64)
    (hk : ∀ (m : Mode) {A B : Binary64}, Fin64 A → Fin64 B → 1 / 2 ^ 400 ≤ val A → val A ≤ 2 ^ 500 →
      val A / 2 ^ 29 ≤ val B → val B ≤ val A →
      Fin64 (k m A B).1 ∧ Fin64 (k m A B).2 ∧
        |val (k m A B).1 + val (k m A B).2 - Real.sqrt (val A ^ 2 + val B ^ 2)| ≤
          1 / 2 ^ 70 * Real.sqrt (val A ^ 2 + val B ^ 2) ∧
        |val (k m A B).2| ≤ 1 / 2 ^ 40 * Real.sqrt (val A ^ 2 + val B ^ 2))
    {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x y : Binary64) :
    ExecFloat.Binary.isNaN (anG k e m x y) = true ∨
      Fin64 x ∧ Fin64 y ∧ IsRound m (Hypot.norm (val x) (val y))
      (anG k e m x y) := by
  rcases anG_cases k hk e hm x y with
    h | ⟨fx, fy, w0, h⟩
  · rw [h]; exact .inl isNaN_const
  rcases h with ⟨fr, vr⟩ | ⟨N0, N1, h, l, ki, n, er, fh, fl, fk, vk, k1, k2, s1, s2⟩
  · exact .inr ⟨fx, fy, isRound_of fr vr w0⟩
  set N := Hypot.norm (val x) (val y)
  have pn := two_zpow_pos n
  have Np : 0 < N := (two_zpow_pos _).trans_le N0
  have P0 : 0 < N * 2 ^ n := mul_pos Np pn
  have e900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 400 := by
    rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by rw [zpow_neg, one_div]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have z := he m fh fl s1 s2 k1 k2
  rw [er]
  rcases z with z | z
  · left
    refine nan_mul _ _ ?_ _
    rw [z]; exact isNaN_const
  right
  refine ⟨fx, fy, ?_⟩
  have g1 : OnGrid ((2 : ℝ) ^ (-400 : ℤ)) := by
    simpa using onGrid_of_int 1 (-400) (by norm_num) (by norm_num)
  have g2 : OnGrid ((2 : ℝ) ^ (501 : ℤ)) := by
    simpa using onGrid_of_int 1 501 (by norm_num) (by norm_num)
  obtain ⟨a, b⟩ := roundAtM_between m g1 g2
    (show (2 : ℝ) ^ (-400 : ℤ) ≤ N * 2 ^ n by
      rw [show (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400 by rw [zpow_neg, one_div]; norm_num]; exact s1)
    (show N * 2 ^ n ≤ (2 : ℝ) ^ (501 : ℤ) by
      rw [show (2 : ℝ) ^ (501 : ℤ) = 2 ^ 501 from zpow_natCast 2 501]; exact s2)
  have p1 := (two_zpow_pos (-400)).trans_le a
  have key : |Model.roundAt fmt (N * 2 ^ n) m| ≤ maxR := by
    rw [abs_of_pos p1]
    refine b.trans ?_
    rw [maxR]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) big_le_posMax
  unfold IsRound at z
  rw [ite_eq_left key] at z
  obtain ⟨fz, vz, -⟩ := z
  have near : |val (e m h l) - N * 2 ^ n| ≤
      1 / 2 ^ 40 * (N * 2 ^ n) := by
    have h1 := roundAtM_relErr m (z := N * 2 ^ n) (by
      rw [abs_of_pos P0]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -900))
        (e900.trans s1))
    rw [vz]
    rw [abs_of_pos P0] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ P0.le)
    unfold u; norm_num
  have un := unscale (m := m) fz fk vk N0 N1 s1 near
  have eN : N * 2 ^ n * 2 ^ (-n) = N := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  refine isRound_of un.1 ?_ w0
  have h := roundAtM_mul_two_zpow m (v := N * 2 ^ n) (-n) (by
    rw [abs_of_pos P0]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -900))
      (e900.trans s1)) (by
    rw [eN, abs_of_pos Np]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) N0)
  rw [eN] at h
  rw [un.2, vz, h]

/-- **`Mathri.F64.zivDD` with the width `wAnE`**, on a double-double near enough to `v`. -/
theorem ziv_near (m : Mode) {h l : Binary64} {v : ℝ} (fh : Fin64 h) (fl : Fin64 l) (s1 : 1 / 2 ^ 400 ≤ v)
    (s2 : v ≤ 2 ^ 501) (k1 : |val h + val l - v| ≤ 1 / 2 ^ 70 * v) (k2 : |val l| ≤ 1 / 2 ^ 40 * v) :
    zivDD m (ExecFloat.Binary.ofNatBits wAnE) h l = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m v (zivDD m (ExecFloat.Binary.ofNatBits wAnE) h l) := by
  have wE : Fin64 (ExecFloat.Binary.ofNatBits wAnE : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wAnE : Binary64) = 64 / 2 ^ 69 := by
    have := of_decodes (w := wAnE) (q := 64 / 2 ^ 69) (by decide +kernel)
    push_cast at this; exact this
  have P0 : 0 < v := lt_of_lt_of_le (by positivity) s1
  have e900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 400 := by
    rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by rw [zpow_neg, one_div]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h900 : (2 : ℝ) ^ 501 ≤ 2 ^ (900 : ℤ) := by
    rw [show (2 : ℝ) ^ (900 : ℤ) = 2 ^ 900 from zpow_natCast 2 900]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact zivDD_spec m fh fl wE.1 wE.2 (y := v) (B := 1 / 2 ^ 70) (by norm_num)
    (by norm_num) (by norm_num) (by rw [abs_of_pos P0]; exact k1)
    (by rw [abs_of_pos P0]; exact k2.trans (mul_le_mul_of_nonneg_right (by norm_num) P0.le))
    (by rw [abs_of_pos P0]; exact e900.trans s1) (by rw [abs_of_pos P0]; exact s2.trans h900)

/-- **`Mathri.F64.zivDD` with the width `wAnE` in a directed mode**, around any kernel near enough. -/
theorem anG_ziv_spec (k : Mode → Binary64 → Binary64 → Binary64 × Binary64)
    (hk : ∀ (m : Mode) {A B : Binary64}, Fin64 A → Fin64 B → 1 / 2 ^ 400 ≤ val A → val A ≤ 2 ^ 500 →
      val A / 2 ^ 29 ≤ val B → val B ≤ val A →
      Fin64 (k m A B).1 ∧ Fin64 (k m A B).2 ∧
        |val (k m A B).1 + val (k m A B).2 - Real.sqrt (val A ^ 2 + val B ^ 2)| ≤
          1 / 2 ^ 70 * Real.sqrt (val A ^ 2 + val B ^ 2) ∧
        |val (k m A B).2| ≤ 1 / 2 ^ 40 * Real.sqrt (val A ^ 2 + val B ^ 2))
    {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x y : Binary64) :
    ExecFloat.Binary.isNaN (anG k (fun m => zivDD m (ExecFloat.Binary.ofNatBits wAnE)) m x y) = true ∨
      Fin64 x ∧ Fin64 y ∧ IsRound m (Hypot.norm (val x) (val y))
      (anG k (fun m => zivDD m (ExecFloat.Binary.ofNatBits wAnE)) m x y) := by
  exact anG_test_spec _ (fun m _ _ _ fh fl s1 s2 k1 k2 => ziv_near m fh fl s1 s2 k1 k2) k hk hm x y

/-- **`anCR` in a directed mode**: NaN, or the norm rounded in the mode, on finite inputs. -/
theorem anCR_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x y : Binary64) :
    ExecFloat.Binary.isNaN (anCR m x y) = true ∨
      Fin64 x ∧ Fin64 y ∧ IsRound m (Hypot.norm (val x) (val y)) (anCR m x y) :=
  anG_ziv_spec anKer anKer_near70 hm x y

end Mathri.Hypot.F64.AnyMode
