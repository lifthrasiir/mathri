/-
The binary64 `erfc_cr` keeps its promise in every rounding mode `m` (`ecfc_round`): on a finite `x`
it returns `erfc x` rounded in `m`, on the axioms `Mathri.TMD.erfc_tmd` and `Mathri.TMD.erf_tmd`.

* `|x| < 2^-55`: `1 - x` and `erfc x` lie in the same cell of the grid next to `1` (`tiny0_round`);
* Ziv's tests: `Mathri.Erfc.ct_round`, `cs_round`, `cfFast_spec`;
* the accurate path: `Mathri.Erfc.eac_round`;
* `27.25 ≤ x`: `2^-1076` and `erfc x` lie in `(0, 2^-1075)` (`zero_round`);
* `x ≤ -95/16`: `2 - 2^-60` and `erfc x` lie in `(2 - 2^-53, 2)` (`two_round`).
-/
module

public import Mathri.Erfc.F64.CR.Fn
public import Mathri.Erfc.F64.CR.TMD
public import Mathri.Erf.F64.CR.TMD
public import Mathri.Erfc.Spec
public import Mathri.F64.Directed
import Mathri.Erfc.F64.CR.AccRound
import Mathri.Erf.F64.Range
import Mathri.Erf.F64.Tiny
import Mathri.Real.Erfcx
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Mode
import Mathri.F64.Err
import Mathri.F64.Ovf
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (zivLb zivUb wTiny64 wBig64 wSmall64)

set_option exponentiation.threshold 2000

/-! ## Helpers -/

theorem eq_of_bits {a b : Binary64} (h : bits64 a = bits64 b) : a = b := by
  have hn : ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits b := by
    have := congrArg BitVec.toNat h
    rwa [sp64_bits, sp64_bits] at this
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, hn, ExecFloat.Binary.ofNatBits_toNatBits]

/-- The rounding of a positive real, by a finite word without sign bit or a nonzero value. -/
theorem isRound_pos (m : Mode) {v : ℝ} (hv : 0 < v) {y : Binary64} (hy : Fin64 y)
    (hyv : val y = Model.roundAt fmt v m)
    (hs : ExecFloat.Binary.toNatBits y < 2 ^ 63 ∨ val y ≠ 0) : IsRound m v y := by
  unfold IsRound
  have hmax : |Model.roundAt fmt v m| ≤ maxR := by rw [← hyv]; exact abs_val_le_max hy
  simp only [hmax, ↓reduceIte]
  refine ⟨hy, hyv, fun h0 => ⟨fun h1 => ?_, fun h2 => absurd h2 (not_lt.2 hv.le)⟩⟩
  rcases hs with h | h
  · unfold signBit at h1
    rw [decide_eq_true_eq] at h1
    omega
  · exact absurd (hyv.trans h0) h

theorem round_ne0 (m : Mode) {z : ℝ} (hz : (2 : ℝ) ^ (-1022 : ℤ) ≤ z) :
    Model.roundAt fmt z m ≠ 0 := by
  intro h
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz
  have := roundAtM_relErr m (z := z) (by rwa [abs_of_pos hz0])
  rw [h, zero_sub, abs_neg, abs_of_pos hz0] at this
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  rw [hu] at this
  linarith only [this, hz0]

private theorem fw (w : ℕ) (q : ℚ) (h : decodes w q = true) : Fin64 (f64w w) ∧ val (f64w w) = q :=
  of_decodes h

theorem wa55 : wordAbs crW55 = 1 / 2 ^ 55 := by unfold wordAbs crW55; norm_num
private theorem waT : wordAbs wTiny64 = 2 ^ (-30 : ℤ) := by unfold wordAbs wTiny64; norm_num
theorem wa716 : wordAbs w716 = 7 / 16 := by unfold wordAbs w716; norm_num
theorem waB : wordAbs wBig64 = 95 / 16 := by unfold wordAbs wBig64; norm_num
theorem waZ : wordAbs wZero = 109 / 4 := by unfold wordAbs wZero; norm_num

/-- `erfc x ≥ 1/2` up to `7/16`. -/
theorem erfc_half {v : ℝ} (hv : v ≤ 7 / 16) : 1 / 2 ≤ erfc v := by
  have := (strictMono_erf.monotone hv).trans erf_716
  rw [erfc_eq_one_sub]; linarith only [this]

/-- `erfc x < 2^-1075` from `27.25`. -/
theorem erfc_lt1075 {x : ℝ} (hx : 109 / 4 ≤ x) : erfc x < 2 ^ (-1075 : ℤ) := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  rw [Mathri.Real.erfc_eq_exp_mul_erfcx]
  have hm := mul_erfcx_le hx0
  have hpi : (6 / 5 : ℝ) ≤ √Real.pi := by
    rw [show (6 / 5 : ℝ) = √((6 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by have := Real.pi_gt_three; norm_num; linarith only [this])
  have hE : 0 ≤ erfcx x := (erfcx_pos x).le
  have h32 : erfcx x < 1 / 32 := by
    have h1 : 1 / √Real.pi ≤ 5 / 6 := by
      rw [div_le_iff₀ (by positivity)]; linarith only [hpi]
    have h2 : 109 / 4 * erfcx x ≤ x * erfcx x := mul_le_mul_of_nonneg_right hx hE
    linarith only [hm, h1, h2]
  have hl := Real.log_two_lt_d9
  have hexp : Real.exp (-x ^ 2) ≤ 2 ^ (-1070 : ℤ) := by
    have hxx : (109 / 4 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.2
    push_cast
    linarith only [hxx, hl]
  have hp : (0 : ℝ) < 2 ^ (-1070 : ℤ) := by positivity
  calc Real.exp (-x ^ 2) * erfcx x ≤ 2 ^ (-1070 : ℤ) * erfcx x := mul_le_mul_of_nonneg_right hexp hE
    _ < 2 ^ (-1070 : ℤ) * (1 / 32) := mul_lt_mul_of_pos_left h32 hp
    _ = 2 ^ (-1075 : ℤ) := by
      rw [show (1 : ℝ) / 32 = 2 ^ (-5 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num

/-! ## The ends of the range -/

/-- The cell `(1 - 2^-54, 1)`. -/
theorem g54_below1 :
    g54 0x7fdfffffffffffff = 1 - 1 / 2 ^ 54 ∧ g54 (0x7fdfffffffffffff + 1) = 1 := by
  unfold g54; constructor <;> norm_num

/-- The cell `(1, 1 + 2^-53)`. -/
theorem g54_above1 :
    g54 0x7fe0000000000000 = 1 ∧ g54 (0x7fe0000000000000 + 1) = 1 + 1 / 2 ^ 53 := by
  unfold g54; constructor <;> norm_num

/-- The cell `(2 - 2^-53, 2)`. -/
theorem g54_below2 :
    g54 0x7fffffffffffffff = 2 - 1 / 2 ^ 53 ∧ g54 (0x7fffffffffffffff + 1) = 2 := by
  unfold g54; constructor <;> norm_num

/-- The cell `(0, 2^-1075)`. -/
theorem g54_zero : g54 0 = 0 ∧ g54 (0 + 1) = 2 ^ (-1075 : ℤ) := by
  unfold g54; constructor <;> norm_num

/-- `erf a < 2^-54` below `2^-55`. -/
theorem erf_small {a : ℝ} (ha : 0 ≤ a) (h : a < 1 / 2 ^ 55) : erf a < 1 / 2 ^ 54 := by
  have hl := Mathri.Erf.erf_lin ha (le_trans h.le (by norm_num))
  have hk := Mathri.Erf.k0_le
  have h1 := (abs_le.1 hl).2
  have h2 : 2 / √Real.pi * a ≤ 3 / 2 * a := mul_le_mul_of_nonneg_right hk ha
  have h3 : a * (1 / 2 ^ 61) ≤ a := by linarith only [ha]
  linarith only [h1, h2, h3, h]

/-- **`|x| < 2^-55`**: `1 - x` rounded in `m` is `erfc x` rounded. -/
theorem tiny0_round (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < crW55) :
    Fin64 (sub64M m (f64w wOne64) x) ∧
      val (sub64M m (f64w wOne64) x) = Model.roundAt fmt (erfc (val x)) m ∧
      val (sub64M m (f64w wOne64) x) ≠ 0 := by
  obtain ⟨f1, v1⟩ := fw wOne64 1 (by decide +kernel)
  push_cast at v1
  have hX : |val x| < 1 / 2 ^ 55 := by
    have := (word_cmp hx (c := crW55) (by unfold crW55; norm_num)).1 h
    rwa [wa55] at this
  obtain ⟨hX1, hX2⟩ := abs_lt.1 hX
  obtain ⟨fs, vs⟩ := subM_spec (m := m) f1 hx (by
    rw [v1, abs_le]
    constructor <;> linarith only [hX1, hX2, show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  rw [v1] at vs
  have heq : Model.roundAt fmt (1 - val x) m = Model.roundAt fmt (erfc (val x)) m := by
    rcases lt_trichotomy (val x) 0 with hn | hz | hp
    · obtain ⟨g1, g2⟩ := g54_above1
      have he0 : 0 < erf (-val x) := erf_pos (by linarith only [hn])
      have he1 := erf_small (a := -val x) (by linarith only [hn]) (by linarith only [hX1])
      have e : erfc (val x) = 1 + erf (-val x) := by rw [erfc_eq_one_sub, erf_neg]; ring
      rw [e]
      exact roundAt_eq_of_cell m _ (by rw [g1]; linarith only [hn])
        (by rw [g2]; linarith only [hX1])
        (by rw [g1]; linarith only [he0]) (by rw [g2]; linarith only [he1])
    · rw [hz, erfc_eq_one_sub, erf_zero]
    · obtain ⟨g1, g2⟩ := g54_below1
      have he0 : 0 < erf (val x) := erf_pos hp
      have he1 := erf_small hp.le hX2
      rw [erfc_eq_one_sub]
      exact roundAt_eq_of_cell m _ (by rw [g1]; linarith only [hX2])
        (by rw [g2]; linarith only [hp])
        (by rw [g1]; linarith only [he1]) (by rw [g2]; linarith only [he0])
  refine ⟨fs, vs.trans heq, ?_⟩
  rw [vs, heq]
  exact round_ne0 m (le_trans (by norm_num) (erfc_half (by linarith only [hX2])))

/-- **`27.25 ≤ x`**: `2^-1074·0.25` rounded in `m` is `erfc x` rounded. -/
theorem zero_round (m : Mode) {x : Binary64} (hx : 109 / 4 ≤ val x) :
    Fin64 (mul64M m (f64w 1) (f64w crWQ)) ∧
      val (mul64M m (f64w 1) (f64w crWQ)) = Model.roundAt fmt (erfc (val x)) m := by
  obtain ⟨f1, v1⟩ := fw 1 (1 / 2 ^ 1074) (by decide +kernel)
  obtain ⟨fq, vq⟩ := fw crWQ (1 / 4) (by decide +kernel)
  push_cast at v1 vq
  obtain ⟨fm, vm⟩ := mulM_spec (m := m) f1 fq (by rw [v1, vq]; norm_num)
  refine ⟨fm, ?_⟩
  rw [vm, v1, vq]
  obtain ⟨g1, g2⟩ := g54_zero
  exact roundAt_eq_of_cell m 0 (by rw [g1]; norm_num) (by rw [g2]; norm_num)
    (by rw [g1]; exact erfc_pos _) (by rw [g2]; exact erfc_lt1075 hx)

theorem zero_sign (m : Mode) :
    ExecFloat.Binary.toNatBits (mul64M m (f64w 1) (f64w crWQ)) < 2 ^ 63 := by
  cases m <;> decide +kernel

/-- **`x ≤ -95/16`**: `2 - 2^-60` rounded in `m` is `erfc x` rounded. -/
theorem two_round (m : Mode) {x : Binary64} (hx : val x ≤ -(95 / 16)) :
    Fin64 (sub64M m (f64w wTwo) (f64w crWT)) ∧
      val (sub64M m (f64w wTwo) (f64w crWT)) = Model.roundAt fmt (erfc (val x)) m ∧
      val (sub64M m (f64w wTwo) (f64w crWT)) ≠ 0 := by
  obtain ⟨f2, v2⟩ := fw wTwo 2 (by decide +kernel)
  obtain ⟨ft, vt⟩ := fw crWT (1 / 2 ^ 60) (by decide +kernel)
  push_cast at v2 vt
  obtain ⟨fs, vs⟩ := subM_spec (m := m) f2 ft (by rw [v2, vt]; norm_num)
  rw [v2, vt] at vs
  obtain ⟨h1, h2⟩ := Erf.erf_big64 (x := -val x) (by linarith only [hx])
  have e : erfc (val x) = 1 + erf (-val x) := by rw [erfc_eq_one_sub, erf_neg]; ring
  obtain ⟨g1, g2⟩ := g54_below2
  have heq : Model.roundAt fmt (2 - 1 / 2 ^ 60) m = Model.roundAt fmt (erfc (val x)) m := by
    rw [e]
    exact roundAt_eq_of_cell m _ (by rw [g1]; norm_num) (by rw [g2]; norm_num)
      (by rw [g1]; linarith only [h1]) (by rw [g2]; linarith only [h2])
  refine ⟨fs, vs.trans heq, ?_⟩
  rw [vs, heq]
  exact round_ne0 m (by rw [e]; linarith only [h1, show (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 by norm_num])

/-! ## Ziv's tests -/

theorem axw_eq (x : Binary64) :
    axw x = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) :=
  BitVec.eq_of_toNat_eq (by
    rw [show (axw x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 from word64_abs_toNat x,
      BitVec.toNat_ofNat]; omega)

theorem abs_axw (x : Binary64) :
    (ExecFloat.Binary.ofNatBits (axw x).toNat : Binary64) = ExecFloat.Binary.abs x := by
  rw [abs_eq_word,
    show (axw x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 from word64_abs_toNat x]

/-- The common shape of a path's result: `erfc x` rounded, by a nonzero value or a word without
sign bit. -/
def RoundsTo (m : Mode) (x y : Binary64) : Prop :=
  Fin64 y ∧ val y = Model.roundAt fmt (erfc (val x)) m ∧
    (ExecFloat.Binary.toNatBits y < 2 ^ 63 ∨ val y ≠ 0)

theorem acc_rounds (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hlo : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < crW55)
    (hd : EacDom (ExecFloat.Binary.toNatBits x)) :
    RoundsTo m x (eacAccR m x) := by
  obtain ⟨a, b, c⟩ := eac_round m hx hlo hd
  exact ⟨a, b, Or.inl c⟩

theorem small_rounds {m : Mode} {x y : Binary64} (f : Fin64 y)
    (v : val y = Model.roundAt fmt (erfc (val x)) m) (hx : val x ≤ 7 / 16) : RoundsTo m x y :=
  ⟨f, v, Or.inr (by rw [v]; exact round_ne0 m (le_trans (by norm_num) (erfc_half hx)))⟩

theorem ct_rounds (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < crW55)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (hd : EacDom (ExecFloat.Binary.toNatBits x)) :
    RoundsTo m x (ctZ (eacAccR m) m x) := by
  have hX0 : (2 : ℝ) ^ (-55 : ℤ) ≤ |val x| := by
    have := word_ge hx (c := crW55) (by unfold crW55; norm_num) h1
    rw [wa55] at this; rw [show (2 : ℝ) ^ (-55 : ℤ) = 1 / 2 ^ 55 by norm_num]; exact this
  have hX : |val x| ≤ 2 ^ (-30 : ℤ) := by
    have := (word_cmp hx (c := wTiny64) (by unfold wTiny64; norm_num)).1 h2
    rw [waT] at this; exact this.le
  unfold ctZ
  dsimp only
  split_ifs with heq
  · rw [abs_axw] at heq ⊢
    have := ct_round m hx hX hX0 (eq_of_bits heq).symm
    exact small_rounds this.1 this.2 (le_trans (abs_le.1 hX).2 (by norm_num))
  · exact acc_rounds m hx h1 hd

theorem cs_rounds (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < crW55)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) (hx7 : val x < 7 / 16)
    (hd : EacDom (ExecFloat.Binary.toNatBits x)) :
    RoundsTo m x (csZ (eacAccR m) m x) := by
  unfold csZ
  dsimp only
  split_ifs with heq
  · have := cs_round m hx h1 h2 hx7 (eq_of_bits heq).symm
    exact small_rounds this.1 this.2 hx7.le
  · exact acc_rounds m hx h0 hd

theorem cf_rounds (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < crW55)
    (h1 : w716 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wFast)
    (hd : EacDom (ExecFloat.Binary.toNatBits x)) :
    RoundsTo m x (cfZ (eacAccR m) m x) := by
  unfold cfZ
  dsimp only
  rw [axw_eq]
  split_ifs with heq
  · have := cfFast_spec m hx rfl hpos h1 h2 (eq_of_bits heq).symm
    refine ⟨this.1, this.2, Or.inr ?_⟩
    rw [this.2]
    obtain ⟨-, -, -, -, -, -, hK, -, -, V, hV1, -, hVe⟩ := cfBigM_spec m hx rfl hpos h1 h2
    refine round_ne0 m ?_
    rw [← hVe]
    have hz : (2 : ℝ) ^ (-((cfBigM m F64.CR.FastData.words x
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).1 >>> 8).toNat : ℤ) ≥
          2 ^ (-1013 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 8 * 2 ^ (-1013 : ℤ) := by norm_num
      _ ≤ _ := mul_le_mul hV1 hz (by positivity) (le_trans (by norm_num) hV1)
  · exact acc_rounds m hx h0 hd

/-- A small path `cs` rounds `erfc x` for `2^-30 ≤ |x|`, `x < 7/16`, `x > -95/16`. -/
def CsRounds (cs : CfPath) : Prop :=
  ∀ (m : Mode) {x : Binary64}, Fin64 x →
    ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < crW55 →
    ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64 →
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64 → val x < 7 / 16 →
    EacDom (ExecFloat.Binary.toNatBits x) → RoundsTo m x (cs (eacAccR m) m x)

/-- A fast path `cf` rounds `erfc x` for `7/16 ≤ x < 26.5`. -/
def CfRounds (cf : CfPath) : Prop :=
  ∀ (m : Mode) {x : Binary64}, Fin64 x → ExecFloat.Binary.toNatBits x < 2 ^ 63 →
    ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < crW55 →
    w716 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < wFast → EacDom (ExecFloat.Binary.toNatBits x) →
    RoundsTo m x (cf (eacAccR m) m x)

theorem csZ_rounds : CsRounds csZ := @cs_rounds

theorem cfZ_rounds : CfRounds cfZ := @cf_rounds

/-! ## The program -/

/-- **`erfc_cr` in the mode `m`** on a finite `x`, on the small path `cs` and the fast path `cf`:
`erfc x` rounded in `m`, by a nonzero value or a word without sign bit. -/
theorem ecfcMGG_round {cs cf : CfPath} (hcs : CsRounds cs) (hcf : CfRounds cf) (m : Mode)
    {x : Binary64} (hx : Fin64 x) : RoundsTo m x (ecfcMGG cs cf (eacAccR m) m x) := by
  have hA : (axw x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := word64_abs_toNat x
  have hW : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  have hw := toNatBits_lt64 x
  have hS : (bits64 x + 0x8000000000000000#64).toNat =
      (ExecFloat.Binary.toNatBits x + 2 ^ 63) % 2 ^ 64 := by
    rw [BitVec.toNat_add, hW]; rfl
  have hf := sp64_fin_lt hx
  unfold ecfcMGG
  rw [hA, hW, hS, ite_eq_left (show ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 by
    norm_num at hf ⊢; omega)]
  set W := ExecFloat.Binary.toNatBits x with hWd
  by_cases c1 : W % 2 ^ 63 < crW55
  · rw [ite_eq_left c1]
    obtain ⟨a, b, c⟩ := tiny0_round m hx c1
    exact ⟨a, b, Or.inr c⟩
  rw [ite_eq_right c1]
  have hd0 : ∀ {c : ℕ}, c ≤ 0x403b400000000000 → (W < 2 ^ 63 → W < c) →
      (2 ^ 63 ≤ W → W % 2 ^ 63 < wBig64) → EacDom W := fun hc h1 h2 => by
    unfold EacDom; by_cases h : W < 2 ^ 63
    · left; have := h1 h; omega
    · right; exact ⟨by omega, h2 (by omega)⟩
  by_cases c2 : W % 2 ^ 63 < wTiny64
  · rw [ite_eq_left c2]
    exact ct_rounds m hx c1 c2 (hd0 (c := wTiny64) (by unfold wTiny64; norm_num) (fun h => by omega)
      (fun _ => by unfold wTiny64 wBig64 at *; omega))
  rw [ite_eq_right c2]
  by_cases c3 : W < crWNeg
  · rw [ite_eq_left c3]
    by_cases c4 : (W + 2 ^ 63) % 2 ^ 64 < crWSm
    · rw [ite_eq_left c4]
      have hb : W % 2 ^ 63 < wBig64 := by unfold crWNeg crWSm wBig64 at *; omega
      have hx7 : val x < 7 / 16 := by
        by_cases hs : W < 2 ^ 63
        · have := (word_cmp hx (c := w716) (by unfold w716; norm_num)).1
            (by unfold crWSm w716 at *; omega)
          rw [wa716] at this; exact lt_of_le_of_lt (le_abs_self _) this
        · have := (val_word_sign x hx).2.1 (by omega); linarith only [this]
      exact hcs m hx c1 c2 hb hx7 (hd0 (c := w716) (by unfold w716; norm_num)
        (fun h => by unfold crWSm w716 at *; omega) (fun _ => hb))
    rw [ite_eq_right c4]
    have hpos : W < 2 ^ 63 := by unfold crWSm at c4; omega
    have hA' : W % 2 ^ 63 = W := Nat.mod_eq_of_lt hpos
    have h716 : w716 ≤ W % 2 ^ 63 := by unfold crWSm w716 at *; omega
    by_cases c5 : W % 2 ^ 63 < wFast
    · rw [ite_eq_left c5]
      exact hcf m hx hpos c1 h716 c5 (hd0 (c := wFast) (by unfold wFast; norm_num)
        (fun _ => by omega) (fun h => by omega))
    rw [ite_eq_right c5]
    by_cases c6 : W % 2 ^ 63 < wZero
    · rw [ite_eq_left c6]
      exact acc_rounds m hx c1 (hd0 (c := wZero) le_rfl (fun _ => by omega) (fun h => by omega))
    rw [ite_eq_right c6]
    have hz : 109 / 4 ≤ val x := by
      have := word_ge hx (c := wZero) (by unfold wZero; norm_num) c6
      rw [waZ, abs_of_nonneg ((val_word_sign x hx).1 hpos)] at this; exact this
    obtain ⟨a, b⟩ := zero_round m hz
    exact ⟨a, b, Or.inl (zero_sign m)⟩
  · rw [ite_eq_right c3]
    have hneg : val x ≤ -(95 / 16) := by
      have := word_ge hx (c := wBig64) (by unfold wBig64; norm_num)
        (by unfold crWNeg wBig64 at *; omega)
      rw [waB] at this
      have hv := (val_word_sign x hx).2.1 (by unfold crWNeg at c3; omega)
      rw [abs_of_nonpos hv] at this; linarith only [this]
    obtain ⟨a, b, c⟩ := two_round m hneg
    exact ⟨a, b, Or.inr c⟩

/-- The ends, in every mode, whatever the small and fast paths. -/
theorem ecfcMGG_ends (cs cf : CfPath) (acc : Binary64 → Binary64) (m : Mode) :
    ErfcEnds64 (ecfcMGG cs cf acc m) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h := sp64_nan_word hx
    unfold ecfcMGG
    rw [show (axw x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 from word64_abs_toNat x,
      ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000),
      ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000)]
    decide
  · unfold ecfcMGG
    rw [show (axw _).toNat = _ from word64_abs_toNat _, sp64_bits, sp64_inf_val]
    rfl
  · unfold ecfcMGG
    rw [show (axw _).toNat = _ from word64_abs_toNat _, sp64_bits, sp64_ninf_val]
    rfl
  · have hz := sp64_zero hx h0
    have hw := toNatBits_lt64 x
    have hx' : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) :=
      (ExecFloat.Binary.ofNatBits_toNatBits x).symm
    rcases (show ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63 by omega)
      with h | h <;> rw [hx', h] <;> cases m <;> rfl

/-- **Every mode**: `erfc x` rounded in `m`, as `Mathri.CRMode64` asks, for a program `fn` running
`ecfcMGG` on `cs`, `cf`. -/
theorem ecfcFn_isRound_of {cs cf : CfPath} (hcs : CsRounds cs) (hcf : CfRounds cf) (fn : Fn1D)
    (hrun : ∀ m x, fn.runM m x = ecfcMGG cs cf (eacAccR m) m x) (m : Mode) {x : Binary64}
    (hx : Fin64 x) : IsRound m (erfc (val x)) (fn.runM m x) := by
  rw [hrun]
  obtain ⟨a, b, c⟩ := ecfcMGG_round hcs hcf m hx
  exact isRound_pos m (erfc_pos _) a b c

/-- **Round-to-nearest**: `erfc x` correctly rounded, for a program `fn` running `ecfcMGG` on `cs`,
`cf`, on the axioms `Mathri.TMD.erfc_tmd` and `Mathri.TMD.erf_tmd`. -/
theorem ecfcFn_spec_of {cs cf : CfPath} (hcs : CsRounds cs) (hcf : CfRounds cf) (fn : Fn1D)
    (hrun : ∀ m x, fn.runM m x = ecfcMGG cs cf (eacAccR m) m x) : ErfcSpec64CR fn.run := by
  have e : fn.run = ecfcMGG cs cf (eacAccR .nearest) .nearest :=
    funext fun x => by rw [← Fn1D.runM_nearest, hrun]
  rw [e]
  exact ⟨fun x hx => ⟨(ecfcMGG_round hcs hcf .nearest hx).1, (ecfcMGG_round hcs hcf .nearest
    hx).2.1⟩,
    ecfcMGG_ends _ _ _ _⟩

/-- **No run fails**, for a program whose only failure is the accurate path's, on the axioms
`Mathri.TMD.erfc_tmd` and `Mathri.TMD.erf_tmd`. -/
theorem ecfcFn_noFail_of (fn : Fn1D)
    (hf : ∀ x, fn.fails x = true → (axw x).toNat < 0x7ff0000000000000 ∧
      ¬ (axw x).toNat < crW55 ∧ EacDom (ExecFloat.Binary.toNatBits x) ∧
      eacBody.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true) (x : Binary64) :
    fn.fails x = false := by
  by_contra hc
  have hc' : fn.fails x = true := by simpa using hc
  obtain ⟨h1, h2, h3, h4⟩ := hf x hc'
  have hA : (axw x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := word64_abs_toNat x
  rw [hA] at h1 h2
  have hx : Fin64 x := by
    rw [Fin64, fin_iff_word64]
    omega
  rw [eacBody_fails _ hx h3, sp64_bits] at h4
  exact eac_ne hx h2 h3 (of_decide_eq_true h4)

/-- **`erfc_cr` in the mode `m`** on a finite `x`: `erfc x` rounded in `m`, by a nonzero value or a
word without sign bit. -/
theorem ecfc_round (m : Mode) {x : Binary64} (hx : Fin64 x) : RoundsTo m x (ecfcM m x) :=
  ecfcMGG_round csZ_rounds cfZ_rounds m hx

/-- **Every mode**: `erfc x` rounded in `m`, as `Mathri.CRMode64` asks. -/
theorem ecfc_isRound (m : Mode) {x : Binary64} (hx : Fin64 x) :
    IsRound m (erfc (val x)) (ecfcFn.runM m x) :=
  ecfcFn_isRound_of csZ_rounds cfZ_rounds ecfcFn (fun m x => ecfcFn_runM m x) m hx

/-- The ends, in every mode. -/
theorem ecfc_ends (m : Mode) : ErfcEnds64 (ecfcFn.runM m) := by
  have e : ecfcFn.runM m = ecfcM m := funext (ecfcFn_runM m)
  rw [e]; exact ecfcMGG_ends _ _ _ m

/-- **Round-to-nearest**: `erfc x` correctly rounded, on the axioms `Mathri.TMD.erfc_tmd` and
`Mathri.TMD.erf_tmd`. -/
theorem ecfc_spec : ErfcSpec64CR ecfcFn.run :=
  ecfcFn_spec_of csZ_rounds cfZ_rounds ecfcFn (fun m x => ecfcFn_runM m x)

/-- **No run fails**, on the axioms `Mathri.TMD.erfc_tmd` and `Mathri.TMD.erf_tmd`. -/
theorem ecfc_noFail (x : Binary64) : ecfcFn.fails x = false :=
  ecfcFn_noFail_of ecfcFn (fun x h => ecfcG_fails _ _ x h) x

end Mathri.Erfc
