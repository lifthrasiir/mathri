/-
The entry of `Mathri.Registry.altDirs64` of `tanh` with FMA: `Mathri.Sinh.tdFn` for `2^-8 ≤ |x| < 20`,
`Mathri.Sinh.thCRFn` below, down to `2^-26`, and one step towards zero from `x` or `±1` for the rest.
-/
module

public import Mathri.Sinh.F64.AnyMode.TanhDdFn
public import Mathri.Sinh.F64.AnyMode.TanhCrSpec
public import Mathri.Exp.F64.Inst
public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Promise.AltDir64
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.Real.HypTiny
import Mathri.Real.Tanh
import Mathri.Sinh.F64.AnyMode.HypDd
import Mathri.Sinh.F64.AnyMode.TanhDd
import Mathri.Sinh.F64.P0.Hyp

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Expm1 (zwF zw_spec isRound_fin)

set_option exponentiation.threshold 2000

private theorem hyAbs_spec {x : Binary64} (hx : Fin64 x) : Fin64 (hyAbs x) ∧ val (hyAbs x) = |val x| := by
  have e : hyAbs x = ExecFloat.Binary.abs x := by rw [abs_eq_word]; unfold hyAbs; rw [word64_abs_toNat]
  rw [e]; exact ⟨abs_fin hx, val_abs hx⟩

private theorem wTdW_spec : Fin64 (d64 wTdW) ∧ val (d64 wTdW) = 32 / 2 ^ 72 := by
  obtain ⟨f, v⟩ := of_decodes (w := wTdW) (q := 32 / 2 ^ 72) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- **The kernel**: `tanh x` rounded, or NaN. -/
theorem tdCr_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true) (hs : quickShortOK T = true)
    (m : Mode) {x : Binary64} (hx : Fin64 x) (b0 : 1 / 2 ^ 8 ≤ |val x|) (b1 : |val x| ≤ 40) :
    tdCr m T x = altNaN64 ∨ IsRound m (Real.tanh (val x)) (tdCr m T x) := by
  obtain ⟨fa, va⟩ := hyAbs_spec hx
  obtain ⟨K, K0, K1, hKC, hCK, -, -, ⟨f1, f2, a1, a2, a3⟩, g1, g2, c1, c2, c3⟩ :=
    hdSC_spec hT hs m fa (by rw [va]; exact b0) (by rw [va]; exact b1)
  rw [va] at a2 c2 hKC hCK
  have S0 : 0 ≤ Real.sinh |val x| := Real.sinh_nonneg_iff.2 (abs_nonneg _)
  obtain ⟨fq, ft, hV, bt, bq⟩ := tdQ_spec m f1 f2 g1 g2 K0 K1 a1 a3 a2 c1 c3 c2 hKC (by
    rw [abs_of_nonneg S0]; exact (Real.sinh_lt_cosh _).le)
  rw [← Real.tanh_eq_sinh_div_cosh] at hV
  have key : ∀ y : Binary64, Fin64 y → Fin64 (hySgn y x) ∧
      (0 ≤ val x ∧ val (hySgn y x) = val y ∨ val x ≤ 0 ∧ val (hySgn y x) = -val y) := fun y fy => sgn_val hx fy
  unfold tdCr
  dsimp only
  obtain ⟨gq, kq⟩ := key _ fq
  obtain ⟨gt, kt⟩ := key _ ft
  have x0 : val x ≠ 0 := by intro h; rw [h, abs_zero] at b0; norm_num at b0
  have eV : |Real.tanh (val x)| = Real.tanh |val x| := by
    rcases le_total 0 (val x) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.2 h) (Real.cosh_pos _).le)]
    · rw [abs_of_nonpos h, Real.tanh_neg, abs_of_nonpos]
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.2 h) (Real.cosh_pos _).le
  have V0 : (2 : ℝ) ^ (-900 : ℤ) ≤ |Real.tanh (val x)| := by
    rw [eV, Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos _)]
    have h1 := Real.self_le_sinh_iff.2 (abs_nonneg (val x))
    have h2 : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-80 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h3 := mul_le_mul h2 (hCK.trans (mul_le_mul_of_nonneg_left K1 (by norm_num))) (Real.cosh_pos _).le (by positivity)
    refine h3.trans (le_trans ?_ (b0.trans h1))
    norm_num
  have ht : |val (hySgn (tdQ m (hdSinh m T (hyAbs x)) (hdCosh m T (hyAbs x))).2 x)| ≤ 11 / 10 ^ 7 := by
    rcases kt with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact bt
    · rw [abs_neg]; exact bt
  rcases zw_spec m (δ := 30 / 2 ^ 72) (V := Real.tanh (val x)) id gq gt wTdW_spec.1 (by
      refine le_trans ?_ (show (11 : ℝ) / 10 ≤ 2 ^ 80 by norm_num)
      rcases kq with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · exact bq
      · rw [abs_neg]; exact bq) (ht.trans (by norm_num)) (by rw [wTdW_spec.2]; norm_num) (by
      rcases kq with ⟨s, e⟩ | ⟨s, e⟩ <;> rcases kt with ⟨s', e'⟩ | ⟨s', e'⟩ <;> rw [e, e']
      · rwa [abs_of_nonneg s] at hV
      · exact absurd (le_antisymm s' s) x0
      · exact absurd (le_antisymm s s') x0
      · rw [abs_of_nonpos s, Real.tanh_neg] at hV
        rwa [← abs_neg, show ∀ a b c : ℝ, -(-a + -b - c) = a + b - -c from fun a b c => by ring]) (by
      have e : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      rw [wTdW_spec.2]
      generalize (1 : ℝ) / 2 ^ 1000 = t at e ⊢
      norm_num at ht e ⊢; linarith only [ht, e]) with h | ⟨y, e, fy, vy⟩
  · exact .inl h
  · right; rw [e]; exact isRound_fin fy vy V0

private theorem far_side {x : ℝ} (h : 20 ≤ |x|) : |Real.tanh |x| - 1| < 1 / 2 ^ 53 ∧ Real.tanh |x| < 1 := by
  obtain ⟨-, b⟩ := tanh_big (a := |x|) (by linarith only [h])
  have e : 1 - Real.tanh |x| ≤ 2 * Real.exp (-(2 * |x|)) := by
    rw [Real.tanh_eq_sinh_div_cosh, one_sub_div (Real.cosh_pos _).ne', Real.cosh_sub_sinh, div_le_iff₀ (Real.cosh_pos _)]
    have e1 : Real.exp (-(2 * |x|)) * Real.exp |x| = Real.exp (-|x|) := by rw [← Real.exp_add]; congr 1; ring
    have e2 := Real.exp_pos (-(2 * |x|))
    have e3 := mul_pos e2 (Real.exp_pos (-|x|))
    rw [Real.cosh_eq]; linarith only [e1, e3]
  have e4 : Real.exp (-(2 * |x|)) ≤ 1 / 2 ^ 55 := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp, one_div, Real.log_inv, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith only [h, this]
  refine ⟨?_, b⟩
  rw [abs_of_neg (by linarith only [b])]
  norm_num at e4 ⊢; linarith only [e, e4]

/-- **The ends**: one step towards zero from `x` or `±1`. -/
theorem tanhValCr_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (h0 : (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x|) (h : aw x < wTdLo ∨ wTd20 ≤ aw x) :
    IsRound m (Real.tanh (val x)) (tanhValCr.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)) := by
  have X0 : 0 < |val x| := (two_zpow_pos _).trans_le h0
  have ev : ∀ u : Binary64, (oddVal wTdLo 0x3ff0000000000000#64).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = u → tanhValCr.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        ExecFloat.Binary.fma u (d64 wTdStep) u m := fun u e => by subst e; rfl
  by_cases ht : aw x < wTdLo
  · rw [ev x (oddVal_small (by decide) ht)]
    have h1 := (word_cmp hx (c := wTdLo) (by decide)).1 ht
    rw [show wordAbs wTdLo = 1 / 2 ^ 26 by unfold wordAbs wTdLo; norm_num] at h1
    obtain ⟨t1, t2⟩ := Mathri.Real.tanh_tiny_pos X0 (h1.trans (by norm_num))
    have t3 : |val x| ^ 3 / 2 < |val x| / 2 ^ 53 := by
      have a : |val x| ^ 2 < (1 / 2 ^ 26) ^ 2 := pow_lt_pow_left₀ h1 X0.le (by norm_num)
      have b := mul_lt_mul_of_pos_left a X0
      rw [show |val x| * |val x| ^ 2 = |val x| ^ 3 by ring] at b
      norm_num at b ⊢; linarith only [b]
    refine stepDown_isRound hm hx h0 (h1.le.trans (le_trans (by norm_num)
      (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)))) ?_ ?_
    · rcases lt_or_gt_of_ne (abs_pos.1 X0) with hn | hp
      · rw [abs_of_neg hn, Real.tanh_neg] at t2
        exact mul_pos_of_neg_of_neg (by linarith only [t2]) hn
      · rw [abs_of_pos hp] at t2
        exact mul_pos (by linarith only [t2]) hp
    · rcases lt_or_gt_of_ne (abs_pos.1 X0) with hn | hp
      · rw [abs_of_neg hn] at t1 t2 t3 ⊢
        rw [Real.tanh_neg] at t1 t2
        rw [abs_of_pos (by linarith only [t2])]; linarith only [t1, t3]
      · rw [abs_of_pos hp] at t1 t2 t3 ⊢
        rw [abs_of_neg (by linarith only [t2])]; linarith only [t1, t3]
  · have hb := h.resolve_left ht
    have h1 : 20 ≤ |val x| := by
      obtain ⟨-, he, hg⟩ := word_cmp hx (c := wTd20) (by decide)
      rw [show wordAbs wTd20 = 20 by unfold wordAbs wTd20; norm_num] at he hg
      rcases hb.eq_or_lt with h | h
      · exact (he h.symm).ge
      · exact (hg h).le
    obtain ⟨c1, c2⟩ := far_side h1
    rw [ev _ (oddVal_big (by decide) ht)]
    obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
    have lo : (2 : ℝ) ^ (-1020 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have hi : (1 : ℝ) ≤ 2 ^ (900 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    split_ifs with hp
    · obtain ⟨f, v⟩ : Fin64 (ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 : BitVec 64).toNat : Binary64) ∧
          val (ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 : BitVec 64).toNat : Binary64) = 1 := by
        obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
        exact ⟨f, by rw [show (0x3ff0000000000000#64 : BitVec 64).toNat = 0x3ff0000000000000 from rfl, v]; norm_num⟩
      rw [abs_of_nonneg (s0 hp)] at c1 c2
      refine stepDown_isRound hm f (by rw [v, abs_one]; exact lo) (by rw [v, abs_one]; exact hi) ?_ ?_
      · rw [v, mul_one]; linarith only [c2]
      · rw [v, abs_one]; exact c1
    · obtain ⟨f, v⟩ : Fin64 (ExecFloat.Binary.ofNatBits
            (0x8000000000000000#64 ||| 0x3ff0000000000000#64 : BitVec 64).toNat : Binary64) ∧
          val (ExecFloat.Binary.ofNatBits
            (0x8000000000000000#64 ||| 0x3ff0000000000000#64 : BitVec 64).toNat : Binary64) = -1 := by
        obtain ⟨f, v⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
        have e : (0x8000000000000000#64 ||| 0x3ff0000000000000#64 : BitVec 64).toNat = 0xbff0000000000000 := by decide
        exact ⟨by rw [e]; exact f, by rw [e, v]; norm_num⟩
      rw [abs_of_nonpos (s1 (not_lt.1 hp)), Real.tanh_neg] at c1 c2
      refine stepDown_isRound hm f (by rw [v, abs_neg, abs_one]; exact lo) (by rw [v, abs_neg, abs_one]; exact hi) ?_ ?_
      · rw [v]; linarith only [c2]
      · rw [v, abs_neg, abs_one, ← abs_neg, show ∀ t : ℝ, -(t - -1) = -t - 1 from fun t => by ring]; exact c1

namespace F64.AnyMode.TanhDdInst

open Mathri.Exp2.F64.CR

/-- The program in the middle. -/
def near : Fn1D := tdFn QuickHData.H512 (thCRFn Mathri.Exp.F64.Inst.E "tanh_cr_any_far") "tanh_cr_any_far"
  "mathri_tanh_cr_any"

/-- `mathri_tanh_cr` in the directed modes. -/
def tanh_cr : AltDir64 where
  func := "tanh"
  F := .mk Real.tanh
  alt := crFullFn wTdLo wTd20 wTd20 tanhValCr near "mathri_tanh_cr_any"
  lo := 0x0030000000000000#64
  bound := 0x7ff0000000000000#64
  anyMode := fun m hm x hx hl _ => by
    rw [Erased.out_mk]
    have w26 : wordAbs wTdLo = 1 / 2 ^ 26 := by unfold wordAbs wTdLo; norm_num
    have w8 : wordAbs wHdLo = 1 / 2 ^ 8 := by unfold wordAbs wHdLo; norm_num
    have w20 : wordAbs wTd20 = 20 := by unfold wordAbs wTd20; norm_num
    have ge : ∀ {c : ℕ} {v : ℝ}, 2 ^ 52 ≤ c → wordAbs c = v → c ≤ aw x → v ≤ |val x| := fun {c v} hc e h => by
      obtain ⟨-, he, hg⟩ := word_cmp hx (c := c) hc
      rw [e] at he hg
      rcases h.eq_or_lt with h | h
      · exact (he h.symm).ge
      · exact (hg h).le
    rcases crFullFn_cases (S := wTdLo) (H := wTd20) (B := wTd20) (val := tanhValCr) (near := near)
        (name := "mathri_tanh_cr_any") (by decide) (by decide) (by decide) (by decide) (by decide) m x with
      ⟨a, b, e⟩ | ⟨h, e⟩ | e <;> rw [e]
    · unfold near
      rw [tdFn_runM]
      split_ifs with h
      · have b1 := (word_cmp hx (c := wTd20) (by decide)).1 h.2
        rw [w20] at b1
        exact tdCr_spec QuickHData.tabOK QuickHData.shortOK m hx (ge (by decide) w8 h.1) (by linarith only [b1])
      · rw [thCRFn_runM]
        exact thCR_spec Mathri.Exp.F64.Inst.inst m hx (ge (by decide) w26 a)
    · refine .inr (tanhValCr_spec hm hx ?_ h)
      unfold alt64Cond at hl
      rw [word64_abs_toNat] at hl
      exact (Mathri.Expm1.abs_cmp hx (c := 0x0030000000000000) (by norm_num)
        (show wordAbs 0x0030000000000000 = 2 ^ (-1020 : ℤ) by unfold wordAbs; norm_num)).2 hl
    · exact .inl rfl
  theorem_ := "Mathri.Sinh.F64.AnyMode.TanhDdInst.tanh_cr"

end F64.AnyMode.TanhDdInst

end Mathri.Sinh
