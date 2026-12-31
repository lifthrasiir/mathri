/-
The programs of `Mathri.Asinh.NF.Fn` in the caller's mode: the fast path of `_cr` gives NaN or the value
rounded in the mode, and the program of `_pN` is faithful in the directed modes. Both use the kernel's
double-double `h + l` and its width `w` (`NK`, `Mathri.Asinh.NF.Dom`); no axiom.
-/
module

public import Mathri.Asinh.F64.AnyMode.NoFma.Dom
public import Mathri.Promise.AltDir64
public import Mathri.Promise.Alt64
public import Mathri.Asinh.Promise
import Mathri.F64.ModeDD
import Mathri.F64.ModeOut
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.Real.HypTiny
import Mathri.Real.Sinh
import Mathri.Log.F64.AnyMode.CrKer
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

set_option exponentiation.threshold 2000

namespace Mathri.Asinh.NF

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log Mathri.NoFma

/-! ## Sharper bounds on the tiny inputs -/

theorem artanh_cube {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 4096) :
    Real.artanh t ≤ t + t ^ 3 / 3 + 2 * t ^ 5 := by
  have t1 : t < 1 := by linarith only [h1]
  have h := Real.log_div_le_sum_range_add h0.le t1 2
  rw [Real.artanh_eq_half_log ⟨by linarith only [h0], t1.le⟩]
  have e : ∑ i ∈ Finset.range 2, t ^ (2 * i + 1) / (2 * (i : ℝ) + 1) = t + t ^ 3 / 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; push_cast; ring
  rw [e, show 2 * 2 + 1 = 5 from rfl] at h
  have h5 : t ^ 5 / (1 - t ^ 2) ≤ 2 * t ^ 5 := by
    have t2 : t ^ 2 ≤ 1 / 2 := by
      have := pow_le_pow_left₀ h0.le h1.le 2
      exact this.trans (by norm_num)
    rw [div_le_iff₀ (by linarith only [t2])]
    have := mul_le_mul_of_nonneg_left t2 (pow_nonneg h0.le 5)
    linarith only [this]
  linarith only [h, h5]

theorem arsinh_cube {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 4096) : t - t ^ 3 / 6 ≤ Real.arsinh t := by
  have t2 : t ^ 2 ≤ 1 / 2 ^ 24 := (pow_le_pow_left₀ h0.le h1.le 2).trans (by norm_num)
  have t30 : 0 ≤ t ^ 3 := pow_nonneg h0.le 3
  set k := 1 - t ^ 2 / 6 with hk
  have k1 : k ≤ 1 := by have := sq_nonneg t; linarith only [hk, this]
  have k0 : 0 ≤ k := by linarith only [hk, t2]
  set y := t - t ^ 3 / 6 with hy
  have ey : y = t * k := by rw [hy, hk]; ring
  have y0 : 0 ≤ y := ey ▸ mul_nonneg h0.le k0
  have yt : y ≤ t := by linarith only [hy, t30]
  have y1 : y ≤ 1 := by linarith only [yt, h1]
  have s := (abs_le.1 (Mathri.Real.sinh_taylor9 y0 y1)).2
  have y3 : y ^ 3 ≤ t ^ 3 * k := by
    rw [ey, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ t30
    calc k ^ 3 ≤ k ^ 1 := pow_le_pow_of_le_one k0 k1 (by norm_num)
      _ = k := pow_one k
  have y5 : y ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ y0 yt 5
  have hi : ∀ n : ℕ, 5 ≤ n → y ^ n ≤ y ^ 5 := fun n hn => pow_le_pow_of_le_one y0 y1 hn
  have y50 : 0 ≤ y ^ 5 := pow_nonneg y0 5
  have key : Real.sinh y ≤ t := by
    have e5 : t ^ 3 * k / 6 = t ^ 3 / 6 - t ^ 5 / 36 := by rw [hk]; ring
    have t50 : 0 ≤ t ^ 5 := pow_nonneg h0.le 5
    linarith only [s, y3, y5, hi 7 (by norm_num), hi 9 (by norm_num), hi 11 (by norm_num), y50, e5,
      hy, t50]
  calc y = Real.arsinh (Real.sinh y) := (Real.arsinh_sinh y).symm
    _ ≤ Real.arsinh t := Real.arsinh_le_arsinh.2 key

/-- On tiny `x ≠ 0`: `arsinh x` is within `|x|·2^-54` of `x`, toward zero. -/
theorem asinh_near_x {x : ℝ} (h0 : x ≠ 0) (h1 : |x| ≤ 19 / 16 / 2 ^ 26) :
    0 < (Real.arsinh x - x) * -x ∧ |Real.arsinh x - x| ≤ |x| / 2 ^ 54 := by
  have key : ∀ t : ℝ, 0 < t → t ≤ 19 / 16 / 2 ^ 26 →
      Real.arsinh t - t < 0 ∧ t - Real.arsinh t ≤ t / 2 ^ 54 := by
    intro t t0 t1
    have t4 : t < 1 / 4096 := lt_of_le_of_lt t1 (by norm_num)
    have a := (Mathri.Real.arsinh_tiny t0 t4).2
    have b := arsinh_cube t0 t4
    refine ⟨by linarith only [a], ?_⟩
    have t2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0.le t1 2) t0.le
    have e : ((19 : ℝ) / 16 / 2 ^ 26) ^ 2 ≤ 6 / 2 ^ 54 := by norm_num
    have e' := mul_le_mul_of_nonneg_left e t0.le
    have e3 : t ^ 3 = t * t ^ 2 := by ring
    linarith only [b, t2, e', e3]
  rcases lt_or_gt_of_ne h0 with hn | hp
  · rw [abs_of_neg hn] at h1 ⊢
    obtain ⟨a, b⟩ := key (-x) (by linarith only [hn]) h1
    rw [Real.arsinh_neg] at a b
    refine ⟨mul_pos (by linarith only [a]) (by linarith only [hn]), ?_⟩
    rw [abs_of_pos (by linarith only [a])]
    linarith only [b]
  · rw [abs_of_pos hp] at h1 ⊢
    obtain ⟨a, b⟩ := key x hp h1
    refine ⟨mul_pos_of_neg_of_neg a (by linarith only [hp]), ?_⟩
    rw [abs_of_neg a]; linarith only [b]

/-- On tiny `x ≠ 0`: `artanh x` is within `|x|·2^-54` of `x`, away from zero. -/
theorem atanh_near_x {x : ℝ} (h0 : x ≠ 0) (h1 : |x| ≤ 3 / 2 / 2 ^ 27) :
    0 < (Real.artanh x - x) * x ∧ |Real.artanh x - x| ≤ |x| / 2 ^ 54 := by
  have key : ∀ t : ℝ, 0 < t → t ≤ 3 / 2 / 2 ^ 27 →
      0 < Real.artanh t - t ∧ Real.artanh t - t ≤ t / 2 ^ 54 := by
    intro t t0 t1
    have t4 : t < 1 / 4096 := lt_of_le_of_lt t1 (by norm_num)
    have a := (Mathri.Real.artanh_tiny t0 t4).1
    have b := artanh_cube t0 t4
    refine ⟨by linarith only [a], ?_⟩
    have t2 := pow_le_pow_left₀ t0.le t1 2
    have s : t ^ 2 / 3 + 2 * (t ^ 2) ^ 2 ≤ 1 / 2 ^ 54 := by
      have t22 := pow_le_pow_left₀ (sq_nonneg t) t2 2
      have e : ((3 : ℝ) / 2 / 2 ^ 27) ^ 2 / 3 + 2 * (((3 : ℝ) / 2 / 2 ^ 27) ^ 2) ^ 2 ≤
          1 / 2 ^ 54 := by norm_num
      linarith only [t2, t22, e]
    have s' := mul_le_mul_of_nonneg_left s t0.le
    have e3 : t * (t ^ 2 / 3 + 2 * (t ^ 2) ^ 2) = t ^ 3 / 3 + 2 * t ^ 5 := by ring
    linarith only [b, s', e3]
  have neg : ∀ t : ℝ, |t| < 1 → Real.artanh (-t) = -Real.artanh t := by
    intro t ht
    obtain ⟨a, b⟩ := abs_lt.1 ht
    rw [Real.artanh_eq_half_log ⟨by linarith only [b], by linarith only [a]⟩,
      Real.artanh_eq_half_log ⟨a.le, b.le⟩,
      show (1 + -t) / (1 - -t) = ((1 + t) / (1 - t))⁻¹ by rw [inv_div]; ring, Real.log_inv]
    ring
  have x1 : |x| < 1 := lt_of_le_of_lt h1 (by norm_num)
  rcases lt_or_gt_of_ne h0 with hn | hp
  · rw [abs_of_neg hn] at h1 ⊢
    obtain ⟨a, b⟩ := key (-x) (by linarith only [hn]) h1
    rw [neg x x1] at a b
    refine ⟨mul_pos_of_neg_of_neg (by linarith only [a]) hn, ?_⟩
    rw [abs_of_neg (by linarith only [a])]
    linarith only [b]
  · rw [abs_of_pos hp] at h1 ⊢
    obtain ⟨a, b⟩ := key x hp h1
    exact ⟨mul_pos a hp, by rw [abs_of_pos a]; exact b⟩

/-! ## What the programs compute -/

/-- The word of `x`. -/
abbrev uxw (x : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)

/-- The word of `|x|`. -/
abbrev axw (x : Binary64) : BitVec 64 := uxw x &&& 0x7fffffffffffffff#64

/-- `[ax, ux, x]`. -/
abbrev E3 (x : Binary64) : Env [.u64, .u64, .f64] := .cons (axw x) (.cons (uxw x) (.cons x .nil))

/-- The pool of no constants. -/
abbrev pool0 : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

theorem zivWIR_evalM {Γ : List Ty} (m : Mode) (h l w : Binary64) (ρ : Env Γ) :
    zivWIR.evalM m pool0 (.cons w (.cons l (.cons h ρ))) = lcrTest m h l w := by
  simp only [zivWIR, lcrTest, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

theorem crBody_tiny (m : Mode) {t : BitVec 64} {out : Bool}
    {hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64])} {x h l w : Binary64}
    (hhl : hl.evalM m pool0 (E3 x) = (h, l, w, ())) :
    (nfCRBody (some (t, out)) hl).evalM m pool0 (.cons x .nil) =
      if (axw x).toNat < t.toNat then subStepM m out x else lcrTest m h l w := by
  unfold nfCRBody
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs
  · exact subStepIR_evalM m pool0 out _ _ _ rfl
  · rw [hhl]
    exact zivWIR_evalM m h l w _

theorem pnBody_tiny (m : Mode) {t : BitVec 64}
    {hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64])} {x h l w : Binary64}
    (hhl : hl.evalM m pool0 (E3 x) = (h, l, w, ())) :
    (nfPNBody (some t) hl).evalM m pool0 (.cons x .nil) =
      if (axw x).toNat < t.toNat then x else fixDD m h l := by
  unfold nfPNBody
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs
  · rfl
  · rw [hhl]
    rfl

theorem asnHL (m : Mode) (x : Binary64) :
    (asnHLIR KP).evalM m pool0 (E3 x) =
      ((hlOf m false (asnA m (uxw x) (axw x) x)).1, (hlOf m false (asnA m (uxw x) (axw x) x)).2.1,
        (hlOf m false (asnA m (uxw x) (axw x) x)).2.2, ()) :=
  nfHLIR_evalM m pool0 false _ _ _ _ (asnArgIR_evalM m pool0 _ _ x)

theorem acnHL (m : Mode) (x : Binary64) :
    (acnHLIR KP).evalM m pool0 (E3 x) =
      ((hlOf m false (acnA m (uxw x) x)).1, (hlOf m false (acnA m (uxw x) x)).2.1,
        (hlOf m false (acnA m (uxw x) x)).2.2, ()) :=
  nfHLIR_evalM m pool0 false _ _ _ _ (acnArgIR_evalM m pool0 _ _ x)

theorem atnHL (m : Mode) (x : Binary64) :
    (atnHLIR KP).evalM m pool0 (E3 x) =
      ((hlOf m true (atnA m (uxw x) (axw x))).1, (hlOf m true (atnA m (uxw x) (axw x))).2.1,
        (hlOf m true (atnA m (uxw x) (axw x))).2.2, ()) :=
  nfHLIR_evalM m pool0 true _ _ _ _ (atnArgIR_evalM m pool0 _ _ x)

/-! ## The test and `fixDD` from `NK` -/

theorem NK.cr (m : Mode) {h l w : Binary64} {T : ℝ} (H : NK h l w T) :
    lcrTest m h l w = altNaN64 ∨ IsRound m T (lcrTest m h l w) := by
  refine lcrTest_spec m H.fh H.fl H.fw le_rfl H.w0 H.w1 H.l1 H.hH ?_ H.hY1
    (H.hY2.trans (by
      rw [show (2 : ℝ) ^ 11 = 2 ^ (11 : ℤ) by norm_cast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have h1 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 197 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  linarith only [H.hm, h1]

theorem NK.faithful {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {h l w : Binary64} {T : ℝ}
    (H : NK h l w T) : Fin64 (fixDD m h l) ∧ |val (fixDD m h l) - T| ≤ ulp T := by
  have t1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-900 : ℤ) / 2 := by
    rw [le_div_iff₀ (by norm_num), ← zpow_add_one₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hY := H.hY1
  have hh : |T| / 2 ≤ |val h| := by
    have a1 := abs_sub_abs_le_abs_sub T (val h + val l)
    rw [abs_sub_comm] at a1
    have a2 := abs_add_le (val h) (val l)
    have a3 : (1 / 2 ^ 54 - 1 / 2 ^ 60) * |T| ≤ 1 / 4 * |T| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    have h900 : (0 : ℝ) ≤ 1 / 2 ^ 900 := by positivity
    linarith only [a1, a2, a3, H.hf, h900, H.hl, abs_nonneg (val h)]
  have t2 : (2 : ℝ) ^ 11 ≤ 2 ^ (1000 : ℤ) := by
    rw [show (2 : ℝ) ^ 11 = 2 ^ (11 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have t3 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-900 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h900 : (0 : ℝ) ≤ 1 / 2 ^ 900 := by positivity
  refine fixDD_faithful hm H.fh H.fl (t1.trans (le_trans (div_le_div_of_nonneg_right hY
    (by norm_num)) hh)) (H.hH.trans t2) H.hl (t3.trans hY) ?_
  linarith only [H.hf, h900]

/-! ## The fast paths of `_cr` -/

/-- From the word of `x` to a bound on `|x|`. -/
theorem abs_le_axw {x : Binary64} (hx : Fin64 x) {n : ℕ} (hn : n < 0x7ff0000000000000)
    (h : (axw x).toNat ≤ n) : |val x| ≤ wordVal n := by
  obtain ⟨-, va, habs, -⟩ := nf_abs hx rfl rfl (show (axw x).toNat < 0x7ff0000000000000 by
    unfold axw at h ⊢; omega)
  rw [habs, va]; exact wordVal_le h

theorem asinh_nfCR (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (hlo : 2 ^ (-1020 : ℤ) ≤ |val x|)
    (hhi : (axw x).toNat < 0x7fe0000000000000) :
    (asnNfCRFn KP name).runM m x = altNaN64 ∨
      IsRound m (Real.arsinh (val x)) ((asnNfCRFn KP name).runM m x) := by
  have e : (asnNfCRFn KP name).runM m x = _ := crBody_tiny m (asnHL m x)
  rw [e]
  have x0 : val x ≠ 0 := abs_pos.1 ((two_zpow_pos (-1020)).trans_le hlo)
  split_ifs with ht
  · right
    have b : |val x| ≤ 19 / 16 / 2 ^ 26 := by
      rw [← wv_w26i]; exact abs_le_axw hx (by norm_num) (Nat.le_of_lt ht)
    obtain ⟨s, c⟩ := asinh_near_x x0 b
    refine subStepM_isRound hm hx hlo (b.trans ?_) (by simpa using s) c
    have : (1 : ℝ) ≤ 2 ^ (900 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    exact le_trans (by norm_num) this
  · exact (asn_nk m hx rfl rfl (Nat.le_of_not_lt ht) hhi).cr m

theorem atanh_nfCR (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (hlo : 2 ^ (-1020 : ℤ) ≤ |val x|)
    (hhi : (axw x).toNat < 0x3ff0000000000000) :
    (atnNfCRFn KP name).runM m x = altNaN64 ∨
      IsRound m (Real.artanh (val x)) ((atnNfCRFn KP name).runM m x) := by
  have e : (atnNfCRFn KP name).runM m x = _ := crBody_tiny m (atnHL m x)
  rw [e]
  have x0 : val x ≠ 0 := abs_pos.1 ((two_zpow_pos (-1020)).trans_le hlo)
  split_ifs with ht
  · right
    have b : |val x| ≤ 3 / 2 / 2 ^ 27 := by
      rw [← wv_w27i]; exact abs_le_axw hx (by norm_num) (Nat.le_of_lt ht)
    obtain ⟨s, c⟩ := atanh_near_x x0 b
    refine subStepM_isRound hm hx hlo (b.trans ?_) (by simpa using s) c
    have : (1 : ℝ) ≤ 2 ^ (900 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    exact le_trans (by norm_num) this
  · exact (atn_nk m hx rfl rfl (Nat.le_of_not_lt ht) hhi).2.cr m

theorem acosh_nfCR (name : String) (m : Mode) {x : Binary64} (hlo : 0x3ff0000000000001 ≤ (axw x).toNat)
    (hhi : (axw x).toNat < 0x7fe0000000000000) :
    (acnNfCRFn KP name).runM m x = altNaN64 ∨
      (Fin64 x ∧ IsRound m (Real.arcosh (val x)) ((acnNfCRFn KP name).runM m x)) := by
  have e : (acnNfCRFn KP name).runM m x =
      if (uxw x).toNat < 0x8000000000000000 then
        lcrTest m (hlOf m false (acnA m (uxw x) x)).1 (hlOf m false (acnA m (uxw x) x)).2.1
          (hlOf m false (acnA m (uxw x) x)).2.2
      else altNaN64 := by
    have h := acnHL m x
    unfold acnNfCRFn Fn1D.runM
    simp only [Exp.evalM, Env.get]
    rw [h]
    simp only [Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, zivWIR_evalM]
    rfl
  rw [e]
  split_ifs with hs
  swap
  · exact .inl rfl
  have pos : (axw x).toNat = (uxw x).toNat := by
    have h2 : (axw x).toNat = (uxw x).toNat % 2 ^ 63 := by
      unfold axw
      rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [h2]; exact Nat.mod_eq_of_lt hs
  obtain ⟨fx, -, H⟩ := acn_nk m (x := x) rfl (pos ▸ hlo) (pos ▸ hhi)
  rcases H.cr m with h | h
  · exact .inl h
  · exact .inr ⟨fx, h⟩

/-! ## The faithful programs -/

theorem zero_axw {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) : (axw x).toNat = 0 := by
  have := sp64_zero hx h0
  unfold axw uxw
  rw [and_mask, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num)]
  exact this

/-- `x` itself is faithful for `v` within `|x|·2^-54` of it. -/
private theorem self_faithful {x v : ℝ} (h : |v - x| ≤ |x| / 2 ^ 54) : |x - v| ≤ ulp v := by
  have h1 := abs_sub_abs_le_abs_sub x v
  rw [abs_sub_comm] at h
  have h2 : 1 / 2 ^ 53 * |v| ≤ ulp v := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (ulp_ge v)
    norm_num
  linarith only [h, h1, h2, abs_nonneg x]

theorem asinh_nfPN (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (hhi : (axw x).toNat < 0x7fe0000000000000) :
    Fin64 ((asnNfPNFn KP name).runM m x) ∧
      |val ((asnNfPNFn KP name).runM m x) - Real.arsinh (val x)| ≤ ulp (Real.arsinh (val x)) ∧
      (val x = 0 → (asnNfPNFn KP name).runM m x = x) := by
  have e : (asnNfPNFn KP name).runM m x = _ := pnBody_tiny m (asnHL m x)
  rw [e]
  split_ifs with ht
  · have b : |val x| ≤ 19 / 16 / 2 ^ 26 := by
      rw [← wv_w26i]; exact abs_le_axw hx (by norm_num) (Nat.le_of_lt ht)
    refine ⟨hx, self_faithful ?_, fun _ => rfl⟩
    rcases eq_or_ne (val x) 0 with h0 | h0
    · simp [h0]
    · exact (asinh_near_x h0 b).2
  · have F := (asn_nk m hx rfl rfl (Nat.le_of_not_lt ht) hhi).faithful hm
    refine ⟨F.1, F.2, fun h0 => absurd (zero_axw hx h0) fun h => ht ?_⟩
    rw [h]; decide

theorem atanh_nfPN_in (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (hhi : (axw x).toNat < 0x3ff0000000000000) :
    Fin64 ((atnNfPNFn KP name).runM m x) ∧
      |val ((atnNfPNFn KP name).runM m x) - Real.artanh (val x)| ≤ ulp (Real.artanh (val x)) ∧
      (val x = 0 → (atnNfPNFn KP name).runM m x = x) := by
  have e : (atnNfPNFn KP name).runM m x = (nfPNBody (some w27i) (atnHLIR KP)).evalM m pool0
      (.cons x .nil) := by
    unfold atnNfPNFn Fn1D.runM
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
    exact ite_eq_left (show (axw x).toNat < (wOneW).toNat from hhi)
  rw [e, pnBody_tiny m (atnHL m x)]
  split_ifs with ht
  · have b : |val x| ≤ 3 / 2 / 2 ^ 27 := by
      rw [← wv_w27i]; exact abs_le_axw hx (by norm_num) (Nat.le_of_lt ht)
    refine ⟨hx, self_faithful ?_, fun _ => rfl⟩
    rcases eq_or_ne (val x) 0 with h0 | h0
    · simp [h0]
    · exact (atanh_near_x h0 b).2
  · have F := (atn_nk m hx rfl rfl (Nat.le_of_not_lt ht) hhi).2.faithful hm
    refine ⟨F.1, F.2, fun h0 => absurd (zero_axw hx h0) fun h => ht ?_⟩
    rw [h]; decide

/-- `atanh` at `±1` and beyond. -/
theorem atanh_nfPN_out (name : String) (m : Mode) {x : Binary64}
    (hhi : 0x3ff0000000000000 ≤ (axw x).toNat) :
    (atnNfPNFn KP name).runM m x =
      if axw x = wOneW then
        ExecFloat.Binary.ofNatBits (wInf ^^^ (uxw x &&& 0x8000000000000000#64)).toNat
      else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat := by
  unfold atnNfPNFn Fn1D.runM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  refine (ite_eq_right (show ¬ (axw x).toNat < (wOneW).toNat from Nat.not_lt.2 hhi)).trans ?_
  simp only []

theorem acn_run (name : String) (m : Mode) (x : Binary64) :
    (acnNfPNFn KP name).runM m x =
      if (uxw x - wOneUp).toNat < (wInf - wOneUp).toNat then
        fixDD m (hlOf m false (acnA m (uxw x) x)).1 (hlOf m false (acnA m (uxw x) x)).2.1
      else if uxw x = wOneW then (Exp.f64 0 : Exp [] .f64).evalM m pool0 .nil
      else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat := by
  have h := acnHL m x
  unfold acnNfPNFn Fn1D.runM
  simp only [Exp.evalM, Env.get]
  rw [h]
  simp only [Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq,
    fixDDIR_evalM]

private theorem zero_val (m : Mode) : Fin64 ((Exp.f64 0 : Exp [] .f64).evalM m pool0 .nil) ∧
    val ((Exp.f64 0 : Exp [] .f64).evalM m pool0 .nil) = 0 := by
  have e : (Exp.f64 0 : Exp [] .f64).evalM m pool0 .nil = d64 0 := by
    cases m <;> decide +kernel
  rw [e]
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at this; exact this

/-- The word of an `x` at least `1`, and of one below it. -/
theorem acn_word {x : Binary64} (hx : Fin64 x) :
    (1 ≤ val x → (uxw x).toNat = (axw x).toNat ∧ 0x3ff0000000000000 ≤ (uxw x).toNat ∧
      (val x = 1 → uxw x = wOneW) ∧ (val x ≠ 1 → 0x3ff0000000000001 ≤ (uxw x).toNat)) ∧
    (val x < 1 → uxw x ≠ wOneW ∧ ((uxw x).toNat < 0x3ff0000000000000 ∨
      0x8000000000000000 ≤ (uxw x).toNat)) := by
  have hw : (uxw x).toNat = ExecFloat.Binary.toNatBits x := by
    unfold uxw; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have h64 := toNatBits_lt64 x
  have ha : (axw x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    unfold axw uxw; rw [word64_abs_toNat]
  have hfin := (fin_iff_word64 x).1 hx
  have habs : |val x| = wordVal (axw x).toNat := by rw [ha, abs_val_word hx]
  have hs := val_word_sign x hx
  have one : ∀ n : ℕ, n < 0x3ff0000000000000 → wordVal n < 1 := fun n hn => by
    refine lt_of_le_of_lt (wordVal_le (show n ≤ 0x3fefffffffffffff by omega)) ?_
    rw [wv_predOne]
    have : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
    linarith only [this]
  have up : ∀ n : ℕ, 0x3ff0000000000001 ≤ n → 1 < wordVal n := fun n hn => by
    refine lt_of_lt_of_le ?_ (wordVal_le hn)
    rw [wv_wOneUp]
    have : (0 : ℝ) < 1 / 2 ^ 52 := by positivity
    linarith only [this]
  have pos : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x → val x ≤ 0 := fun h =>
    hs.2.1 h
  constructor
  · intro h1
    have hlt : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra hc
      have := pos (not_lt.1 hc)
      linarith only [this, h1]
    have e : (uxw x).toNat = (axw x).toNat := by rw [hw, ha, Nat.mod_eq_of_lt hlt]
    have v : val x = wordVal (uxw x).toNat := by
      rw [e, ← habs, abs_of_nonneg (le_trans zero_le_one h1)]
    have lo : 0x3ff0000000000000 ≤ (uxw x).toNat := by
      by_contra hc
      have := one _ (not_le.1 hc)
      linarith only [this, h1, v]
    refine ⟨e, lo, fun h => ?_, fun h => ?_⟩
    · apply BitVec.eq_of_toNat_eq
      rw [show wOneW.toNat = 0x3ff0000000000000 from rfl]
      by_contra hc
      have := up (uxw x).toNat (by omega)
      linarith only [this, h, v]
    · by_contra hc
      refine h ?_
      rw [v, show (uxw x).toNat = 0x3ff0000000000000 by omega, wv_one]
  · intro h1
    have key : (uxw x).toNat < 0x3ff0000000000000 ∨ 0x8000000000000000 ≤ (uxw x).toNat := by
      by_contra hc
      rw [not_or, not_lt, not_le] at hc
      have e : (uxw x).toNat = (axw x).toNat := by
        rw [hw, ha, Nat.mod_eq_of_lt (by omega)]
      have v : |val x| = wordVal (uxw x).toNat := by rw [e, habs]
      have h0 : 0 ≤ val x := hs.1 (by omega)
      rw [abs_of_nonneg h0] at v
      have : 1 ≤ wordVal (uxw x).toNat := by rw [← wv_one]; exact wordVal_le hc.1
      linarith only [this, v, h1]
    refine ⟨fun h => ?_, key⟩
    rw [h, show wOneW.toNat = 0x3ff0000000000000 from rfl] at key
    omega

theorem acosh_nfPN (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (h1 : 1 ≤ val x) (hhi : (axw x).toNat < 0x7fe0000000000000) :
    Fin64 ((acnNfPNFn KP name).runM m x) ∧
      |val ((acnNfPNFn KP name).runM m x) - Real.arcosh (val x)| ≤ ulp (Real.arcosh (val x)) := by
  obtain ⟨e, lo, eq1, ne1⟩ := (acn_word hx).1 h1
  have range : (wInf - wOneUp).toNat = 0x7ff0000000000000 - 0x3ff0000000000001 := by decide
  have sub : ∀ n : ℕ, n = (uxw x).toNat → 0x3ff0000000000001 ≤ n →
      (uxw x - wOneUp).toNat = n - 0x3ff0000000000001 := fun n hn h => by
    rw [BitVec.toNat_sub, show wOneUp.toNat = 0x3ff0000000000001 from rfl]
    have := (uxw x).isLt
    omega
  rw [acn_run]
  rcases eq_or_ne (val x) 1 with h | h
  · have ew := eq1 h
    rw [ite_eq_right (by rw [ew]; decide), ite_eq_left ew]
    obtain ⟨f, v⟩ := zero_val m
    refine ⟨f, ?_⟩
    have a0 : Real.arcosh (val x) = 0 := by
      rw [h]; simp [Real.arcosh]
    rw [v, a0, sub_self, abs_zero]
    exact le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge (0 : ℝ))
  · have lo' := ne1 h
    rw [ite_eq_left (by rw [sub _ rfl lo', range]; omega)]
    exact (acn_nk m (x := x) rfl lo' (e ▸ hhi)).2.2.faithful hm

theorem acosh_nfPN_nan (name : String) (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : val x < 1) :
    ExecFloat.Binary.isNaN ((acnNfPNFn KP name).runM m x) = true := by
  obtain ⟨ne, h⟩ := (acn_word hx).2 h1
  have range : (wInf - wOneUp).toNat = 0x7ff0000000000000 - 0x3ff0000000000001 := by decide
  have out : ¬ (uxw x - wOneUp).toNat < (wInf - wOneUp).toNat := by
    rw [range, BitVec.toNat_sub, show wOneUp.toNat = 0x3ff0000000000001 from rfl]
    have := (uxw x).isLt
    omega
  rw [acn_run, ite_eq_right out, ite_eq_right ne]
  decide

end Mathri.Asinh.NF
