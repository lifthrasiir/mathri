/-
`Mathri.Sinh.chNfCRF` and `shaNfCRF` are NaN or correctly rounded in round-down, round-up and
round-toward-zero on `2^-1020 ≤ |x| < 690` (`chNfCR_spec`, `shaNfCR_spec`). Each path's double-double is
within `B` of `f(x)·2^(1-ie)`, with `B` below the width of its test: `exp`'s kernel gives `13·2^-65` for
each of `e^a`, `e^-a`, the roundings add under `9·2^-65`, and `sinh`'s subtraction divides by
`1 - e^-2a`. No TMD axiom is used.
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.CrFn
import Mathri.Sinh.F64.AnyMode.NoFma.PolySpec
import Mathri.Sinh.F64.AnyMode.NoFma.CrEnd
public import Mathri.F64.Directed
import Mathri.Sinh.F64.AnyMode.NoFma.SinhSpec
import Mathri.Sinh.F64.AnyMode.SinhPath
import Mathri.Sinh.F64.AnyMode.CoshSpec
import Mathri.Sinh.F64.AnyMode.CoshPath
import Mathri.Sinh.F64.AnyMode.CoshErr
import Mathri.Exp.F64.AnyMode.NoFma.KerSpec
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.Real.Exp
import Mathri.Real.Sinh
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Scale
import Mathri.F64.ModeOut
import Mathri.F64.ModeZiv
import Mathri.F64.Sign
import Mathri.F64.TinyStep
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (acKerNf acKerNf_spec)
open Mathri.Expm1 (powW armK wNfStep isRound_fin powW_spec)

set_option exponentiation.threshold 2000

/-! ## The paths -/

/-- What the end `Z` of a path gives, as `nfZEnd_spec` does for `nfZEnd`: `R` of the value. -/
def EndRule {α : Type} (Z : Binary64 → Binary64 → Binary64 → Binary64 → α) (R : α → ℝ → Prop) :
    Prop :=
  ∀ ⦃E h l two : Binary64⦄ ⦃v e B : ℝ⦄ ⦃ie : ℤ⦄, Fin64 h → Fin64 l → Fin64 E → val E = e →
    e ≤ 1 / 2 ^ 54 → 0 ≤ B → B + 36 / 2 ^ 69 ≤ 998 / 1000 * e → |val h| ≤ 16 →
    |val l| ≤ |val h| / 2 ^ 6 →
    |val h + val l - v| + |val l| * (1 / 2 ^ 52 + 1 / 2 ^ 60) + |val h| / 2 ^ 100 +
      1 / 2 ^ 197 ≤ B * |v| →
    1 / 2 ^ 30 ≤ |v| → |v| ≤ 8 → Fin64 two → val two = 2 ^ ie → -2 ≤ ie → ie ≤ 1012 →
    R (Z E h l two) (v * 2 ^ (ie - 1))

theorem nfZEnd_rule (m : Mode) :
    EndRule (nfZEnd m) (fun z v => z = altNaN64 ∨ IsRound m v z) := by
  intro E h l two v e B ie fh fl fE hE he1 hB0 hBe hh hl err h0 h8 ft vt i0 i1
  exact nfZEnd_spec m fh fl fE hE he1 hB0 hBe hh hl err h0 h8 ft vt i0 i1

/-- A constant given by a positive word. -/
theorem val_const {c : Nat} {r : ℝ} (hf : Fin64 (d64 c))
    (hw : ExecFloat.Binary.toNatBits (d64 c) = c) (h52 : 2 ^ 52 ≤ c % 2 ^ 63) (h63 : c < 2 ^ 63)
    (hr : wordAbs c = r) : val (d64 c) = r := by
  rw [val_word hf (by rw [hw]; exact h52), hw, ite_eq_left h63, one_mul, Nat.mod_eq_of_lt h63, hr]

theorem cE59 : Fin64 (d64 wNfE59) ∧ val (d64 wNfE59) = 1 / 2 ^ 59 := by
  have f : Fin64 (d64 wNfE59) := by decide +kernel
  exact ⟨f, val_const f (by decide +kernel) (by decide) (by decide)
    (by unfold wordAbs wNfE59; norm_num)⟩

theorem cE60 : Fin64 (d64 wNfE60) ∧ val (d64 wNfE60) = 1 / 2 ^ 60 := by
  have f : Fin64 (d64 wNfE60) := by decide +kernel
  exact ⟨f, val_const f (by decide +kernel) (by decide) (by decide)
    (by unfold wordAbs wNfE60; norm_num)⟩

theorem cTwo : Fin64 (d64 wNfTwo) ∧ val (d64 wNfTwo) = 2 ^ (1 : ℤ) := by
  have f : Fin64 (d64 wNfTwo) := by decide +kernel
  exact ⟨f, val_const f (by decide +kernel) (by decide) (by decide)
    (by unfold wordAbs wNfTwo; norm_num)⟩

theorem cOne : Fin64 (d64 wOneC) ∧ val (d64 wOneC) = 1 := by
  have f : Fin64 (d64 wOneC) := by decide +kernel
  exact ⟨f, val_const f (by decide +kernel) (by decide) (by decide)
    (by unfold wordAbs wOneC; norm_num)⟩

theorem cHalf : Fin64 (d64 wHalfC) ∧ val (d64 wHalfC) = 1 / 2 := by
  have f : Fin64 (d64 wHalfC) := by decide +kernel
  exact ⟨f, val_const f (by decide +kernel) (by decide) (by decide)
    (by unfold wordAbs wHalfC; norm_num)⟩

theorem cC24 : Fin64 (d64 wC24) ∧ val (d64 wC24) = 6004799503160661 / 2 ^ 57 := by
  have f : Fin64 (d64 wC24) := by decide +kernel
  exact ⟨f, val_const f (by decide +kernel) (by decide) (by decide)
    (by unfold wordAbs wC24; norm_num)⟩

/-- A large argument: `exp`'s kernel alone, `e^-a` in the error. -/
theorem big_cr {α : Type} {Z : Binary64 → Binary64 → Binary64 → Binary64 → α}
    {R : α → ℝ → Prop} {m : Mode} (HZ : EndRule Z R)
    {a : Binary64} (ha : Fin64 a) (h1 : 22 < val a)
    (h2 : val a < 690) {s : ℝ} (hs : |s| = 1) {h l : Binary64}
    (hh : val h = (if s = 1 then val (acKerNf m a).1 else -val (acKerNf m a).1))
    (hl : val l = (if s = 1 then val (acKerNf m a).2.1 else -val (acKerNf m a).2.1))
    (fh : Fin64 h) (fl : Fin64 l) {s' : ℝ} (hs' : |s'| = 1) :
    R (Z (d64 wNfE60) h l (powW (armK (acKerNf m a).2.2)))
      (s * ((Real.exp (val a) + s' * Real.exp (-val a)) / 2)) := by
  have ha0 : 0 < val a := by linarith only [h1]
  obtain ⟨ie, hsc, fth, ffl, t1, t2, hfl, hA⟩ :=
    chaKerNf m ha (by rw [abs_of_pos ha0]; linarith only [h2])
  generalize acKerNf m a = k at *
  obtain ⟨th, fll, sb⟩ := k
  dsimp only at *
  set A := Real.exp (val a) * 2 ^ (-ie) with hAd
  obtain ⟨Ar1, Ar2⟩ := ker_range t1 t2 hfl hA
  have i0 : -2 ≤ ie ∧ ie ≤ 1012 := by
    have := ie_range ha0.le (by linarith only [h2]) Ar1 Ar2
    exact this
  obtain ⟨ft, vt⟩ := powW_spec (K := armK sb) (k := ie) hsc (by omega) (by omega)
  set c := Real.exp (-val a) * 2 ^ (-ie) with hcd
  have hc0 : 0 < c := by positivity
  have hcA : c ≤ A / 2 ^ 63 := by
    have e : c = A * Real.exp (-(2 * val a)) := by
      rw [hcd, hAd, mul_comm (Real.exp (val a)), mul_assoc, ← Real.exp_add, mul_comm]
      congr 2; ring
    have : Real.exp (-(2 * val a)) ≤ 1 / 2 ^ 63 := by
      have a1 : Real.exp (-(2 * val a)) ≤ Real.exp (-((63 : ℕ) * Real.log 2)) :=
        Real.exp_le_exp.2 (by
          have := Real.log_two_lt_d9
          push_cast; linarith only [this, h1])
      rwa [Real.exp_neg ((63 : ℕ) * Real.log 2), Real.exp_nat_mul, Real.exp_log (by norm_num),
        ← one_div] at a1
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ A by linarith only [Ar1])
    rw [e]; linarith only [this]
  have hc : c ≤ 1 / 2 ^ 60 := hcA.trans (by
    rw [div_le_iff₀ (by positivity)]; exact Ar2.trans (by norm_num))
  have bl : |val fll| ≤ 1 / 2 ^ 11 := hfl.trans (by
    rw [div_le_iff₀ (by positivity)]; exact t2.trans (by norm_num))
  have hhabs : |val h| = val th := by
    rw [hh]; split_ifs <;> (try simp only [abs_neg]) <;> exact abs_of_pos (by linarith only [t1])
  have hlabs : |val l| = |val fll| := by
    rw [hl]; split_ifs <;> simp only [abs_neg]
  have hsv : |val h + val l - s * (A + s' * c)| = |val th + val fll - (A + s' * c)| := by
    rcases (abs_eq zero_le_one).1 hs with e | e
    · rw [hh, hl, e, ite_eq_left rfl, ite_eq_left rfl, one_mul]
    · rw [hh, hl, e, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
        show -val th + -val fll - -1 * (A + s' * c) = -(val th + val fll - (A + s' * c)) by ring,
        abs_neg]
  have esc : |s' * c| = c := by rw [abs_mul, hs', one_mul, abs_of_pos hc0]
  have verr : |val th + val fll - (A + s' * c)| ≤ 18 * val th / 2 ^ 65 := by
    have := abs_sub (val th + val fll - A) (s' * c)
    rw [show val th + val fll - A - s' * c = val th + val fll - (A + s' * c) by ring, esc] at this
    have h4 : c ≤ 5 * val th / 2 ^ 65 := by
      refine hcA.trans ?_
      have := abs_le.1 hA
      have := (abs_le.1 hfl).2
      linarith only [this, ‹-(13 * val th / 2 ^ 65) ≤ val th + val fll - A ∧ _›.1, t1]
    linarith only [‹|val th + val fll - (A + s' * c)| ≤ _›, hA, h4]
  have vlow : 999 / 1000 * val th ≤ |s * (A + s' * c)| := by
    rw [abs_mul, hs, one_mul]
    have := abs_le.1 verr
    have := abs_le.1 hfl
    refine le_trans ?_ (le_abs_self _)
    linarith only [‹-(18 * val th / 2 ^ 65) ≤ _ ∧ _›.2, this.1, t1]
  have vhigh : |s * (A + s' * c)| ≤ 8 := by
    rw [abs_mul, hs, one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [esc, abs_of_pos (by linarith only [Ar1])]; linarith only [Ar2, hc]
  have key := HZ (E := d64 wNfE60) (two := powW (armK sb)) (v := s * (A + s' * c))
    (B := 29 / 2 ^ 65) fh fl cE60.1 cE60.2 (by norm_num) (by positivity) (by norm_num)
    (by rw [hhabs]; exact t2.trans (by norm_num))
    (by rw [hlabs, hhabs]; exact hfl.trans (div_le_div_of_nonneg_left (by linarith only [t1])
      (by positivity) (by norm_num : (2 : ℝ) ^ 6 ≤ 2 ^ 12)))
    (by
      rw [hsv, hlabs, hhabs]
      have a1 : |val fll| * (1 / 2 ^ 52 + 1 / 2 ^ 60) ≤
          val th / 2 ^ 12 * (1 / 2 ^ 52 + 1 / 2 ^ 60) :=
        mul_le_mul_of_nonneg_right hfl (by positivity)
      have a2 := mul_le_mul_of_nonneg_left vlow (by positivity : (0 : ℝ) ≤ 29 / 2 ^ 65)
      have t : (1 : ℝ) / 2 ^ 197 ≤ val th / 2 ^ 197 :=
        div_le_div_of_nonneg_right t1 (by positivity)
      linarith only [verr, a1, a2, t, t1])
    (le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left t1 (by norm_num :
      (0 : ℝ) ≤ 999 / 1000))) vlow) vhigh ft vt i0.1 i0.2
  have e : s * (A + s' * c) * 2 ^ (ie - 1) =
      s * ((Real.exp (val a) + s' * Real.exp (-val a)) / 2) := by
    rw [hAd, hcd, zpow_sub₀ (by norm_num), zpow_one, zpow_neg]
    have : (2 : ℝ) ^ ie ≠ 0 := (two_zpow_pos ie).ne'
    field_simp
  rwa [e] at key

/-- The two kernel values of the middle paths. -/
theorem mid_setup (m : Mode) {a : Binary64} (ha : Fin64 a) (h1 : 1 / 2 ^ 10 ≤ val a)
    (h2 : val a ≤ 22) :
    ∃ (ie : ℤ) (A B : ℝ) (th fl : Binary64) (sb : BitVec 64) (th2 fl2 : Binary64)
      (sb2 : BitVec 64), acKerNf m a = (th, fl, sb) ∧ acKerNf m (-a) = (th2, fl2, sb2) ∧
      Fin64 th ∧ Fin64 fl ∧ Fin64 th2 ∧ Fin64 fl2 ∧ 1 ≤ val th ∧ val th ≤ 2 ∧ 1 ≤ val th2 ∧
      val th2 ≤ 2 ∧ |val fl| ≤ val th / 2 ^ 12 ∧ |val fl2| ≤ val th2 / 2 ^ 12 ∧
      |val th + val fl - A| ≤ 13 * val th / 2 ^ 65 ∧
      |val th2 + val fl2 - B| ≤ 13 * val th2 / 2 ^ 65 ∧
      Fin64 (chaD sb sb2) ∧ 0 < val (chaD sb sb2) ∧ val th2 * val (chaD sb sb2) ≤ val th ∧
      Fin64 (ExecFloat.Binary.mul th2 (chaD sb sb2) m) ∧
      val (ExecFloat.Binary.mul th2 (chaD sb sb2) m) = val th2 * val (chaD sb sb2) ∧
      B * val (chaD sb sb2) = A * Real.exp (-(2 * val a)) ∧
      -2 ≤ ie ∧ ie ≤ 1012 ∧ Fin64 (powW (armK sb)) ∧ val (powW (armK sb)) = 2 ^ ie ∧
      1 / 2 ≤ A ∧ A ≤ 3 ∧ A = Real.exp (val a) * 2 ^ (-ie) := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h1
  have fn := neg_fin ha
  have vn : val (-a) = -val a := val_neg ha
  obtain ⟨ie, hsc, fth, ffl, t1, t2, hfl, hA⟩ :=
    chaKerNf m ha (by rw [abs_of_pos ha0]; linarith only [h2])
  obtain ⟨ie2, hsc2, fth2, ffl2, u1, u2, hfl2, hB⟩ :=
    chaKerNf m fn (by rw [vn, abs_neg, abs_of_pos ha0]; linarith only [h2])
  rw [vn] at hB
  generalize acKerNf m a = k at *
  generalize acKerNf m (-a) = k2 at *
  obtain ⟨th, fl, sb⟩ := k
  obtain ⟨th2, fl2, sb2⟩ := k2
  dsimp only at *
  set A := Real.exp (val a) * 2 ^ (-ie) with hAd
  set B := Real.exp (-val a) * 2 ^ (-ie2) with hBd
  obtain ⟨Ar1, Ar2⟩ := ker_range t1 t2 hfl hA
  obtain ⟨Br1, Br2⟩ := ker_range u1 u2 hfl2 hB
  obtain ⟨ie1, ie1'⟩ := ie_range ha0.le (by linarith only [h2]) Ar1 Ar2
  have hP : B * 2 ^ (ie2 - ie) = Real.exp (-val a) * 2 ^ (-ie) := by
    rw [hBd, mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
  have hPA : Real.exp (-val a) * 2 ^ (-ie) * Real.exp (2 * val a) = A := by
    rw [hAd, mul_comm (Real.exp (-val a)), mul_assoc, ← Real.exp_add]; ring_nf
  obtain ⟨k1, k2⟩ := chaK_range h2 Ar1 Ar2 Br1 Br2 hP hPA ha0.le
  obtain ⟨fD, vD⟩ := chaD_spec hsc hsc2 (by omega) k2
  set D := chaD sb sb2 with hDd
  have hD0 : 0 < val D := by rw [vD]; positivity
  have hBD : B * val D = A * Real.exp (-(2 * val a)) := by
    rw [vD, hP, hAd, mul_comm (Real.exp (val a)), mul_assoc, ← Real.exp_add, mul_comm]
    congr 2; ring
  have hAB : (1 + 1 / 2 ^ 10) * (B * val D) ≤ A := by
    have e : B * val D * Real.exp (2 * val a) = A := by rw [vD, hP]; exact hPA
    have := Real.add_one_le_exp (2 * val a)
    have hq : (0 : ℝ) ≤ B * val D := mul_nonneg (by linarith only [Br1]) hD0.le
    have := mul_le_mul_of_nonneg_left (show 1 + 1 / 2 ^ 10 ≤ Real.exp (2 * val a) by
      have t : (1 : ℝ) / 2 ^ 10 ≤ 2 * (1 / 2 ^ 10) := by norm_num
      linarith only [this, h1, t]) hq
    linarith only [this, e]
  have hNth := cha_order t1 u1 hfl hfl2 hA hB hD0 hAB
  have hD2 : val D ≤ 2 := by
    have := mul_le_mul_of_nonneg_right u1 hD0.le; linarith only [this, hNth, t2]
  have hth2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val th2| :=
    by rw [abs_of_pos (by linarith only [u1])]; exact le_trans (by norm_num) u1
  have hN1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val th2 * 2 ^ (ie2 - ie)| := by
    rw [abs_of_pos (by positivity)]
    have : (2 : ℝ) ^ (-67 : ℤ) ≤ 2 ^ (ie2 - ie) := zpow_le_zpow_right₀ (by norm_num) k1
    have := mul_le_mul u1 this (by norm_num) (by linarith only [u1])
    exact le_trans (by norm_num) this
  obtain ⟨fN, vN⟩ := mulM_spec m fth2 fD (by
    rw [abs_mul, abs_of_pos (by linarith only [u1]), abs_of_pos hD0]
    exact le_trans (mul_le_mul u2 hD2 hD0.le (by norm_num)) (by norm_num))
  rw [vD, roundAtM_mul_two_zpow m (ie2 - ie) hth2 hN1, roundAtM_of_onGrid m (onGrid_val fth2),
    ← vD] at vN
  obtain ⟨ft, vt⟩ := powW_spec (K := armK sb) (k := ie) hsc (by omega) (by omega)
  exact ⟨ie, A, B, th, fl, sb, th2, fl2, sb2, rfl, rfl, fth, ffl, fth2, ffl2, t1, t2, u1, u2,
    hfl, hfl2, hA, hB, fD, hD0, hNth, fN, vN, hBD, ie1, ie1', ft, vt, Ar1, Ar2, hAd⟩

/-- `h = th ± N` and `d = h - th`, exact. -/
private theorem first_sum (m : Mode) {th N N' : Binary64} (fth : Fin64 th)
    (t1 : 1 ≤ val th) (t2 : val th ≤ 2) (hN0 : 0 ≤ val N) (hN : val N ≤ val th)
    (hN' : val N' = val N ∨ val N' = -val N) (fN' : Fin64 N')
    {h : Binary64} (_fh : Fin64 h) (vh : val h = Model.roundAt fmt (val th + val N') m)
    (eh : |val h - (val th + val N')| ≤ 2 * u * |val th + val N'| + 2 * η) :
    |val h - (val th + val N')| ≤ 1 / 2 ^ 52 * |val th + val N'| + 1 / 2 ^ 199 ∧
      OnGrid (val h - val th) ∧ |val h - val th| ≤ 3 := by
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 199 := by unfold η; norm_num
  have aN : |val N'| = val N := by
    rcases hN' with e | e <;> rw [e] <;> (try simp only [abs_neg]) <;> exact abs_of_nonneg hN0
  rw [hu] at eh
  have e1 : |val h - (val th + val N')| ≤ 1 / 2 ^ 52 * |val th + val N'| + 1 / 2 ^ 199 := by
    linarith only [eh, hη]
  have hthb : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val th| :=
    by rw [abs_of_pos (by linarith only [t1])]; exact le_trans (by norm_num) t1
  have g := f2s_first_onGrid m (onGrid_val fth) (onGrid_val fN')
    (by rw [aN, abs_of_pos (by linarith only [t1])]; exact hN) hthb
  rw [← vh] at g
  have g' : OnGrid (val h - val th) := by simpa only [neg_sub] using onGrid_neg g
  refine ⟨e1, g', ?_⟩
  have s4 : |val th + val N'| ≤ 4 := (abs_add_le _ _).trans (by
    rw [aN, abs_of_pos (by linarith only [t1])]; linarith only [hN, t2])
  have a := abs_add_le (val h - (val th + val N')) (val N')
  rw [show val h - (val th + val N') + val N' = val h - val th by ring, aN] at a
  have b := mul_le_mul_of_nonneg_left s4 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have t : (1 : ℝ) / 2 ^ 52 * 4 + 1 / 2 ^ 199 ≤ 1 := by norm_num
  linarith only [a, b, e1, t, hN, t2]

/-- **A middle path**: from the two kernel values to the end, `s = 1` for `cosh` and `-1` for `sinh`. -/
theorem mid_cr {α : Type} {Z : Binary64 → Binary64 → Binary64 → Binary64 → α}
    {R : α → ℝ → Prop} (m : Mode) (HZ : EndRule Z R)
    {th fl th2 fl2 D N N' h d e q f l E two h' l' : Binary64}
    {A B s σ ε β : ℝ} {ie : ℤ} (hs : |s| = 1) (hσ : |σ| = 1)
    (fth : Fin64 th) (ffl : Fin64 fl) (t1 : 1 ≤ val th) (t2 : val th ≤ 2) (u1 : 1 ≤ val th2)
    (hfl : |val fl| ≤ val th / 2 ^ 12) (hfl2 : |val fl2| ≤ val th2 / 2 ^ 12)
    (hA : |val th + val fl - A| ≤ 13 * val th / 2 ^ 65)
    (hB : |val th2 + val fl2 - B| ≤ 13 * val th2 / 2 ^ 65)
    (hD0 : 0 < val D) (hNth : val th2 * val D ≤ val th)
    (vN : val N = val th2 * val D) (fN' : Fin64 N') (vN' : val N' = s * val N)
    (fh : Fin64 h) (vh : val h = Model.roundAt fmt (val th + val N') m)
    (eh : |val h - (val th + val N')| ≤ 2 * u * |val th + val N'| + 2 * η)
    (hd : Fin64 d → val d = val h - val th →
      Fin64 e ∧ |val e - (val N' - val d)| ≤ 2 * u * |val N' - val d| + 2 * η)
    (hdx : Fin64 d ∧ val d = val h - val th ∨
      ¬ OnGrid (val h - val th) ∨ 3 < |val h - val th|)
    (fq : Fin64 q) (ep : |val q - s * val fl2 * val D| ≤
      1 / 2 ^ 52 * |s * val fl2 * val D| + 1 / 2 ^ 199)
    (bq : |val q| ≤ 5) (hf : f = ExecFloat.Binary.add q fl m) (hl : l = ExecFloat.Binary.add f e m)
    (fE : Fin64 E) (hE : val E = ε) (he1 : ε ≤ 1 / 2 ^ 54) (hβ0 : 0 ≤ β)
    (hβ : β + 36 / 2 ^ 69 ≤ 998 / 1000 * ε)
    (hβv : 22 * (val th + val N) / 2 ^ 65 ≤ β * |A + s * (B * val D)|)
    (h0 : 1 / 2 ^ 30 ≤ |A + s * (B * val D)|) (h8 : |A + s * (B * val D)| ≤ 8)
    (hhlow : val th / 10 ≤ val h)
    (hh' : Fin64 h' ∧ val h' = σ * val h) (hl' : Fin64 l → Fin64 l' ∧ val l' = σ * val l)
    (ft : Fin64 two) (vt : val two = 2 ^ ie) (i0 : -2 ≤ ie) (i1 : ie ≤ 1012) :
    R (Z E h' l' two)
      (σ * (A + s * (B * val D)) * 2 ^ (ie - 1)) := by
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 199 := by unfold η; norm_num
  have hN0 : 0 ≤ val N := by rw [vN]; exact mul_nonneg (by linarith only [u1]) hD0.le
  have hNle : val N ≤ val th := vN ▸ hNth
  have aN : |val N'| = val N := by rw [vN', abs_mul, hs, one_mul, abs_of_nonneg hN0]
  obtain ⟨eh1, gd, bd⟩ := first_sum m fth t1 t2 hN0 hNle ((abs_eq hN0).1 aN) fN' fh vh eh
  obtain ⟨fd, vd⟩ : Fin64 d ∧ val d = val h - val th := by
    rcases hdx with x | x | x
    · exact x
    · exact absurd gd x
    · exact absurd bd (not_le.2 x)
  obtain ⟨fe, ee⟩ := hd fd vd
  rw [hu] at ee
  have he : |val e - (s * (val th2 * val D) - (val h - val th))| ≤
      1 / 2 ^ 52 * |s * (val th2 * val D) - (val h - val th)| + 1 / 2 ^ 199 := by
    rw [← vN, ← vN', ← vd]; linarith only [ee, hη]
  have hh : |val h - (val th + s * (val th2 * val D))| ≤
      1 / 2 ^ 52 * |val th + s * (val th2 * val D)| + 1 / 2 ^ 199 := by
    rw [← vN, ← vN']; exact eh1
  have bfl : |val fl| ≤ 1 := hfl.trans (by
    rw [div_le_iff₀ (by positivity)]; exact t2.trans (by norm_num))
  have be : |val e| ≤ 8 := by
    have a := abs_le_of_sub ee
    have s8 : |val N' - val d| ≤ 5 := by
      refine (abs_sub _ _).trans ?_
      rw [aN, vd]; linarith only [bd, hNle, t2]
    have b := mul_le_mul_of_nonneg_left s8 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have t : (1 : ℝ) / 2 ^ 52 * 5 + 1 / 2 ^ 199 ≤ 1 := by norm_num
    linarith only [a, b, s8, ee, hη, t]
  have big : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans (show (100 : ℝ) ≤ 2 ^ (7 : ℤ) by norm_num) ?_
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have s1 : |val q + val fl| ≤ 6 := (abs_add_le _ _).trans (by linarith only [bq, bfl])
  obtain ⟨ff, ef⟩ := addM_err m fq ffl (s1.trans ((by norm_num : (6 : ℝ) ≤ 100).trans big))
  rw [← hf, hu] at ef
  rw [← hf] at ff
  have bf : |val f| ≤ 8 := by
    have a := abs_le_of_sub ef
    have b := mul_le_mul_of_nonneg_left s1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have t : (1 : ℝ) / 2 ^ 52 * 6 + 1 / 2 ^ 199 ≤ 1 := by norm_num
    linarith only [a, b, s1, hη, t]
  have s2 : |val f + val e| ≤ 16 := (abs_add_le _ _).trans (by linarith only [bf, be])
  obtain ⟨flf, el⟩ := addM_err m ff fe (s2.trans ((by norm_num : (16 : ℝ) ≤ 100).trans big))
  rw [← hl, hu] at el
  rw [← hl] at flf
  obtain ⟨fh', vh'⟩ := hh'
  obtain ⟨fl', vl'⟩ := hl' flf
  -- `f` against the exact product
  have hfr : |val f - (s * val fl2 * val D + val fl)| ≤
      1 / 2 ^ 52 * |val q + val fl| + 1 / 2 ^ 199 +
        (1 / 2 ^ 52 * |s * val fl2 * val D| + 1 / 2 ^ 199) := by
    have a := abs_add_le (val f - (val q + val fl)) (val q - s * val fl2 * val D)
    rw [show val f - (val q + val fl) + (val q - s * val fl2 * val D) =
      val f - (s * val fl2 * val D + val fl) by ring] at a
    linarith only [a, ef, ep, hη]
  have xq : |s * val fl2 * val D| ≤ val N * (1 / 2 ^ 12) := by
    rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hD0, vN]
    have := mul_le_mul_of_nonneg_right hfl2 hD0.le
    linarith only [this]
  obtain ⟨X, Y⟩ := mid_err' hs t1 t2 u1 hfl hfl2 hA hB hD0 hNth hh he hfr (vN ▸ xq) ep
    (show |val l - (val f + val e)| ≤ 1 / 2 ^ 52 * |val f + val e| + 1 / 2 ^ 199 by
      linarith only [el, hη])
  rw [← vN] at X Y
  have hhlow' : 0 < val h := lt_of_lt_of_le (by linarith only [t1]) hhlow
  have hhabs : |val h| = val h := abs_of_pos hhlow'
  have h16 : |val h| ≤ 16 := by
    have a := abs_le.1 bd
    rw [hhabs]; linarith only [a.2, t2]
  have hlh : |val l| ≤ |val h| / 2 ^ 6 := by
    rw [hhabs]; refine Y.trans ?_
    have a : (val th + val N) * (1 + 1 / 2 ^ 10) / 2 ^ 12 ≤ val th / 10 / 2 ^ 6 := by
      linarith only [hNle, t1]
    exact a.trans (div_le_div_of_nonneg_right hhlow (by positivity))
  have err : |val h' + val l' - σ * (A + s * (B * val D))| + |val l'| * (1 / 2 ^ 52 + 1 / 2 ^ 60) +
      |val h'| / 2 ^ 100 + 1 / 2 ^ 197 ≤ β * |σ * (A + s * (B * val D))| := by
    rw [vh', vl', ← mul_add, ← mul_sub, abs_mul, abs_mul, abs_mul, abs_mul, hσ, one_mul, one_mul,
      one_mul, one_mul]
    have a := mul_le_mul_of_nonneg_right Y (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52 + 1 / 2 ^ 60)
    have S : 1 ≤ val th + val N := by linarith only [t1, hN0]
    have b : |val h| / 2 ^ 100 ≤ (val th + val N) / 2 ^ 90 := by
      have : |val h| / 2 ^ 100 ≤ 16 / 2 ^ 100 := div_le_div_of_nonneg_right h16 (by positivity)
      have c : (16 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 90 := by norm_num
      exact this.trans (c.trans (div_le_div_of_nonneg_right S (by positivity)))
    have c : (1 : ℝ) / 2 ^ 197 ≤ (val th + val N) / 2 ^ 197 :=
      div_le_div_of_nonneg_right S (by positivity)
    linarith only [X, a, b, c, S, hβv]
  have key := HZ (E := E) (two := two) (v := σ * (A + s * (B * val D))) (B := β) (ie := ie)
    fh' fl' fE hE he1 hβ0 hβ
    (by rw [vh', abs_mul, hσ, one_mul]; exact h16)
    (by rw [vh', vl', abs_mul, abs_mul, hσ, one_mul, one_mul]; exact hlh) err
    (by rw [abs_mul, hσ, one_mul]; exact h0) (by rw [abs_mul, hσ, one_mul]; exact h8) ft vt i0 i1
  exact key

/-! ## The programs -/

theorem exp_one : Real.exp (-1) ≤ 368 / 1000 :=
  Real.exp_neg_one_lt_d9.le.trans (by norm_num)

/-- The signed values of the kernel at `a`, `-a` near each other. -/
private theorem near_ker {th fl A : ℝ} (_t1 : 1 ≤ th) (hfl : |fl| ≤ th / 2 ^ 12)
    (hA : |th + fl - A| ≤ 13 * th / 2 ^ 65) :
    th * (1 - 1 / 2 ^ 11) ≤ A ∧ A ≤ th * (1 + 1 / 2 ^ 11) := by
  have a := abs_le.1 hA
  have b := abs_le.1 hfl
  constructor <;> linarith only [a.1, a.2, b.1, b.2, _t1]

/-- The middle path of `cosh`. -/
theorem chMid_cr {α : Type} {Z : Binary64 → Binary64 → Binary64 → Binary64 → α}
    {R : α → ℝ → Prop} (m : Mode) (HZ : EndRule Z R)
    {a : Binary64} (ha : Fin64 a) (h1 : 1 / 2 ^ 10 ≤ val a)
    (h2 : val a ≤ 22) :
    R (Z (d64 wNfE60) (chNfMidHL m (acKerNf m a) (acKerNf m (-a))).1
        (chNfMidHL m (acKerNf m a) (acKerNf m (-a))).2 (powW (armK (acKerNf m a).2.2)))
      (Real.cosh (val a)) := by
  obtain ⟨ie, A, B, th, fl, sb, th2, fl2, sb2, k1, k2, fth, ffl, fth2, ffl2, t1, t2, u1, u2,
    hfl, hfl2, hA, hB, fD, hD0, hNth, fN, vN, hBD, i0, i1, ft, vt, Ar1, Ar2, hAd⟩ :=
    mid_setup m ha h1 h2
  rw [k1, k2]
  unfold chNfMidHL
  dsimp only
  set D := chaD sb sb2 with hDd
  set N := ExecFloat.Binary.mul th2 D m with hNd
  have u2u : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 199 := by unfold η; norm_num
  have hNle : val N ≤ val th := vN ▸ hNth
  have hN0 : 0 ≤ val N := by rw [vN]; exact mul_nonneg (by linarith only [u1]) hD0.le
  have big : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans (show (100 : ℝ) ≤ 2 ^ (7 : ℤ) by norm_num) ?_
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have s0 : |val th + val N| ≤ 4 := by
    rw [abs_of_nonneg (by linarith only [t1, hN0])]; linarith only [hNle, t2]
  obtain ⟨fh, eh⟩ := addM_err m fth fN (s0.trans ((by norm_num : (4 : ℝ) ≤ 100).trans big))
  obtain ⟨-, vh⟩ := addM_spec m fth fN (s0.trans ((by norm_num : (4 : ℝ) ≤ 100).trans big))
  set h := ExecFloat.Binary.add th N m with hhd
  set d := ExecFloat.Binary.sub h th m with hdd
  set e := ExecFloat.Binary.sub N d m with hed
  have hd : Fin64 d → val d = val h - val th →
      Fin64 e ∧ |val e - (val N - val d)| ≤ 2 * u * |val N - val d| + 2 * η := by
    intro fd vd
    have s5 : |val N - val d| ≤ 100 := by
      have a := abs_le.1 (show |val h - (val th + val N)| ≤ 1 by
        rw [u2u] at eh
        have b := mul_le_mul_of_nonneg_left s0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
        have t : (1 : ℝ) / 2 ^ 52 * 4 + 1 / 2 ^ 199 ≤ 1 := by norm_num
        linarith only [eh, b, hη, t])
      rw [vd, abs_le]; constructor <;> linarith only [a.1, a.2, hNle, hN0, t2]
    exact subM_err m fN fd (s5.trans big)
  have hdx : Fin64 d ∧ val d = val h - val th ∨
      ¬ OnGrid (val h - val th) ∨ 3 < |val h - val th| := by
    by_cases hg : OnGrid (val h - val th)
    swap
    · exact .inr (.inl hg)
    by_cases hb : 3 < |val h - val th|
    · exact .inr (.inr hb)
    exact .inl (subM_exact m fh fth ((not_lt.1 hb).trans
      ((by norm_num : (3 : ℝ) ≤ 100).trans big)) hg)
  -- `q = fl2·D`
  have bfl2 : |val fl2| ≤ 1 := hfl2.trans (by
    rw [div_le_iff₀ (by positivity)]; exact u2.trans (by norm_num))
  have hD2 : val D ≤ 2 := by
    have := mul_le_mul_of_nonneg_right u1 hD0.le; linarith only [this, hNth, t2]
  have bD : |val D| ≤ 2 := by rw [abs_of_pos hD0]; exact hD2
  obtain ⟨fq, eq0, bq⟩ := rm_mul m ffl2 fD bfl2 bD (by norm_num)
  have eq' : |val (ExecFloat.Binary.mul fl2 D m) - val fl2 * val D| ≤
      1 / 2 ^ 52 * |val fl2 * val D| + 1 / 2 ^ 199 := by
    rw [u2u] at eq0; linarith only [eq0, hη]
  -- the values
  have hAr := near_ker t1 hfl hA
  have hBr := near_ker u1 hfl2 hB
  set r := Real.exp (-(2 * val a)) with hr
  have r0 : 0 < r := Real.exp_pos _
  have r1 : r ≤ 1 := by
    rw [hr, ← Real.exp_zero]
    exact Real.exp_le_exp.2 (by linarith only [h1, show (0 : ℝ) ≤ 1 / 2 ^ 10 by positivity])
  have hv : A + 1 * (B * val D) = A * (1 + r) := by rw [one_mul, hBD]; ring
  have A0 : 0 < A := by linarith only [Ar1]
  have vA : A ≤ A * (1 + r) := le_mul_of_one_le_right A0.le (by linarith only [r0])
  have habs : |A + 1 * (B * val D)| = A * (1 + r) := by
    rw [hv]; exact abs_of_nonneg (A0.le.trans vA)
  have key := mid_cr m HZ (th := th) (fl := fl) (th2 := th2) (fl2 := fl2) (D := D) (N := N) (N' := N)
    (h := h) (d := d) (e := e) (q := ExecFloat.Binary.mul fl2 D m) (E := d64 wNfE60)
    (two := powW (armK sb)) (h' := h)
    (l' := ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.mul fl2 D m) fl m) e m)
    (A := A) (B := B) (s := 1) (σ := 1) (ε := 1 / 2 ^ 60) (β := 23 / 2 ^ 65) (ie := ie)
    (by norm_num) (by norm_num) fth ffl t1 t2 u1 hfl hfl2 hA hB hD0 hNth vN fN (by rw [one_mul])
    fh vh eh hd hdx fq (by rw [one_mul]; exact eq') (bq.trans (by norm_num)) rfl rfl
    cE60.1 cE60.2 (by norm_num) (by positivity) (by norm_num)
    (by
      rw [habs]
      have a1 : val N * (1 - 1 / 2 ^ 11) ≤ B * val D := by
        rw [vN]
        have := mul_le_mul_of_nonneg_right hBr.1 hD0.le
        linarith only [this]
      have a2 : A * (1 + r) = A + B * val D := by rw [hBD]; ring
      rw [a2]
      linarith only [a1, hAr.1, t1, hN0])
    (by
      rw [habs]
      exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2) (Ar1.trans vA))
    (by
      rw [habs]
      have := mul_le_mul Ar2 (show 1 + r ≤ 2 by linarith only [r1]) (by linarith only [r0])
        (by norm_num : (0 : ℝ) ≤ 3)
      exact this.trans (by norm_num))
    (by
      have a := abs_le.1 eh
      rw [u2u, abs_of_nonneg (show 0 ≤ val th + val N by linarith only [t1, hN0])] at a
      have t : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 := by norm_num
      linarith only [a.1, hN0, t1, t2, hNle, hη, t])
    ⟨fh, (one_mul _).symm⟩ (fun f => ⟨f, (one_mul _).symm⟩) ft vt i0 i1
  have ev : 1 * (A + 1 * (B * val D)) * 2 ^ (ie - 1) = Real.cosh (val a) := by
    rw [one_mul, hv, hr, hAd, Real.cosh_eq, zpow_sub₀ (by norm_num), zpow_one, zpow_neg]
    have : (2 : ℝ) ^ ie ≠ 0 := (two_zpow_pos ie).ne'
    have e2 : Real.exp (val a) * Real.exp (-(2 * val a)) = Real.exp (-val a) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← e2]
    field_simp
  rw [ev] at key
  exact key

/-- The small path of `cosh`. -/
theorem chSmall_cr {α : Type} {Z : Binary64 → Binary64 → Binary64 → Binary64 → α}
    {R : α → ℝ → Prop} (m : Mode) (HZ : EndRule Z R)
    {a : Binary64} (ha : Fin64 a) (h1 : 1 / 2 ^ 27 ≤ val a)
    (h2 : val a ≤ 1 / 2 ^ 10) :
    R (Z (d64 wNfE60) (d64 wOneC) (chNfSmallL m a) (d64 wNfTwo))
      (Real.cosh (val a)) := by
  have u2u : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 199 := by unfold η; norm_num
  have ha0 : 0 < val a := lt_of_lt_of_le (by positivity) h1
  have ha1 : |val a| ≤ 1 := by
    rw [abs_of_pos ha0]; exact h2.trans (by norm_num)
  have a2b : val a * val a ≤ 1 / 2 ^ 20 := by
    have := mul_le_mul h2 h2 ha0.le (by positivity); norm_num at this ⊢; linarith only [this]
  have a20 : 0 ≤ val a * val a := mul_self_nonneg _
  obtain ⟨c0, v0⟩ := cC24
  obtain ⟨ch, vh⟩ := cHalf
  have bC : |val (d64 wC24)| ≤ 1 := by rw [v0]; norm_num
  have bH : |val (d64 wHalfC)| ≤ 1 := by rw [vh]; norm_num
  obtain ⟨gs, es0, bs⟩ := rm_mul m ha ha ha1 ha1 (by norm_num)
  have bs' : |val (ExecFloat.Binary.mul a a m)| ≤ 3 := bs.trans (by norm_num)
  obtain ⟨gp, ep0, bp⟩ := rm_mul m gs c0 bs' bC (by norm_num)
  obtain ⟨gr, er0, br⟩ := rm_add m gp ch (bp.trans (by norm_num : 2 * (3 * 1) + 1 ≤ (7 : ℝ))) bH
    (by norm_num)
  obtain ⟨gl, el0, -⟩ := rm_mul m gs gr bs'
    (br.trans (by norm_num : 2 * (7 + 1) + 1 ≤ (17 : ℝ))) (by norm_num)
  unfold chNfSmallL
  dsimp only
  set sq := ExecFloat.Binary.mul a a m with hsq
  set p := ExecFloat.Binary.mul sq (d64 wC24) m with hpd
  set r := ExecFloat.Binary.add p (d64 wHalfC) m with hrd
  set l := ExecFloat.Binary.mul sq r m with hld
  rw [u2u] at es0 ep0 er0 el0
  have es : |val sq - val a * val a| ≤ 1 / 2 ^ 71 := by
    rw [abs_of_nonneg a20] at es0
    have t : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 20) + 1 / 2 ^ 199 ≤ 1 / 2 ^ 71 := by norm_num
    have := mul_le_mul_of_nonneg_left a2b (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [es0, hη, t, this]
  have hsqb : |val sq| ≤ 1 / 2 ^ 19 := by
    have := abs_le_of_sub es
    rw [abs_of_nonneg a20] at this
    have t : (1 : ℝ) / 2 ^ 20 + 1 / 2 ^ 71 ≤ 1 / 2 ^ 19 := by norm_num
    linarith only [this, a2b, t]
  have sC : |val sq * val (d64 wC24)| ≤ 1 / 2 ^ 23 := by
    rw [abs_mul]
    refine (mul_le_mul hsqb (show |val (d64 wC24)| ≤ 1 / 16 by rw [v0]; norm_num)
      (abs_nonneg _) (by positivity)).trans (by norm_num)
  have ep : |val p - val sq * val (d64 wC24)| ≤ 1 / 2 ^ 70 := by
    have := mul_le_mul_of_nonneg_left sC (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have t : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 23) + 1 / 2 ^ 199 ≤ 1 / 2 ^ 70 := by norm_num
    linarith only [ep0, this, hη, t]
  have pb : |val p + val (d64 wHalfC)| ≤ 3 / 4 := by
    have := abs_le_of_sub ep
    refine (abs_add_le _ _).trans ?_
    rw [vh, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have t : (1 : ℝ) / 2 ^ 23 + 1 / 2 ^ 70 ≤ 1 / 4 := by norm_num
    linarith only [this, sC, t]
  have er : |val r - (val p + val (d64 wHalfC))| ≤ 1 / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_left pb (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have t : (1 : ℝ) / 2 ^ 52 * (3 / 4) + 1 / 2 ^ 199 ≤ 1 / 2 ^ 52 := by norm_num
    linarith only [er0, this, hη, t]
  have rb : |val r| ≤ 1 := by
    have := abs_le_of_sub er
    have t : (1 : ℝ) / 2 ^ 52 ≤ 1 / 4 := by norm_num
    linarith only [this, pb, t]
  set P := 1 / 2 + val a * val a / 24 with hP
  have dr : |val r - P| ≤ 1 / 2 ^ 51 := by
    have dC : |val (d64 wC24) - 1 / 24| ≤ 1 / 2 ^ 56 := by rw [v0]; norm_num
    have x1 : |val a * val a * (val (d64 wC24) - 1 / 24)| ≤ 1 / 2 ^ 76 := by
      rw [abs_mul, abs_of_nonneg a20]
      exact (mul_le_mul a2b dC (abs_nonneg _) (by positivity)).trans (by norm_num)
    have x2 : |(val sq - val a * val a) * val (d64 wC24)| ≤ 1 / 2 ^ 71 := by
      rw [abs_mul]
      exact (mul_le_mul es bC (abs_nonneg _) (by positivity)).trans (by norm_num)
    have e : val r - P = (val r - (val p + val (d64 wHalfC))) +
        (val p - val sq * val (d64 wC24)) + (val sq - val a * val a) * val (d64 wC24) +
        val a * val a * (val (d64 wC24) - 1 / 24) := by rw [hP, vh]; ring
    rw [e]
    refine (abs_add4 _ _ _ _).trans ?_
    have t : (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 70 + 1 / 2 ^ 71 + 1 / 2 ^ 76 ≤ 1 / 2 ^ 51 := by norm_num
    linarith only [er, ep, x1, x2, t]
  have srb : |val sq * val r| ≤ 1 / 2 ^ 19 := by
    rw [abs_mul]
    exact (mul_le_mul hsqb rb (abs_nonneg _) (by positivity)).trans (by norm_num)
  have el : |val l - val sq * val r| ≤ 1 / 2 ^ 70 := by
    have := mul_le_mul_of_nonneg_left srb (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have t : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 19) + 1 / 2 ^ 199 ≤ 1 / 2 ^ 70 := by norm_num
    linarith only [el0, this, hη, t]
  have dl : |val l - val a * val a * P| ≤ 1 / 2 ^ 68 := by
    have x1 : |val sq * (val r - P)| ≤ 1 / 2 ^ 70 := by
      rw [abs_mul]
      exact (mul_le_mul hsqb dr (abs_nonneg _) (by positivity)).trans (by norm_num)
    have Pb : |P| ≤ 1 := by
      rw [hP, abs_of_nonneg (by positivity)]
      have t : (1 : ℝ) / 2 ^ 20 ≤ 12 := by norm_num
      linarith only [a2b, t]
    have x2 : |(val sq - val a * val a) * P| ≤ 1 / 2 ^ 71 := by
      rw [abs_mul]
      exact (mul_le_mul es Pb (abs_nonneg _) (by positivity)).trans (by norm_num)
    have e : val l - val a * val a * P = (val l - val sq * val r) + val sq * (val r - P) +
        (val sq - val a * val a) * P := by ring
    rw [e]
    have := abs_add_le (val l - val sq * val r + val sq * (val r - P))
      ((val sq - val a * val a) * P)
    have := abs_add_le (val l - val sq * val r) (val sq * (val r - P))
    have t : (1 : ℝ) / 2 ^ 70 + 1 / 2 ^ 70 + 1 / 2 ^ 71 ≤ 1 / 2 ^ 68 := by norm_num
    linarith only [‹|val l - val sq * val r + val sq * (val r - P) + _| ≤ _›, this, el, x1, x2, t]
  have trunc : |Real.cosh (val a) - (1 + val a ^ 2 / 2 + val a ^ 4 / 24)| ≤ 1 / 2 ^ 66 := by
    refine (cosh_taylor4 ha1).trans ?_
    have := pow_le_pow_left₀ (abs_nonneg (val a))
      (show |val a| ≤ 1 / 2 ^ 10 by rw [abs_of_pos ha0]; exact h2) 6
    norm_num at this ⊢; linarith only [this]
  have err : |1 + val l - Real.cosh (val a)| ≤ 1 / 2 ^ 65 := by
    have e : 1 + val l - Real.cosh (val a) = (val l - val a * val a * P) -
        (Real.cosh (val a) - (1 + val a ^ 2 / 2 + val a ^ 4 / 24)) := by rw [hP]; ring
    rw [e]
    have := abs_sub (val l - val a * val a * P)
      (Real.cosh (val a) - (1 + val a ^ 2 / 2 + val a ^ 4 / 24))
    have t : (1 : ℝ) / 2 ^ 68 + 1 / 2 ^ 66 ≤ 1 / 2 ^ 65 := by norm_num
    linarith only [this, dl, trunc, t]
  have lb : |val l| ≤ 1 / 2 ^ 18 := by
    have := abs_le_of_sub el
    have t : (1 : ℝ) / 2 ^ 19 + 1 / 2 ^ 70 ≤ 1 / 2 ^ 18 := by norm_num
    linarith only [this, srb, t]
  have c1 := Real.one_le_cosh (val a)
  have c8 : Real.cosh (val a) ≤ 8 := by
    have e1 := (abs_le.1 err).1
    have e2 := (abs_le.1 lb).2
    have t : (1 : ℝ) / 2 ^ 65 + 1 / 2 ^ 18 ≤ 6 := by norm_num
    linarith only [e1, e2, t]
  have cabs : |Real.cosh (val a)| = Real.cosh (val a) := abs_of_pos (Real.cosh_pos _)
  obtain ⟨f1, w1⟩ := cOne
  obtain ⟨f2, w2⟩ := cTwo
  have key := HZ (E := d64 wNfE60) (two := d64 wNfTwo) (v := Real.cosh (val a))
    (B := 1 / 2 ^ 62) (h := d64 wOneC) (l := l) (ie := 1) f1 gl cE60.1 cE60.2 (by norm_num)
    (by positivity) (by norm_num) (by rw [w1]; norm_num)
    (by rw [w1, abs_one]; exact lb.trans (by norm_num))
    (by
      rw [w1, abs_one, cabs]
      have a := mul_le_mul_of_nonneg_right lb (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52 + 1 / 2 ^ 60)
      have b := mul_le_mul_of_nonneg_left c1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 62)
      have t : (1 : ℝ) / 2 ^ 65 + 1 / 2 ^ 18 * (1 / 2 ^ 52 + 1 / 2 ^ 60) + 1 / 2 ^ 100 +
          1 / 2 ^ 197 ≤ 1 / 2 ^ 62 := by norm_num
      linarith only [err, a, b, t])
    (by rw [cabs]; exact le_trans (by norm_num) c1) (by rw [cabs]; exact c8) f2 w2 (by norm_num)
    (by norm_num)
  rwa [show (1 : ℤ) - 1 = 0 by norm_num, zpow_zero, mul_one] at key

/-- `cosh x` for `x` tiny: `1` moved up. -/
private theorem chTiny_cr {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : ℝ}
    (h0 : x ≠ 0) (h1 : |x| ≤ 1 / 2 ^ 27) :
    IsRound m (Real.cosh x) (ExecFloat.Binary.add (d64 wNfOne) (d64 wNfStep) m) := by
  have f1 : Fin64 (d64 wNfOne) := by decide +kernel
  have v1 : val (d64 wNfOne) = 1 := val_const f1 (by decide +kernel) (by decide) (by decide)
    (by unfold wordAbs wNfOne; norm_num)
  have e : ExecFloat.Binary.add (d64 wNfOne) (d64 wNfStep) m =
      stepM m true (d64 wNfOne) := by
    unfold stepM
    congr 1
  rw [e]
  have c1 : 1 < Real.cosh x := Real.one_lt_cosh.2 h0
  have hc : Real.cosh x - 1 ≤ 1 / 2 ^ 54 := by
    have h := (abs_le.1 (cosh_taylor4 (h1.trans (by norm_num : (1 : ℝ) / 2 ^ 27 ≤ 1)))).2
    have p6 := pow_le_pow_left₀ (abs_nonneg x) h1 6
    have p2 : x ^ 2 ≤ (1 / 2 ^ 27) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) h1 2
    have p4 : x ^ 4 ≤ (1 / 2 ^ 27) ^ 4 := by
      rw [← Even.pow_abs ⟨2, rfl⟩ x]; exact pow_le_pow_left₀ (abs_nonneg x) h1 4
    norm_num at p2 p4 p6 h ⊢
    linarith only [h, p2, p4, p6]
  refine stepM_isRound hm f1 ?_ ?_ ?_ ?_
  · rw [v1, abs_one]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-960 : ℤ) ≤ 0))
      (by norm_num)
  · rw [v1, abs_one]
    exact le_trans (by norm_num : (1 : ℝ) ≤ 2 ^ (0 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  · rw [v1, ite_eq_left rfl, mul_one]; linarith only [c1]
  · rw [v1, abs_one, abs_of_pos (by linarith only [c1])]; exact hc

/-- **`cosh`** on `2^-1020 ≤ |x| < 690` in the directed modes: NaN, or correctly rounded. -/
theorem chNfCR_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (h0 : (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x|) (h1 : |val x| < 690) :
    chNfCRF m x = altNaN64 ∨ IsRound m (Real.cosh (val x)) (chNfCRF m x) := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    simp only [wAbsMask]; exact word64_abs_toNat x
  have haeq : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      ExecFloat.Binary.abs x := (abs_eq_word x).symm
  have fa := abs_fin hx
  have va := val_abs hx
  have ht := Mathri.Expm1.abs_cmp hx (c := 0x3e40000000000000) (by norm_num)
    (show wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 by unfold wordAbs; norm_num)
  have hs := Mathri.Expm1.abs_cmp hx (c := 0x3f50000000000000) (by norm_num)
    (show wordAbs 0x3f50000000000000 = 1 / 2 ^ 10 by unfold wordAbs; norm_num)
  have hc : Real.cosh (val x) = Real.cosh (val (ExecFloat.Binary.abs x)) := by
    rw [va, Real.cosh_abs]
  unfold chNfCRF
  dsimp only
  rw [hw, haeq, show wNfZTiny.toNat = 0x3e40000000000000 from rfl,
    show wNfZCosh.toNat = 0x3f50000000000000 from rfl]
  split_ifs with c1 c2 c3
  · right
    have hx0 : val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (two_zpow_pos _) h0)
    exact chTiny_cr hm hx0 (ht.1 c1).le
  · rw [hc]
    exact chSmall_cr m (nfZEnd_rule m) fa (va ▸ ht.2 c1) (va ▸ (hs.1 c2).le)
  · rw [hc]
    obtain ⟨f22, v22⟩ := t22_spec'
    have a22 := (lt_iff f22 fa).1 c3
    rw [v22] at a22
    have b := big_cr (m := m) (nfZEnd_rule m) fa a22 (va ▸ h1) (s := 1) (by norm_num)
      (h := (acKerNf m (ExecFloat.Binary.abs x)).1)
      (l := (acKerNf m (ExecFloat.Binary.abs x)).2.1) (by rw [ite_eq_left rfl])
      (by rw [ite_eq_left rfl])
      (chaKerNf m fa (by rw [va, abs_abs]; exact h1.trans (by norm_num))).choose_spec.2.1
      (chaKerNf m fa (by rw [va, abs_abs]; exact h1.trans (by norm_num))).choose_spec.2.2.1
      (s' := 1) (by norm_num)
    rw [one_mul, one_mul, ← Real.cosh_eq] at b
    exact b
  · rw [hc]
    obtain ⟨f22, v22⟩ := t22_spec'
    have a22 := (lt_iff f22 fa).not.1 c3
    rw [v22, not_lt] at a22
    exact chMid_cr m (nfZEnd_rule m) fa (va ▸ hs.2 c2) a22

theorem cE52 : Fin64 (d64 wNfE52) ∧ val (d64 wNfE52) = 52 / 2 ^ 65 := by
  have f : Fin64 (d64 wNfE52) := by decide +kernel
  exact ⟨f, val_const f (by decide +kernel) (by decide) (by decide)
    (by unfold wordAbs wNfE52; norm_num)⟩

theorem cE38 : Fin64 (d64 wNfE38) ∧ val (d64 wNfE38) = 38 / 2 ^ 65 := by
  have f : Fin64 (d64 wNfE38) := by decide +kernel
  exact ⟨f, val_const f (by decide +kernel) (by decide) (by decide)
    (by unfold wordAbs wNfE38; norm_num)⟩

/-- The width of the middle path of `sinh` and the bound it takes, by `a`. -/
theorem sinh_width {a : ℝ} (h1 : 1 / 2 ≤ a) {w : Nat} {ax : BitVec 64}
    (hw : w = shaNfW ax) (hh : ax.toNat < wNfZ34.toNat ↔ a < 3 / 4)
    (ht : ax.toNat < wNfZOne.toNat ↔ a < 1) :
    ∃ ε β ρ : ℝ, Fin64 (d64 w) ∧ val (d64 w) = ε ∧ ε ≤ 1 / 2 ^ 54 ∧ 0 ≤ β ∧
      β + 36 / 2 ^ 69 ≤ 998 / 1000 * ε ∧ Real.exp (-(2 * a)) ≤ ρ ∧ ρ ≤ 883 / 1000 ∧
      22 * (1 + ρ * (1002 / 1000)) ≤ β * 2 ^ 65 * (999 / 1000) * (1 - ρ) := by
  subst hw
  unfold shaNfW
  by_cases c1 : a < 3 / 4
  · rw [ite_eq_left (hh.2 c1)]
    refine ⟨_, 48 / 2 ^ 65, 368 / 1000, cE52.1, cE52.2, by norm_num, by positivity, by norm_num,
      ?_, by norm_num, by norm_num⟩
    exact (Real.exp_le_exp.2 (by linarith only [h1])).trans exp_one
  rw [ite_eq_right (mt hh.1 c1)]
  rw [not_lt] at c1
  by_cases c2 : a < 1
  · rw [ite_eq_left (ht.2 c2)]
    refine ⟨_, 35 / 2 ^ 65, 224 / 1000, cE38.1, cE38.2, by norm_num, by positivity, by norm_num,
      ?_, by norm_num, by norm_num⟩
    refine (Real.exp_le_exp.2 (show -(2 * a) ≤ -1 + -(1 / 2) by linarith only [c1])).trans ?_
    have half : Real.exp (-(1 / 2)) ≤ 607 / 1000 := by
      have p : (1648 / 1000 : ℝ) ≤ Real.exp (1 / 2) := by
        refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 6)
        norm_num [Finset.sum_range_succ, Nat.factorial]
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      exact le_trans (by norm_num) p
    rw [Real.exp_add]
    exact (mul_le_mul exp_one half (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  rw [ite_eq_right (mt ht.1 c2)]
  rw [not_lt] at c2
  refine ⟨_, 29 / 2 ^ 65, 1355 / 10000, cE60.1, by rw [cE60.2], by norm_num,
    by positivity, by norm_num, ?_, by norm_num, by norm_num⟩
  refine (Real.exp_le_exp.2 (show -(2 * a) ≤ -1 + -1 by linarith only [c2])).trans ?_
  rw [Real.exp_add]
  exact (mul_le_mul exp_one exp_one (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

/-- The middle path of `sinh`, with the sign `σ` of `x`. -/
theorem shMid_cr {α : Type} {Z : Binary64 → Binary64 → Binary64 → Binary64 → α}
    {R : α → ℝ → Prop} (m : Mode) (HZ : EndRule Z R)
    {a : Binary64} (ha : Fin64 a) (h1 : 1 / 16 ≤ val a)
    (h2 : val a ≤ 22) {σ : ℝ} (hσ : |σ| = 1) {ux : BitVec 64}
    (hsg : ∀ y : Binary64, Fin64 y → Fin64 (nfSgn ux y) ∧ val (nfSgn ux y) = σ * val y)
    {w : Nat} (hw : ∃ ε β ρ : ℝ, Fin64 (d64 w) ∧ val (d64 w) = ε ∧ ε ≤ 1 / 2 ^ 54 ∧ 0 ≤ β ∧
      β + 36 / 2 ^ 69 ≤ 998 / 1000 * ε ∧ Real.exp (-(2 * val a)) ≤ ρ ∧ ρ ≤ 883 / 1000 ∧
      22 * (1 + ρ * (1002 / 1000)) ≤ β * 2 ^ 65 * (999 / 1000) * (1 - ρ)) :
    R (Z (d64 w) (nfSgn ux (shaNfMidHL m (acKerNf m a) (acKerNf m (-a))).1)
        (nfSgn ux (shaNfMidHL m (acKerNf m a) (acKerNf m (-a))).2) (powW (armK (acKerNf m a).2.2)))
      (σ * Real.sinh (val a)) := by
  obtain ⟨ε, β, ρ, fE, hE, he1, hβ0, hβ, hr, hρ, num⟩ := hw
  obtain ⟨ie, A, B, th, fl, sb, th2, fl2, sb2, k1, k2, fth, ffl, fth2, ffl2, t1, t2, u1, u2,
    hfl, hfl2, hA, hB, fD, hD0, hNth, fN, vN, hBD, i0, i1, ft, vt, Ar1, Ar2, hAd⟩ :=
    mid_setup m ha (le_trans (by norm_num) h1) h2
  rw [k1, k2]
  unfold shaNfMidHL
  dsimp only
  set D := chaD sb sb2 with hDd
  set N := ExecFloat.Binary.mul th2 D m with hNd
  have u2u : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 199 := by unfold η; norm_num
  have hNle : val N ≤ val th := vN ▸ hNth
  have hN0 : 0 ≤ val N := by rw [vN]; exact mul_nonneg (by linarith only [u1]) hD0.le
  have big : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans (show (100 : ℝ) ≤ 2 ^ (7 : ℤ) by norm_num) ?_
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have s0 : |val th - val N| ≤ 2 := by
    rw [abs_of_nonneg (by linarith only [hNle])]; linarith only [t2, hN0]
  obtain ⟨fh, eh⟩ := subM_err m fth fN (s0.trans ((by norm_num : (2 : ℝ) ≤ 100).trans big))
  obtain ⟨-, vh⟩ := subM_spec m fth fN (s0.trans ((by norm_num : (2 : ℝ) ≤ 100).trans big))
  set h := ExecFloat.Binary.sub th N m with hhd
  set dt := ExecFloat.Binary.sub th h m with hdd
  set e := ExecFloat.Binary.sub dt N m with hed
  have fnN := neg_fin fN
  have vnN : val (-N) = -val N := val_neg fN
  have vh' : val h = Model.roundAt fmt (val th + val (-N)) m := by
    rw [vnN, ← sub_eq_add_neg]; exact vh
  have eh' : |val h - (val th + val (-N))| ≤ 2 * u * |val th + val (-N)| + 2 * η := by
    rw [vnN, ← sub_eq_add_neg]; exact eh
  have hd : Fin64 (-dt) → val (-dt) = val h - val th →
      Fin64 e ∧ |val e - (val (-N) - val (-dt))| ≤ 2 * u * |val (-N) - val (-dt)| + 2 * η := by
    intro fd vd
    have hb1 : |val th - val h| ≤ 100 := by
      have b := abs_le.1 (show |val h - (val th - val N)| ≤ 1 by
        rw [u2u] at eh
        have c := mul_le_mul_of_nonneg_left s0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
        have t : (1 : ℝ) / 2 ^ 52 * 2 + 1 / 2 ^ 199 ≤ 1 := by norm_num
        linarith only [eh, c, hη, t])
      rw [abs_le]; constructor <;> linarith only [b.1, b.2, hNle, hN0, t2]
    have fdt : Fin64 dt := (subM_err m fth fh (hb1.trans big)).1
    have vdt : val dt = val th - val h := by
      have := val_neg fdt; linarith only [this, vd]
    have s5 : |val dt - val N| ≤ 100 := by
      have a := abs_le.1 (show |val h - (val th - val N)| ≤ 1 by
        rw [u2u] at eh
        have b := mul_le_mul_of_nonneg_left s0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
        have t : (1 : ℝ) / 2 ^ 52 * 2 + 1 / 2 ^ 199 ≤ 1 := by norm_num
        linarith only [eh, b, hη, t])
      rw [vdt, abs_le]; constructor <;> linarith only [a.1, a.2, hNle, hN0, t2]
    obtain ⟨fe, ee⟩ := subM_err m fdt fN (s5.trans big)
    refine ⟨fe, ?_⟩
    have ev : val (-N) - val (-dt) = val dt - val N := by
      rw [vnN, val_neg fdt]; ring
    rw [ev]; exact ee
  have hdx : Fin64 (-dt) ∧ val (-dt) = val h - val th ∨
      ¬ OnGrid (val h - val th) ∨ 3 < |val h - val th| := by
    by_cases hg : OnGrid (val h - val th)
    swap
    · exact .inr (.inl hg)
    by_cases hb : 3 < |val h - val th|
    · exact .inr (.inr hb)
    have hg' : OnGrid (val th - val h) := by simpa only [neg_sub] using onGrid_neg hg
    obtain ⟨f, v⟩ := subM_exact m fth fh (show |val th - val h| ≤ 2 ^ (1023 : ℤ) by
      rw [abs_sub_comm]; exact (not_lt.1 hb).trans ((by norm_num : (3 : ℝ) ≤ 100).trans big)) hg'
    exact .inl ⟨neg_fin f, by rw [val_neg f, v]; ring⟩
  have bfl2 : |val (-fl2)| ≤ 1 := by
    rw [val_neg ffl2, abs_neg]
    exact hfl2.trans (by rw [div_le_iff₀ (by positivity)]; exact u2.trans (by norm_num))
  have hD2 : val D ≤ 2 := by
    have := mul_le_mul_of_nonneg_right u1 hD0.le; linarith only [this, hNth, t2]
  have bD : |val D| ≤ 2 := by rw [abs_of_pos hD0]; exact hD2
  obtain ⟨fq, eq0, bq⟩ := rm_mul m (neg_fin ffl2) fD bfl2 bD (by norm_num)
  have eq' : |val (ExecFloat.Binary.mul (-fl2) D m) - (-1) * val fl2 * val D| ≤
      1 / 2 ^ 52 * |(-1) * val fl2 * val D| + 1 / 2 ^ 199 := by
    rw [u2u, val_neg ffl2] at eq0; rw [neg_one_mul]; linarith only [eq0, hη]
  have hAr := near_ker t1 hfl hA
  have hBr := near_ker u1 hfl2 hB
  set r := Real.exp (-(2 * val a)) with hrd
  have r0 : 0 < r := Real.exp_pos _
  have hv : A + (-1) * (B * val D) = A * (1 - r) := by rw [hBD]; ring
  have A0 : 0 < A := by linarith only [Ar1]
  have r1 : r ≤ 883 / 1000 := hr.trans hρ
  have vpos : 0 ≤ A * (1 - r) := mul_nonneg A0.le (by linarith only [r1])
  have habs : |A + (-1) * (B * val D)| = A * (1 - r) := by rw [hv]; exact abs_of_nonneg vpos
  have vlow : val th * (1 - ρ) * (999 / 1000) ≤ A * (1 - r) := by
    have a : val th * (999 / 1000) ≤ A := le_trans (mul_le_mul_of_nonneg_left
      (by norm_num) (by linarith only [t1])) hAr.1
    have := mul_le_mul a (show 1 - ρ ≤ 1 - r by linarith only [hr])
      (by linarith only [hρ]) A0.le
    linarith only [this]
  have ρ0 : 0 ≤ ρ := r0.le.trans hr
  have hNρ : val N ≤ val th * ρ * (1002 / 1000) := by
    have a : val th2 * (1 - 1 / 2 ^ 11) * val D ≤ B * val D :=
      mul_le_mul_of_nonneg_right hBr.1 hD0.le
    have b : B * val D ≤ val th * (1 + 1 / 2 ^ 11) * ρ := by
      rw [hBD]; exact mul_le_mul hAr.2 hr r0.le
        (mul_nonneg (by linarith only [t1]) (by norm_num))
    have c : val N * (1 - 1 / 2 ^ 11) ≤ val th * ρ * (1 + 1 / 2 ^ 11) := by
      rw [vN]; linarith only [a, b]
    have d : 0 ≤ val th * ρ := mul_nonneg (by linarith only [t1]) ρ0
    linarith only [c, d, hN0]
  have key := mid_cr m HZ (th := th) (fl := fl) (th2 := th2) (fl2 := fl2) (D := D) (N := N) (N' := -N)
    (h := h) (d := -dt) (e := e) (q := ExecFloat.Binary.mul (-fl2) D m) (E := d64 w)
    (two := powW (armK sb)) (h' := nfSgn ux h)
    (l' := nfSgn ux (ExecFloat.Binary.add (ExecFloat.Binary.add
      (ExecFloat.Binary.mul (-fl2) D m) fl m) e m))
    (A := A) (B := B) (s := -1) (σ := σ) (ε := ε) (β := β) (ie := ie)
    (by norm_num) hσ fth ffl t1 t2 u1 hfl hfl2 hA hB hD0 hNth vN fnN (by rw [vnN, neg_one_mul])
    fh vh' eh' hd hdx fq eq' (bq.trans (by norm_num)) rfl rfl fE hE he1 hβ0 hβ
    (by
      rw [habs]
      have a : 22 * (val th + val N) ≤ 22 * (1 + ρ * (1002 / 1000)) * val th := by
        linarith only [hNρ]
      have b := mul_le_mul_of_nonneg_right num (show 0 ≤ val th by linarith only [t1])
      have c := mul_le_mul_of_nonneg_left vlow (show (0 : ℝ) ≤ β * 2 ^ 65 by positivity)
      rw [div_le_iff₀ (by positivity)]
      linarith only [a, b, c])
    (by
      rw [habs]
      have a := mul_le_mul Ar1 (show 1 / 10 ≤ 1 - r by linarith only [r1]) (by norm_num) A0.le
      exact le_trans (by norm_num) a)
    (by
      rw [habs]
      have := mul_le_mul Ar2 (show 1 - r ≤ 1 by linarith only [r0]) (by linarith only [r1])
        (by norm_num : (0 : ℝ) ≤ 3)
      exact this.trans (by norm_num))
    (by
      have a := abs_le.1 eh
      rw [u2u, abs_of_nonneg (show 0 ≤ val th - val N by linarith only [hNle])] at a
      have b : val N ≤ val th * (885 / 1000) := by
        refine hNρ.trans ?_
        have := mul_le_mul_of_nonneg_left hρ (show 0 ≤ val th by linarith only [t1])
        linarith only [this, t1]
      have t : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 100 := by norm_num
      have t' : (1 : ℝ) / 2 ^ 100 ≤ 1 / 1000 := by norm_num
      linarith only [a.1, b, t1, t2, hN0, hη, t, t'])
    (hsg h fh) (fun f => hsg _ f) ft vt i0 i1
  have ev : σ * (A + (-1) * (B * val D)) * 2 ^ (ie - 1) = σ * Real.sinh (val a) := by
    rw [hv, mul_assoc, hrd, hAd, Real.sinh_eq, zpow_sub₀ (by norm_num), zpow_one, zpow_neg]
    have : (2 : ℝ) ^ ie ≠ 0 := (two_zpow_pos ie).ne'
    have e2 : Real.exp (val a) * Real.exp (-(2 * val a)) = Real.exp (-val a) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← e2]
    field_simp
  rw [ev] at key
  exact key

/-- The polynomial path of `sinh`, with the sign `σ` of `x`. -/
theorem shPoly_cr {α : Type} {Z : Binary64 → Binary64 → Binary64 → Binary64 → α}
    {R : α → ℝ → Prop} (m : Mode) (HZ : EndRule Z R)
    {a : Binary64} (ha : Fin64 a) (h1 : 1 / 2 ^ 26 ≤ val a) (h2 : val a ≤ 1 / 2) {σ : ℝ}
    (hσ : |σ| = 1) {ux : BitVec 64}
    (hsg : ∀ y : Binary64, Fin64 y → Fin64 (nfSgn ux y) ∧ val (nfSgn ux y) = σ * val y)
    {w : Nat} (hw : (w = wNfE60 ∧ val a ≤ 3 / 8) ∨ w = wNfE59) :
    R (Z (d64 w) (nfSgn ux (shaPoly m a).1) (nfSgn ux (shaPoly m a).2) (d64 wNfTwo))
      (σ * Real.sinh (val a)) := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by positivity) h1
  obtain ⟨gh, gl, err, lb, hlo, hhi⟩ := shaPoly_spec m ha h1 h2
  set h := (shaPoly m a).1
  set l := (shaPoly m a).2
  -- the width and the bound it takes
  obtain ⟨ε, B, fE, hE, he1, hB0, hB, hA⟩ : ∃ ε B : ℝ, Fin64 (d64 w) ∧ val (d64 w) = ε ∧
      ε ≤ 1 / 2 ^ 54 ∧ 0 ≤ B ∧ B + 36 / 2 ^ 69 ≤ 998 / 1000 * ε ∧
      1 / 2 ^ 52 * (9 * (val a ^ 2) ^ 2 / 120 + val a ^ 2 / 300) + 3 / 2 ^ 65 +
        1 / 1000 * (1 / 2 ^ 52 + 1 / 2 ^ 60) + 1 / 2 ^ 90 ≤ B := by
    have bnd {T : ℝ} (hT : val a ^ 2 ≤ T) :
        1 / 2 ^ 52 * (9 * (val a ^ 2) ^ 2 / 120 + val a ^ 2 / 300) ≤
          1 / 2 ^ 52 * (9 * T ^ 2 / 120 + T / 300) := by
      have p := pow_le_pow_left₀ (sq_nonneg (val a)) hT 2
      exact mul_le_mul_of_nonneg_left (by linarith only [p, hT]) (by positivity)
    rcases hw with ⟨rfl, h3⟩ | rfl
    · have b := bnd (T := 9 / 64) ((pow_le_pow_left₀ ha0.le h3 2).trans (by norm_num))
      have t : (1 : ℝ) / 2 ^ 52 * (9 * (9 / 64) ^ 2 / 120 + (9 / 64) / 300) + 3 / 2 ^ 65 +
          1 / 1000 * (1 / 2 ^ 52 + 1 / 2 ^ 60) + 1 / 2 ^ 90 ≤ 28 / 2 ^ 65 := by norm_num
      refine ⟨_, 28 / 2 ^ 65, cE60.1, cE60.2, by norm_num, by positivity, by norm_num, ?_⟩
      linarith only [b, t]
    · have b := bnd (T := 1 / 4) ((pow_le_pow_left₀ ha0.le h2 2).trans (by norm_num))
      have t : (1 : ℝ) / 2 ^ 52 * (9 * (1 / 4) ^ 2 / 120 + (1 / 4) / 300) + 3 / 2 ^ 65 +
          1 / 1000 * (1 / 2 ^ 52 + 1 / 2 ^ 60) + 1 / 2 ^ 90 ≤ 59 / 2 ^ 65 := by norm_num
      refine ⟨_, 59 / 2 ^ 65, cE59.1, cE59.2, by norm_num, by positivity, by norm_num, ?_⟩
      linarith only [b, t]
  obtain ⟨fh', vh'⟩ := hsg h gh
  obtain ⟨fl', vl'⟩ := hsg l gl
  have hs0 : val a ≤ Real.sinh (val a) := Real.self_le_sinh_iff.2 ha0.le
  have s0 : 0 < Real.sinh (val a) := lt_of_lt_of_le ha0 hs0
  have h0' : 0 ≤ val h := le_trans (by linarith only [ha0]) hlo
  have sa1 : val a * (1 / 2 ^ 52 * (9 * (val a ^ 2) ^ 2 / 120 + val a ^ 2 / 300) + 3 / 2 ^ 65) ≤
      1 := by
    have b : val a ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ ha0.le h2 2).trans (by norm_num)
    have p := pow_le_pow_left₀ (sq_nonneg (val a)) b 2
    have k : 1 / 2 ^ 52 * (9 * (val a ^ 2) ^ 2 / 120 + val a ^ 2 / 300) + 3 / 2 ^ 65 ≤ 1 := by
      have c := mul_le_mul_of_nonneg_left (show 9 * (val a ^ 2) ^ 2 / 120 + val a ^ 2 / 300 ≤
          9 * (1 / 4) ^ 2 / 120 + (1 / 4) / 300 by linarith only [p, b])
        (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      exact (add_le_add c le_rfl).trans (by norm_num)
    exact (mul_le_mul (h2.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)) k (by positivity)
      zero_le_one).trans (le_of_eq (one_mul 1))
  have s8 : Real.sinh (val a) ≤ 8 := by
    have e := (abs_le.1 (err.trans sa1)).1
    have l1 := (abs_le.1 lb).2
    linarith only [e, l1, hhi, h2]
  obtain ⟨f2, w2⟩ := cTwo
  have habs : |σ * Real.sinh (val a)| = Real.sinh (val a) := by
    rw [abs_mul, hσ, one_mul, abs_of_pos s0]
  have key := HZ (E := d64 w) (two := d64 wNfTwo) (v := σ * Real.sinh (val a))
    (B := B) (h := nfSgn ux h) (l := nfSgn ux l) (ie := 1) fh' fl' fE hE he1 hB0 hB
    (by
      rw [vh', abs_mul, hσ, one_mul, abs_of_nonneg h0']
      linarith only [hhi, h2])
    (by
      rw [vh', vl', abs_mul, abs_mul, hσ, one_mul, one_mul, abs_of_nonneg h0']
      linarith only [lb, hlo, ha0])
    (by
      rw [habs, vh', vl', ← mul_add, ← mul_sub, abs_mul, abs_mul, abs_mul, hσ, one_mul, one_mul,
        one_mul, abs_of_nonneg h0']
      have b := mul_le_mul_of_nonneg_right lb (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52 + 1 / 2 ^ 60)
      have c := mul_le_mul_of_nonneg_left hs0 hB0
      have d := mul_le_mul_of_nonneg_right hA ha0.le
      have t : (1 : ℝ) / 2 ^ 197 ≤ val a * (1 / 2 ^ 92) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by positivity))
        norm_num
      have u : val h / 2 ^ 100 ≤ val a * (1 / 2 ^ 92) := by
        have := div_le_div_of_nonneg_right hhi (by positivity : (0 : ℝ) ≤ 2 ^ 100)
        refine this.trans ?_
        have e : 2 * val a / 2 ^ 100 = val a * (2 / 2 ^ 100) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (by norm_num) ha0.le
      have v : val a * (1 / 2 ^ 92) + val a * (1 / 2 ^ 92) ≤ val a * (1 / 2 ^ 90) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by norm_num) ha0.le
      linarith only [err, b, c, d, t, u, v])
    (by
      rw [habs]; exact le_trans (by norm_num) (h1.trans hs0))
    (by rw [habs]; exact s8) f2 w2 (by norm_num) (by norm_num)
  rwa [show (1 : ℤ) - 1 = 0 by norm_num, zpow_zero, mul_one] at key

/-- `sinh x` for `x` tiny: `x` moved away from zero. -/
private theorem shTiny_cr {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (h0 : (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x|) (h1 : |val x| ≤ 1 / 2 ^ 26) :
    IsRound m (Real.sinh (val x)) (subStepM m true x) := by
  have hx0 : val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (two_zpow_pos _) h0)
  have ha : 0 < |val x| := abs_pos.2 hx0
  have hd : |val x| < Real.sinh |val x| := Real.self_lt_sinh_iff.2 ha
  have hu : Real.sinh |val x| - |val x| ≤ |val x| / 2 ^ 54 := by
    have h := (abs_le.1 (Mathri.Real.sinh_taylor9 ha.le (h1.trans (by norm_num)))).2
    have p (n : ℕ) (hn : 2 ≤ n) : |val x| ^ (n + 1) ≤ |val x| * (1 / 2 ^ 26) ^ 2 * (1 / 2) ^
        (n - 2) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show 2 + k + 1 = 1 + 2 + k by ring, pow_add, pow_add, pow_one,
        show 2 + k - 2 = k by omega]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le h1 2) ha.le)
        (pow_le_pow_left₀ ha.le (h1.trans (by norm_num)) k) (by positivity) (by positivity)
    have p3 := p 2 (by norm_num)
    have p5 := p 4 (by norm_num)
    have p7 := p 6 (by norm_num)
    have p9 := p 8 (by norm_num)
    have p11 := p 10 (by norm_num)
    norm_num at p3 p5 p7 p9 p11 h
    norm_num
    linarith only [h, p3, p5, p7, p9, p11, ha]
  have hsg : Real.sinh (val x) - val x = (Real.sinh |val x| - |val x|) *
      (if 0 < val x then 1 else -1) := by
    by_cases c : 0 < val x
    · rw [ite_eq_left c, abs_of_pos c, mul_one]
    · have c' : val x < 0 := lt_of_le_of_ne (not_lt.1 c) hx0
      rw [ite_eq_right c, abs_of_neg c', Real.sinh_neg]; ring
  refine subStepM_isRound hm hx h0 ?_ ?_ ?_
  · exact h1.trans (le_trans (by norm_num : (1 : ℝ) / 2 ^ 26 ≤ 2 ^ (0 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  · rw [ite_eq_left rfl, hsg, mul_assoc]
    refine mul_pos (by linarith only [hd]) ?_
    by_cases c : 0 < val x
    · rw [ite_eq_left c, one_mul]; exact c
    · rw [ite_eq_right c, neg_one_mul]
      exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 c) hx0)
  · rw [hsg, abs_mul, abs_of_pos (by linarith only [hd])]
    have : |if 0 < val x then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
    rw [this, mul_one]; exact hu

/-- **`sinh`** on `2^-1020 ≤ |x| < 690` in the directed modes: NaN, or correctly rounded. -/
theorem shaNfCR_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (h0 : (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x|) (h1 : |val x| < 690) :
    shaNfCRF m x = altNaN64 ∨ IsRound m (Real.sinh (val x)) (shaNfCRF m x) := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    simp only [wAbsMask]; exact word64_abs_toNat x
  have haeq : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      ExecFloat.Binary.abs x := (abs_eq_word x).symm
  have fa := abs_fin hx
  have va := val_abs hx
  have ht := Mathri.Expm1.abs_cmp hx (c := 0x3e50000000000001) (by norm_num)
    (show wordAbs 0x3e50000000000001 = 1 / 2 ^ 26 * (1 + 1 / 2 ^ 52) by unfold wordAbs; norm_num)
  have h38 := Mathri.Expm1.abs_cmp hx (c := 0x3fd8000000000000) (by norm_num)
    (show wordAbs 0x3fd8000000000000 = 3 / 8 by unfold wordAbs; norm_num)
  have hh := Mathri.Expm1.abs_cmp hx (c := 0x3fe0000000000000) (by norm_num)
    (show wordAbs 0x3fe0000000000000 = 1 / 2 by unfold wordAbs; norm_num)
  have h34 := Mathri.Expm1.abs_cmp hx (c := 0x3fe8000000000000) (by norm_num)
    (show wordAbs 0x3fe8000000000000 = 3 / 4 by unfold wordAbs; norm_num)
  have h11 := Mathri.Expm1.abs_cmp hx (c := 0x3ff0000000000000) (by norm_num)
    (show wordAbs 0x3ff0000000000000 = 1 by unfold wordAbs; norm_num)
  -- the sign
  obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := word64_toNat x
  obtain ⟨σ, hσ, hsg, hv⟩ : ∃ σ : ℝ, |σ| = 1 ∧
      (∀ y : Binary64, Fin64 y →
        Fin64 (nfSgn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) y) ∧
        val (nfSgn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) y) = σ * val y) ∧
      Real.sinh (val x) = σ * Real.sinh (val (ExecFloat.Binary.abs x)) := by
    unfold nfSgn
    rw [hux, show wSignB.toNat = 2 ^ 63 from rfl, va]
    by_cases c : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · refine ⟨1, by norm_num, fun y fy => ?_, ?_⟩
      · rw [ite_eq_left c, one_mul]; exact ⟨fy, rfl⟩
      · rw [abs_of_nonneg (s0 c), one_mul]
    · refine ⟨-1, by norm_num, fun y fy => ?_, ?_⟩
      · rw [ite_eq_right c, neg_one_mul]; exact ⟨neg_fin fy, val_neg fy⟩
      · rw [abs_of_nonpos (s1 (not_lt.1 c)), Real.sinh_neg]; ring
  unfold shaNfCRF
  dsimp only
  rw [hw, haeq, show wNfT26.toNat = 0x3e50000000000001 from rfl,
    show wNfZHalf.toNat = 0x3fe0000000000000 from rfl]
  split_ifs with c1 c2 c3
  · right
    have h26 : |val x| ≤ 1 / 2 ^ 26 := by
      have c := word_cmp hx (c := 0x3e50000000000000) (by norm_num)
      rw [wordAbs_t26'] at c
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ c1) with d | d
      · exact (c.1 d).le
      · exact (c.2.1 d).le
    exact shTiny_cr hm hx h0 h26
  · rw [hv]
    have g : 1 / 2 ^ 26 ≤ |val x| := le_trans (by norm_num) (ht.2 c1)
    refine shPoly_cr m (nfZEnd_rule m) fa (va ▸ g) (va ▸ (hh.1 c2).le) hσ hsg ?_
    unfold shaPolyW
    rw [hw, show wNfZ38.toNat = 0x3fd8000000000000 from rfl]
    split_ifs with c3
    · exact .inl ⟨rfl, va ▸ (h38.1 c3).le⟩
    · exact .inr rfl
  · rw [hv]
    obtain ⟨f22, v22⟩ := t22_spec'
    have a22 := (lt_iff f22 fa).1 c3
    rw [v22] at a22
    have k := chaKerNf m fa (by rw [va, abs_abs]; exact h1.trans (by norm_num))
    obtain ⟨f1, v1⟩ := hsg _ k.choose_spec.2.1
    obtain ⟨f2, v2⟩ := hsg _ k.choose_spec.2.2.1
    have pick (y : Binary64) (fy : Fin64 y) :
        val (nfSgn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) y) =
          if σ = 1 then val y else -val y := by
      rw [(hsg y fy).2]
      rcases (abs_eq zero_le_one).1 hσ with e | e
      · rw [ite_eq_left e, e, one_mul]
      · rw [ite_eq_right (by rw [e]; norm_num), e, neg_one_mul]
    have b := big_cr (m := m) (nfZEnd_rule m) fa a22 (va ▸ h1) (s := σ) hσ (pick _ k.choose_spec.2.1)
      (pick _ k.choose_spec.2.2.1) f1 f2 (s' := -1) (by norm_num)
    rw [neg_one_mul, ← sub_eq_add_neg, ← Real.sinh_eq] at b
    exact b
  · rw [hv]
    obtain ⟨f22, v22⟩ := t22_spec'
    have a22 := (lt_iff f22 fa).not.1 c3
    rw [v22, not_lt] at a22
    have g : 1 / 2 ≤ |val x| := hh.2 c2
    refine shMid_cr m (nfZEnd_rule m) fa (va ▸ le_trans (by norm_num) g) a22 hσ hsg (sinh_width (va ▸ g)
      (ax := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask) rfl ?_ ?_)
    · rw [hw, va, show wNfZ34.toNat = 0x3fe8000000000000 from rfl]
      exact ⟨h34.1, fun h => not_le.1 fun c => not_le.2 h (h34.2 (not_lt.2 c))⟩
    · rw [hw, va, show wNfZOne.toNat = 0x3ff0000000000000 from rfl]
      exact ⟨h11.1, fun h => not_le.1 fun c => not_le.2 h (h11.2 (not_lt.2 c))⟩

end Mathri.Sinh
