/-
The binary32 `expm1f` on the kernel in binary64 arithmetic of `Mathri.Expm1.F32.Wide`, in
round-to-nearest:

    X = x in binary64;  s = fma(X, INV, SH);  r = fma(-(s - SH), L2H, X)    `Mathri.Expm1.red9`
    y = fma(t·r, fma(r, fma(r, 1/6, 1/2), 1), t - 1)                        `Mathri.Expm1.wideF`

`wideE_ok`: within `2^-36·|e^x - 1|` for `2^-50 ≤ |x| < 88`; `wideEP0_spec`: rounded once it is
faithful, in front of a program that is; `wideEIn_spec`: the ends by the neighbour test, in front of
an interval program, in every rounding mode. No axiom.
-/
module

public import Mathri.Exp.F64.CR.QuickFn
public import Mathri.Expm1.F32.Wide
public import Mathri.Expm1.Spec
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.Expm1.F64.M1End
import Mathri.Expm1.F64.P9.Ker
import Mathri.Expm1.F64.P9.Poly
import Mathri.F32.Class
import Mathri.F32.Special
import Mathri.F32.Word
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.Real.Exp
import Mathri.Real.Exp2


@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.FastM Mathri.Expm1 FloatLib.Floats
open Mathri.Exp
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `RN(1/6)`. -/
def wWideE3 : Nat := 0x3fc5555555555555

/-- The kernel. -/
def wideE (T : List (BitVec 64)) (x : Binary32) : Binary64 :=
  let X := extF x
  let s := ExecFloat.Binary.fma X (d64 wQInv) (d64 wSH52)
  wideF T wOne64 wQC2 wWideE3 s (ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2H) X)

/-- The kernel as a program, on `[ux, x]`. -/
def wideEIR (T : List (BitVec 64)) : Exp [.u32, .f32] .f64 :=
  -- X: [X, ux, x]
  .let_ (.ext (v# 1))
  -- s: [s, X, ux, x]
  (.let_ (.fma64 (v# 0) (.f64 wQInv) (.f64 wSH52))
  -- r: [r, s, X, ux, x]
  (.let_ (.fma64 (.neg64 (.sub64 (v# 0) (.f64 wSH52))) (.f64 wQL2H) (v# 1))
  -- v: [v, r, s, X, ux, x]
  (.let_ (.bits64 (v# 1)) (wideIR T wOne64 wQC2 wWideE3))))

/-- The end of the kernel, with FMA and without, for a reduced argument `r` and a polynomial `b`. -/
theorem wideE_fin {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) (hl : tailOK T = true)
    {X r b s : Binary64} {n : ℤ} (hxl : 1 / 2 ^ 50 ≤ |val X|) (hxa : |val X| < 88)
    (hnZ : |n| ≤ 458002) (fr : Fin64 r) (hz : |val X - n * (Real.log 2 / 512)| ≤ 67691 / 10 ^ 8)
    (hr : |val r| ≤ 678 / 10 ^ 6) (h0 : n = 0 → val r = val X)
    (h1 : n ≠ 0 → 6768 / 10 ^ 7 ≤ |val X| ∧
      |val r - (val X - n * (Real.log 2 / 512))| ≤ 182 / 100 / 2 ^ 53 * (|val X| + 7 / 10 ^ 4))
    (hmod : (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + n) (fb : Fin64 b)
    (eb : |val b - (1 + 1 / 2 * val r + 6004799503160661 / 36028797018963968 * val r ^ 2)| ≤ 1 / 2 ^ 50)
    (ab : |val b| ≤ 25 / 10) :
    let t := quickTF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))
    (Fin64 (ExecFloat.Binary.fma (t * r) b (t - d64 wOne64)) ∧
      |val (ExecFloat.Binary.fma (t * r) b (t - d64 wOne64)) - (Real.exp (val X) - 1)| ≤ 1 / 2 ^ 36 * |Real.exp (val X) - 1|) ∧
    Fin64 ((t - d64 wOne64) + t * r * b) ∧
      |val ((t - d64 wOne64) + t * r * b) - (Real.exp (val X) - 1)| ≤ 1 / 2 ^ 36 * |Real.exp (val X) - 1| := by
  obtain ⟨n1, n2⟩ := abs_le.1 hnZ
  obtain ⟨k, j, hj, hnk, ft, -, vt, -⟩ := quickT_entry hT _ n (by omega) (by omega) hmod
  have hk : k ≤ 200 := by
    -- `n ≤ (88 + 1)·739`
    have hL := Real.log_two_gt_d9
    have h2 : (n : ℝ) * (Real.log 2 / 512) ≤ 89 := by
      have a := (abs_le.1 hz).1
      have b := (abs_lt.1 hxa).2
      linarith only [a, b]
    by_contra hc
    have h3 : (102400 : ℝ) ≤ n := by exact_mod_cast (by omega : (102400 : ℤ) ≤ n)
    have h4 := mul_le_mul h3 (by linarith only [hL] : 69 / 100 / 512 ≤ Real.log 2 / 512) (by norm_num)
      (by linarith only [h3])
    norm_num at h4; linarith only [h2, h4]
  have hP := rel_poly (r := val r) (T := 1) (R := 678 / 10 ^ 6) (c1 := 1) (c2 := 1 / 2)
    (c3 := 6004799503160661 / 36028797018963968) (c4 := 0) (d1 := 0) (d2 := 0) (d3 := 1 / 10 ^ 16)
    (d4 := 1 / 24) (A := 132 / 10 ^ 13) hr (by norm_num) (by rw [mul_one]; exact hr.trans (by norm_num))
    (by norm_num) (by norm_num) (by norm_num [abs_le]) (by norm_num [abs_of_pos]) (by norm_num)
  rw [zero_mul, add_zero, mul_one] at hP
  refine wide_fin (κ := 182 / 100 / 2 ^ 53) (L := 1) (ρ := val r) hT hl hj hk ft fr fb vt
    (quickExp rfl hnk) hz ?_ (le_trans (by norm_num) hxl) (by norm_num)
    (by linarith only [hxa]) (by norm_num) (by rw [mul_one]) (hr.trans (by norm_num))
    (hP.trans (by linarith only [abs_nonneg (val r)])) eb ab
  by_cases hn0 : n = 0
  · exact .inl ⟨by rw [hn0]; simp, by rw [h0 hn0, hn0]; simp⟩
  · exact .inr (h1 hn0)

/-- **The kernel** is within `2^-36·|e^x - 1|` of `e^x - 1`. -/
theorem wideE_ok {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) (hl : tailOK T = true)
    {x : Binary32} (hx : F32.Fin32 x) (hxl : 1 / 2 ^ 50 ≤ |F32.val x|) (hxa : |F32.val x| < 88) :
    Fin64 (wideE T x) ∧ |val (wideE T x) - (Real.exp (F32.val x) - 1)| ≤ 1 / 2 ^ 36 * |Real.exp (F32.val x) - 1| := by
  obtain ⟨fX, vX⟩ := ext_spec hx
  rw [← vX] at hxl hxa ⊢
  obtain ⟨n, hn, fr, hz, hr, h0, h1, hmod⟩ := red9 fX (hxa.le.trans (by norm_num))
  have hnZ : |n| ≤ 458002 := by
    have : |(n : ℝ)| ≤ 458002 := hn.trans (by norm_num)
    rw [← Int.cast_abs] at this; exact_mod_cast this
  have w1 := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  have w2 := of_decodes (w := wQC2) (q := 1 / 2) (by decide +kernel)
  have w3 := of_decodes (w := wWideE3) (q := 6004799503160661 / 36028797018963968) (by decide +kernel)
  push_cast at w1 w2 w3
  obtain ⟨fb, eb, ab⟩ := wide_poly fr (hr.trans (by norm_num)) w1 w2 w3 (by norm_num [abs_of_pos])
    (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
  refine (wideE_fin hT hl hxl hxa hnZ fr hz hr h0 (fun h => ?_) hmod fb eb ab).1
  obtain ⟨g1, g2⟩ := h1 h
  exact ⟨le_trans (by norm_num) g1, g2.trans (by linarith only [abs_nonneg (val (extF x))])⟩

/-- The inputs of the fast path: `2^-50 ≤ |x| < 88`. -/
def wideER : Range := ⟨0x26800000, 0x42b00000, 0⟩

private theorem rOK : wideER.ok := by unfold wideER Range.ok; decide

/-- The word of `16.625`: past it `b^x < 2^-24` for a negative `x`, where the neighbour test of `in` fails. -/
def wideEHn : Nat := 0x41850000

private theorem nOK : wideER.lo ≤ wideEHn ∧ wideEHn ≤ wideER.hi := by decide

private theorem rLo : F32.wordAbs32 wideER.lo = 1 / 2 ^ 50 := by
  change F32.wordAbs32 0x26800000 = _; unfold F32.wordAbs32; norm_num

private theorem rHi : F32.wordAbs32 wideER.hi = 88 := by
  change F32.wordAbs32 0x42b00000 = _; unfold F32.wordAbs32; norm_num

/-- `|e^x - 1|` on the fast path. -/
private theorem low {x : ℝ} (h : 1 / 2 ^ 50 ≤ |x|) : 1 / 2 ^ 100 ≤ |Real.exp x - 1| := by
  have h1 := expm1_ge (z := x) (z0 := 1 / 2 ^ 50) (by norm_num) (by norm_num) h
  exact le_trans (by norm_num) h1

private theorem up {x : ℝ} (h : |x| < 88) : |Real.exp x - 1| ≤ 5 / 2 * 2 ^ (126 : ℤ) := by
  have h1 := (abs_lt.1 h).2
  have h2 : Real.exp x ≤ 2 ^ (1270 / 10 : ℝ) := by
    rw [Mathri.Real.two_rpow_eq]
    refine Real.exp_le_exp.2 ?_
    have := Real.log_two_gt_d9
    linarith only [this, h1]
  rw [show (1270 / 10 : ℝ) = ((127 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
  have h3 := Real.exp_pos x
  rw [abs_le]; constructor <;> norm_num at h2 ⊢ <;> linarith only [h2, h3]

private theorem fin {x : Binary32} (h : 0x26800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b00000) : F32.Fin32 x :=
  F32.fin_of_magword (h.2.trans (by norm_num))

private theorem inR {x : Binary32} (hx : F32.Fin32 x)
    (h : 0x26800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b00000) : 1 / 2 ^ 50 ≤ |F32.val x| ∧ |F32.val x| < 88 := by
  refine ⟨?_, ?_⟩
  · rw [← rLo]
    obtain ⟨-, c2, c3⟩ := F32.word_cmp32 hx rOK.1
    rcases eq_or_lt_of_le h.1 with h' | h'
    · exact (c2 h'.symm).ge
    · exact (c3 h').le
  · rw [← rHi]; exact (F32.word_cmp32 hx (rOK.1.trans rOK.2.1.le)).1 h.2

private theorem big {x : Binary32} (_ : F32.Fin32 x) (h : 128 * Real.log 2 ≤ F32.val x) :
    88 ≤ |F32.val x| := by
  have := Real.log_two_gt_d9
  exact le_abs.2 (.inl (by linarith only [this, h]))

/-- The faithful program on any such kernel. -/
theorem wideEP0_of {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (hok : ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 50 ≤ |F32.val x| → |F32.val x| < 88 →
      Fin64 (K x) ∧ |val (K x) - (Real.exp (F32.val x) - 1)| ≤ 1 / 2 ^ 36 * |Real.exp (F32.val x) - 1|)
    {slow : Fn1} (hS : Expm1Spec32 slow.run 0) (name : String) :
    Expm1Spec32 (fastFn wideER ker slow name).run 0 := by
  have e : (fastFn wideER ker slow name).run = (fastFn wideER ker slow name).runM .nearest :=
    (funext (Fn1.runM_nearest _)).symm
  have es : slow.runM .nearest = slow.run := funext (Fn1.runM_nearest _)
  rw [e]
  have off : ∀ x : Binary32, ¬ (0x26800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b00000) →
      (fastFn wideER ker slow name).runM .nearest x = slow.run x := fun x h => by
    rw [fastFn_off rOK hK slow name h, es]
  refine ⟨fun x => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h1 => ?_⟩
  rotate_left
  · rw [off x (fun h => absurd (inR hx h).2 (not_lt.2 (big hx h1)))]; exact hS.2.1 x hx h1
  · rw [off x (fun h => absurd (fin h) (F32.nan_not_fin hx))]; exact hS.2.2.1 x hx
  · rw [off F32.inf32 (by decide)]; exact hS.2.2.2.1
  · rw [off F32.ninf32 (by decide)]; exact hS.2.2.2.2.1
  · rw [off x (fun h => absurd (inR hx h).1 (by rw [h1, abs_zero]; norm_num))]
    exact hS.2.2.2.2.2 x hx h1
  refine fastFn_spec rOK hK (P := fun x y => F32.Fin32 x → F32.val x < 128 * Real.log 2 →
    F32.Fin32 y ∧ |F32.val y - (Real.exp (F32.val x) - 1)| ≤
      (2 : ℝ) ^ (0 : ℤ) * F32.ulp (Real.exp (F32.val x) - 1))
    (fun x => by rw [es]; exact hS.1 x) (fun x hx _ hlo hhi _ _ => ?_) x
  rw [rLo] at hlo; rw [rHi] at hhi
  obtain ⟨fy, ey⟩ := hok x hx hlo hhi
  rw [zpow_zero, one_mul]
  exact wide_faithful fy ey (up hhi)

/-- **`expm1f` on the kernel is faithful**, given a faithful slow path. -/
theorem wideEP0_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {slow : Fn1} (hS : Expm1Spec32 slow.run 0) (name : String) :
    Expm1Spec32 (fastFn wideER (wideEIR T) slow name).run 0 :=
  wideEP0_of (K := wideE T) (fun _ _ => rfl) (fun _ hx => wideE_ok hT hl hx) hS name

/-- The interval program on any such kernel, in every rounding mode. -/
theorem wideEIn_of {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (hok : ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 50 ≤ |F32.val x| → |F32.val x| < 88 →
      Fin64 (K x) ∧ |val (K x) - (Real.exp (F32.val x) - 1)| ≤ 1 / 2 ^ 36 * |Real.exp (F32.val x) - 1|)
    {slow : Fn1I} (hS : ∀ m : Mode, Expm1Spec32In (slow.runM m))
    (slowName name : String) (m : Mode) :
    Expm1Spec32In ((wideInFn wideER wideEHn ker slow slowName name).runM m) := by
  by_cases hm : m = .nearest
  · subst hm
    have h0 := hS .nearest
    rw [Fn1I.runM_nearest] at h0 ⊢
    have hor := fun x => wideInFn_or nOK rOK hK slow slowName name x
    have hout : ∀ x : Binary32, ¬ F32.Fin32 x →
        (wideInFn wideER wideEHn ker slow slowName name).run x = slow.run x :=
      fun x hx => (hor x).resolve_left fun h => hx h.1
    obtain ⟨hin, hnan, hinf, hninf⟩ := h0
    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
    · rcases hor x with ⟨-, hlo, hhi, he⟩ | he
      · rw [rLo] at hlo; rw [rHi] at hhi
        rw [he]
        obtain ⟨fy, ey⟩ := hok x hx hlo hhi
        exact wide_encl fy ey (low hlo) (up hhi) (hin x hx)
      · rw [he]; exact hin x hx
    · rw [hout x (F32.nan_not_fin hx)]; exact hnan x hx
    · rw [hout F32.inf32 (by decide)]; exact hinf
    · rw [hout F32.ninf32 (by decide)]; exact hninf
  · rw [funext (wideInFn_runM hm wideER wideEHn ker slow slowName name)]; exact hS m

/-- **`expm1f_in` on the kernel encloses strictly in every rounding mode**, given a slow path that
does. -/
theorem wideEIn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {slow : Fn1I} (hS : ∀ m : Mode, Expm1Spec32In (slow.runM m))
    (slowName name : String) (m : Mode) :
    Expm1Spec32In ((wideInFn wideER wideEHn (wideEIR T) slow slowName name).runM m) :=
  wideEIn_of (K := wideE T) (fun _ _ => rfl) (fun _ hx => wideE_ok hT hl hx) hS slowName name m

/-- **`expm1f` with the rounding test on a kernel is correctly rounded in every rounding mode**, given a
slow path that is. -/
theorem wideECR_of {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (hok : ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 50 ≤ |F32.val x| → |F32.val x| < 88 →
      Fin64 (K x) ∧ |val (K x) - (Real.exp (F32.val x) - 1)| ≤ 1 / 2 ^ 36 * |Real.exp (F32.val x) - 1|)
    {slow : Fn1} (hS : ∀ m : Mode, Expm1Spec32RM m (slow.runM m)) (slowName name : String) (m : Mode) :
    Expm1Spec32RM m ((wideCRFn wideER ker slow slowName name).runM m) := by
  by_cases hm : m = .nearest
  · subst hm
    have h0 := hS .nearest
    rw [show slow.runM .nearest = slow.run from funext (Fn1.runM_nearest _)] at h0
    rw [show (wideCRFn wideER ker slow slowName name).runM .nearest =
      (wideCRFn wideER ker slow slowName name).run from funext (Fn1.runM_nearest _)]
    have hor := fun x => wideCRFn_or rOK hK slow slowName name x
    have hout : ∀ x : Binary32, (F32.Fin32 x → F32.val x = 0) →
        (wideCRFn wideER ker slow slowName name).run x = slow.run x :=
      fun x hx => (hor x).resolve_left fun h => by
        have h1 := h.2.1
        rw [rLo, hx h.1, abs_zero] at h1
        norm_num at h1
    obtain ⟨hin, hnan, hinf, hninf, hz⟩ := h0
    refine ⟨fun x hx hx0 => ?_, fun x hx => ?_, ?_, ?_, fun x hx hx0 => ?_⟩
    · rcases hor x with ⟨-, hlo, hhi, ht, he⟩ | he
      · rw [rLo] at hlo; rw [rHi] at hhi
        rw [he]
        obtain ⟨fy, ey⟩ := hok x hx hlo hhi
        exact wide_test fy ey (low hlo) (up hhi) ht
      · rw [he]; exact hin x hx hx0
    · rw [hout x (fun h => absurd h (F32.nan_not_fin hx))]; exact hnan x hx
    · rw [hout F32.inf32 (fun h => absurd h (by decide))]; exact hinf
    · rw [hout F32.ninf32 (fun h => absurd h (by decide))]; exact hninf
    · rw [hout x (fun _ => hx0)]; exact hz x hx hx0
  · rw [funext (wideCRFn_runM hm wideER ker slow slowName name)]; exact hS m

end Mathri.Expm1
