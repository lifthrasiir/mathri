/-
The binary32 `exp2m1f` on the kernel in binary64 arithmetic of `Mathri.Expm1.F32.Wide`, in
round-to-nearest:

    X = x in binary64;  s = X + SH;  r = X - (s - SH) exactly    `Mathri.Exp2.quickRed`
    y = fma(t·r, fma(r, fma(r, C3, C2), C1), t - 1)              `Mathri.Expm1.wideF`

`wide2_ok`: within `2^-36·|2^x - 1|` for `2^-120 ≤ |x| < 126`; `wide2P0_spec`: rounded once it is
faithful, in front of a program that is; `wide2In_spec`: the ends by the neighbour test, in front of
an interval program, in every rounding mode. No axiom.
-/
module

public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Expm1.F32.Ends
public import Mathri.Expm1.F32.WideFn
public import Mathri.Exp2m1.F32.CR.Spec
public import Mathri.Exp2m1.Spec
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp2.F64.CR.QuickRed
import Mathri.Expm1.F64.M1End
import Mathri.Expm1.F64.P9.Poly
import Mathri.F32.Class
import Mathri.F32.Special
import Mathri.F32.Word
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.Real.Exp
import Mathri.Real.Exp2


@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.FastM Mathri.Expm1 FloatLib.Floats
open Mathri.Exp2.F64.CR.QuickData (C)
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel. -/
def wide2 (T : List (BitVec 64)) (x : Binary32) : Binary64 :=
  let X := extF x
  let s := X + d64 wSH43
  wideF T C.wC1 C.wC2 C.wC3 s (X - (s - d64 wSH43))

/-- The kernel as a program, on `[ux, x]`. -/
def wide2IR (T : List (BitVec 64)) : Exp [.u32, .f32] .f64 :=
  -- X: [X, ux, x]
  .note (.rem "X = x, exact. Reduction: x = k/512 + r, k an integer.") <|
  .note (.rem "k is in the low bits of s = x + 1.5*2^43.") <|
  .let_ "X" (.ext (v# 1))
  -- s: [s, X, ux, x]
  (.let_ "s" (.add64 (v# 0) (.f64 wSH43))
  -- r: [r, s, X, ux, x]
  (.let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH43)))
  -- v: [v, r, s, X, ux, x]
  (.let_ "v" (.bits64 (v# 1)) (wideIR T C.wC1 C.wC2 C.wC3))))

/-- The end of the kernel, with FMA and without, for a polynomial `b`. -/
theorem wide2_fin {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) (hl : tailOK T = true)
    {X b : Binary64} (fX : Fin64 X) (hxl : 1 / 2 ^ 120 ≤ |val X|) (hxa : |val X| < 126) (fb : Fin64 b)
    (eb : |val b - (6243314768165359 / 9007199254740992 +
      8655072057804175 / 36028797018963968 * val (X - (X + d64 wSH43 - d64 wSH43)) +
      7998985218462123 / 144115188075855872 * val (X - (X + d64 wSH43 - d64 wSH43)) ^ 2)| ≤ 1 / 2 ^ 50)
    (ab : |val b| ≤ 25 / 10) :
    let t := quickTF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (X + d64 wSH43)))
    let r := X - (X + d64 wSH43 - d64 wSH43)
    (Fin64 (ExecFloat.Binary.fma (t * r) b (t - d64 wOne64)) ∧
      |val (ExecFloat.Binary.fma (t * r) b (t - d64 wOne64)) - ((2 : ℝ) ^ val X - 1)| ≤
        1 / 2 ^ 36 * |(2 : ℝ) ^ val X - 1|) ∧
    Fin64 ((t - d64 wOne64) + t * r * b) ∧
      |val ((t - d64 wOne64) + t * r * b) - ((2 : ℝ) ^ val X - 1)| ≤ 1 / 2 ^ 36 * |(2 : ℝ) ^ val X - 1| := by
  obtain ⟨n, hn1, hn2, fr, hrv, hnX, hmod⟩ := quickRed fX (hxa.trans (by norm_num))
  obtain ⟨k, j, hj, hnk, ft, -, vt, -⟩ := quickT_entry hT _ n (by omega) (by omega) hmod
  have hk : k ≤ 200 := by
    by_contra hc
    have h3 : (102400 : ℝ) ≤ n := by exact_mod_cast (by omega : (102400 : ℤ) ≤ n)
    linarith only [(abs_le.1 hnX).1, (abs_lt.1 hxa).2, h3]
  have hr : |val (X - (X + d64 wSH43 - d64 wSH43))| ≤ 1 / 1024 := by rw [hrv]; exact hnX
  set r := X - (X + d64 wSH43 - d64 wSH43)
  obtain ⟨a, b⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at a; unfold Mathri.Real.ln2Hi at b
  push_cast at a b
  rw [Mathri.Real.two_rpow_eq]
  set L := Real.log 2
  have l1 : (6931471805599453094 / 10 ^ 19 : ℝ) ≤ L := le_trans (by norm_num) a
  have l2 : L ≤ (6931471805599453095 / 10 ^ 19 : ℝ) := b.trans (by norm_num)
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) l1
  have p2 := (pow_le_pow_left₀ (by norm_num) l1 2 : _ ≤ L ^ 2)
  have p2' := (pow_le_pow_left₀ hL0.le l2 2 : L ^ 2 ≤ _)
  have p3 := (pow_le_pow_left₀ (by norm_num) l1 3 : _ ≤ L ^ 3)
  have p3' := (pow_le_pow_left₀ hL0.le l2 3 : L ^ 3 ≤ _)
  have p4 := (pow_le_pow_left₀ (by norm_num) l1 4 : _ ≤ L ^ 4)
  have p4' := (pow_le_pow_left₀ hL0.le l2 4 : L ^ 4 ≤ _)
  have hLa : |L| = L := abs_of_pos hL0
  have hP := rel_poly (r := val r) (T := L) (R := 1 / 1024) (c1 := 6243314768165359 / 9007199254740992)
    (c2 := 8655072057804175 / 36028797018963968) (c3 := 7998985218462123 / 144115188075855872) (c4 := 0)
    (d1 := 6 / 10 ^ 17) (d2 := 1 / 10 ^ 16) (d3 := 12 / 10 ^ 10) (d4 := 963 / 10 ^ 5) (A := 90 / 10 ^ 13) hr
    (by rw [hLa]; linarith only [l2]) ((pm hr (hLa.le.trans l2)).trans (by norm_num))
    (by rw [abs_le]; constructor <;> norm_num at l1 l2 ⊢ <;> linarith only [l1, l2])
    (by rw [abs_le]; constructor <;> norm_num at p2 p2' ⊢ <;> linarith only [p2, p2'])
    (by rw [abs_le]; constructor <;> norm_num at p3 p3' ⊢ <;> linarith only [p3, p3'])
    (by rw [abs_le]; constructor <;> norm_num at p4 p4' ⊢ <;> linarith only [p4, p4'])
    (by rw [hLa]; norm_num at l2 ⊢; linarith only [l2])
  rw [zero_mul, add_zero] at hP
  have hUa : |val (X) * L| = |val (X)| * L := by rw [abs_mul, hLa]
  have hx0 := abs_nonneg (val (X))
  have hU1 := mul_le_mul_of_nonneg_left l1 hx0
  refine wide_fin (κ := 0) (L := L) (ρ := val r * L) (z := (val (X) - n / 512) * L) hT hl hj hk ft fr
    fb vt ?_ ?_ ?_ ?_ (le_refl _) (by rw [zero_mul]; norm_num)
    (le_trans (by norm_num) l1) rfl (hr.trans (by norm_num)) (hP.trans ?_) eb ab
  · have hxe : val (X) * L = ((k : ℝ) + (j : ℝ) / 512) * L + (val (X) - n / 512) * L := by
      have : (n : ℝ) = 512 * k + j := by rw [hnk]; push_cast; ring
      rw [this]; ring
    rw [hxe, Real.exp_add, ← Mathri.Real.two_rpow_eq, Mathri.Real.two_rpow_add,
      Mathri.Real.two_rpow_int]
  · exact (pm hnX (hLa.le.trans l2)).trans (by norm_num)
  · by_cases hn0 : n = 0
    · exact .inl ⟨by rw [hn0]; simp, by rw [hrv]⟩
    · refine .inr ⟨?_, by rw [hrv, sub_self, abs_zero, zero_mul]⟩
      have hn1' : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
      have h1 := abs_sub_abs_le_abs_sub ((n : ℝ) / 512) (val (X))
      rw [abs_sub_comm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 512)] at h1
      rw [hUa]
      linarith only [h1, hn1', hnX, hU1]
  · rw [hUa]; linarith only [hU1, hxl]
  · rw [abs_mul, hLa]
    have := mul_le_mul_of_nonneg_left l1 (abs_nonneg (val r))
    linarith only [this, abs_nonneg (val r)]

/-- **The kernel** is within `2^-36·|2^x - 1|` of `2^x - 1`. -/
theorem wide2_ok {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) (hl : tailOK T = true)
    {x : Binary32} (hx : F32.Fin32 x) (hxl : 1 / 2 ^ 120 ≤ |F32.val x|) (hxa : |F32.val x| < 126) :
    Fin64 (wide2 T x) ∧ |val (wide2 T x) - ((2 : ℝ) ^ F32.val x - 1)| ≤ 1 / 2 ^ 36 * |(2 : ℝ) ^ F32.val x - 1| := by
  obtain ⟨fX, vX⟩ := ext_spec hx
  rw [← vX] at hxl hxa ⊢
  obtain ⟨n, -, -, fr, hrv, hnX, -⟩ := quickRed fX (hxa.trans (by norm_num))
  have hr : |val (extF x - (extF x + d64 wSH43 - d64 wSH43))| ≤ 1 / 1000 := by
    rw [hrv]; exact hnX.trans (by norm_num)
  have w1 := of_decodes (w := C.wC1) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  have w2 := of_decodes (w := C.wC2) (q := 8655072057804175 / 36028797018963968) (by decide +kernel)
  have w3 := of_decodes (w := C.wC3) (q := 7998985218462123 / 144115188075855872) (by decide +kernel)
  push_cast at w1 w2 w3
  obtain ⟨fb, eb, ab⟩ := wide_poly fr hr w1 w2 w3 (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
    (by norm_num [abs_of_pos])
  exact (wide2_fin hT hl fX hxl hxa fb eb ab).1

/-- The inputs of the fast path: `2^-120 ≤ |x| < 126`. -/
def wide2R : Range := ⟨0x03800000, 0x42fc0000, 0⟩

private theorem rOK : wide2R.ok := by unfold wide2R Range.ok; decide

/-- The word of `24`: past it `b^x < 2^-24` for a negative `x`, where the neighbour test of `in` fails. -/
def wide2Hn : Nat := 0x41c00000

private theorem nOK : wide2R.lo ≤ wide2Hn ∧ wide2Hn ≤ wide2R.hi := by decide

private theorem rLo : F32.wordAbs32 wide2R.lo = 1 / 2 ^ 120 := by
  change F32.wordAbs32 0x03800000 = _; unfold F32.wordAbs32; norm_num

private theorem rHi : F32.wordAbs32 wide2R.hi = 126 := by
  change F32.wordAbs32 0x42fc0000 = _; unfold F32.wordAbs32; norm_num

/-- `|2^x - 1|` on the fast path. -/
private theorem low {x : ℝ} (h : 1 / 2 ^ 120 ≤ |x|) : 1 / 2 ^ 124 ≤ |(2 : ℝ) ^ x - 1| := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hl : 69 / 100 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  refine le_trans (by norm_num) (Mathri.Expm1.expm1_ge (z0 := 1 / 2 ^ 121) (by norm_num) (by norm_num) ?_)
  rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) hl)]
  have := mul_le_mul hl h (by norm_num) (le_trans (by norm_num) hl)
  refine le_trans (by norm_num) this

theorem wide2_up {x : ℝ} (h : |x| < 126) : |(2 : ℝ) ^ x - 1| ≤ 5 / 2 * 2 ^ (126 : ℤ) := by
  have h1 := (abs_lt.1 h).2
  have h2 : (2 : ℝ) ^ x ≤ 2 ^ (126 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
  rw [show (126 : ℝ) = ((126 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
  have h3 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) x
  rw [abs_le]; constructor <;> norm_num at h2 ⊢ <;> linarith only [h2, h3]

private theorem fin {x : Binary32} (h : 0x03800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42fc0000) : F32.Fin32 x :=
  F32.fin_of_magword (h.2.trans (by norm_num))

private theorem inR {x : Binary32} (hx : F32.Fin32 x)
    (h : 0x03800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42fc0000) : 1 / 2 ^ 120 ≤ |F32.val x| ∧ |F32.val x| < 126 := by
  refine ⟨?_, ?_⟩
  · rw [← rLo]
    obtain ⟨-, c2, c3⟩ := F32.word_cmp32 hx rOK.1
    rcases eq_or_lt_of_le h.1 with h' | h'
    · exact (c2 h'.symm).ge
    · exact (c3 h').le
  · rw [← rHi]; exact (F32.word_cmp32 hx (rOK.1.trans rOK.2.1.le)).1 h.2

/-- The faithful program on any such kernel, in front of a cold slow path. -/
private theorem wide2P0_fast {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (hok : ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 120 ≤ |F32.val x| → |F32.val x| < 126 →
      Fin64 (K x) ∧ |val (K x) - ((2 : ℝ) ^ F32.val x - 1)| ≤ 1 / 2 ^ 36 * |(2 : ℝ) ^ F32.val x - 1|)
    {slow : Fn1} (hS : Exp2m1Spec32 slow.run 0) (name : String) :
    Exp2m1Spec32 (fastFn wide2R ker slow name).run 0 := by
  have e : (fastFn wide2R ker slow name).run = (fastFn wide2R ker slow name).runM .nearest :=
    (funext (Fn1.runM_nearest _)).symm
  have es : slow.runM .nearest = slow.run := funext (Fn1.runM_nearest _)
  rw [e]
  have off : ∀ x : Binary32, ¬ (0x03800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42fc0000) →
      (fastFn wide2R ker slow name).runM .nearest x = slow.run x := fun x h => by
    rw [fastFn_off rOK hK slow name h, es]
  refine ⟨fun x => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · rw [off x (fun h => absurd (inR hx h).2 (not_lt.2 (le_abs.2 (.inl (by linarith only [h1])))))]
    exact hS.2.1 x hx h1
  · rw [off x (fun h => absurd (fin h) (F32.nan_not_fin hx))]; exact hS.2.2.1 x hx
  · rw [off F32.inf32 (by decide)]; exact hS.2.2.2.1
  · rw [off F32.ninf32 (by decide)]; exact hS.2.2.2.2.1
  · rw [off F32.zero32 (by decide)]; exact hS.2.2.2.2.2.1
  · rw [off nzero32 (by decide)]; exact hS.2.2.2.2.2.2
  refine fastFn_spec rOK hK (P := fun x y => F32.Fin32 x → F32.val x < 128 →
    F32.Fin32 y ∧ |F32.val y - ((2 : ℝ) ^ F32.val x - 1)| ≤
      (2 : ℝ) ^ (0 : ℤ) * F32.ulp ((2 : ℝ) ^ F32.val x - 1))
    (fun x => by rw [es]; exact hS.1 x) (fun x hx _ hlo hhi _ _ => ?_) x
  rw [rLo] at hlo; rw [rHi] at hhi
  obtain ⟨fy, ey⟩ := hok x hx hlo hhi
  rw [zpow_zero, one_mul]
  exact wide_faithful fy ey (wide2_up hhi)

/-- `Exp2m1Spec32` within one ulp in the form of `Mathri.Expm1.FaithEnds`. -/
private theorem faith2_iff {f : Binary32 → Binary32} :
    Exp2m1Spec32 f 0 ↔ FaithEnds (fun X => (2 : ℝ) ^ X - 1) (fun X => 128 ≤ X) f := by
  unfold Exp2m1Spec32 Exp2m1SpecEnds32 FaithEnds
  simp only [not_le, zpow_zero, one_mul]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr Iff.rfl ⟨fun h x hx h0 => ?_, fun h => ⟨h _ (by decide) ((F32.val_word_sign _ (by decide)).2.2.2 (by decide)), h _ (by decide) ((F32.val_word_sign _ (by decide)).2.2.2 (by decide))⟩⟩
  rcases zero_cases hx h0 with rfl | rfl
  · exact h.1
  · exact h.2

/-- The program of the other inputs: the selects of `Mathri.Expm1.endsIR`. -/
def wide2P0Fn (ker : Exp [.u32, .f32] .f64) (slow : Fn1) (slowName name : String) : Fn1 :=
  wideP0Fn wide2R ker 0x3fe62e42fefa39ef 0x43000000 slow slowName name

private theorem off2_spec {slow : Fn1} (hS : Exp2m1Spec32 slow.run 0) (slowName : String) :
    Exp2m1Spec32 (offFn wide2R 0x3fe62e42fefa39ef 0x43000000 slow slowName).run 0 := by
  refine faith2_iff.2 ?_
  refine offFn_spec rOK (by decide) (by decide +kernel)
    (faith2_iff.1 hS) (fun x hx h0 => ?_)
    (fun x hx h0 hlt => ?_) (fun X h => ?_) (fun x h => ?_) (fun X h => ?_) slowName
  · rcases zero_cases hx h0 with rfl | rfl <;> decide +kernel
  · rw [rLo] at hlt
    rw [Mathri.Real.two_rpow_eq, mul_comm (F32.val x)]
    have h1 := Real.log_two_gt_d9
    have h2 := Real.log_two_lt_d9
    refine tiny_mul (q := 6243314768165359 / 9007199254740992) (of_decodes (by decide +kernel)) ?_
      ⟨by linarith only [h1], by linarith only [h2]⟩ hx h0 (hlt.trans (by norm_num))
    push_cast; rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith only [h1, h2]
  · rw [rHi] at h
    refine neg_one_faithful rfl (Real.rpow_pos_of_pos (by norm_num) X).le ?_
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h] : X ≤ -26)).trans ?_
    rw [show (-26 : ℝ) = ((-26 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  · have h1 : F32.wordAbs32 0x43000000 = 128 := by unfold F32.wordAbs32; norm_num
    rw [h1] at h; exact h
  · rw [rHi]; linarith only [h]

/-- The faithful program on any such kernel. -/
theorem wide2P0_of {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (hok : ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 120 ≤ |F32.val x| → |F32.val x| < 126 →
      Fin64 (K x) ∧ |val (K x) - ((2 : ℝ) ^ F32.val x - 1)| ≤ 1 / 2 ^ 36 * |(2 : ℝ) ^ F32.val x - 1|)
    {slow : Fn1} (hS : Exp2m1Spec32 slow.run 0) (slowName name : String) :
    Exp2m1Spec32 (wide2P0Fn ker slow slowName name).run 0 := by
  unfold wide2P0Fn
  rw [wideP0Fn_run rfl hK]
  exact wide2P0_fast hK hok (off2_spec hS slowName) name

/-- **`exp2m1f` on the kernel is faithful**, given a faithful slow path. -/
theorem wide2P0_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {slow : Fn1} (hS : Exp2m1Spec32 slow.run 0) (slowName name : String) :
    Exp2m1Spec32 (wide2P0Fn (wide2IR T) slow slowName name).run 0 :=
  wide2P0_of (K := wide2 T) (fun _ _ => rfl) (fun _ hx => wide2_ok hT hl hx) hS slowName name

/-- The interval program on any such kernel, in every rounding mode. -/
theorem wide2In_of {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (hok : ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 120 ≤ |F32.val x| → |F32.val x| < 126 →
      Fin64 (K x) ∧ |val (K x) - ((2 : ℝ) ^ F32.val x - 1)| ≤ 1 / 2 ^ 36 * |(2 : ℝ) ^ F32.val x - 1|)
    {slow : Fn1I} (hS : ∀ m : Mode, Exp2m1Spec32In (slow.runM m))
    (slowName name : String) (m : Mode) :
    Exp2m1Spec32In ((wideInFn wide2R wide2Hn ker slow slowName name).runM m) := by
  by_cases hm : m = .nearest
  · subst hm
    have h0 := hS .nearest
    rw [Fn1I.runM_nearest] at h0 ⊢
    have hor := fun x => wideInFn_or nOK rOK hK slow slowName name x
    have hout : ∀ x : Binary32, ¬ F32.Fin32 x →
        (wideInFn wide2R wide2Hn ker slow slowName name).run x = slow.run x :=
      fun x hx => (hor x).resolve_left fun h => hx h.1
    obtain ⟨hin, hnan, hinf, hninf⟩ := h0
    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
    · rcases hor x with ⟨-, hlo, hhi, he⟩ | he
      · rw [rLo] at hlo; rw [rHi] at hhi
        rw [he]
        obtain ⟨fy, ey⟩ := hok x hx hlo hhi
        exact wide_encl fy ey (low hlo) (wide2_up hhi) (hin x hx)
      · rw [he]; exact hin x hx
    · rw [hout x (F32.nan_not_fin hx)]; exact hnan x hx
    · rw [hout F32.inf32 (by decide)]; exact hinf
    · rw [hout F32.ninf32 (by decide)]; exact hninf
  · rw [funext (wideInFn_runM hm wide2R wide2Hn ker slow slowName name)]; exact hS m

/-- **`exp2m1f_in` on the kernel encloses strictly in every rounding mode**, given a slow path that
does. -/
theorem wide2In_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {slow : Fn1I} (hS : ∀ m : Mode, Exp2m1Spec32In (slow.runM m))
    (slowName name : String) (m : Mode) :
    Exp2m1Spec32In ((wideInFn wide2R wide2Hn (wide2IR T) slow slowName name).runM m) :=
  wide2In_of (K := wide2 T) (fun _ _ => rfl) (fun _ hx => wide2_ok hT hl hx) hS slowName name m

private theorem zero_val : F32.val F32.zero32 = 0 ∧ F32.val nzero32 = 0 := by
  constructor
  · have : ExecFloat.Binary.toRat? (F32.zero32 : Binary32) = some 0 := by decide +kernel
    have := ExecFloat.Binary.toReal_of_toRat?_eq_some this
    rwa [Rat.cast_zero] at this
  · have : ExecFloat.Binary.toRat? (nzero32 : Binary32) = some 0 := by decide +kernel
    have := ExecFloat.Binary.toReal_of_toRat?_eq_some this
    rwa [Rat.cast_zero] at this

/-- **`exp2m1f` with the rounding test on a kernel is correctly rounded in every rounding mode**, given a
slow path that is. -/
theorem wide2CR_of {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (hok : ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 120 ≤ |F32.val x| → |F32.val x| < 126 →
      Fin64 (K x) ∧ |val (K x) - ((2 : ℝ) ^ F32.val x - 1)| ≤ 1 / 2 ^ 36 * |(2 : ℝ) ^ F32.val x - 1|)
    {slow : Fn1} (hS : ∀ m : Mode, Exp2m1Spec32RM m (slow.runM m)) (slowName name : String) (m : Mode) :
    Exp2m1Spec32RM m ((wideCRFn wide2R ker slow slowName name).runM m) := by
  by_cases hm : m = .nearest
  · subst hm
    have h0 := hS .nearest
    rw [show slow.runM .nearest = slow.run from funext (Fn1.runM_nearest _)] at h0
    rw [show (wideCRFn wide2R ker slow slowName name).runM .nearest =
      (wideCRFn wide2R ker slow slowName name).run from funext (Fn1.runM_nearest _)]
    have hor := fun x => wideCRFn_or rOK hK slow slowName name x
    have hout : ∀ x : Binary32, (F32.Fin32 x → F32.val x = 0) →
        (wideCRFn wide2R ker slow slowName name).run x = slow.run x :=
      fun x hx => (hor x).resolve_left fun h => by
        have h1 := h.2.1
        rw [rLo, hx h.1, abs_zero] at h1
        norm_num at h1
    obtain ⟨hin, hnan, hinf, hninf, hz, hz'⟩ := h0
    refine ⟨fun x hx hx0 => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
    · rcases hor x with ⟨-, hlo, hhi, ht, he⟩ | he
      · rw [rLo] at hlo; rw [rHi] at hhi
        rw [he]
        obtain ⟨fy, ey⟩ := hok x hx hlo hhi
        exact wide_test fy ey (low hlo) (wide2_up hhi) ht
      · rw [he]; exact hin x hx hx0
    · rw [hout x (fun h => absurd h (F32.nan_not_fin hx))]; exact hnan x hx
    · rw [hout F32.inf32 (fun h => absurd h (by decide))]; exact hinf
    · rw [hout F32.ninf32 (fun h => absurd h (by decide))]; exact hninf
    · rw [hout F32.zero32 (fun _ => zero_val.1)]; exact hz
    · rw [hout nzero32 (fun _ => zero_val.2)]; exact hz'
  · rw [funext (wideCRFn_runM hm wide2R ker slow slowName name)]; exact hS m

end Mathri.Exp2m1
