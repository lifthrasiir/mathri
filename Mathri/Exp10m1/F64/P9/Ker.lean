/-
The kernel of the `p9` tier of the binary64 `exp10m1` (`Mathri.Expm1.M1Ker`):

    s = fma(x, INV, SH);  k = s - SH        INV ≈ 512·log2 10, SH = 1.5·2^52
    r = fma(-k, L2H, x)                     x - k·RN(log10 2/512) exactly, within 2^-56.5·|x| of x - k·log10 2/512
    t                                       RN(2^(k/512)), from the word of s
    P = fma(r², fma(r, D4, D3), fma(r, D2, D1));  q = r·P

`fma(t, q, t - 1)` is within `2^9` ulp of `10^x - 1` for `2^-54 ≤ |x| < 270` (`ker910_ok`), and
`mathri_exp10m1_p9` runs it there (`quick10mP9_spec`). No axiom.
-/
module

public import Mathri.Exp10.F64.CR.QuickFn
public import Mathri.Exp10m1.Spec
public import Mathri.Expm1.F64.P9.Rough
import Mathri.Exp.F64.CR.QuickRed
import Mathri.Exp.F64.Red
import Mathri.Exp10.Real
import Mathri.Exp2.F64.CR.Quick
import Mathri.Expm1.F64.M1End
import Mathri.Expm1.F64.P9.Poly
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.Real.Exp2
import Mathri.Promise

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp10 Mathri.Expm1 FloatLib.Floats
open Mathri.Exp (wSH52 wSH52_spec stepRed1)
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel as a program. -/
def ker910 (T : List (BitVec 64)) : M1Ker where
  -- [q, P, r2, t, i, v, r, k, s, x]
  Γ := [.f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64]
  t := .succ (.succ (.succ .zero))
  q := .zero
  x := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  ir := fun c =>
    -- s: [s, x]
    .note (.rem "Reduction: x = k*log10(2)/512 + r, k an integer.") <|
    .note (.rem "k is in the low bits of s = x*512/log10(2) + 1.5*2^52.") <|
    .let_ "s" (.fma64 (v# 0) (.f64 wQInv10) (.f64 wSH52))
    -- k: [k, s, x]
    (.let_ "k" (.sub64 (v# 0) (.f64 wSH52))
    -- r: [r, k, s, x]
    (.let_ "r" (.fma64 (.neg64 (v# 0)) (.f64 wQL2H10) (v# 2))
    -- v: [v, r, k, s, x]
    (.let_ "v" (.bits64 (v# 2))
      (tab1IR T
        -- r2: [r2, t, i, v, r, k, s, x]
        (.note (.rem "\nq = r*P(r), with r*P(r) = 10^r - 1.") <|
          .note (.rem "10^x - 1 = (t - 1) + t*q.") <|
          .let_ "r2" (.mul64 (v# 3) (v# 3))
        -- P: [P, r2, t, i, v, r, k, s, x]
        (.let_ "P" (.fma64 (v# 0) (.fma64 (v# 4) (.f64 quickW10.wC4) (.f64 quickW10.wC3))
            (.fma64 (v# 4) (.f64 quickW10.wC2) (.f64 quickW10.wC1)))
        -- q: [q, P, r2, t, i, v, r, k, s, x]
        (.let_ "q" (.mul64 (v# 5) (v# 0)) c)))))))
  env := fun x =>
    let s := ExecFloat.Binary.fma x (d64 wQInv10) (d64 wSH52)
    let k := s - d64 wSH52
    let r := ExecFloat.Binary.fma (-k) (d64 wQL2H10) x
    let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
    .cons (r * quickPF quickW10 r) (.cons (quickPF quickW10 r) (.cons (r * r) (.cons (quickTF T v)
      (.cons ((v &&& 511#64) <<< 1) (.cons v (.cons r (.cons k (.cons s (.cons x .nil)))))))))
  ir_eval := fun _ _ => rfl
  x_get := fun _ => rfl

theorem ln10_lohi : (2302585092994045684 / 10 ^ 18 : ℝ) ≤ Real.log 10 ∧
    Real.log 10 ≤ (2302585092994045685 / 10 ^ 18 : ℝ) := by
  obtain ⟨a, b⟩ := Mathri.Exp10.ln10_mem
  unfold Mathri.Exp10.ln10Lo at a; unfold Mathri.Exp10.ln10Hi at b
  push_cast at a b
  exact ⟨le_trans (by norm_num) a, b.trans (by norm_num)⟩

private theorem ker910Q_spec {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 2945 / 10 ^ 7) :
    Fin64 (r * quickPF quickW10 r) ∧
      |val (r * quickPF quickW10 r) - (Real.exp (val r * Real.log 10) - 1)| ≤
        9 / 10 / 2 ^ 47 * |val r * Real.log 10| + 1 / 2 ^ 190 := by
  have w1 := of_decodes (w := quickW10.wC1) (q := 2592480341699211 / 1125899906842624) (by decide +kernel)
  have w2 := of_decodes (w := quickW10.wC2) (q := 5969406588676713 / 2251799813685248) (by decide +kernel)
  have w3 := of_decodes (w := quickW10.wC3) (q := 2290844483125419 / 1125899906842624) (by decide +kernel)
  have w4 := of_decodes (w := quickW10.wC4) (q := 1318716063049265 / 1125899906842624) (by decide +kernel)
  push_cast at w1 w2 w3 w4
  obtain ⟨gp, eP, aP⟩ := rough_PF fr (hr.trans (by norm_num)) w1 w2 w3 w4 (by norm_num [abs_of_pos])
    (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
  obtain ⟨gq, eq⟩ := rough_mul fr gp (hr.trans (by norm_num)) aP eP
  refine ⟨gq, ?_⟩
  obtain ⟨l1, l2⟩ := ln10_lohi
  set L := Real.log 10
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) l1
  have p2 := (pow_le_pow_left₀ (by norm_num) l1 2 : _ ≤ L ^ 2)
  have p2' := (pow_le_pow_left₀ hL0.le l2 2 : L ^ 2 ≤ _)
  have p3 := (pow_le_pow_left₀ (by norm_num) l1 3 : _ ≤ L ^ 3)
  have p3' := (pow_le_pow_left₀ hL0.le l2 3 : L ^ 3 ≤ _)
  have p4 := (pow_le_pow_left₀ (by norm_num) l1 4 : _ ≤ L ^ 4)
  have p4' := (pow_le_pow_left₀ hL0.le l2 4 : L ^ 4 ≤ _)
  have hLa : |L| = L := abs_of_pos hL0
  have hs := rel_poly (r := val r) (T := L) (R := 2945 / 10 ^ 7) (d1 := 3 / 10 ^ 16) (d2 := 3 / 10 ^ 16)
    (d3 := 5 / 10 ^ 8) (d4 := 3 / 10 ^ 16) (A := 10 / 10 ^ 15) hr
    (by rw [hLa]; linarith only [l2])
    ((pm hr (hLa.le.trans l2)).trans (by norm_num))
    (c1 := 2592480341699211 / 1125899906842624) (c2 := 5969406588676713 / 2251799813685248)
    (c3 := 2290844483125419 / 1125899906842624) (c4 := 1318716063049265 / 1125899906842624)
    (by rw [abs_le]; constructor <;> norm_num at l1 l2 ⊢ <;> linarith only [l1, l2])
    (by rw [abs_le]; constructor <;> norm_num at p2 p2' ⊢ <;> linarith only [p2, p2'])
    (by rw [abs_le]; constructor <;> norm_num at p3 p3' ⊢ <;> linarith only [p3, p3'])
    (by rw [abs_le]; constructor <;> norm_num at p4 p4' ⊢ <;> linarith only [p4, p4'])
    (by rw [hLa]; norm_num at l2 ⊢; linarith only [l2])
  have a1 := abs_sub_le (val (r * quickPF quickW10 r)) (val r * (2592480341699211 / 1125899906842624 +
    5969406588676713 / 2251799813685248 * val r + 2290844483125419 / 1125899906842624 * val r ^ 2 +
    1318716063049265 / 1125899906842624 * val r ^ 3)) (Real.exp (val r * L) - 1)
  have hrL : |val r * L| = L * |val r| := by rw [abs_mul, hLa, mul_comm]
  have hm := mul_le_mul_of_nonneg_right l1 (abs_nonneg (val r))
  have h0 := abs_nonneg (val r)
  rw [hrL]
  linarith only [a1, eq, hs, hm, h0]

/-! ## The reduction -/

/-- `Λ = log10 2/512` against the program's constants. -/
theorem step9 : ∃ Λ : ℝ, Λ = Real.log 2 / (512 * Real.log 10) ∧
    58794920 / 10 ^ 11 ≤ Λ ∧ Λ ≤ 58794922 / 10 ^ 11 ∧
    |((5422874305198591 : ℕ) : ℝ) / 2 ^ (11 + 52) - Λ| ≤ 54763 / 10 ^ 25 ∧
    |7480317065143153 / 4398046511104 - 1 / Λ| ≤ 1 / 2 ^ 40 := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨t1, t2⟩ := Mathri.Exp10.ln10_mem
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at l1; unfold Mathri.Real.ln2Hi at l2
  unfold Mathri.Exp10.ln10Lo at t1; unfold Mathri.Exp10.ln10Hi at t2
  push_cast at l1 l2 t1 t2
  set L := Real.log 2
  set T := Real.log 10
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) l1
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) t1
  have h512 : 0 < 512 * T := by positivity
  have hd : |((5422874305198591 : ℕ) : ℝ) / 2 ^ (11 + 52) - L / (512 * T)| ≤ 54763 / 10 ^ 25 := by
    rw [abs_le]; constructor
    · have : L / (512 * T) ≤ ((5422874305198591 : ℕ) : ℝ) / 2 ^ (11 + 52) + 54763 / 10 ^ 25 := by
        rw [div_le_iff₀ h512]; norm_num at l2 t1 ⊢; linarith only [l2, t1]
      linarith only [this]
    · have : ((5422874305198591 : ℕ) : ℝ) / 2 ^ (11 + 52) - 54763 / 10 ^ 25 ≤ L / (512 * T) := by
        rw [le_div_iff₀ h512]; norm_num at l1 t2 ⊢; linarith only [l1, t2]
      linarith only [this]
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  refine ⟨by norm_num at d2 ⊢; linarith only [d2], by norm_num at d1 ⊢; linarith only [d1], hd, ?_⟩
  rw [one_div_div, abs_le]; constructor
  · have : 512 * T / L ≤ 7480317065143153 / 4398046511104 + 1 / 2 ^ 40 := by
      rw [div_le_iff₀ hL0]; norm_num at l1 t2 ⊢; linarith only [l1, t2]
    linarith only [this]
  · have : 7480317065143153 / 4398046511104 - 1 / 2 ^ 40 ≤ 512 * T / L := by
      rw [le_div_iff₀ hL0]; norm_num at l2 t1 ⊢; linarith only [l2, t1]
    linarith only [this]

/-- The reduction in one step. -/
theorem red910 {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 270) :
    let s := ExecFloat.Binary.fma x (d64 wQInv10) (d64 wSH52)
    let r := ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2H10) x
    ∃ n : ℤ, |(n : ℝ)| ≤ 459301 ∧ Fin64 r ∧
      |val x - n * (Real.log 2 / (512 * Real.log 10))| ≤ 293976 / 10 ^ 9 ∧ |val r| ≤ 2945 / 10 ^ 7 ∧
      (n = 0 → val r = val x) ∧
      (n ≠ 0 → 29397 / 10 ^ 8 ≤ |val x| ∧
        |val r - (val x - n * (Real.log 2 / (512 * Real.log 10)))| ≤
          9316 / 10 ^ 21 * |val x| + 27382 / 10 ^ 25) ∧
      (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + n := by
  intro s r
  obtain ⟨f1, v1⟩ : Fin64 (d64 wQInv10) ∧ val (d64 wQInv10) = 7480317065143153 / 4398046511104 := by
    have := of_decodes (w := wQInv10) (q := 7480317065143153 / 4398046511104) (by decide +kernel)
    push_cast at this; exact this
  obtain ⟨f2, v2⟩ : Fin64 (d64 wQL2H10) ∧
      val (d64 wQL2H10) = ((5422874305198591 : ℕ) : ℝ) / 2 ^ (11 + 52) := by
    have := of_decodes (w := wQL2H10) (q := 5422874305198591 / 2 ^ 63) (by decide +kernel)
    push_cast at this; exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨fS, vS⟩ := wSH52_spec
  obtain ⟨Λ, hΛ, l1, l2, hH, hinv⟩ := step9
  rw [← hΛ]
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by norm_num) l1
  obtain ⟨n, hn, hnX, -, -, fr, vr, -, -, hz, hbig, hm⟩ := stepRed1 (Λ := Λ) (N := 459300)
    (l := Λ - ((5422874305198591 : ℕ) : ℝ) / 2 ^ (11 + 52)) (M := 5422874305198591) (g := 11)
    (b := 0) hx f1 fS f2 (by rw [vS]; norm_num) v2 (by norm_num) (by norm_num) hΛ0
    (by norm_num at l1 ⊢; linarith only [l1]) (by norm_num at l2 ⊢; linarith only [l2])
    ((pm hxa (by rw [v1]; norm_num [abs_le] : |val (d64 wQInv10)| ≤ 17009 / 10)).trans (by norm_num))
    (by norm_num)
    (by
      rw [show val x * val (d64 wQInv10) - val x / Λ =
        val x * (7480317065143153 / 4398046511104 - 1 / Λ) by rw [v1]; ring]
      exact (pm hxa hinv).trans (by norm_num))
    (by rw [abs_sub_comm]; exact (mul_le_mul_of_nonneg_left hH (by norm_num)).trans (by norm_num))
    (by rw [add_sub_cancel, sub_self, abs_zero]; norm_num)
  rw [add_zero] at hm
  have hz' : |val x - n * Λ| ≤ 293976 / 10 ^ 9 := by
    refine hz.trans ?_
    norm_num at l2 ⊢; linarith only [l2]
  have hrz : val r - (val x - n * Λ) = n * (Λ - ((5422874305198591 : ℕ) : ℝ) / 2 ^ (11 + 52)) := by
    rw [show val r = _ from vr]; ring
  have hrza : |val r - (val x - n * Λ)| ≤ |(n : ℝ)| * (54763 / 10 ^ 25) := by
    rw [hrz, abs_mul, abs_sub_comm Λ]
    exact mul_le_mul_of_nonneg_left hH (abs_nonneg _)
  refine ⟨n, hn.trans (by norm_num), fr, hz', ?_, fun h0 => ?_, fun h0 => ⟨?_, ?_⟩, hm⟩
  · have h1 := abs_le_of_sub hrza
    linarith only [h1, hz', hn]
  · rw [show val r = _ from vr, h0]; simp
  · refine le_trans ?_ (hbig h0)
    norm_num at l1 ⊢; linarith only [l1]
  · refine hrza.trans ?_
    have h1 := abs_le_of_sub hnX
    have h2 : |val x / Λ| ≤ |val x| * (170083 / 100) := by
      rw [abs_div, abs_of_pos hΛ0, div_le_iff₀ hΛ0]
      have := mul_le_mul_of_nonneg_left (by norm_num at l1 ⊢; linarith only [l1] :
        1 ≤ 170083 / 100 * Λ) (abs_nonneg (val x))
      linarith only [this]
    have := abs_nonneg (val x)
    linarith only [h1, h2, this]

/-- **The kernel** is within `2^9` ulp on `2^-54 ≤ |x| < 270`. -/
theorem ker910_ok {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {x : Binary64} (hx : Fin64 x) (hxl : 1 / 2 ^ 54 ≤ |val x|)
    (hxa : |val x| < 270) :
    Fin64 (ExecFloat.Binary.fma ((ker910 T).T x) ((ker910 T).Q x)
        ((ker910 T).T x - d64 wOne64)) ∧
      |val (ExecFloat.Binary.fma ((ker910 T).T x) ((ker910 T).Q x)
          ((ker910 T).T x - d64 wOne64)) - e10m1 (val x)| ≤
        2 ^ (9 : ℤ) * ulp (e10m1 (val x)) := by
  obtain ⟨n, hn, fr, hz, hr, h0, h1, hmod⟩ := red910 hx hxa.le
  have hnZ : |n| ≤ 459301 := by rw [← Int.cast_abs] at hn; exact_mod_cast hn
  obtain ⟨n1, n2⟩ := abs_le.1 hnZ
  obtain ⟨k, j, hj, hnk, ft, -, vt, -⟩ := quickT_entry hT _ n (by omega) (by omega) hmod
  obtain ⟨fq, hq⟩ := ker910Q_spec fr hr
  obtain ⟨l1, l2⟩ := ln10_lohi
  have hL0 : 0 < Real.log 10 := lt_of_lt_of_le (by norm_num) l1
  have hLa : |Real.log 10| = Real.log 10 := abs_of_pos hL0
  have hUa : |val x * Real.log 10| = |val x| * Real.log 10 := by rw [abs_mul, hLa]
  have hx0 := abs_nonneg (val x)
  have hU1 := mul_le_mul_of_nonneg_left l1 hx0
  have hU2 := mul_le_mul_of_nonneg_left l2 hx0
  unfold e10m1
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 10)]
  refine (rough_fin (κ := 940 / 10 ^ 20)
    (z := (val x - n * (Real.log 2 / (512 * Real.log 10))) * Real.log 10) hT hl hj (by omega) ft fq vt
    ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) ?_ hq).1
  · have hxe : val x * Real.log 10 = ((k : ℝ) + (j : ℝ) / 512) * Real.log 2 +
        (val x - n * (Real.log 2 / (512 * Real.log 10))) * Real.log 10 := by
      have : (n : ℝ) = 512 * k + j := by rw [hnk]; push_cast; ring
      rw [this]; field_simp; ring
    rw [hxe, Real.exp_add, ← Mathri.Real.two_rpow_eq, Mathri.Real.two_rpow_add,
      Mathri.Real.two_rpow_int]
  · exact (pm hz (hLa.le.trans l2)).trans (by norm_num)
  · by_cases hn0 : n = 0
    · exact .inl ⟨by rw [hn0]; simp, by rw [h0 hn0, hn0]; simp⟩
    · obtain ⟨g1, g2⟩ := h1 hn0
      refine .inr ⟨?_, ?_⟩
      · rw [hUa]; linarith only [g1, hU1]
      · rw [← sub_mul, hUa]
        refine (pm g2 (hLa.le.trans l2)).trans ?_
        linarith only [hU1, hx0]
  · rw [hUa]; linarith only [hU1, hxl]
  · rw [hUa]; linarith only [hU2, hxa]

/-! ## The program -/

/-- The words of `2^-54` and `270`. -/
def quick10mLoP9 : BitVec 64 := 0x3c90000000000000#64
def quick10mHiP9 : BitVec 64 := 0x4070e00000000000#64

private theorem rngP9 : M1Rng quick10mLoP9 quick10mHiP9 (1 / 2 ^ 54) 270 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3c90000000000000 = 1 / 2 ^ 54; unfold wordAbs; norm_num
  · change wordAbs 0x4070e00000000000 = 270; unfold wordAbs; norm_num

/-- **`exp10m1_p9`**, given a faithful slow path. -/
theorem quick10mP9_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {slow : Fn1D} (hS : Exp10m1Spec64 slow.run 0) (name : String) :
    Exp10m1Spec64 (m1PFn (ker910 T) quick10mLoP9 quick10mHiP9 slow name).run 9 := by
  rw [funext (m1PFn_run (ker910 T) quick10mLoP9 quick10mHiP9 name · slow)]
  obtain ⟨hin, hhi, hnan, hinf, hninf, h0⟩ := hS
  have h : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 2 ^ 54 ∨ 270 ≤ |val x|) →
      m1PF (ker910 T) quick10mLoP9 quick10mHiP9 slow.run x = slow.run x := fun x hx =>
    m1Shell_out rngP9 _ _ hx
  refine ⟨fun x hx h1024 => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h1 => ?_⟩
  · unfold m1PF
    rcases m1Shell rngP9 (fun x => ExecFloat.Binary.fma ((ker910 T).T x) ((ker910 T).Q x)
      ((ker910 T).T x - d64 wOne64)) slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]; exact ker910_ok hT hl hx hxl hxa
    · rw [he]; exact close_mono (hin x hx h1024) (by norm_num)
  · rw [h x (fun _ => .inr (le_abs.2 (.inl (by
      by_contra hc
      have h2 : (10 : ℝ) ^ val x ≤ 10 ^ (270 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hc])
      unfold e10m1 at h1
      rw [show (270 : ℝ) = ((270 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
      norm_num at h1 h2; linarith only [h1, h2]))))]
    exact hhi x hx h1
  · rw [h x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [h inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [h ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [h x (fun _ => .inl (by rw [h1, abs_zero]; norm_num))]; exact h0 x hx h1

end Mathri.Exp10m1
