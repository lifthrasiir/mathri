/-
The kernel of the `p9` tier of the binary64 `exp2m1` (`Mathri.Expm1.M1Ker`):

    s = x + SH;  r = x - (s - SH)           SH = 1.5·2^43: r = x - k/512 exactly, |r| ≤ 2^-10
    t                                       RN(2^(k/512)), from the word of s
    P = fma(r², fma(r, C4, C3), fma(r, C2, C1));  q = r·P

`fma(t, q, t - 1)` is within `2^9` ulp of `2^x - 1` for `2^-54 ≤ |x| < 900` (`ker92_ok`), and
`mathri_exp2m1_p9` runs it there (`quick2P9_spec`). No axiom.
-/
module

public import Mathri.Exp2.F64.CR.Quick
public import Mathri.Exp2m1.Spec
public import Mathri.Expm1.F64.P9.Rough
import Mathri.Exp2.F64.CR.QuickRed
import Mathri.Expm1.F64.M1End
import Mathri.Expm1.F64.P9.Poly
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.Real.Exp2
import Mathri.Promise

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Expm1 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel as a program. -/
def ker92 (W : QuickWords) (T : List (BitVec 64)) : M1Ker where
  -- [q, P, r2, t, i, v, r, s, x]
  Γ := [.f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64]
  t := .succ (.succ (.succ .zero))
  q := .zero
  x := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  ir := fun c =>
    -- s: [s, x]
    .note (.rem "Reduction: x = k/512 + r, k an integer.") <|
    .note (.rem "k is in the low bits of s = x + 1.5*2^43. r is exact.") <|
    .let_ "s" (.add64 (v# 0) (.f64 wSH43))
    -- r: [r, s, x]
    (.let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH43)))
    -- v: [v, r, s, x]
    (.let_ "v" (.bits64 (v# 1))
      (tab1IR T
        -- r2: [r2, t, i, v, r, s, x]
        (.note (.rem "\nq = r*P(r), with r*P(r) = 2^r - 1.") <|
          .note (.rem "2^x - 1 = (t - 1) + t*q.") <|
          .let_ "r2" (.mul64 (v# 3) (v# 3))
        -- P: [P, r2, t, i, v, r, s, x]
        (.let_ "P" (.fma64 (v# 0) (.fma64 (v# 4) (.f64 W.wC4) (.f64 W.wC3))
            (.fma64 (v# 4) (.f64 W.wC2) (.f64 W.wC1)))
        -- q: [q, P, r2, t, i, v, r, s, x]
        (.let_ "q" (.mul64 (v# 5) (v# 0)) c))))))
  env := fun x =>
    let s := x + d64 wSH43
    let r := x - (s - d64 wSH43)
    let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
    .cons (r * quickPF W r) (.cons (quickPF W r) (.cons (r * r) (.cons (quickTF T v)
      (.cons ((v &&& 511#64) <<< 1) (.cons v (.cons r (.cons s (.cons x .nil))))))))
  ir_eval := fun _ _ => rfl
  x_get := fun _ => rfl

private theorem ker92Q_spec {W : QuickWords} {T0 : List (BitVec 64)}
    (hI : QuickInst W T0 (6243314768165359 / 9007199254740992) (8655072057804175 / 36028797018963968)
      (7998985218462123 / 144115188075855872) (5544473941134967 / 576460752303423488))
    {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 1 / 1024) :
    Fin64 (r * quickPF W r) ∧ |val (r * quickPF W r) - (Real.exp (val r * Real.log 2) - 1)| ≤
      9 / 10 / 2 ^ 47 * |val r * Real.log 2| + 1 / 2 ^ 190 := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hdec
  have w1 := of_decodes d1
  have w2 := of_decodes d2
  have w3 := of_decodes d3
  have w4 := of_decodes d4
  push_cast at w1 w2 w3 w4
  obtain ⟨gp, eP, aP⟩ := rough_PF fr (hr.trans (by norm_num)) w1 w2 w3 w4 (by norm_num [abs_of_pos])
    (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
  obtain ⟨gq, eq⟩ := rough_mul fr gp (hr.trans (by norm_num)) aP eP
  refine ⟨gq, ?_⟩
  obtain ⟨a, b⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at a; unfold Mathri.Real.ln2Hi at b
  push_cast at a b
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
  have hs := rel_poly (r := val r) (T := L) (R := 1 / 1024) (d1 := 6 / 10 ^ 17) (d2 := 1 / 10 ^ 16)
    (d3 := 12 / 10 ^ 10) (d4 := 1 / 10 ^ 16) (A := 262 / 10 ^ 17) hr
    (by rw [hLa]; linarith only [l2])
    ((pm hr (hLa.le.trans l2)).trans (by norm_num))
    (c1 := 6243314768165359 / 9007199254740992) (c2 := 8655072057804175 / 36028797018963968)
    (c3 := 7998985218462123 / 144115188075855872) (c4 := 5544473941134967 / 576460752303423488)
    (by rw [abs_le]; constructor <;> norm_num at l1 l2 ⊢ <;> linarith only [l1, l2])
    (by rw [abs_le]; constructor <;> norm_num at p2 p2' ⊢ <;> linarith only [p2, p2'])
    (by rw [abs_le]; constructor <;> norm_num at p3 p3' ⊢ <;> linarith only [p3, p3'])
    (by rw [abs_le]; constructor <;> norm_num at p4 p4' ⊢ <;> linarith only [p4, p4'])
    (by rw [hLa]; norm_num at l2 ⊢; linarith only [l2])
  have a1 := abs_sub_le (val (r * quickPF W r)) (val r * (6243314768165359 / 9007199254740992 +
    8655072057804175 / 36028797018963968 * val r + 7998985218462123 / 144115188075855872 * val r ^ 2 +
    5544473941134967 / 576460752303423488 * val r ^ 3)) (Real.exp (val r * L) - 1)
  have hrL : |val r * L| = L * |val r| := by rw [abs_mul, hLa, mul_comm]
  have hm := mul_le_mul_of_nonneg_right l1 (abs_nonneg (val r))
  have h0 := abs_nonneg (val r)
  rw [hrL]
  linarith only [a1, eq, hs, hm, h0]

/-- **The kernel** is within `2^9` ulp on `2^-54 ≤ |x| < 900`. -/
theorem ker92_ok {W : QuickWords} {T : List (BitVec 64)}
    (hI : QuickInst W T (6243314768165359 / 9007199254740992) (8655072057804175 / 36028797018963968)
      (7998985218462123 / 144115188075855872) (5544473941134967 / 576460752303423488))
    (hl : tailOK T = true) {x : Binary64} (hx : Fin64 x) (hxl : 1 / 2 ^ 54 ≤ |val x|)
    (hxa : |val x| < 900) :
    Fin64 (ExecFloat.Binary.fma ((ker92 W T).T x) ((ker92 W T).Q x)
        ((ker92 W T).T x - d64 wOne64)) ∧
      |val (ExecFloat.Binary.fma ((ker92 W T).T x) ((ker92 W T).Q x)
          ((ker92 W T).T x - d64 wOne64)) - ((2 : ℝ) ^ val x - 1)| ≤
        2 ^ (9 : ℤ) * ulp ((2 : ℝ) ^ val x - 1) := by
  obtain ⟨n, -, -, hrf, hrv, hnX, hmod⟩ := quickRed hx (hxa.trans (by norm_num))
  have hn : |n| ≤ 460800 := by
    have h1 := abs_sub_abs_le_abs_sub ((n : ℝ) / 512) (val x)
    rw [abs_sub_comm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 512)] at h1
    have h2 : |(n : ℝ)| < 460801 := by linarith only [h1, hnX, hxa]
    rw [← Int.cast_abs] at h2
    have : |n| < 460801 := by exact_mod_cast h2
    omega
  obtain ⟨hn1, hn2⟩ := abs_le.1 hn
  obtain ⟨k, j, hj, hnk, ft, -, vt, -⟩ := quickT_entry hI.tab _ n (by omega) (by omega) hmod
  have hr : |val (x - (x + d64 wSH43 - d64 wSH43))| ≤ 1 / 1024 := by rw [hrv]; exact hnX
  obtain ⟨fq, hq⟩ := ker92Q_spec hI hrf hr
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  rw [Mathri.Real.two_rpow_eq]
  have hUa : |val x * Real.log 2| = |val x| * Real.log 2 := by rw [abs_mul, abs_of_pos hL0]
  refine (rough_fin (κ := 0) (z := (val x - n / 512) * Real.log 2) hI.tab hl hj (by omega) ft fq vt ?_ ?_
    ?_ ?_ (le_refl _) (by norm_num) (by rw [zero_mul]; norm_num) hq).1
  · have hxe : val x * Real.log 2 = ((k : ℝ) + (j : ℝ) / 512) * Real.log 2 +
        (val x - n / 512) * Real.log 2 := by
      have : (n : ℝ) = 512 * k + j := by rw [hnk]; push_cast; ring
      rw [this]; ring
    rw [hxe, Real.exp_add, ← Mathri.Real.two_rpow_eq, Mathri.Real.two_rpow_add,
      Mathri.Real.two_rpow_int]
  · refine (pm hnX (abs_of_pos hL0).le).trans ?_
    linarith only [hL2]
  · by_cases hn0 : n = 0
    · exact .inl ⟨by rw [hn0]; simp, by rw [hrv]⟩
    · refine .inr ⟨?_, by rw [hrv, sub_self, abs_zero, zero_mul]⟩
      have hn1' : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
      have h1 := abs_sub_abs_le_abs_sub ((n : ℝ) / 512) (val x)
      rw [abs_sub_comm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 512)] at h1
      have h2 : 1 / 1024 ≤ |val x| := by linarith only [h1, hn1', hnX]
      rw [hUa]
      have := mul_le_mul h2 hL1.le (by norm_num) (abs_nonneg _)
      refine le_trans ?_ this
      norm_num
  · rw [hUa]
    have := mul_le_mul hxl hL1.le (by norm_num) (abs_nonneg _)
    refine le_trans ?_ this
    norm_num

/-! ## The program -/

/-- The words of `2^-54` and `900`. -/
def quick2LoP9 : BitVec 64 := 0x3c90000000000000#64
def quick2HiP9 : BitVec 64 := 0x408c200000000000#64

private theorem rngP9 : M1Rng quick2LoP9 quick2HiP9 (1 / 2 ^ 54) 900 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3c90000000000000 = 1 / 2 ^ 54; unfold wordAbs; norm_num
  · change wordAbs 0x408c200000000000 = 900; unfold wordAbs; norm_num

/-- **`exp2m1_p9`**, given a faithful slow path. -/
theorem quick2P9_spec {W : QuickWords} {T : List (BitVec 64)}
    (hI : QuickInst W T (6243314768165359 / 9007199254740992) (8655072057804175 / 36028797018963968)
      (7998985218462123 / 144115188075855872) (5544473941134967 / 576460752303423488))
    (hl : tailOK T = true) {slow : Fn1D} (hS : Exp2m1Spec64 slow.run 0) (name : String) :
    Exp2m1Spec64 (m1PFn (ker92 W T) quick2LoP9 quick2HiP9 slow name).run 9 := by
  rw [funext (m1PFn_run (ker92 W T) quick2LoP9 quick2HiP9 name · slow)]
  obtain ⟨hin, hhi, hnan, hinf, hninf, h0, h0'⟩ := hS
  have h : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 2 ^ 54 ∨ 900 ≤ |val x|) →
      m1PF (ker92 W T) quick2LoP9 quick2HiP9 slow.run x = slow.run x := fun x hx =>
    m1Shell_out rngP9 _ _ hx
  have z0 : val zero64 = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this.2
  have z1 : val nzero64 = 0 := by
    have := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel); exact_mod_cast this.2
  refine ⟨fun x hx h1024 => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · unfold m1PF
    rcases m1Shell rngP9 (fun x => ExecFloat.Binary.fma ((ker92 W T).T x) ((ker92 W T).Q x)
      ((ker92 W T).T x - d64 wOne64)) slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]; exact ker92_ok hI hl hx hxl hxa
    · rw [he]; exact close_mono (hin x hx h1024) (by norm_num)
  · rw [h x (fun _ => .inr (le_abs.2 (.inl (by linarith only [h1]))))]; exact hhi x hx h1
  · rw [h x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [h inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [h ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [h zero64 (fun _ => .inl (by rw [z0, abs_zero]; norm_num))]; exact h0
  · rw [h nzero64 (fun _ => .inl (by rw [z1, abs_zero]; norm_num))]; exact h0'

end Mathri.Exp2m1
