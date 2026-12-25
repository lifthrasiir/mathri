/-
The kernel of the `p9` tier of the binary64 `expm1` (`Mathri.Expm1.M1Ker`):

    s = fma(x, INV, SH);  k = s - SH        INV ≈ 512/log 2, SH = 1.5·2^52
    r = fma(-k, L2H, x)                     x - k·RN(log 2/512) exactly, within 2^-54.7·|x| of x - k·log 2/512
    t                                       RN(2^(k/512)), from the word of s
    q = fma(r², fma(r, fma(r, C4, C3), 1/2), r)

`fma(t, q, t - 1)` is within `2^9` ulp of `e^x - 1` for `2^-54 ≤ |x| < 620` (`ker9E_ok`), and `mathri_expm1_p9`
runs it there (`quickMP9_spec`). No axiom.
-/
module

public import Mathri.Exp.F64.CR.QuickFn
public import Mathri.Expm1.F64.P9.Rough
public import Mathri.Expm1.Spec
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp.F64.CR.QuickRed
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp.F64.Red
import Mathri.Exp2.F64.CR.Quick
import Mathri.Expm1.F64.M1End
import Mathri.Expm1.F64.P9.Poly
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.Real.Exp
import Mathri.Promise

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `q ≈ e^r - 1`. -/
def ker9QF (r : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (r * r)
    (ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (d64 wQC4) (d64 wQC3)) (d64 wQC2)) r

/-- The kernel as a program. -/
def ker9E (T : List (BitVec 64)) : M1Ker where
  -- [q, r2, t, i, v, r, k, s, x]
  Γ := [.f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64]
  t := .succ (.succ .zero)
  q := .zero
  x := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  ir := fun c =>
    -- s: [s, x]
    .note (.rem "Reduction: x = k*log(2)/512 + r, k an integer.") <|
    .note (.rem "k is in the low bits of s = x*512/log 2 + 1.5*2^52.") <|
    .let_ "s" (.fma64 (v# 0) (.f64 wQInv) (.f64 wSH52))
    -- k: [k, s, x]
    (.let_ "k" (.sub64 (v# 0) (.f64 wSH52))
    -- r: [r, k, s, x]
    (.let_ "r" (.fma64 (.neg64 (v# 0)) (.f64 wQL2H) (v# 2))
    -- v: [v, r, k, s, x]
    (.let_ "v" (.bits64 (v# 2))
      (tab1IR T
        -- r2: [r2, t, i, v, r, k, s, x]
        (.note (.rem "\nq = e^r - 1, so that e^x - 1 = (t - 1) + t*q.") <|
          .let_ "r2" (.mul64 (v# 3) (v# 3))
        -- q: [q, r2, t, i, v, r, k, s, x]
        (.let_ "q" (.fma64 (v# 0) (.fma64 (v# 4) (.fma64 (v# 4) (.f64 wQC4) (.f64 wQC3)) (.f64 wQC2)) (v# 4))
          c))))))
  env := fun x =>
    let s := ExecFloat.Binary.fma x (d64 wQInv) (d64 wSH52)
    let k := s - d64 wSH52
    let r := ExecFloat.Binary.fma (-k) (d64 wQL2H) x
    let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
    .cons (ker9QF r) (.cons (r * r) (.cons (quickTF T v) (.cons ((v &&& 511#64) <<< 1) (.cons v
      (.cons r (.cons k (.cons s (.cons x .nil))))))))
  ir_eval := fun _ _ => rfl
  x_get := fun _ => rfl

/-! ## The polynomial -/

private theorem wC_spec : (Fin64 (d64 wQC2) ∧ val (d64 wQC2) = 1 / 2) ∧
    (Fin64 (d64 wQC3) ∧ val (d64 wQC3) = 750599952838479 / 4503599627370496) ∧
    (Fin64 (d64 wQC4) ∧ val (d64 wQC4) = 6004799503160661 / 144115188075855872) := by
  have h2 := of_decodes (w := wQC2) (q := 1 / 2) (by decide +kernel)
  have h3 := of_decodes (w := wQC3) (q := 750599952838479 / 4503599627370496) (by decide +kernel)
  have h4 := of_decodes (w := wQC4) (q := 6004799503160661 / 144115188075855872) (by decide +kernel)
  push_cast at h2 h3 h4
  exact ⟨h2, h3, h4⟩

private theorem ker9Q_spec {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 678 / 10 ^ 6) :
    Fin64 (ker9QF r) ∧
      |val (ker9QF r) - (Real.exp (val r) - 1)| ≤ 9 / 10 / 2 ^ 47 * |val r| + 1 / 2 ^ 190 := by
  obtain ⟨⟨f2, v2⟩, ⟨f3, v3⟩, ⟨f4, v4⟩⟩ := wC_spec
  have b2 : |val (d64 wQC2)| ≤ 1 / 2 := by rw [v2]; norm_num
  have b3 : |val (d64 wQC3)| ≤ 1 / 5 := by rw [v3]; norm_num [abs_le]
  have b4 : |val (d64 wQC4)| ≤ 1 / 20 := by rw [v4]; norm_num [abs_le]
  obtain ⟨gw, ew, aw⟩ := rn_mul fr fr hr hr (by norm_num)
  obtain ⟨ga, ea, aa⟩ := rn_fma fr f4 f3 hr b4 b3 (by norm_num)
  obtain ⟨gp, ep, ap⟩ := rn_fma fr ga f2 hr aa b2 (by norm_num)
  obtain ⟨gq, eq, -⟩ := rn_fma gw gp fr aw ap hr (by norm_num)
  refine ⟨gq, ?_⟩
  rw [v4, v3, u_val] at ea
  rw [v2, u_val] at ep
  rw [u_val] at ew eq
  have hη := η_le
  unfold ker9QF
  set w := r * r
  set a := ExecFloat.Binary.fma r (d64 wQC4) (d64 wQC3)
  set p := ExecFloat.Binary.fma r a (d64 wQC2)
  set q := ExecFloat.Binary.fma w p r
  obtain ⟨R, hR⟩ : ∃ R, R = val r := ⟨_, rfl⟩
  rw [← hR] at hr ea ep ew eq ⊢
  set c3 : ℝ := 750599952838479 / 4503599627370496 with hc3
  set c4 : ℝ := 6004799503160661 / 144115188075855872 with hc4
  have c3a : |c3| ≤ 17 / 100 := by rw [hc3]; norm_num [abs_le]
  have c4a : |c4| ≤ 5 / 100 := by rw [hc4]; norm_num [abs_le]
  have hA : |R * c4 + c3| ≤ 18 / 100 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr c4a) c3a).trans (by norm_num))
  have ea' : |val a - (R * c4 + c3)| ≤ 1 / 2 ^ 55 := by linarith only [ea, hA, hη]
  have ha : |val a| ≤ 2 / 10 := (abs_le_of_sub ea').trans (by linarith only [hA])
  have hP : |R * val a + 1 / 2| ≤ 51 / 100 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr ha) (by norm_num [abs_of_pos] : |(1 / 2 : ℝ)| ≤ 1 / 2)).trans
      (by norm_num))
  have ep' : |val p - (R * val a + 1 / 2)| ≤ 1 / 2 ^ 53 := by linarith only [ep, hP, hη]
  have hp : |val p| ≤ 52 / 100 := (abs_le_of_sub ep').trans (by linarith only [hP])
  have eP : |val p - (1 / 2 + R * (c3 + R * c4))| ≤ 2 / 2 ^ 53 := by
    rw [show val p - (1 / 2 + R * (c3 + R * c4)) =
      (val p - (R * val a + 1 / 2)) + R * (val a - (R * c4 + c3)) by ring]
    refine (abs_add_le _ _).trans ((add_le_add ep' (pm hr ea')).trans (by norm_num))
  have hRR : |R * R| ≤ 678 / 10 ^ 6 * |R| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  have hR0 := abs_nonneg R
  have ew' : |val w - R * R| ≤ 1 / 2 ^ 63 * |R| + 1 / 2 ^ 200 := by
    linarith only [ew, hRR, hη, hR0]
  have hwa : |val w| ≤ 679 / 10 ^ 6 * |R| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub ew'; linarith only [this, hRR, hR0]
  -- `w·p + R` against the polynomial
  have m1 := pm ew' hp
  have m2 := pm hRR eP
  have e1 : |(val w * val p + R) - R * (1 + 1 / 2 * R + c3 * R ^ 2 + c4 * R ^ 3)| ≤
      1 / 2 ^ 60 * |R| + 1 / 2 ^ 200 := by
    rw [show (val w * val p + R) - R * (1 + 1 / 2 * R + c3 * R ^ 2 + c4 * R ^ 3) =
      (val w - R * R) * val p + R * R * (val p - (1 / 2 + R * (c3 + R * c4))) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [m1, m2, hR0]
  have hwp : |val w * val p + R| ≤ 1002 / 1000 * |R| + 1 / 2 ^ 200 := by
    refine (abs_add_le _ _).trans ?_
    have := pm hwa hp
    linarith only [this, hR0]
  have hs := rel_poly (r := R) (T := 1) (R := 678 / 10 ^ 6) (c1 := 1) (c2 := 1 / 2) (c3 := c3) (c4 := c4)
    (d1 := 0) (d2 := 0) (d3 := 4 / 10 ^ 9) (d4 := 1 / 10 ^ 9) (A := 45 / 10 ^ 16) hr (by norm_num)
    (by rw [mul_one]; exact hr.trans (by norm_num)) (by norm_num) (by norm_num)
    (by rw [hc3]; norm_num [abs_le]) (by rw [hc4]; norm_num [abs_le]) (by norm_num)
  rw [mul_one] at hs
  have a1 := abs_add_le (val q - (val w * val p + R))
    ((val w * val p + R) - R * (1 + 1 / 2 * R + c3 * R ^ 2 + c4 * R ^ 3))
  have a2 := abs_add_le ((val q - (val w * val p + R)) +
    ((val w * val p + R) - R * (1 + 1 / 2 * R + c3 * R ^ 2 + c4 * R ^ 3)))
    (R * (1 + 1 / 2 * R + c3 * R ^ 2 + c4 * R ^ 3) - (Real.exp R - 1))
  rw [show (val q - (val w * val p + R)) +
    ((val w * val p + R) - R * (1 + 1 / 2 * R + c3 * R ^ 2 + c4 * R ^ 3)) +
    (R * (1 + 1 / 2 * R + c3 * R ^ 2 + c4 * R ^ 3) - (Real.exp R - 1)) =
    val q - (Real.exp R - 1) by ring] at a2
  linarith only [a1, a2, e1, eq, hwp, hs, hη, hR0]

/-! ## The reduction -/

/-- The reduction in one step. -/
theorem red9 {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 620) :
    let s := ExecFloat.Binary.fma x (d64 wQInv) (d64 wSH52)
    let r := ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2H) x
    ∃ n : ℤ, |(n : ℝ)| ≤ 458001 ∧ Fin64 r ∧
      |val x - n * (Real.log 2 / 512)| ≤ 67691 / 10 ^ 8 ∧ |val r| ≤ 678 / 10 ^ 6 ∧
      (n = 0 → val r = val x) ∧
      (n ≠ 0 → 6768 / 10 ^ 7 ≤ |val x| ∧
        |val r - (val x - n * (Real.log 2 / 512))| ≤ 336 / 10 ^ 19 * (|val x| + 7 / 10 ^ 4)) ∧
      (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + n := by
  intro s r
  obtain ⟨f1, v1⟩ : Fin64 (d64 wQInv) ∧ val (d64 wQInv) = 3248660424278399 / 4398046511104 := by
    have := of_decodes (w := wQInv) (q := 3248660424278399 / 4398046511104) (by decide +kernel)
    push_cast at this; exact this
  obtain ⟨f2, v2⟩ : Fin64 (d64 wQL2H) ∧
      val (d64 wQL2H) = ((6243314768165359 : ℕ) : ℝ) / 2 ^ (10 + 52) := by
    have := of_decodes (w := wQL2H) (q := 6243314768165359 / 4611686018427387904) (by decide +kernel)
    push_cast at this; exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨fS, vS⟩ := wSH52_spec
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  set L := Real.log 2
  have l1' : (235865763225513294137944142764154484399 / 2 ^ 128 : ℝ) ≤ L := by
    have := l1; unfold Mathri.Real.ln2Lo at this; push_cast at this; exact this
  have l2' : L ≤ (235865763225513294137944142764154484401 / 2 ^ 128 : ℝ) := by
    have := l2; unfold Mathri.Real.ln2Hi at this; push_cast at this; exact this
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) l1'
  have hinv : |3248660424278399 / 4398046511104 - 1 / (L / 512)| ≤ 1 / 2 ^ 42 := by
    rw [one_div_div, abs_le]
    constructor
    · have : 512 / L ≤ 3248660424278399 / 4398046511104 + 1 / 2 ^ 42 := by
        rw [div_le_iff₀ hL0]; norm_num at l1' ⊢; linarith only [l1']
      linarith only [this]
    · have : 3248660424278399 / 4398046511104 - 1 / 2 ^ 42 ≤ 512 / L := by
        rw [le_div_iff₀ hL0]; norm_num at l2' ⊢; linarith only [l2']
      linarith only [this]
  have hH : |((6243314768165359 : ℕ) : ℝ) / 2 ^ (10 + 52) - L / 512| ≤ 45294 / 10 ^ 24 := by
    rw [abs_le]; constructor <;> norm_num at l1' l2' ⊢ <;> linarith only [l1', l2']
  obtain ⟨n, hn, hnX, -, -, fr, vr, -, -, hz, hbig, hm⟩ := stepRed1 (Λ := L / 512) (N := 458000)
    (l := L / 512 - ((6243314768165359 : ℕ) : ℝ) / 2 ^ (10 + 52)) (M := 6243314768165359) (g := 10)
    (b := 0) hx f1 fS f2 (by rw [vS]; norm_num) v2 (by norm_num) (by norm_num) (by positivity)
    (by norm_num at l1' ⊢; linarith only [l1']) (by norm_num at l2' ⊢; linarith only [l2'])
    ((pm hxa (by rw [v1]; norm_num [abs_le] : |val (d64 wQInv)| ≤ 7386631 / 10000)).trans (by norm_num))
    (by norm_num)
    (by
      rw [show val x * val (d64 wQInv) - val x / (L / 512) =
        val x * (3248660424278399 / 4398046511104 - 1 / (L / 512)) by rw [v1]; ring]
      exact (pm hxa hinv).trans (by norm_num))
    (by rw [abs_sub_comm]; exact (mul_le_mul_of_nonneg_left hH (by norm_num)).trans (by norm_num))
    (by rw [add_sub_cancel, sub_self, abs_zero]; norm_num)
  rw [add_zero] at hm
  have hz' : |val x - n * (L / 512)| ≤ 67691 / 10 ^ 8 := by
    refine hz.trans ?_
    norm_num at l2' ⊢; linarith only [l2']
  have hrz : val r - (val x - n * (L / 512)) =
      n * (L / 512 - ((6243314768165359 : ℕ) : ℝ) / 2 ^ (10 + 52)) := by
    rw [show val r = _ from vr]; ring
  have hrza : |val r - (val x - n * (L / 512))| ≤ |(n : ℝ)| * (45294 / 10 ^ 24) := by
    rw [hrz, abs_mul, abs_sub_comm (L / 512)]
    exact mul_le_mul_of_nonneg_left hH (abs_nonneg _)
  refine ⟨n, hn.trans (by norm_num), fr, hz', ?_, fun h0 => ?_, fun h0 => ⟨?_, ?_⟩, hm⟩
  · have h1 := abs_le_of_sub hrza
    linarith only [h1, hz', hn]
  · rw [show val r = _ from vr, h0]; simp
  · refine le_trans ?_ (hbig h0)
    norm_num at l1' ⊢; linarith only [l1']
  · refine hrza.trans ?_
    have h1 := abs_le_of_sub hnX
    have h2 : |val x / (L / 512)| ≤ |val x| * (73866305 / 10 ^ 5) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < L / 512), div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (by norm_num at l1' ⊢; linarith only [l1'] :
        1 ≤ 73866305 / 10 ^ 5 * (L / 512)) (abs_nonneg (val x))
      linarith only [this]
    have := abs_nonneg (val x)
    linarith only [h1, h2, this]

/-- **The kernel** is within `2^9` ulp on `2^-54 ≤ |x| < 620`. -/
theorem ker9E_ok {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {x : Binary64} (hx : Fin64 x) (hxl : 1 / 2 ^ 54 ≤ |val x|)
    (hxa : |val x| < 620) :
    Fin64 (ExecFloat.Binary.fma ((ker9E T).T x) ((ker9E T).Q x) ((ker9E T).T x - d64 wOne64)) ∧
      |val (ExecFloat.Binary.fma ((ker9E T).T x) ((ker9E T).Q x) ((ker9E T).T x - d64 wOne64)) -
        (Real.exp (val x) - 1)| ≤ 2 ^ (9 : ℤ) * ulp (Real.exp (val x) - 1) := by
  obtain ⟨n, hn, fr, hz, hr, h0, h1, hmod⟩ := red9 hx hxa.le
  have hnZ : |n| ≤ 458001 := by rw [← Int.cast_abs] at hn; exact_mod_cast hn
  obtain ⟨n1, n2⟩ := abs_le.1 hnZ
  obtain ⟨k, j, hj, hnk, ft, -, vt, -⟩ := quickT_entry hT _ n (by omega) (by omega) hmod
  obtain ⟨fq, hq⟩ := ker9Q_spec fr hr
  refine (rough_fin (κ := 336 / 10 ^ 19) hT hl hj (by omega) ft fq vt (quickExp rfl hnk) hz ?_
    (le_trans (by norm_num) hxl) (by norm_num) (by norm_num) (by linarith only [hxa]) hq).1
  by_cases hn0 : n = 0
  · exact .inl ⟨by rw [hn0]; simp, by rw [h0 hn0, hn0]; simp⟩
  · exact .inr (h1 hn0)

/-! ## The program -/

/-- The words of `2^-54` and `620`. -/
def quickMLoP9 : BitVec 64 := 0x3c90000000000000#64
def quickMHiP9 : BitVec 64 := 0x4083600000000000#64

private theorem rngP9 : M1Rng quickMLoP9 quickMHiP9 (1 / 2 ^ 54) 620 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3c90000000000000 = 1 / 2 ^ 54; unfold wordAbs; norm_num
  · change wordAbs 0x4083600000000000 = 620; unfold wordAbs; norm_num

/-- **`expm1_p9`**, given a faithful slow path. -/
theorem quickMP9_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {slow : Fn1D} (hS : Expm1Spec64 slow.run 0) (name : String) :
    Expm1Spec64 (m1PFn (ker9E T) quickMLoP9 quickMHiP9 slow name).run 9 := by
  rw [funext (m1PFn_run (ker9E T) quickMLoP9 quickMHiP9 name · slow)]
  obtain ⟨hin, hhi, hnan, hinf, hninf, h0⟩ := hS
  have h : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 2 ^ 54 ∨ 620 ≤ |val x|) →
      m1PF (ker9E T) quickMLoP9 quickMHiP9 slow.run x = slow.run x := fun x hx =>
    m1Shell_out rngP9 _ _ hx
  refine ⟨fun x hx h1024 => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h1 => ?_⟩
  · unfold m1PF
    rcases m1Shell rngP9 (fun x => ExecFloat.Binary.fma ((ker9E T).T x) ((ker9E T).Q x)
      ((ker9E T).T x - d64 wOne64)) slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]; exact ker9E_ok hT hl hx hxl hxa
    · rw [he]; exact close_mono (hin x hx h1024) (by norm_num)
  · rw [h x (fun _ => .inr (le_abs.2 (.inl (by
      have := Real.log_two_gt_d9; linarith only [this, h1]))))]
    exact hhi x hx h1
  · rw [h x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [h inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [h ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [h x (fun _ => .inl (by rw [h1, abs_zero]; norm_num))]; exact h0 x hx h1

end Mathri.Expm1
