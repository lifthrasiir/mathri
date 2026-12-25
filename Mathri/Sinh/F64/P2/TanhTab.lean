/-
Proof of `mathri_tanh_p2_tab` (`Mathri.Sinh.F64.P2.TanhTabFn`), with no axiom. With `x = σ·(c + R)`
(`Mathri.Sinh.tqRedW`), `T`, `A` the entries nearest to `tanh c` and `1 - tanh² c`, its correction is
that of `p0` in exact numbers, `A·R·(1 + G)` (`Mathri.Sinh.tq_formula`, `tq_formulaB`), without the low
words of the table. In units of `2^-53·T`: `T` costs 1, the roundings of the correction, at most
`T/40`, `0.4` (`t2_quot`), and that of the sum 1.
-/
module

public import Mathri.Sinh.F64.P2.TanhTabFn
public import Mathri.Sinh.Spec
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.Err
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.Sinh.F64.CR.TanhQuick
import Mathri.Sinh.F64.CR.TanhQuickB
import Mathri.Sinh.F64.CR.TanhQuickBErr
import Mathri.Sinh.F64.CR.TanhQuickErr
import Mathri.Sinh.F64.CR.TanhQuickRed

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The unit of the errors. -/
local notation "e₅₃" => (1 / 9007199254740992 : ℝ)

/-! ## The table's roundings -/

/-- `T` is within half a unit of `T + Tl`, relatively. -/
def tqTlOK (T : List (BitVec 64)) : Bool := (List.range 192).all fun i =>
  match ExecFloat.Binary.toRat? (tqE T i 0), ExecFloat.Binary.toRat? (tqE T i 1) with
  | some a, some b => decide (|b| * 2 ^ 53 ≤ a)
  | _, _ => false

private theorem tqTl_spec {T : List (BitVec 64)} (h : tqTlOK T = true) {i : ℕ} (hi : i < 192) :
    |val (tqE T i 1)| ≤ e₅₃ * val (tqE T i 0) := by
  have h1 := List.all_eq_true.1 h i (List.mem_range.2 hi)
  split at h1
  · next a b ha hb =>
    have h2 := of_decide_eq_true h1
    have h3 : |(b : ℝ)| * 2 ^ 53 ≤ (a : ℝ) := by exact_mod_cast h2
    rw [show val (tqE T i 0) = (a : ℝ) from ExecFloat.Binary.toReal_of_toRat?_eq_some ha,
      show val (tqE T i 1) = (b : ℝ) from ExecFloat.Binary.toReal_of_toRat?_eq_some hb]
    norm_num at h3 ⊢; linarith only [h3]
  · exact absurd h1 (by simp)

/-! ## The correction -/

/-- `1 + G` as the quotient of the polynomials. -/
private theorem one_add_G {T R : ℝ} (hD : 0 < 1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) +
      T * R * (1 + 2 / 21 * R ^ 2)) :
    1 + tqG T R = (1 + 2 / 21 * R ^ 2) / (1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) +
      T * R * (1 + 2 / 21 * R ^ 2)) := by
  unfold tqG
  rw [eq_div_iff hD.ne', add_mul, div_mul_cancel₀ _ hD.ne']; ring

/-- The rounded correction, for `Ts = σ·T` and `r = σ·R`. -/
private theorem t2_quot {Ts A r : Binary64} {σ T R : ℝ} (hσ : σ = 1 ∨ σ = -1) (fTs : Fin64 Ts)
    (fA : Fin64 A) (fr : Fin64 r) (vT : val Ts = σ * T) (vr : val r = σ * R) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (a0 : 0 < val A) (a1 : val A ≤ 1) (hR : |R| ≤ 1 / 4) :
    Fin64 (t2L Ts A r) ∧ |σ * val (t2L Ts A r) - val A * R * (1 + tqG T R)| ≤
      e₅₃ * 13 * (val A * |R|) + 1 / 2 ^ 190 ∧
      |val A * R * (1 + tqG T R)| ≤ 137 / 100 * (val A * |R|) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have s1 : ∀ a : ℝ, |σ * a| = |a| := fun a => by rw [abs_mul, hσa, one_mul]
  obtain ⟨w0, w1, -, hD, hG⟩ := tq_partsB hT0 hT1 hR
  have hra : |val r| ≤ 1 / 4 := by rw [vr, s1]; exact hR
  have hRa := abs_nonneg R
  obtain ⟨fw, -, -⟩ := rn_mul fr fr hra hra (by norm_num)
  have ew := (rnd_lt 4 (by norm_num) ((pm hra hra).trans (by norm_num))).trans
    (show 1 / 2 ^ (4 + 54) + 1 / 2 ^ 200 ≤ e₅₃ / 31 by norm_num)
  rw [← mul_val fw, show val r * val r = R ^ 2 by
    rw [vr, show σ * R * (σ * R) = σ * σ * (R * R) by ring, hσ2]; ring] at ew
  obtain ⟨⟨fP, dP⟩, fQ, dQ⟩ := tqPQ_spec hR fw ew
  unfold t2L t2N
  set P := ExecFloat.Binary.fma (r * r) (d64 tqW1) (d64 wOne64)
  set Q := ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma (r * r) (d64 tqW2) (d64 tqW3)) (d64 wOne64)
  set p : ℝ := 1 + 2 / 21 * R ^ 2 with hp
  set qq : ℝ := 1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) with hqq
  have bp : |p| ≤ 1006 / 1000 := by rw [hp, abs_of_nonneg (by positivity)]; linarith only [w1]
  have bP : |val P| ≤ 1007 / 1000 := by have := abs_le_of_sub dP; linarith only [this, bp]
  have bQ : |val Q| ≤ 103 / 100 := by
    have := abs_le_of_sub dQ
    rw [hqq, abs_of_nonneg (by positivity : 0 ≤ 1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2))] at this
    nlinarith only [this, w0, w1]
  -- `n`
  obtain ⟨fn, en, -⟩ := rn_mul fr fP hra bP (by norm_num)
  have en' := weaken_η en
  set n := r * P
  have dn : |σ * val n - R * p| ≤ e₅₃ * (204 / 100) * |R| + 1 / 2 ^ 200 := by
    rw [show σ * val n - R * p = σ * (val n - val r * val P) + R * (val P - p) by
      rw [vr, mul_sub, show σ * (σ * R * val P) = σ * σ * (R * val P) by ring, hσ2]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [s1]
    have m1 := pm (le_refl |R|) dP
    have m2 : |val r * val P| ≤ |R| * (1007 / 1000) := by
      refine pm ?_ bP; rw [vr, s1]
    linarith only [m1, m2, en', hRa]
  have bRp : |R * p| ≤ |R| * (1006 / 1000) := pm le_rfl bp
  have bn : |val n| ≤ 1007 / 1000 * |R| + 1 / 2 ^ 199 := by
    have := abs_le_of_sub dn; rw [s1] at this; norm_num [-abs_mul] at this ⊢
    linarith only [this, bRp, hRa]
  have bn' : |val n| ≤ 26 / 100 := bn.trans (by norm_num; linarith only [hR])
  have aA : |val A| ≤ val A := (abs_of_pos a0).le
  have hAR : 0 ≤ val A * |R| := mul_nonneg a0.le hRa
  -- `m`
  obtain ⟨fm, em, -⟩ := rn_mul fA fn (aA.trans a1) bn' (by norm_num)
  have em' := weaken_η em
  set m := A * n
  have dm : |σ * val m - val A * (R * p)| ≤ e₅₃ * (306 / 100) * (val A * |R|) + 1 / 2 ^ 198 := by
    rw [show σ * val m - val A * (R * p) = σ * (val m - val A * val n) + val A * (σ * val n - R * p) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [s1]
    have m1 := pm aA dn
    have m2 := pm aA bn
    norm_num [-abs_mul] at m1 m2 em' ⊢; linarith only [m1, m2, em', a1, a0, hAR]
  -- `d`
  have hTa : |val Ts| ≤ 1 := by rw [vT, s1, abs_of_nonneg hT0]; exact hT1
  obtain ⟨fd, ed, -⟩ := rn_fma fTs fn fQ hTa bn' bQ (by norm_num)
  have ed' := weaken_η ed
  set d := ExecFloat.Binary.fma Ts n Q
  have hTn : |val Ts * val n + val Q| ≤ 129 / 100 :=
    (abs_add_le _ _).trans ((add_le_add (pm hTa bn') bQ).trans (by norm_num))
  have dd : |val d - (qq + T * R * p)| ≤ e₅₃ * 3 := by
    rw [show val d - (qq + T * R * p) = (val d - (val Ts * val n + val Q)) + (val Q - qq) +
      T * (σ * val n - R * p) by rw [vT]; ring]
    refine (abs_add_three _ _ _).trans ?_
    have m1 := pm (show |T| ≤ 1 by rw [abs_of_nonneg hT0]; exact hT1) dn
    norm_num [-abs_mul] at m1 ed' dQ ⊢; linarith only [m1, ed', dQ, hTn, hR]
  set D : ℝ := qq + T * R * p with hDd
  have hD0 : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have hd1 : 747 / 1000 ≤ val d := by have := (abs_le.1 dd).1; linarith only [this, hD]
  have hd0 : 0 < val d := by linarith only [hd1]
  -- the quotient
  have hE : val A * R * (1 + tqG T R) = val A * (R * p) / D := by
    rw [one_add_G hD0]; ring
  have hEb : |val A * R * (1 + tqG T R)| ≤ 137 / 100 * (val A * |R|) := by
    have h1 : |1 + tqG T R| ≤ 137 / 100 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hG])
    have h2 := pm (show |val A * R| ≤ val A * |R| by rw [abs_mul, abs_of_pos a0]) h1
    linarith only [h2]
  have bm : |val m| ≤ 1 := by
    have := abs_le_of_sub em'
    have h2 := pm (aA.trans a1) bn'
    norm_num [-abs_mul] at this h2 ⊢; linarith only [this, h2]
  obtain ⟨fl, el, -⟩ := rn_div fm fd bm (by linarith only [hd1]) (by norm_num)
  have el' := weaken_η el
  refine ⟨fl, ?_, hEb⟩
  have key : |σ * (val m / val d) - val A * (R * p) / D| ≤ e₅₃ * (97 / 10) * (val A * |R|) + 1 / 2 ^ 197 := by
    have e : σ * (val m / val d) - val A * (R * p) / D =
        ((σ * val m - val A * (R * p)) - val A * (R * p) / D * (val d - D)) / val d := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    have a := abs_sub (σ * val m - val A * (R * p)) (val A * (R * p) / D * (val d - D))
    have b := pm (hE ▸ hEb) dd
    have c := mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ e₅₃ * (97 / 10) * (val A * |R|) + 1 / 2 ^ 197)
    norm_num [-abs_mul] at a b c dm ⊢; linarith only [a, b, c, dm, hAR]
  have bq : |val m / val d| ≤ 138 / 100 * (val A * |R|) + 1 / 2 ^ 196 := by
    have := abs_le_of_sub key
    rw [s1, ← hE] at this; norm_num [-abs_mul] at this ⊢; linarith only [this, hEb, hAR]
  rw [hE, show σ * val (m / d) - val A * (R * p) / D = σ * (val (m / d) - val m / val d) +
    (σ * (val m / val d) - val A * (R * p) / D) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [s1]; norm_num [-abs_mul] at el' key bq ⊢; linarith only [el', key, bq, hAR]

/-- The sum: `S = RN(s + l)` against `Y = σ·Z`. -/
private theorem t2_sum {σ T l F Z s S δ X : ℝ} (hσ : |σ| = 1) (hσ2 : σ * σ = 1) (t0 : 1 / 20 ≤ T)
    (hX : X ≤ T / 40) (hl : |σ * l - F| ≤ e₅₃ * 13 * X + 1 / 2 ^ 190) (hF : |F| ≤ 137 / 100 * X)
    (hZ : |T + F - Z| ≤ δ) (hδ : δ ≤ 105 / 100 * e₅₃ * T) (hs : s = σ * T)
    (hS : |S - (s + l)| ≤ e₅₃ * |s + l| + 1 / 2 ^ 200) : |S - σ * Z| ≤ 2 ^ (2 : ℤ) * ulp (σ * Z) := by
  have s1 : ∀ a : ℝ, |σ * a| = |a| := fun a => by rw [abs_mul, hσ, one_mul]
  have hV : |s + l - σ * Z| ≤ 14 / 10 * e₅₃ * T := by
    have e : s + l - σ * Z = σ * ((T + F - Z) + (σ * l - F)) - (σ * σ - 1) * l := by rw [hs]; ring
    rw [e, hσ2, sub_self, zero_mul, sub_zero, s1]
    have := abs_add_le (T + F - Z) (σ * l - F)
    norm_num at hl hδ ⊢; linarith only [this, hZ, hl, hδ, hX, t0]
  have hTY : T ≤ 104 / 100 * |σ * Z| := by
    rw [s1]
    have b1 := abs_sub_abs_le_abs_sub T Z
    have b2 := abs_sub (T + F - Z) F
    rw [show T + F - Z - F = T - Z by ring] at b2
    rw [abs_of_nonneg (by linarith only [t0] : 0 ≤ T)] at b1
    norm_num at hδ; linarith only [b1, b2, hZ, hδ, hF, hX, t0]
  have b1 := abs_add_le (S - (s + l)) (s + l - σ * Z)
  rw [sub_add_sub_cancel] at b1
  have b2 := abs_le_of_sub hV
  have hu := ulp_ge (σ * Z)
  rw [zpow_neg] at hu
  norm_num [-abs_mul] at hS hV hu b2 ⊢
  linarith only [hS, hV, hu, b1, b2, hTY, t0]

/-! ## The rows -/

/-- `A·|R| ≤ T/40`, from the kernel's formula. -/
private theorem ar_le {i : ℕ} (hi : i < 192) {T Tl A Al R : ℝ} (t0 : 1 / 20 ≤ T) (a0 : 0 < A)
    (hTl : |Tl| ≤ 1 / 2 ^ 54) (hAl : |Al| ≤ A / 2 ^ 53)
    (tT : |T + Tl - Real.tanh ((tqM i : ℝ) / 1024)| ≤ 1 / 2 ^ 104)
    (tA : |A + Al - (1 - Real.tanh ((tqM i : ℝ) / 1024) ^ 2)| ≤ 1 / 2 ^ 101)
    (hR : |R| ≤ 2 ^ (i / 32) / 1024) : A * |R| ≤ T / 40 := by
  set c : ℝ := (tqM i : ℝ) / 1024 with hc
  have hc0 : 0 < c := by have : 0 < tqM i := by unfold tqM; positivity
                         rw [hc]; positivity
  have hRc : |R| ≤ c / 65 := by rw [hc]; have := tqM_ge i; linarith only [this, hR]
  have h0 := Real.cosh_pos c
  have h1 := Real.one_le_cosh c
  have h2 : c ≤ Real.sinh c := Real.self_le_sinh_iff.2 hc0.le
  have e : 1 - Real.tanh c ^ 2 = 1 / Real.cosh c ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, eq_div_iff (by positivity), sub_mul,
      div_mul_cancel₀ _ (by positivity), Real.cosh_sq]
    ring
  -- `(1 - tanh² c)·c ≤ tanh c`
  have hs : (1 - Real.tanh c ^ 2) * c ≤ Real.tanh c := by
    rw [e, Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) h0]
    have a1 := mul_le_mul_of_nonneg_right h2 h0.le
    have a2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hc0.le.trans h2) h0.le)
    rw [show Real.sinh c * Real.cosh c ^ 2 = Real.sinh c * Real.cosh c * Real.cosh c by ring]
    linarith only [a1, a2]
  have hA : A ≤ 1001 / 1000 * (1 - Real.tanh c ^ 2) + 1 / 2 ^ 90 := by
    have x1 := (abs_le.1 tA).2
    have x2 := (abs_le.1 hAl).1
    norm_num at x1 x2 ⊢; linarith only [x1, x2, a0]
  have hc4 : c ≤ 4 := by
    have : tqM i ≤ 4096 := by
      unfold tqM
      have h5 : 2 ^ (i / 32) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h6 : 65 + 2 * (i % 32) ≤ 127 := by omega
      exact (Nat.mul_le_mul h6 h5).trans (by norm_num)
    have : (tqM i : ℝ) ≤ 4096 := by exact_mod_cast this
    rw [hc]; linarith only [this]
  have m1 := mul_le_mul_of_nonneg_left hRc a0.le
  have m2 := mul_le_mul_of_nonneg_right hA hc0.le
  have t1 := (abs_le.1 tT).1
  have t2 := (abs_le.1 hTl).2
  norm_num at m2 t1 t2; linarith only [m1, m2, hs, t1, t2, t0, hc4]

/-- **`tanh`** on the fast path. -/
theorem t2F_spec {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTB : tqTabBOK T = true)
    (hTl : tqTlOK T = true) {x : Binary64} (hx : Fin64 x) (h1 : 1 / 16 ≤ |val x|) (h2 : |val x| < 20) :
    Fin64 (t2F T x) ∧ |val (t2F T x) - Real.tanh (val x)| ≤ 2 ^ (2 : ℤ) * ulp (Real.tanh (val x)) := by
  obtain ⟨i, σ, hi, -, hidx, hσb, fr, hrc, hxe⟩ := tqRedW hx h1 h2
  obtain ⟨hlen, htab⟩ := tqTab_spec hT
  have hσ : σ = 1 ∨ σ = -1 := hσb.imp And.left And.left
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  unfold t2F
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (2#64) = BitVec.ofNat 64 2 from rfl,
    tqTabF_eq hlen hi hidx 0 (by norm_num), tqTabF_eq hlen hi hidx 2 (by norm_num)]
  set r := x - tqMid x
  obtain ⟨R, hRd⟩ : ∃ R, R = σ * val r := ⟨_, rfl⟩
  have vr : val r = σ * R := by rw [hRd, ← mul_assoc, hσ2, one_mul]
  have hRr : |R| = |val r| := by rw [hRd, abs_mul, hσa, one_mul]
  rw [← hRr] at hrc
  have hY : Real.tanh (val x) = σ * Real.tanh ((tqM i : ℝ) / 1024 + R) := by
    have : val x = σ * ((tqM i : ℝ) / 1024 + R) := by rw [hxe, vr, mul_add]
    rw [this]
    rcases hσ with h | h <;> rw [h]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, Real.tanh_neg]
  rw [hY]
  -- what a row gives
  suffices H : ∃ δ : ℝ, Fin64 (tqE T i 0) ∧ Fin64 (tqE T i 2) ∧ 1 / 20 ≤ val (tqE T i 0) ∧
      val (tqE T i 0) ≤ 1 ∧ 0 < val (tqE T i 2) ∧ val (tqE T i 2) ≤ 1 ∧ |R| ≤ 1 / 4 ∧
      val (tqE T i 2) * |R| ≤ val (tqE T i 0) / 40 ∧
      |val (tqE T i 0) + val (tqE T i 2) * R * (1 + tqG (val (tqE T i 0)) R) -
        Real.tanh ((tqM i : ℝ) / 1024 + R)| ≤ δ ∧ δ ≤ 105 / 100 * e₅₃ * val (tqE T i 0) by
    obtain ⟨δ, fT, fA, t0, t1, a0, a1, hR, hAR, hF, hδ⟩ := H
    obtain ⟨fTs, vTs⟩ := sgn_spec fT hσb
    have t0' : 0 ≤ val (tqE T i 0) := by linarith only [t0]
    obtain ⟨fl, el, bl⟩ := t2_quot hσ fTs fA fr vTs vr t0' t1 a0 a1 hR
    set l := t2L (a64Sgn (tqE T i 0) x) (tqE T i 2) r
    have hX0 : 0 ≤ val (tqE T i 2) * |R| := mul_nonneg a0.le (abs_nonneg _)
    have bl' : |val l| ≤ 1 := by
      have := abs_le_of_sub el
      rw [abs_mul, hσa, one_mul] at this
      norm_num [-abs_mul] at this ⊢; linarith only [this, bl, hAR, t1, hX0]
    have bTs : |val (a64Sgn (tqE T i 0) x)| ≤ 1 := by
      rw [vTs, abs_mul, hσa, one_mul, abs_of_nonneg t0']; exact t1
    obtain ⟨fy, ey, -⟩ := rn_add fTs fl bTs bl' (by norm_num)
    exact ⟨fy, t2_sum hσa hσ2 t0 hAR el bl hF hδ vTs (weaken_η ey)⟩
  rcases lt_or_ge i 192 with h | h
  · obtain ⟨fT, -, fA, -, t0, t1, tl, a0, a1, al, tT, tA⟩ := htab i h
    have hR : |R| ≤ 1 / 32 := by
      have : (2 : ℝ) ^ (i / 32) ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [this, hrc]
    have t1' : val (tqE T i 0) ≤ 1 := t1.trans (by norm_num)
    have hF := tq_formula t0 t1' hR tl a0 al tT tA
    have hAR := ar_le h t0 a0 tl al tT tA hrc
    have tl' := tqTl_spec hTl h
    refine ⟨_, fT, fA, t0, t1', a0, a1, hR.trans (by norm_num), hAR, le_rfl, ?_⟩
    have m := pm hR al
    have hX : |val (tqE T i 2) * R| = val (tqE T i 2) * |R| := by rw [abs_mul, abs_of_pos a0]
    rw [hX] at hF
    have e := abs_sub (val (tqE T i 0) + (val (tqE T i 2) * R + (val (tqE T i 2) * R *
      tqG (val (tqE T i 0)) R + (R * val (tqE T i 3) + val (tqE T i 1)))) -
        Real.tanh ((tqM i : ℝ) / 1024 + R)) (R * val (tqE T i 3) + val (tqE T i 1))
    rw [show val (tqE T i 0) + (val (tqE T i 2) * R + (val (tqE T i 2) * R *
      tqG (val (tqE T i 0)) R + (R * val (tqE T i 3) + val (tqE T i 1)))) -
        Real.tanh ((tqM i : ℝ) / 1024 + R) - (R * val (tqE T i 3) + val (tqE T i 1)) =
      val (tqE T i 0) + val (tqE T i 2) * R * (1 + tqG (val (tqE T i 0)) R) -
        Real.tanh ((tqM i : ℝ) / 1024 + R) by ring] at e
    have e2 := abs_add_le (R * val (tqE T i 3)) (val (tqE T i 1))
    have m' : |R * val (tqE T i 3)| ≤ val (tqE T i 2) * |R| * e₅₃ := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left al (abs_nonneg R)
      norm_num at this ⊢; linarith only [this]
    norm_num [-abs_mul] at hF tl' m' ⊢; linarith only [e, e2, hF, tl', m', hAR, t0]
  · obtain ⟨fT, -, fA, -, t0, t1, tl, a0, a7, al, tT, tA⟩ := tqTabB_spec hlen hTB h hi
    obtain ⟨hR, a1, hAR, hcv⟩ := slope_conv h hi a0 a7 hrc
    have hF := tq_formulaB t0 t1 hR tl a0 a1 al tT tA hcv
    refine ⟨_, fT, fA, by linarith only [t0], t1, a0, a1.trans (by norm_num), hR,
      by linarith only [hAR, t0], le_rfl, ?_⟩
    have m := pm hR (al.trans (div_le_div_of_nonneg_right a1 (by positivity)))
    have e := abs_sub (val (tqE T i 0) + (val (tqE T i 2) * R + (val (tqE T i 2) * R *
      tqG (val (tqE T i 0)) R + (R * val (tqE T i 3) + val (tqE T i 1)))) -
        Real.tanh ((tqM i : ℝ) / 1024 + R)) (R * val (tqE T i 3) + val (tqE T i 1))
    rw [show val (tqE T i 0) + (val (tqE T i 2) * R + (val (tqE T i 2) * R *
      tqG (val (tqE T i 0)) R + (R * val (tqE T i 3) + val (tqE T i 1)))) -
        Real.tanh ((tqM i : ℝ) / 1024 + R) - (R * val (tqE T i 3) + val (tqE T i 1)) =
      val (tqE T i 0) + val (tqE T i 2) * R * (1 + tqG (val (tqE T i 0)) R) -
        Real.tanh ((tqM i : ℝ) / 1024 + R) by ring] at e
    have e2 := abs_add_le (R * val (tqE T i 3)) (val (tqE T i 1))
    norm_num [-abs_mul] at hF tl m ⊢; linarith only [e, e2, hF, tl, m, t0]

/-! ## The whole function -/

/-- **`tanh_p2_tab` is within 4 ulp**, given a slow path that is. -/
theorem tanhP2TabFn_spec {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTB : tqTabBOK T = true)
    (hTl : tqTlOK T = true)
    {slow : Fn1D} (hS : TanhSpec64 slow.run 2) (slowName name : String) :
    TanhSpec64 (tanhP2TabFn T slow slowName name).run 2 := by
  rw [funext (tanhP2TabFn_run T slow slowName name)]
  obtain ⟨hcr, hinf, hninf, hnan, h0⟩ := hS
  obtain ⟨wL, wH⟩ := wordAbs_tqW
  have hslow : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 16 ∨ 20 ≤ |val x|) →
      quickShellF wQuickLoT wWideHiT (t2F T) slow.run x = slow.run x :=
    fun x hx => quickShell_out (by decide) (by decide) (by decide) wL wH _ _ hx
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · rcases quickShell_ge (lo := wQuickLoT) (by decide) (by decide) (by decide) wL wH
      (t2F T) slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]; exact t2F_spec hT hTB hTl hx hxl hxa
    · rw [he]; exact hcr x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow x (fun _ => .inl (by rw [h, abs_zero]; norm_num))]; exact h0 x hx h

end Mathri.Sinh
