/-
The kernels of `tanh` on a table in any rounding mode (`Mathri.Sinh.tmFaithF`, `tmQuickF`): with
`x = σ·(c + R)` (`Mathri.Sinh.tqRedG`, exact in every mode), `T + Tl ≈ tanh c` and `A ≈ 1 - tanh² c`, the
correction `l` is `A·R·(1 + G)` of `Mathri.Sinh.tq_formula` up to `11.2·2^-52` relatively (`tmQuot`), and it is
at most `1.37·T/64`. So `T + (l + Tl)` is within `0.84·2^-54·T` of `tanh |x|`, for a faithful end
(`tmFaith_spec`), and `RM(T + l)` is within 4 ulp (`tmQuick_spec`).
-/
module

public import Mathri.Sinh.F64.AnyMode.TanhTabFn
public import Mathri.Sinh.F64.P2.TanhTab
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.Word
import Mathri.Sinh.F64.CR.TanhQuick
import Mathri.Sinh.F64.CR.TanhQuickB
import Mathri.Sinh.F64.CR.TanhQuickBErr
import Mathri.Sinh.F64.CR.TanhQuickErr
import Mathri.Sinh.F64.CR.TanhQuickRed

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The units of the errors: of the table, and of a rounding in any mode. -/
local notation "e₅₃" => (1 / 9007199254740992 : ℝ)
local notation "e₅₂" => (1 / 4503599627370496 : ℝ)

private theorem big {a : ℝ} (h : |a| ≤ 1000) : |a| ≤ 2 ^ (1023 : ℤ) := h.trans (by norm_num)

private theorem rfma (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h : |val a * val b + val c| ≤ 1000) : Fin64 (ExecFloat.Binary.fma a b c m) ∧
      |val (ExecFloat.Binary.fma a b c m) - (val a * val b + val c)| ≤
        e₅₂ * |val a * val b + val c| + 1 / 2 ^ 199 := by
  obtain ⟨f, v⟩ := fmaM_val m ha hb hc (big h)
  exact ⟨f, weakM (by rw [v]; exact roundAtM_err m _)⟩

private theorem rmul (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h : |val a * val b| ≤ 1000) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧
      |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤ e₅₂ * |val a * val b| + 1 / 2 ^ 199 := by
  obtain ⟨f, e⟩ := mulM_err m ha hb (big h)
  exact ⟨f, weakM e⟩

/-! ## The correction -/

/-- The polynomials `P` and `Q` for `|R| ≤ 1/4`. -/
private theorem pq_spec (m : Mode) {w : Binary64} {R : ℝ} (hR : |R| ≤ 1 / 4) (fw : Fin64 w)
    (ew : |val w - R ^ 2| ≤ e₅₂ / 15) :
    (Fin64 (ExecFloat.Binary.fma w (d64 tqW1) (d64 wOne64) m) ∧
      |val (ExecFloat.Binary.fma w (d64 tqW1) (d64 wOne64) m) - (1 + 2 / 21 * R ^ 2)| ≤ e₅₂ * (102 / 100)) ∧
    Fin64 (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (d64 tqW2) (d64 tqW3) m) (d64 wOne64) m) ∧
      |val (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (d64 tqW2) (d64 tqW3) m) (d64 wOne64) m) -
        (1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2))| ≤ e₅₂ * (111 / 100) := by
  obtain ⟨⟨f1, k1⟩, ⟨f2, k2⟩, ⟨f3, k3⟩, -, -, fo, vo⟩ := tqW_spec
  obtain ⟨w0, w1, -, -, -⟩ := tq_partsB (T := 0) le_rfl zero_le_one hR
  have hR2 : |R ^ 2| ≤ 1 / 16 := by rw [abs_of_nonneg w0]; exact w1
  have hw : |val w| ≤ 626 / 10 ^ 4 := by
    have := abs_le_of_sub ew; norm_num [-abs_pow] at this hR2 ⊢; linarith only [this, hR2]
  have b1 : |val (d64 tqW1)| ≤ 1 / 10 := by
    have := abs_le_of_sub k1; rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 21)] at this
    exact this.trans (by norm_num)
  have b2 : |val (d64 tqW2)| ≤ 1 / 100 := by
    have := abs_le_of_sub k2; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 105)] at this
    exact this.trans (by norm_num)
  have b3 : |val (d64 tqW3)| ≤ 43 / 100 := by
    have := abs_le_of_sub k3; rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 7)] at this
    exact this.trans (by norm_num)
  have bo : |val (d64 wOne64)| ≤ 1 := by rw [vo, abs_one]
  have sP : |val w * val (d64 tqW1) + val (d64 wOne64)| ≤ 10063 / 10000 :=
    (abs_add_le _ _).trans ((add_le_add (pm hw b1) bo).trans (by norm_num))
  obtain ⟨fP, eP⟩ := rfma m fw f1 fo (sP.trans (by norm_num))
  have sq' : |val w * val (d64 tqW2) + val (d64 tqW3)| ≤ 4307 / 10000 :=
    (abs_add_le _ _).trans ((add_le_add (pm hw b2) b3).trans (by norm_num))
  obtain ⟨fq, eq⟩ := rfma m fw f2 f3 (sq'.trans (by norm_num))
  set q := ExecFloat.Binary.fma w (d64 tqW2) (d64 tqW3) m
  have dP : |val (ExecFloat.Binary.fma w (d64 tqW1) (d64 wOne64) m) - (1 + 2 / 21 * R ^ 2)| ≤
      e₅₂ * (102 / 100) := by
    have m1 := pm ew b1
    have m2 := pm hR2 k1
    have e : ∀ p : ℝ, p - (1 + 2 / 21 * R ^ 2) = (p - (val w * val (d64 tqW1) + 1)) +
      ((val w - R ^ 2) * val (d64 tqW1) + R ^ 2 * (val (d64 tqW1) - 2 / 21)) := fun p => by ring
    rw [vo] at eP sP
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have a := abs_add_le ((val w - R ^ 2) * val (d64 tqW1)) (R ^ 2 * (val (d64 tqW1) - 2 / 21))
    norm_num [-abs_mul, -neg_add_rev] at m1 m2 eP ⊢; linarith only [a, m1, m2, eP, sP]
  have dq : |val q - (3 / 7 + 1 / 105 * R ^ 2)| ≤ e₅₂ * (7 / 10) := by
    have m1 := pm ew b2
    have m2 := pm hR2 k2
    rw [show val q - (3 / 7 + 1 / 105 * R ^ 2) = (val q - (val w * val (d64 tqW2) + val (d64 tqW3))) +
      (((val w - R ^ 2) * val (d64 tqW2) + R ^ 2 * (val (d64 tqW2) - 1 / 105)) +
        (val (d64 tqW3) - 3 / 7)) by ring]
    refine (abs_add_le _ _).trans ?_
    have a := abs_add_le ((val w - R ^ 2) * val (d64 tqW2) + R ^ 2 * (val (d64 tqW2) - 1 / 105))
      (val (d64 tqW3) - 3 / 7)
    have b := abs_add_le ((val w - R ^ 2) * val (d64 tqW2)) (R ^ 2 * (val (d64 tqW2) - 1 / 105))
    norm_num [-abs_mul, -neg_add_rev] at m1 m2 eq k3 ⊢; linarith only [a, b, m1, m2, eq, k3, sq']
  have bq : |val q| ≤ 44 / 100 := by
    have := abs_le_of_sub dq
    rw [abs_of_nonneg (by positivity : 0 ≤ 3 / 7 + 1 / 105 * R ^ 2)] at this
    linarith only [this, w1]
  have sQ : |val w * val q + val (d64 wOne64)| ≤ 10276 / 10000 :=
    (abs_add_le _ _).trans ((add_le_add (pm hw bq) bo).trans (by norm_num))
  obtain ⟨fQ, eQ⟩ := rfma m fw fq fo (sQ.trans (by norm_num))
  rw [vo] at eQ sQ
  refine ⟨⟨fP, dP⟩, fQ, ?_⟩
  have m1 := pm ew bq
  have m2 := pm hR2 dq
  have e : ∀ p : ℝ, p - (1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2)) = (p - (val w * val q + 1)) +
    ((val w - R ^ 2) * val q + R ^ 2 * (val q - (3 / 7 + 1 / 105 * R ^ 2))) := fun p => by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have a := abs_add_le ((val w - R ^ 2) * val q) (R ^ 2 * (val q - (3 / 7 + 1 / 105 * R ^ 2)))
  norm_num [-abs_mul, -neg_add_rev] at m1 m2 eQ ⊢; linarith only [a, m1, m2, eQ, sQ]

/-- `1 + G` as the quotient of the polynomials. -/
private theorem one_add_G {T R : ℝ} (hD : 0 < 1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) +
      T * R * (1 + 2 / 21 * R ^ 2)) :
    1 + tqG T R = (1 + 2 / 21 * R ^ 2) / (1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) +
      T * R * (1 + 2 / 21 * R ^ 2)) := by
  unfold tqG
  rw [eq_div_iff hD.ne', add_mul, div_mul_cancel₀ _ hD.ne']; ring

/-- The rounded correction, for `Ts = σ·T` and `r = σ·R`. -/
private theorem tmQuot (m : Mode) {Ts A r : Binary64} {σ T R : ℝ} (hσ : σ = 1 ∨ σ = -1) (fTs : Fin64 Ts)
    (fA : Fin64 A) (fr : Fin64 r) (vT : val Ts = σ * T) (vr : val r = σ * R) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (a0 : 0 < val A) (a1 : val A ≤ 1) (hR : |R| ≤ 1 / 4) :
    Fin64 (tmL m Ts A r) ∧ |σ * val (tmL m Ts A r) - val A * R * (1 + tqG T R)| ≤
      e₅₂ * (112 / 10) * (val A * |R|) + 1 / 2 ^ 190 ∧
      |val A * R * (1 + tqG T R)| ≤ 137 / 100 * (val A * |R|) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have s1 : ∀ a : ℝ, |σ * a| = |a| := fun a => by rw [abs_mul, hσa, one_mul]
  obtain ⟨w0, w1, -, hD, hG⟩ := tq_partsB hT0 hT1 hR
  have hra : |val r| ≤ 1 / 4 := by rw [vr, s1]; exact hR
  have hRa := abs_nonneg R
  have hrr : |val r * val r| ≤ 1 / 16 := (pm hra hra).trans (by norm_num)
  obtain ⟨fw, ew⟩ := rmul m fr fr (hrr.trans (by norm_num))
  have ew : |val (ExecFloat.Binary.mul r r m) - R ^ 2| ≤ e₅₂ / 15 := by
    rw [show R ^ 2 = val r * val r by
      rw [vr, show σ * R * (σ * R) = σ * σ * (R * R) by ring, hσ2]; ring]
    norm_num [-abs_mul] at ew hrr ⊢; linarith only [ew, hrr]
  obtain ⟨⟨fP, dP⟩, fQ, dQ⟩ := pq_spec m hR fw ew
  unfold tmL tmN
  set P := ExecFloat.Binary.fma (ExecFloat.Binary.mul r r m) (d64 tqW1) (d64 wOne64) m
  set Q := ExecFloat.Binary.fma (ExecFloat.Binary.mul r r m)
    (ExecFloat.Binary.fma (ExecFloat.Binary.mul r r m) (d64 tqW2) (d64 tqW3) m) (d64 wOne64) m
  set p : ℝ := 1 + 2 / 21 * R ^ 2 with hp
  set qq : ℝ := 1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) with hqq
  have bp : |p| ≤ 1006 / 1000 := by rw [hp, abs_of_nonneg (by positivity)]; linarith only [w1]
  have bP : |val P| ≤ 1007 / 1000 := by have := abs_le_of_sub dP; linarith only [this, bp]
  have bQ : |val Q| ≤ 103 / 100 := by
    have := abs_le_of_sub dQ
    rw [hqq, abs_of_nonneg (by positivity : 0 ≤ 1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2))] at this
    nlinarith only [this, w0, w1]
  -- `n`
  have m2 : |val r * val P| ≤ |R| * (1007 / 1000) := by
    refine pm ?_ bP; rw [vr, s1]
  obtain ⟨fn, en⟩ := rmul m fr fP (m2.trans (by linarith only [hR]))
  set n := ExecFloat.Binary.mul r P m
  have dn : |σ * val n - R * p| ≤ e₅₂ * (204 / 100) * |R| + 1 / 2 ^ 199 := by
    rw [show σ * val n - R * p = σ * (val n - val r * val P) + R * (val P - p) by
      rw [vr, mul_sub, show σ * (σ * R * val P) = σ * σ * (R * val P) by ring, hσ2]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [s1]
    have m1 := pm (le_refl |R|) dP
    linarith only [m1, m2, en, hRa]
  have bRp : |R * p| ≤ |R| * (1006 / 1000) := pm le_rfl bp
  have bn : |val n| ≤ 1007 / 1000 * |R| + 1 / 2 ^ 198 := by
    have := abs_le_of_sub dn; rw [s1] at this; norm_num [-abs_mul] at this ⊢
    linarith only [this, bRp, hRa]
  have bn' : |val n| ≤ 26 / 100 := bn.trans (by norm_num; linarith only [hR])
  have aA : |val A| ≤ val A := (abs_of_pos a0).le
  have hAR : 0 ≤ val A * |R| := mul_nonneg a0.le hRa
  -- `M = A·n`
  obtain ⟨fm, em⟩ := rmul m fA fn ((pm (aA.trans a1) bn').trans (by norm_num))
  set M := ExecFloat.Binary.mul A n m
  have dm : |σ * val M - val A * (R * p)| ≤ e₅₂ * (306 / 100) * (val A * |R|) + 1 / 2 ^ 197 := by
    rw [show σ * val M - val A * (R * p) = σ * (val M - val A * val n) + val A * (σ * val n - R * p) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [s1]
    have m1 := pm aA dn
    have m2 := pm aA bn
    norm_num [-abs_mul] at m1 m2 em ⊢; linarith only [m1, m2, em, a1, a0, hAR]
  -- `d`
  have hTa : |val Ts| ≤ 1 := by rw [vT, s1, abs_of_nonneg hT0]; exact hT1
  have hTn : |val Ts * val n + val Q| ≤ 129 / 100 :=
    (abs_add_le _ _).trans ((add_le_add (pm hTa bn') bQ).trans (by norm_num))
  obtain ⟨fd, ed⟩ := rfma m fTs fn fQ (hTn.trans (by norm_num))
  set d := ExecFloat.Binary.fma Ts n Q m
  have dd : |val d - (qq + T * R * p)| ≤ e₅₂ * 3 := by
    rw [show val d - (qq + T * R * p) = (val d - (val Ts * val n + val Q)) + (val Q - qq) +
      T * (σ * val n - R * p) by rw [vT]; ring]
    refine (abs_add_three _ _ _).trans ?_
    have m1 := pm (show |T| ≤ 1 by rw [abs_of_nonneg hT0]; exact hT1) dn
    norm_num [-abs_mul] at m1 ed dQ ⊢; linarith only [m1, ed, dQ, hTn, hR]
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
  have key : |σ * (val M / val d) - val A * (R * p) / D| ≤ e₅₂ * (97 / 10) * (val A * |R|) + 1 / 2 ^ 196 := by
    have e : σ * (val M / val d) - val A * (R * p) / D =
        ((σ * val M - val A * (R * p)) - val A * (R * p) / D * (val d - D)) / val d := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    have a := abs_sub (σ * val M - val A * (R * p)) (val A * (R * p) / D * (val d - D))
    have b := pm (hE ▸ hEb) dd
    have c := mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ e₅₂ * (97 / 10) * (val A * |R|) + 1 / 2 ^ 196)
    norm_num [-abs_mul] at a b c dm ⊢; linarith only [a, b, c, dm, hAR]
  have bq : |val M / val d| ≤ 138 / 100 * (val A * |R|) + 1 / 2 ^ 195 := by
    have := abs_le_of_sub key
    rw [s1, ← hE] at this; norm_num [-abs_mul] at this ⊢; linarith only [this, hEb, hAR]
  obtain ⟨fl, el⟩ := divM_err m fm fd hd0.ne' (big (bq.trans (by
    have := mul_le_mul a1 hR hRa zero_le_one; norm_num at this ⊢; linarith only [this])))
  have el := weakM el
  refine ⟨fl, ?_, hEb⟩
  rw [hE, show σ * val (ExecFloat.Binary.div M d m) - val A * (R * p) / D =
    σ * (val (ExecFloat.Binary.div M d m) - val M / val d) + (σ * (val M / val d) - val A * (R * p) / D) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [s1]; norm_num [-abs_mul] at el key bq ⊢; linarith only [el, key, bq, hAR]

/-! ## The rows -/

/-- `A·|R| ≤ T/64`. -/
private theorem ar_le {i : ℕ} (hi : i < 192) {T Tl A Al R : ℝ} (t0 : 1 / 20 ≤ T) (a0 : 0 < A)
    (hTl : |Tl| ≤ 1 / 2 ^ 54) (hAl : |Al| ≤ A / 2 ^ 53)
    (tT : |T + Tl - Real.tanh ((tqM i : ℝ) / 1024)| ≤ 1 / 2 ^ 104)
    (tA : |A + Al - (1 - Real.tanh ((tqM i : ℝ) / 1024) ^ 2)| ≤ 1 / 2 ^ 101)
    (hR : |R| ≤ 2 ^ (i / 32) / 1024) : A * |R| ≤ T / 64 := by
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

/-- What the kernel gives: `Ts = σ·T`, the tail `σ·Tl`, `l` near `σ·F`, and `T + F + Tl` near `Z`. -/
private def Row (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Prop :=
  ∃ σ t tl F X Z : ℝ, (σ = 1 ∨ σ = -1) ∧ Real.tanh (val x) = σ * Z ∧
      Fin64 (tmTL m T x).1 ∧ val (tmTL m T x).1 = σ * t ∧ Fin64 (tmTL m T x).2 ∧
      Fin64 (a64Sgn (tqTabF T x 1#64) x) ∧ val (a64Sgn (tqTabF T x 1#64) x) = σ * tl ∧
      1 / 20 ≤ t ∧ t ≤ 1 ∧ |tl| ≤ e₅₃ * (101 / 100) * t ∧ 0 ≤ X ∧ X ≤ t / 64 ∧
      |σ * val (tmTL m T x).2 - F| ≤ e₅₂ * (112 / 10) * X + 1 / 2 ^ 190 ∧ |F| ≤ 137 / 100 * X ∧
      |t + F + tl - Z| ≤ e₅₃ * X + e₅₃ * (1 / 100) * t

private theorem row {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTB : tqTabBOK T = true)
    (hTl : tqTlOK T = true) (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : 1 / 16 ≤ |val x|) (h2 : |val x| < 20) :
    Row m T x := by
  obtain ⟨i, σ, ⟨fc, hg, vrn⟩, hi, -, hidx, hσb, -, hrc, hxe⟩ := tqRedG hx h1 h2
  obtain ⟨hlen, htab⟩ := tqTab_spec hT
  have hσ : σ = 1 ∨ σ = -1 := hσb.imp And.left And.left
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hpow : (2 : ℝ) ^ (i / 32) ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨fr, vr0⟩ := subM_exact m hx fc (big (by rw [← vrn]; linarith only [hrc, hpow])) hg
  rw [vrn] at hrc hxe
  rw [← vr0] at hrc hxe
  set r := ExecFloat.Binary.sub x (tqMid x) m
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
  -- from a row's facts
  have fin : ∀ {δ : ℝ}, Fin64 (tqE T i 0) → Fin64 (tqE T i 1) → Fin64 (tqE T i 2) → 1 / 20 ≤ val (tqE T i 0) →
      val (tqE T i 0) ≤ 1 → |val (tqE T i 1)| ≤ e₅₃ * (101 / 100) * val (tqE T i 0) → 0 < val (tqE T i 2) →
      val (tqE T i 2) ≤ 1 → |R| ≤ 1 / 4 → val (tqE T i 2) * |R| ≤ val (tqE T i 0) / 64 →
      |val (tqE T i 3)| ≤ val (tqE T i 2) / 2 ^ 53 →
      |val (tqE T i 0) + (val (tqE T i 2) * R + (val (tqE T i 2) * R * tqG (val (tqE T i 0)) R +
        (R * val (tqE T i 3) + val (tqE T i 1)))) - Real.tanh ((tqM i : ℝ) / 1024 + R)| ≤ δ →
      δ ≤ e₅₃ * (1 / 100) * val (tqE T i 0) → Row m T x := by
    intro δ fT fTl fA t0 t1 tl a0 a1 hR hAR al hF hδ
    unfold Row tmTL
    dsimp only
    rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (2#64) = BitVec.ofNat 64 2 from rfl,
      show (1#64) = BitVec.ofNat 64 1 from rfl, tqTabF_eq hlen hi hidx 0 (by norm_num),
      tqTabF_eq hlen hi hidx 1 (by norm_num), tqTabF_eq hlen hi hidx 2 (by norm_num)]
    obtain ⟨fTs, vTs⟩ := sgn_spec fT hσb
    obtain ⟨fTls, vTls⟩ := sgn_spec fTl hσb
    obtain ⟨fl, el, bl⟩ := tmQuot m hσ fTs fA fr vTs vr (by linarith only [t0]) t1 a0 a1 hR
    refine ⟨σ, val (tqE T i 0), val (tqE T i 1), _, val (tqE T i 2) * |R|, _, hσ, hY, fTs, vTs, fl, fTls, vTls,
      t0, t1, tl, mul_nonneg a0.le (abs_nonneg _), hAR, el, bl, ?_⟩
    have e : val (tqE T i 0) + val (tqE T i 2) * R * (1 + tqG (val (tqE T i 0)) R) + val (tqE T i 1) -
        Real.tanh ((tqM i : ℝ) / 1024 + R) =
      (val (tqE T i 0) + (val (tqE T i 2) * R + (val (tqE T i 2) * R * tqG (val (tqE T i 0)) R +
        (R * val (tqE T i 3) + val (tqE T i 1)))) - Real.tanh ((tqM i : ℝ) / 1024 + R)) -
        R * val (tqE T i 3) := by ring
    rw [e]
    have m' : |R * val (tqE T i 3)| ≤ e₅₃ * (val (tqE T i 2) * |R|) := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left al (abs_nonneg R)
      norm_num at this ⊢; linarith only [this]
    refine (abs_sub _ _).trans ?_
    linarith only [m', hF, hδ]
  rcases lt_or_ge i 192 with h | h
  · obtain ⟨fT, fTl, fA, -, t0, t1, tl, a0, a1, al, tT, tA⟩ := htab i h
    have hR : |R| ≤ 1 / 32 := by
      have : (2 : ℝ) ^ (i / 32) ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [this, hrc]
    have hAR := ar_le h t0 a0 tl al tT tA hrc
    have hF := tq_formula t0 (t1.trans (by norm_num)) hR tl a0 al tT tA
    have tl' : |val (tqE T i 1)| ≤ e₅₃ * (101 / 100) * val (tqE T i 0) := by
      have := tqTl_spec hTl h
      linarith only [this, t0]
    refine fin fT fTl fA t0 (t1.trans (by norm_num)) tl' a0 a1 (hR.trans (by norm_num)) hAR al hF ?_
    rw [abs_mul, abs_of_pos a0]
    norm_num; linarith only [hAR, t0]
  · obtain ⟨fT, fTl, fA, -, t0, t1, tl, a0, a7, al, tT, tA⟩ := tqTabB_spec hlen hTB h hi
    obtain ⟨hR, a1, hAR, hcv⟩ := slope_conv h hi a0 a7 hrc
    have hF := tq_formulaB t0 t1 hR tl a0 a1 al tT tA hcv
    exact fin fT fTl fA (by linarith only [t0]) t1 (by norm_num at tl ⊢; linarith only [tl, t0]) a0
      (a1.trans (by norm_num)) hR (by linarith only [hAR, t0]) al hF (by norm_num; linarith only [t0])

/-! ## The ends -/

/-- **`tanh` is faithful** on the table, in every directed mode. -/
theorem tmFaith_spec {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTB : tqTabBOK T = true)
    (hTl : tqTlOK T = true) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (h1 : 1 / 16 ≤ |val x|) (h2 : |val x| < 20) :
    Fin64 (tmFaithF m T x) ∧ |val (tmFaithF m T x) - Real.tanh (val x)| ≤ ulp (Real.tanh (val x)) := by
  obtain ⟨σ, t, tl, F, X, Z, hσ, hY, fTs, vTs, fl, fTl, vTl, t0, t1, htl, X0, hX, el, bF, hV⟩ :=
    row hT hTB hTl m hx h1 h2
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have s1 : ∀ a : ℝ, |σ * a| = |a| := fun a => by rw [abs_mul, hσa, one_mul]
  unfold tmFaithF
  set l := (tmTL m T x).2
  have bl : |val l| ≤ 138 / 100 * X + 1 / 2 ^ 189 := by
    have := abs_le_of_sub el; rw [s1] at this
    norm_num [-abs_mul] at this ⊢; linarith only [this, bF, X0]
  have bs : |val l + val (a64Sgn (tqTabF T x 1#64) x)| ≤ 139 / 100 * (t / 64) := by
    refine (abs_add_le _ _).trans ?_
    rw [vTl, s1]; norm_num at bl htl ⊢; linarith only [bl, htl, hX, t0]
  obtain ⟨fL, eL⟩ := addM_err m fl fTl (big (bs.trans (by linarith only [t1])))
  have eL := weakM eL
  set L := ExecFloat.Binary.add l (a64Sgn (tqTabF T x 1#64) x) m
  have bL : |val L| ≤ 14 / 10 * (t / 64) := by
    have := abs_le_of_sub eL; norm_num [-abs_mul] at this ⊢; linarith only [this, bs, t0]
  have aT : |val (tmTL m T x).1| = t := by rw [vTs, s1, abs_of_pos (by linarith only [t0])]
  have hW : |val (tmTL m T x).1 + val L - σ * Z| ≤ e₅₃ * (43 / 100) * t := by
    have e : val (tmTL m T x).1 + val L - σ * Z = σ * ((t + F + tl - Z) + (σ * val l - F)) -
        (σ * σ - 1) * val l + (val L - (val l + val (a64Sgn (tqTabF T x 1#64) x))) := by
      rw [vTs, vTl]; ring
    rw [e, hσ2, sub_self, zero_mul, sub_zero]
    refine (abs_add_le _ _).trans ?_
    rw [s1]
    have := abs_add_le (t + F + tl - Z) (σ * val l - F)
    norm_num [-abs_mul] at el hV eL ⊢; linarith only [this, hV, el, eL, bs, hX, t0]
  have hZ : 975 / 1000 * t ≤ |σ * Z| := by
    have a := abs_sub_abs_le_abs_sub (val (tmTL m T x).1 + val L) (σ * Z)
    have b := abs_sub_abs_le_abs_sub (val (tmTL m T x).1) (-val L)
    rw [sub_neg_eq_add, abs_neg, aT] at b
    norm_num [-abs_mul] at hW a ⊢; linarith only [a, b, hW, bL, t0]
  have small : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 100 :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1000 : ℤ) ≤ -7)).trans (by norm_num)
  rw [hY]
  refine fixDD_faithful hm fTs fL (by rw [aT]; exact small.trans (by linarith only [t0])) (by
    rw [aT]; exact t1.trans (one_le_zpow₀ (by norm_num) (by norm_num))) (by rw [aT]; linarith only [bL, t0])
    (small.trans (by linarith only [hZ, t0])) (hW.trans ?_)
  norm_num [-abs_mul] at hZ ⊢; linarith only [hZ, t0]

/-- **Within 4 ulp** on the table, in every mode. -/
theorem tmQuick_spec {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTB : tqTabBOK T = true)
    (hTl : tqTlOK T = true) (m : Mode) {x : Binary64}
    (hx : Fin64 x) (h1 : 1 / 16 ≤ |val x|) (h2 : |val x| < 20) :
    Fin64 (tmQuickF m T x) ∧
      |val (tmQuickF m T x) - Real.tanh (val x)| ≤ 2 ^ (2 : ℤ) * ulp (Real.tanh (val x)) := by
  obtain ⟨σ, t, tl, F, X, Z, hσ, hY, fTs, vTs, fl, -, -, t0, t1, htl, X0, hX, el, bF, hV⟩ :=
    row hT hTB hTl m hx h1 h2
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have s1 : ∀ a : ℝ, |σ * a| = |a| := fun a => by rw [abs_mul, hσa, one_mul]
  unfold tmQuickF
  set l := (tmTL m T x).2
  have bl : |val l| ≤ 138 / 100 * X + 1 / 2 ^ 189 := by
    have := abs_le_of_sub el; rw [s1] at this
    norm_num [-abs_mul] at this ⊢; linarith only [this, bF, X0]
  have aT : |val (tmTL m T x).1| = t := by rw [vTs, s1, abs_of_pos (by linarith only [t0])]
  have bs : |val (tmTL m T x).1 + val l| ≤ 1022 / 1000 * t := by
    refine (abs_add_le _ _).trans ?_
    rw [aT]; norm_num at bl ⊢; linarith only [bl, hX, t0]
  obtain ⟨fy, ey⟩ := addM_err m fTs fl (big (bs.trans (by linarith only [t1])))
  have ey := weakM ey
  refine ⟨fy, ?_⟩
  rw [hY]
  set y := ExecFloat.Binary.add (tmTL m T x).1 l m
  have hW : |val y - σ * Z| ≤ e₅₃ * (348 / 100) * t := by
    have e : val y - σ * Z = σ * ((t + F + tl - Z) + (σ * val l - F) - tl) -
        (σ * σ - 1) * val l + (val y - (val (tmTL m T x).1 + val l)) := by
      rw [vTs]; ring
    rw [e, hσ2, sub_self, zero_mul, sub_zero]
    refine (abs_add_le _ _).trans ?_
    rw [s1]
    have a := abs_sub ((t + F + tl - Z) + (σ * val l - F)) tl
    have b := abs_add_le (t + F + tl - Z) (σ * val l - F)
    norm_num [-abs_mul] at el hV ey htl ⊢; linarith only [a, b, hV, el, ey, htl, bs, hX, t0]
  have hZ : 975 / 1000 * t ≤ |σ * Z| := by
    have a := abs_sub_abs_le_abs_sub (val y) (σ * Z)
    have c := abs_sub_abs_le_abs_sub (val (tmTL m T x).1 + val l) (val y)
    rw [abs_sub_comm (val (tmTL m T x).1 + val l)] at c
    have b := abs_sub_abs_le_abs_sub (val (tmTL m T x).1) (-val l)
    rw [sub_neg_eq_add, abs_neg, aT] at b
    norm_num [-abs_mul] at hW a bl ey ⊢; linarith only [a, b, c, hW, bl, ey, bs, hX, t0]
  have hu := ulp_ge (σ * Z)
  rw [zpow_neg] at hu
  norm_num [-abs_mul] at hW hu hZ ⊢
  linarith only [hW, hu, hZ, t0]

end Mathri.Sinh
