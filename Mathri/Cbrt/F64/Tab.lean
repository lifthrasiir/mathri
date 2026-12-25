/-
The tiers of the binary64 `cbrt` on the table of `mathri_cbrt_cr`, in round-to-nearest, on a normal
`x`, with FMA or without. The reduction is that of `mathri_cbrt_cr` (`Mathri.Cbrt.F64.w_red`),

    t = M·R[j] - 1, |t| ≤ 299/65536;    ∛x = g·(1 + lam)·(1 + V), (1 + V)³ = 1 + t

and then, with the polynomials of `Mathri.Cbrt.TabPoly`:

    p24:  g + (g·t)·(c2·t + c1)
    p15:  g + g·(t²·(c3·t + c2) + (c1·t + c0))
    p0:   g + g·(t²·((c5·t + c4)·t² + (c3·t + c2)) + (c1·t + lam))

On every other `x`, `slow`, a whole program with the promise, called cold.
-/
module

public import Mathri.Cbrt.F64.CR.FastD6
public import Mathri.Cbrt.F64.Spec
public import Mathri.Cbrt.TabPoly
public import Mathri.F64.MulAdd
public import Mathri.IR.Cold
import Mathri.Cbrt.F64.Red
import Mathri.F64.EFT
import Mathri.F64.Tight
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Cbrt

set_option exponentiation.threshold 2000

/-! ## The models -/

/-- `t`. -/
def tabT (b : Bool) (w : BitVec 64) : Binary64 := ma b (cbSig w) (cbR w) (d64 wNeg1)

/-- The result of `p24`. -/
def tab2 (b : Bool) (g t : Binary64) : Binary64 :=
  ma b (g * t) (ma b (d64 TabPoly.w2_2) t (d64 TabPoly.w2_1)) g

/-- The `P` of `p15`. -/
def tab3P (b : Bool) (t : Binary64) : Binary64 :=
  ma b (t * t) (ma b (d64 TabPoly.w3_3) t (d64 TabPoly.w3_2))
    (ma b (d64 TabPoly.w3_1) t (d64 TabPoly.w3_0))

/-- The `P` of `p0`. -/
def tab5P (b : Bool) (t lam : Binary64) : Binary64 :=
  ma b (t * t)
    (ma b (ma b (d64 TabPoly.w5_5) t (d64 TabPoly.w5_4)) (t * t)
      (ma b (d64 TabPoly.w5_3) t (d64 TabPoly.w5_2)))
    (ma b (d64 TabPoly.w5_1) t lam)

/-- The degree of the polynomial. -/
inductive Deg | d2 | d3 | d5

/-- The result on the word `w` of a normal `x`. -/
def tabV (b : Bool) (w : BitVec 64) : Deg → Binary64
  | .d2 => tab2 b (dG w) (tabT b w)
  | .d3 => ma b (dG w) (tab3P b (tabT b w)) (dG w)
  | .d5 => ma b (dG w) (tab5P b (tabT b w) (dL w)) (dG w)

/-- The model. -/
def tabF (b : Bool) (d : Deg) (slow : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if dNormal (bits64 x) then tabV b (bits64 x) d else slow x

/-! ## The program -/

/-- The result in the context `[t, g, 2n, …]`. -/
def tabVIR {Γ : List Ty} (b : Bool) : Deg → Exp (.f64 :: .f64 :: .u64 :: Γ) .f64
  | .d2 => maIR b (.mul64 (v# 1) (v# 0))
      (maIR b (.f64 TabPoly.w2_2) (v# 0) (.f64 TabPoly.w2_1)) (v# 1)
  | .d3 => .let_ (.mul64 (v# 0) (v# 0))
      (maIR b (v# 2) (maIR b (v# 0) (maIR b (.f64 TabPoly.w3_3) (v# 1) (.f64 TabPoly.w3_2))
        (maIR b (.f64 TabPoly.w3_1) (v# 1) (.f64 TabPoly.w3_0))) (v# 2))
  | .d5 => .let_ (.mul64 (v# 0) (v# 0))
      (maIR b (v# 2) (maIR b (v# 0)
        (maIR b (maIR b (.f64 TabPoly.w5_5) (v# 1) (.f64 TabPoly.w5_4)) (v# 0)
          (maIR b (.f64 TabPoly.w5_3) (v# 1) (.f64 TabPoly.w5_2)))
        (maIR b (.f64 TabPoly.w5_1) (v# 1)
          (.ofBits64 (.table D6Data.T (.trunc (.iadd (v# 3) (.word 1#64))))))) (v# 2))

/-- The program. -/
def tabFn (b : Bool) (d : Deg) (slow : Fn1D) (slowName name : String) : Fn1D := ⟨name,
  -- w: [w, x]
  .let_ (.bits64 (v# 0))
  -- a: [a, w, x]
  (.let_ (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x10000000000000#64)) (.word 0x7fe0000000000000#64)) true)
    -- E: [E, a, w, x]
    (.let_ (.shr (v# 0) 52)
    -- k: [k, E, a, w, x]
    (.let_ (.shr (.imul (v# 0) (.word 0x5556#64)) 16)
    -- j: [j, k, E, a, w, x]
    (.let_ (.and (.shr (v# 3) 45) (.word 127#64))
    -- n: [2n, j, k, E, a, w, x]
    (.let_ (.shl (.iadd (.shl (.isub (v# 2) (.imul (v# 1) (.word 3#64))) 7) (v# 0)) 1)
    -- g: [g, 2n, j, k, E, a, w, x]
    (.let_ (.ofBits64 (.or
        (.iadd (.table D6Data.T (.trunc (v# 0))) (.shl (.isub (v# 2) (.word 341#64)) 52))
        (.and (v# 5) (.word 0x8000000000000000#64))))
    -- t: [t, g, 2n, j, k, E, a, w, x]
    (.let_ (maIR b
        (.ofBits64 (.or (.and (v# 6) (.word 0xfffffffffffff#64)) (.word 0x3ff0000000000000#64)))
        (.ofBits64 (.table Data.R (.trunc (v# 2)))) (.f64 wNeg1))
      (tabVIR b d)))))))
    (slow.cold slowName (v# 2))))⟩

theorem tabFn_run (b : Bool) (d : Deg) (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (tabFn b d slow slowName name).run x = tabF b d slow.run x := by
  unfold tabFn tabF Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  refine if_congr Iff.rfl ?_ rfl
  cases b <;> cases d <;> rfl

/-! ## The errors -/

private theorem coef {w : ℕ} {q : ℚ} (h : cbQ w = some q) (B : ℚ) (hB : |q| ≤ B) :
    Fin64 (d64 w) ∧ |val (d64 w) - (q : ℝ)| ≤ 0 ∧ |(q : ℝ)| ≤ (B : ℝ) := by
  obtain ⟨f, v⟩ := cbQ_spec h
  refine ⟨f, by rw [show val (d64 w) = _ from v, sub_self, abs_zero], ?_⟩
  have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this

private theorem self (a : ℝ) : |a - a| ≤ 0 := by rw [sub_self, abs_zero]

/-- `t`, by one FMA or by a product and a sum. -/
private theorem t_err (b : Bool) {sg r : Binary64} (fs : Fin64 sg) (fr : Fin64 r)
    (h : |val sg * val r - 1| ≤ 299 / 65536) :
    Fin64 (ma b sg r (d64 wNeg1)) ∧ |val (ma b sg r (d64 wNeg1)) - (val sg * val r - 1)| ≤
      101 / 100 / 2 ^ 53 := by
  obtain ⟨fo, vo⟩ := of_decodes (show decodes wNeg1 (-1) = true by decide +kernel)
  have vo' : val (d64 wNeg1) = -1 := (show _ = _ from vo).trans (by norm_num)
  have big : (2 : ℝ) ^ (-7 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  cases b with
  | true =>
    have e : val sg * val r + val (d64 wNeg1) = val sg * val r - 1 := by rw [vo']; ring
    have h7 : |val sg * val r - 1| ≤ 2 ^ (-7 : ℤ) := h.trans (by norm_num)
    have f := fma_fin fs fr fo (by rw [e]; exact h7.trans big)
    refine ⟨f, ?_⟩
    have h3 := rn_half (-7) (by norm_num) h7
    change |val (ExecFloat.Binary.fma sg r (d64 wNeg1)) - _| ≤ _
    rw [fma_val f, e]
    exact h3.trans (by norm_num)
  | false =>
    have h' := abs_le.1 h
    have h1 : |val sg * val r| ≤ 2 ^ (1 : ℤ) := by
      rw [abs_le]; constructor <;> norm_num <;> linarith only [h'.1, h'.2]
    have f1 : Fin64 (sg * r) := mul_fin fs fr (h1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have e1 := rn_half 1 (by norm_num) h1
    rw [← mul_val f1, show (2 : ℝ) ^ ((1 : ℤ) - 54) = 1 / 2 ^ 53 by norm_num] at e1
    have e1' := abs_le.1 e1
    have h7 : |val (sg * r) + val (d64 wNeg1)| ≤ 2 ^ (-7 : ℤ) := by
      rw [vo', abs_le]; constructor <;> norm_num at e1' ⊢ <;> linarith only [h'.1, h'.2, e1'.1, e1'.2]
    have f := add_fin f1 fo (h7.trans big)
    refine ⟨f, ?_⟩
    have h3 := rn_half (-7) (by norm_num) h7
    change |val (sg * r + d64 wNeg1) - _| ≤ _
    rw [← add_val f, vo', show (2 : ℝ) ^ ((-7 : ℤ) - 54) = 1 / 2 ^ 61 by norm_num] at h3
    rw [show val (sg * r + d64 wNeg1) - (val sg * val r - 1) =
      (val (sg * r + d64 wNeg1) - (val (sg * r) + -1)) + (val (sg * r) - val sg * val r) by ring]
    exact (abs_add_le _ _).trans ((add_le_add h3 e1).trans (by norm_num))

/-- The polynomial near `1 + ·` a value whose cube is near `M·R[j]`. -/
private theorem near {p t X Y e e' : ℝ} (hY : |Y| ≤ 16 / 10000) (hc : |(1 + p) ^ 3 - (1 + t)| ≤ e)
    (ht : |t - (X - 1)| ≤ 101 / 100 / 2 ^ 53) (hX : |(1 + Y) ^ 3 - X| ≤ e')
    (he : e + 101 / 100 / 2 ^ 53 + e' ≤ 1 / 1000) :
    |p - Y| ≤ (e + 101 / 100 / 2 ^ 53 + e') / (298 / 100) := by
  have := near_of_cube (A := 1 + p) (B := 1 + Y) (by rwa [add_sub_cancel_left])
    (e := e + 101 / 100 / 2 ^ 53 + e') (by
      rw [show (1 + p) ^ 3 - (1 + Y) ^ 3 = ((1 + p) ^ 3 - (1 + t)) + (t - (X - 1)) +
        -((1 + Y) ^ 3 - X) by ring]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_neg]
      exact add_le_add (add_le_add hc ht) hX) he
  rwa [show 1 + p - (1 + Y) = p - Y by ring] at this

/-- **The last operation**: `a·c + g` near `g·(1 + W)`, but for the rounding of the sum. -/
private theorem out_err (b : Bool) {a c g : Binary64} {W E : ℝ} (fa : Fin64 a) (fc : Fin64 c)
    (fg : Fin64 g) (g1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val g|) (g2 : |val g| ≤ 2 ^ (400 : ℤ))
    (h : |val a * val c - val g * W| ≤ |val g| * E) (hE : E ≤ 1 / 1000) (hW : |W| ≤ 16 / 10000) :
    ∃ z, Fin64 (ma b a c g) ∧ val (ma b a c g) = Model.roundAt fmt z ∧
      |z - val g * (1 + W)| ≤ |val g| * (E + 1 / 300 / 2 ^ 53) := by
  have big : (2 : ℝ) ^ (400 : ℤ) * 2 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_add_one₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη : η ≤ 1 / 2 ^ 100 * |val g| := by
    have : η ≤ 1 / 2 ^ 100 * (2 : ℝ) ^ (-900 : ℤ) := by norm_num [η]
    generalize (2 : ℝ) ^ (-900 : ℤ) = q at *
    generalize η = n at *
    linarith only [this, g1]
  have hg0 := abs_nonneg (val g)
  have hgE := mul_le_mul_of_nonneg_left hE hg0
  have hgW : |val g * W| ≤ |val g| * (16 / 10000) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hW hg0
  have hp := abs_le_of_sub h
  have h1 : |val a * val c - val g * W| ≤ |val g| * E := h
  have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
  cases b with
  | true =>
    refine ⟨val a * val c + val g, ?_⟩
    have f : Fin64 (ExecFloat.Binary.fma a c g) := fma_fin fa fc fg (by
      have := abs_add_le (val a * val c) (val g)
      linarith only [this, hp, hgW, hgE, g2, big, hg0])
    refine ⟨f, fma_val f, ?_⟩
    rw [show val a * val c + val g - val g * (1 + W) = val a * val c - val g * W by ring]
    linarith only [h, hg0]
  | false =>
    have f1 : Fin64 (a * c) := mul_fin fa fc (by linarith only [hp, hgW, hgE, g2, big, hg0])
    have e1 := roundAt_err (val a * val c)
    rw [← mul_val f1, u0] at e1
    have hp1 := abs_le_of_sub e1
    refine ⟨val (a * c) + val g, ?_⟩
    have f : Fin64 (a * c + g) := add_fin f1 fg (by
      have := abs_add_le (val (a * c)) (val g)
      generalize η = n at *
      linarith only [this, hp1, hp, hgW, hgE, g2, big, hg0, hη])
    refine ⟨f, add_val f, ?_⟩
    rw [show val (a * c) + val g - val g * (1 + W) =
      (val (a * c) - val a * val c) + (val a * val c - val g * W) by ring]
    refine (abs_add_le _ _).trans ?_
    generalize η = n at *
    linarith only [e1, h, hp, hgW, hgE, hη, hg0]

/-- `t²`. -/
private theorem sq_err {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 200) :
    Fin64 (t * t) ∧ |val (t * t) - val t * val t| ≤ 1 / 2 ^ 68 ∧ |val t * val t| ≤ 1 / 40000 := by
  have k2 : |val t * val t| ≤ 1 / 200 * (1 / 200) := pm ht ht
  have g2 : Fin64 (t * t) := mul_fin ft ft (k2.trans (by norm_num))
  refine ⟨g2, ?_, k2.trans (by norm_num)⟩
  rw [mul_val g2]
  refine (roundAt_err _).trans ?_
  have := mul_le_mul_of_nonneg_left k2 (by norm_num [u] : (0 : ℝ) ≤ u)
  refine (add_le_add_left this _).trans (by norm_num [u, η])

/-- The roundings of `p15`'s `P`. -/
private theorem tab3P_err (b : Bool) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 200) :
    Fin64 (tab3P b t) ∧ |val (tab3P b t) - TabPoly.poly3 (val t)| ≤ 1 / 2 ^ 58 := by
  obtain ⟨f0, e0, b0⟩ := coef TabPoly.q3_0_ok (1 / 2 ^ 30) (by unfold TabPoly.q3_0; norm_num [abs_le])
  obtain ⟨f1, e1, b1⟩ := coef TabPoly.q3_1_ok (1 / 2) (by unfold TabPoly.q3_1; norm_num [abs_le])
  obtain ⟨f2, e2, b2⟩ := coef TabPoly.q3_2_ok (1 / 8) (by unfold TabPoly.q3_2; norm_num [abs_le])
  obtain ⟨f3, e3, b3⟩ := coef TabPoly.q3_3_ok (1 / 8) (by unfold TabPoly.q3_3; norm_num [abs_le])
  push_cast at b0 b1 b2 b3
  obtain ⟨g2, h2, k2⟩ := sq_err ft ht
  unfold tab3P
  obtain ⟨g3, h3⟩ := maE b f3 ft f2 e3 (self _) e2 b3 ht b2 (by norm_num)
  replace h3 := h3.trans (show _ ≤ (1 : ℝ) / 2 ^ 55 by norm_num)
  have k3 : |(TabPoly.q3_3 : ℝ) * val t + TabPoly.q3_2| ≤ 126 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm b3 ht) b2).trans (by norm_num))
  obtain ⟨g4, h4⟩ := maE b f1 ft f0 e1 (self _) e0 b1 ht b0 (by norm_num)
  replace h4 := h4.trans (show _ ≤ (1 : ℝ) / 2 ^ 59 by norm_num)
  have k4 : |(TabPoly.q3_1 : ℝ) * val t + TabPoly.q3_0| ≤ 26 / 10000 :=
    (abs_add_le _ _).trans ((add_le_add (pm b1 ht) b0).trans (by norm_num))
  obtain ⟨g5, h5⟩ := maE b g2 g3 g4 h2 h3 h4 k2 k3 k4 (by norm_num)
  refine ⟨g5, ?_⟩
  rw [show TabPoly.poly3 (val t) = val t * val t * ((TabPoly.q3_3 : ℝ) * val t + TabPoly.q3_2) +
    ((TabPoly.q3_1 : ℝ) * val t + TabPoly.q3_0) by unfold TabPoly.poly3; ring]
  exact h5.trans (by norm_num)

/-- The roundings of `p0`'s `P`. -/
private theorem tab5P_err (b : Bool) {t lam : Binary64} (ft : Fin64 t) (fl : Fin64 lam)
    (ht : |val t| ≤ 1 / 200) (hl : |val lam| ≤ 1 / 2 ^ 53) :
    Fin64 (tab5P b t lam) ∧ |val (tab5P b t lam) - (val lam + TabPoly.poly5 (val t))| ≤ 1 / 90 / 2 ^ 53 := by
  obtain ⟨f1, e1, b1⟩ := coef TabPoly.q5_1_ok (334 / 1000) (by unfold TabPoly.q5_1; norm_num [abs_le])
  obtain ⟨f2, e2, b2⟩ := coef TabPoly.q5_2_ok (1 / 8) (by unfold TabPoly.q5_2; norm_num [abs_le])
  obtain ⟨f3, e3, b3⟩ := coef TabPoly.q5_3_ok (1 / 8) (by unfold TabPoly.q5_3; norm_num [abs_le])
  obtain ⟨f4, e4, b4⟩ := coef TabPoly.q5_4_ok (1 / 8) (by unfold TabPoly.q5_4; norm_num [abs_le])
  obtain ⟨f5, e5, b5⟩ := coef TabPoly.q5_5_ok (1 / 8) (by unfold TabPoly.q5_5; norm_num [abs_le])
  push_cast at b1 b2 b3 b4 b5
  obtain ⟨g2, h2, k2⟩ := sq_err ft ht
  unfold tab5P
  obtain ⟨g3, h3⟩ := maE b f3 ft f2 e3 (self _) e2 b3 ht b2 (by norm_num)
  replace h3 := h3.trans (show _ ≤ (1 : ℝ) / 2 ^ 55 by norm_num)
  have k3 : |(TabPoly.q5_3 : ℝ) * val t + TabPoly.q5_2| ≤ 126 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm b3 ht) b2).trans (by norm_num))
  obtain ⟨g4, h4⟩ := maE b f5 ft f4 e5 (self _) e4 b5 ht b4 (by norm_num)
  replace h4 := h4.trans (show _ ≤ (1 : ℝ) / 2 ^ 55 by norm_num)
  have k4 : |(TabPoly.q5_5 : ℝ) * val t + TabPoly.q5_4| ≤ 126 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm b5 ht) b4).trans (by norm_num))
  obtain ⟨g5, h5⟩ := maE b g4 g2 g3 h4 h2 h3 k4 k2 k3 (by norm_num)
  replace h5 := h5.trans (show _ ≤ (1 : ℝ) / 2 ^ 54 by norm_num)
  have k5 := (abs_add_le _ _).trans ((add_le_add (pm k4 k2) k3).trans
    (show _ ≤ (127 / 1000 : ℝ) by norm_num))
  obtain ⟨g6, h6⟩ := maE b f1 ft fl e1 (self _) (self _) b1 ht hl (by norm_num)
  replace h6 := h6.trans (show _ ≤ (1 : ℝ) / 190 / 2 ^ 53 by norm_num)
  have k6 : |(TabPoly.q5_1 : ℝ) * val t + val lam| ≤ 168 / 100000 :=
    (abs_add_le _ _).trans ((add_le_add (pm b1 ht) hl).trans (by norm_num))
  obtain ⟨g7, h7⟩ := maE b g2 g5 g6 h2 h5 h6 k2 k5 k6 (by norm_num)
  refine ⟨g7, ?_⟩
  rw [show val lam + TabPoly.poly5 (val t) = val t * val t *
      (((TabPoly.q5_5 : ℝ) * val t + TabPoly.q5_4) * (val t * val t) +
        ((TabPoly.q5_3 : ℝ) * val t + TabPoly.q5_2)) + ((TabPoly.q5_1 : ℝ) * val t + val lam) by
    unfold TabPoly.poly5; ring]
  exact h7.trans (by norm_num)

/-- The exponent of the promise. -/
def Deg.p : Deg → ℤ
  | .d2 => 24
  | .d3 => 15
  | .d5 => 0

/-- From `out_err` to units, coarsely. -/
private theorem coarse {z v g W E : ℝ} {y : Binary64} (hy : val y = Model.roundAt fmt z)
    (hv : v = g * (1 + W)) (hW : |W| ≤ 16 / 10000) (h : |z - v| ≤ |g| * E) {n : ℕ}
    (hE : E + 2 / 2 ^ 53 ≤ 998 / 1000 * (2 ^ n / 2 ^ 53)) (hE1 : E ≤ 1 / 100)
    (hg : (2 : ℝ) ^ (-900 : ℤ) ≤ |g|) : |val y - v| ≤ 2 ^ n * ulp v := by
  have hη : η ≤ 1 / 2 ^ 100 * |g| := by
    have : η ≤ 1 / 2 ^ 100 * (2 : ℝ) ^ (-900 : ℤ) := by norm_num [η]
    generalize (2 : ℝ) ^ (-900 : ℤ) = q at *
    generalize η = n at *
    linarith only [this, hg]
  have hg0 := abs_nonneg g
  have hu := ulp_ge v
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hW' := abs_le.1 hW
  have h1 : 998 / 1000 * |g| ≤ |v| := by
    rw [hv, abs_mul, abs_of_pos (show 0 < 1 + W by linarith only [hW'.1])]
    have := mul_le_mul_of_nonneg_left hW'.1 hg0
    linarith only [this, hg0]
  have h2 : |v| ≤ 1002 / 1000 * |g| := by
    rw [hv, abs_mul, abs_of_pos (show 0 < 1 + W by linarith only [hW'.1])]
    have := mul_le_mul_of_nonneg_left hW'.2 hg0
    linarith only [this, hg0]
  have hz := abs_le_of_sub h
  have e := roundAt_err z
  rw [← hy, show u = 1 / 2 ^ 53 by norm_num [u]] at e
  have t := abs_sub_le (val y) z v
  have k1 := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 2 ^ n)
  have k2 := mul_le_mul_of_nonneg_right hE hg0
  have k3 := mul_le_mul_of_nonneg_right hE1 hg0
  have k4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ n / 2 ^ 53)
  generalize η = m at *
  linarith only [t, e, h, hz, h2, hη, k1, k2, k3, k4, hg0]

/-- **The tiers on a normal `x`.** -/
private theorem tabV_err (b : Bool) (d : Deg) {x : Binary64} (h : dNormal (bits64 x)) :
    Fin64 (tabV b (bits64 x) d) ∧
      |val (tabV b (bits64 x) d) - cbrt (val x)| ≤ 2 ^ d.p * ulp (cbrt (val x)) := by
  obtain ⟨-, -, W, V, R⟩ := w_red h
  obtain ⟨ft, et⟩ := t_err b R.fs R.fr R.t
  change Fin64 (tabT b (bits64 x)) at ft
  change |val (tabT b (bits64 x)) - _| ≤ _ at et
  have fg := R.fg
  have g1 := R.g1
  have g2 := R.g2
  have hW := R.w
  have ht : |val (tabT b (bits64 x))| ≤ 29901 / 6553600 :=
    (abs_le_of_sub et).trans ((add_le_add_left R.t _).trans (by norm_num))
  have ht' : |val (tabT b (bits64 x))| ≤ 1 / 200 := ht.trans (by norm_num)
  have hv := R.v
  have hg0 := abs_nonneg (val (dG (bits64 x)))
  cases d with
  | d2 =>
    have e2 := near hW (TabPoly.cube2 ht) et R.wc (by norm_num)
    unfold tabV tab2
    generalize tabT b (bits64 x) = t at *
    generalize dG (bits64 x) = g at *
    obtain ⟨f1, q1, b1⟩ := coef TabPoly.q2_1_ok (1 / 2) (by unfold TabPoly.q2_1; norm_num [abs_le])
    obtain ⟨f2, q2, b2⟩ := coef TabPoly.q2_2_ok (1 / 8) (by unfold TabPoly.q2_2; norm_num [abs_le])
    push_cast at b1 b2
    obtain ⟨fc, hc⟩ := maE b f2 ft f1 q2 (self _) q1 b2 ht' b1 (by norm_num)
    replace hc := hc.trans (show _ ≤ (1 : ℝ) / 2 ^ 53 by norm_num)
    have kc : |val (ma b (d64 TabPoly.w2_2) t (d64 TabPoly.w2_1))| ≤ 1 :=
      (abs_le_of_sub hc).trans ((add_le_add_left ((abs_add_le _ _).trans (add_le_add (pm b2 ht') b1))
        _).trans (by norm_num))
    generalize ma b (d64 TabPoly.w2_2) t (d64 TabPoly.w2_1) = c at *
    have hgt : |val g * val t| ≤ |val g| * (1 / 200) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht' hg0
    have fa : Fin64 (g * t) := mul_fin fg ft (by
      have : (2 : ℝ) ^ (400 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith only [hgt, g2, this, hg0])
    have ea := roundAt_err (val g * val t)
    rw [← mul_val fa, show u = 1 / 2 ^ 53 by norm_num [u]] at ea
    have hη : η ≤ 1 / 2 ^ 100 * |val g| := by
      have : η ≤ 1 / 2 ^ 100 * (2 : ℝ) ^ (-900 : ℤ) := by norm_num [η]
      generalize (2 : ℝ) ^ (-900 : ℤ) = q at *
      generalize η = n at *
      linarith only [this, g1]
    have hp : |val (g * t) * val c - val g * W| ≤ |val g| * (158 / 100 / 10 ^ 9) := by
      rw [show val (g * t) * val c - val g * W = (val (g * t) - val g * val t) * val c +
        val g * (val t * (val c - ((TabPoly.q2_2 : ℝ) * val t + TabPoly.q2_1)) +
          (TabPoly.poly2 (val t) - W)) by unfold TabPoly.poly2; ring]
      have k1 := pm ea kc
      have k2 := (abs_add_le _ _).trans (add_le_add (pm ht' hc) e2)
      have k3 := mul_le_mul_of_nonneg_left (k2.trans (show _ ≤ (157 : ℝ) / 100 / 10 ^ 9 by norm_num)) hg0
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (val g)]
      generalize η = n at *
      linarith only [k1, k3, hgt, hη, hg0]
    obtain ⟨z, f, vy, hz⟩ := out_err b fa fc fg g1 g2 hp (by norm_num) hW
    refine ⟨f, ?_⟩
    rw [← hv] at hz
    exact coarse (n := 24) vy hv hW hz (by norm_num) (by norm_num) g1
  | d3 =>
    have e2 := near hW (TabPoly.cube3 ht) et R.wc (by norm_num)
    obtain ⟨fP, eP⟩ := tab3P_err b ft ht'
    have eW : |val (tab3P b (tabT b (bits64 x))) - W| ≤ 24 / 10 / 10 ^ 12 :=
      (abs_sub_le _ _ _).trans ((add_le_add eP e2).trans (by norm_num))
    unfold tabV
    obtain ⟨z, f, vy, hz⟩ := out_err (E := 24 / 10 / 10 ^ 12) b fg fP fg g1 g2 (by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left eW hg0) (by norm_num) hW
    refine ⟨f, ?_⟩
    rw [← hv] at hz
    exact coarse (n := 15) vy hv hW hz (by norm_num) (by norm_num) g1
  | d5 =>
    have e2 := near R.vs (TabPoly.cube5 ht) et R.vc (by norm_num)
    obtain ⟨fP, eP⟩ := tab5P_err b ft R.fl ht' R.l
    have eW : |val (tab5P b (tabT b (bits64 x)) (dL (bits64 x))) - W| ≤ 48 / 100 / 2 ^ 53 := by
      rw [show val (tab5P b (tabT b (bits64 x)) (dL (bits64 x))) - W =
        (val (tab5P b (tabT b (bits64 x)) (dL (bits64 x))) -
          (val (dL (bits64 x)) + TabPoly.poly5 (val (tabT b (bits64 x))))) +
        (TabPoly.poly5 (val (tabT b (bits64 x))) - V) + -(val (dL (bits64 x)) * V) by
          linear_combination -R.wv]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_neg]
      exact (add_le_add (add_le_add eP e2) (pm R.l R.vs)).trans (by norm_num)
    unfold tabV
    obtain ⟨z, f, vy, hz⟩ := out_err (E := 48 / 100 / 2 ^ 53) b fg fP fg g1 g2 (by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left eW hg0) (by norm_num) hW
    refine ⟨f, ?_⟩
    rw [vy, show (2 : ℝ) ^ Deg.d5.p = 1 from zpow_zero _, one_mul]
    refine rn_one ?_
    rw [← hv] at hz
    have hu := ulp_ge (cbrt (val x))
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
    have hW' := abs_le.1 hW
    have h1 : 998 / 1000 * |val (dG (bits64 x))| ≤ |cbrt (val x)| := by
      rw [hv, abs_mul, abs_of_pos (show 0 < 1 + W by linarith only [hW'.1])]
      have := mul_le_mul_of_nonneg_left hW'.1 hg0
      linarith only [this, hg0]
    linarith only [hz, hu, h1, hg0]

/-- **The program keeps its promise**, given a slow path that does. -/
theorem tabFn_spec (b : Bool) (d : Deg) {slow : Fn1D} (hS : CbrtSpec64 slow.run d.p)
    (slowName name : String) : CbrtSpec64 (tabFn b d slow slowName name).run d.p := by
  rw [show (tabFn b d slow slowName name).run = tabF b d slow.run from
    funext (tabFn_run b d slow slowName name)]
  obtain ⟨hin, e1, e2, e3, e4⟩ := hS
  have hslow : ∀ {x : Binary64}, ¬ (Fin64 x ∧ val x ≠ 0) → tabF b d slow.run x = slow.run x := by
    intro x hx
    unfold tabF
    rw [ite_eq_right]
    intro h
    obtain ⟨fx, h0, -⟩ := w_red h
    exact hx ⟨fx, h0⟩
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold tabF
    split_ifs with h
    · exact tabV_err b d h
    · exact hin x hx
  · rw [hslow (fun h => absurd h.1 (by decide))]; exact e1
  · rw [hslow (fun h => absurd h.1 (by decide))]; exact e2
  · rw [hslow (fun h => sp64_nan_not_fin hx h.1)]; exact e3 x hx
  · rw [hslow (fun h => h.2 h0)]; exact e4 x hx h0

end Mathri.Cbrt.F64
