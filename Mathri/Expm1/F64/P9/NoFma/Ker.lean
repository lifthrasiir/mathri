/-
The kernels of the `p9` tiers of the binary64 `expm1`, `exp2m1` and `exp10m1` without FMA, on the table
of `Mathri.Expm1.ker9E` and one polynomial, of `e^y - 1`:

    q = y + y²·(1/2 + y·(C3 + y·C4))        y ≈ r·log b, r the reduced argument
    (t - 1) + t·q                           t = RN(2^(k/512))

* `ker9NQ`: `q` within `0.9·2^-47` relatively of `e^ρ - 1`, for `y` within `3·2^-53` of `ρ`;
* `ker9NE`, `ker9NE_ok`: the kernel of `expm1`, with the reduction in two steps (`Mathri.Exp.stepRedNk`),
  within `2^9` ulp for `2^-54 ≤ |x| < 512`;
* `quickMNP9_spec`: the program. No axiom.
-/
module

public import Mathri.Exp.F64.PnErr
public import Mathri.Expm1.F64.M1Fn
public import Mathri.Expm1.F64.P9.Ker
import Mathri.Expm1.F64.M1End
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp.F64.CR.QuickRed
import Mathri.Exp.F64.Red
import Mathri.Exp2.F64.CR.Quick
import Mathri.Expm1.F64.P9.Poly
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.Exp
import Mathri.Promise

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `q ≈ e^y - 1`. -/
def ker9NQF (y : Binary64) : Binary64 :=
  y + y * y * (d64 wQC2 + y * (d64 wQC3 + y * d64 wQC4))

/-- The table and `q`, on `[v, y, …]`; `c` on `[q, w, t, i, v, y, …]`. -/
def ker9NIR (T : List (BitVec 64)) {Γ : List Ty} {τ : Ty}
    (c : Exp (.f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .f64 :: Γ) τ) : Exp (.u64 :: .f64 :: Γ) τ :=
  tab1IR T
    -- w: [w, t, i, v, y, …]
    (.note (.rem "\nq = e^y - 1, so that b^x - 1 = (t - 1) + t*q.") <|
      .let_ "w" (.mul64 (v# 3) (v# 3))
    -- q: [q, w, t, i, v, y, …]
    (.let_ "q" (.add64 (v# 4) (.mul64 (v# 0) (.add64 (.f64 wQC2) (.mul64 (v# 4)
        (.add64 (.f64 wQC3) (.mul64 (v# 4) (.f64 wQC4))))))) c))

/-- `q` with its roundings, relatively. -/
private theorem ker9NQ_y {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 678 / 10 ^ 6) :
    Fin64 (ker9NQF r) ∧
      |val (ker9NQF r) - (Real.exp (val r) - 1)| ≤ 8 / 10 / 2 ^ 47 * |val r| + 1 / 2 ^ 195 := by
  obtain ⟨f2, v2, f3, v3, f4, v4⟩ := wQC_spec
  have b2 : |val (d64 wQC2)| ≤ 1 / 2 := by rw [v2]; norm_num
  have b3 : |val (d64 wQC3)| ≤ 17 / 100 := by rw [v3]; norm_num [abs_le]
  have b4 : |val (d64 wQC4)| ≤ 5 / 100 := by rw [v4]; norm_num [abs_le]
  have hη := η_le
  unfold ker9NQF
  obtain ⟨g4, e4, -⟩ := rn_mul fr f4 hr b4 (by norm_num)
  have m4 := pm hr b4
  have h4 : |val (r * d64 wQC4)| ≤ 1 / 10 ^ 4 := by
    have := abs_le_of_sub e4; rw [u_val] at this; linarith only [this, m4, hη]
  obtain ⟨g3, e3, -⟩ := rn_add f3 g4 b3 h4 (by norm_num)
  have m3 := (abs_add_le _ _).trans (add_le_add b3 h4)
  have h3 : |val (d64 wQC3 + r * d64 wQC4)| ≤ 2 / 10 := by
    have := abs_le_of_sub e3; rw [u_val] at this; linarith only [this, m3, hη]
  obtain ⟨g2, e2, -⟩ := rn_mul fr g3 hr h3 (by norm_num)
  have m2 := pm hr h3
  have h2 : |val (r * (d64 wQC3 + r * d64 wQC4))| ≤ 2 / 10 ^ 4 := by
    have := abs_le_of_sub e2; rw [u_val] at this; linarith only [this, m2, hη]
  obtain ⟨gp, ep, -⟩ := rn_add f2 g2 b2 h2 (by norm_num)
  have mp := (abs_add_le _ _).trans (add_le_add b2 h2)
  have hp : |val (d64 wQC2 + r * (d64 wQC3 + r * d64 wQC4))| ≤ 52 / 100 := by
    have := abs_le_of_sub ep; rw [u_val] at this; linarith only [this, mp, hη]
  obtain ⟨gw, ew, aw⟩ := rn_mul fr fr hr hr (by norm_num)
  obtain ⟨gm, em, am⟩ := rn_mul gw gp aw hp (by norm_num)
  obtain ⟨gq, eq, -⟩ := rn_add fr gm hr am (by norm_num)
  refine ⟨gq, ?_⟩
  rw [u_val] at e4 e3 e2 ep ew em eq
  rw [v4] at e4 m4
  rw [v3] at e3
  rw [v2] at ep
  set a4 := r * d64 wQC4
  set a3 := d64 wQC3 + a4
  set a2 := r * a3
  set p := d64 wQC2 + a2
  set w := r * r
  set m := w * p
  obtain ⟨R, hR⟩ : ∃ R, R = val r := ⟨_, rfl⟩
  rw [← hR] at hr e4 m4 e2 m2 ew eq ⊢
  set c3 : ℝ := 750599952838479 / 4503599627370496 with hc3
  set c4 : ℝ := 6004799503160661 / 144115188075855872 with hc4
  have e4' : |val a4 - R * c4| ≤ 1 / 2 ^ 60 := by linarith only [e4, m4, hη]
  have e3' : |val a3 - (c3 + val a4)| ≤ 1 / 2 ^ 55 := by rw [v3] at m3; linarith only [e3, m3, hη]
  have e2' : |val a2 - R * val a3| ≤ 1 / 2 ^ 60 := by linarith only [e2, m2, hη]
  have ep' : |val p - (1 / 2 + val a2)| ≤ 1 / 2 ^ 53 := by rw [v2] at mp; linarith only [ep, mp, hη]
  have e3R : |R * (val a3 - (c3 + R * c4))| ≤ 678 / 10 ^ 6 * (1 / 2 ^ 55 + 1 / 2 ^ 60) := by
    refine pm hr ?_
    rw [show val a3 - (c3 + R * c4) = (val a3 - (c3 + val a4)) + (val a4 - R * c4) by ring]
    exact (abs_add_le _ _).trans (add_le_add e3' e4')
  have eP : |val p - (1 / 2 + R * (c3 + R * c4))| ≤ 2 / 2 ^ 53 := by
    rw [show val p - (1 / 2 + R * (c3 + R * c4)) = (val p - (1 / 2 + val a2)) +
      (val a2 - R * val a3) + R * (val a3 - (c3 + R * c4)) by ring]
    have h1 := abs_add_le ((val p - (1 / 2 + val a2)) + (val a2 - R * val a3))
      (R * (val a3 - (c3 + R * c4)))
    have h2' := abs_add_le (val p - (1 / 2 + val a2)) (val a2 - R * val a3)
    refine (h1.trans (add_le_add (h2'.trans (add_le_add ep' e2')) e3R)).trans (by norm_num)
  have hR0 := abs_nonneg R
  have hRR : |R * R| ≤ 678 / 10 ^ 6 * |R| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hr hR0
  have ew' : |val w - R * R| ≤ 1 / 2 ^ 63 * |R| + 1 / 2 ^ 200 := by
    linarith only [ew, hRR, hη, hR0]
  have hwa : |val w| ≤ 679 / 10 ^ 6 * |R| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub ew'; linarith only [this, hRR, hR0]
  have hwp := pm hwa hp
  have em' : |val m - val w * val p| ≤ 1 / 2 ^ 63 * |R| + 1 / 2 ^ 199 := by
    linarith only [em, hwp, hη, hR0]
  have hma : |val m| ≤ 1 / 1000 * |R| + 1 / 2 ^ 198 := by
    have := abs_le_of_sub em'; linarith only [this, hwp, hR0]
  have eq' : |val (r + m) - (R + val m)| ≤ 1002 / 1000 / 2 ^ 53 * |R| + 1 / 2 ^ 199 := by
    have := abs_add_le R (val m); linarith only [eq, this, hma, hη, hR0]
  have m1 := pm ew' hp
  have m2' := pm hRR eP
  have hs := rel_poly (r := R) (T := 1) (R := 678 / 10 ^ 6) (c1 := 1) (c2 := 1 / 2) (c3 := c3) (c4 := c4)
    (d1 := 0) (d2 := 0) (d3 := 4 / 10 ^ 9) (d4 := 1 / 10 ^ 9) (A := 45 / 10 ^ 16) hr (by norm_num)
    (by rw [mul_one]; exact hr.trans (by norm_num)) (by norm_num) (by norm_num)
    (by rw [hc3]; norm_num [abs_le]) (by rw [hc4]; norm_num [abs_le]) (by norm_num)
  rw [mul_one] at hs
  rw [show val (r + m) - (Real.exp R - 1) = ((val (r + m) - (R + val m)) + (val m - val w * val p)) +
    (val w - R * R) * val p + R * R * (val p - (1 / 2 + R * (c3 + R * c4))) +
    (R * (1 + 1 / 2 * R + c3 * R ^ 2 + c4 * R ^ 3) - (Real.exp R - 1)) by ring]
  have a0 := abs_add_le (val (r + m) - (R + val m)) (val m - val w * val p)
  refine (abs_add4 _ _ _ _).trans ?_
  linarith only [a0, eq', em', m1, m2', hs, hR0]

/-- **`q`** against `e^ρ - 1`, for `y` relatively close to `ρ`. -/
theorem ker9NQ {y : Binary64} {ρ : ℝ} (fy : Fin64 y) (hρ : |ρ| ≤ 6775 / 10 ^ 7)
    (hy : |val y - ρ| ≤ 3 / 2 ^ 53 * |ρ| + 1 / 2 ^ 200) :
    Fin64 (ker9NQF y) ∧
      |val (ker9NQF y) - (Real.exp ρ - 1)| ≤ 9 / 10 / 2 ^ 47 * |ρ| + 1 / 2 ^ 190 := by
  have h0 := abs_nonneg ρ
  have hya := abs_le_of_sub hy
  obtain ⟨fq, hq⟩ := ker9NQ_y fy (by linarith only [hya, hρ])
  refine ⟨fq, ?_⟩
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := val y - ρ) (by linarith only [hy, hρ])
  have h2 : (val y - ρ) ^ 2 ≤ 1 / 1000 * |val y - ρ| := by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hy, hρ]) (abs_nonneg _)
  have h3 := abs_le_of_sub h1
  have h5 : |Real.exp ρ| ≤ 1001 / 1000 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := ρ) (by linarith only [hρ])
    have h6 : ρ ^ 2 ≤ 1 / 1000 * |ρ| := by
      rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hρ]) h0
    have h7 := abs_le_of_sub this
    have h8 := abs_add_le (Real.exp ρ - 1) 1
    rw [sub_add_cancel, abs_one] at h8
    linarith only [h6, h7, h8, hρ]
  have h4 : |Real.exp (val y) - Real.exp ρ| ≤ 4 / 2 ^ 53 * |ρ| + 1 / 2 ^ 199 := by
    rw [show Real.exp (val y) - Real.exp ρ = Real.exp ρ * (Real.exp (val y - ρ) - 1) by
      rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]]
    have := pm h5 h3
    linarith only [this, h2, hy, h0]
  rw [show val (ker9NQF y) - (Real.exp ρ - 1) = (val (ker9NQF y) - (Real.exp (val y) - 1)) +
    (Real.exp (val y) - Real.exp ρ) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [hq, h4, hya, h0]

/-- With `k = 0` the reduction returns `x`. -/
theorem redN_zero {x k H L : Binary64} (hx : Fin64 x) (fk : Fin64 k) (hk : val k = 0) (fH : Fin64 H)
    (fL : Fin64 L) (hxa : |val x| ≤ 2 ^ (1023 : ℤ)) : val ((x - k * H) - k * L) = val x := by
  have z : ∀ {c : Binary64}, Fin64 c → Fin64 (k * c) ∧ val (k * c) = 0 := fun {c} fc => by
    have f : Fin64 (k * c) := mul_fin fk fc (by rw [hk, zero_mul, abs_zero]; positivity)
    refine ⟨f, ?_⟩
    rw [mul_exact f (by rw [hk, zero_mul]; exact ⟨0, 0, by simp, by norm_num, by norm_num⟩), hk, zero_mul]
  obtain ⟨f1, v1⟩ := z fH
  obtain ⟨f2, v2⟩ := z fL
  have g1 : Fin64 (x - k * H) := sub_fin hx f1 (by rw [v1, sub_zero]; exact hxa)
  have w1 : val (x - k * H) = val x := by
    rw [sub_exact g1 (by rw [v1, sub_zero]; exact onGrid_val hx), v1, sub_zero]
  have g2 : Fin64 ((x - k * H) - k * L) := sub_fin g1 f2 (by rw [v2, sub_zero, w1]; exact hxa)
  rw [sub_exact g2 (by rw [v2, sub_zero, w1]; exact onGrid_val hx), v2, sub_zero, w1]

/-! ## The kernel of `expm1` -/

/-- The kernel as a program. -/
def ker9NE (T : List (BitVec 64)) : M1Ker where
  -- [q, w, t, i, v, y, k, s, x]
  Γ := [.f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64]
  t := .succ (.succ .zero)
  q := .zero
  x := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  ir := fun c =>
    -- s: [s, x]
    .note (.rem "Reduction: x = k*log(2)/512 + y, k an integer (log(2)/512 in two parts).") <|
    .note (.rem "k is in the low bits of s = x*512/log 2 + 1.5*2^52.") <|
    .let_ "s" (.add64 (.mul64 (v# 0) (.f64 wQInv)) (.f64 wSH52))
    -- k: [k, s, x]
    (.let_ "k" (.sub64 (v# 0) (.f64 wSH52))
    -- y: [y, k, s, x]
    (.let_ "y" (.sub64 (.sub64 (v# 2) (.mul64 (v# 0) (.f64 wPnL2H))) (.mul64 (v# 0) (.f64 wPnL2L)))
    -- v: [v, y, k, s, x]
    (.let_ "v" (.bits64 (v# 2)) (ker9NIR T c))))
  env := fun x =>
    let s := x * d64 wQInv + d64 wSH52
    let k := s - d64 wSH52
    let y := (x - k * d64 wPnL2H) - k * d64 wPnL2L
    let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
    .cons (ker9NQF y) (.cons (y * y) (.cons (quickTF T v) (.cons ((v &&& 511#64) <<< 1) (.cons v
      (.cons y (.cons k (.cons s (.cons x .nil))))))))
  ir_eval := fun _ _ => rfl
  x_get := fun _ => rfl

private theorem wNL_red : Fin64 (d64 wPnL2H) ∧ val (d64 wPnL2H) = ((372130559 : ℕ) : ℝ) / 2 ^ 38 ∧
    Fin64 (d64 wPnL2L) ∧
    val (d64 wPnL2L) = -3250300606318355 / 39614081257132168796771975168 := by
  have h2 := of_decodes (w := wPnL2H) (q := 372130559 / 274877906944) (by decide +kernel)
  have h3 := of_decodes (w := wPnL2L) (q := -3250300606318355 / 39614081257132168796771975168)
    (by decide +kernel)
  push_cast at h2 h3
  exact ⟨h2.1, by rw [h2.2]; norm_num, h3.1, h3.2⟩

/-- **The reduction**, with `k = n` and with `x` itself when `n = 0`. -/
theorem redNE {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 512) :
    let s := x * d64 wQInv + d64 wSH52
    let r := (x - (s - d64 wSH52) * d64 wPnL2H) - (s - d64 wSH52) * d64 wPnL2L
    ∃ n : ℤ, |n| ≤ 458002 ∧ (Fin64 (s - d64 wSH52) ∧ val (s - d64 wSH52) = n) ∧ (n = 0 → val r = val x) ∧
      Fin64 r ∧ |val r - (val x - n * (Real.log 2 / 512))| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 72 ∧
      |val x - n * (Real.log 2 / 512)| ≤ 67691 / 10 ^ 8 ∧ (n ≠ 0 → 6768 / 10 ^ 7 ≤ |val x|) ∧
      (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + n := by
  intro s r
  obtain ⟨fS, vS⟩ := wSH52_spec
  obtain ⟨f1, v1⟩ : Fin64 (d64 wQInv) ∧ val (d64 wQInv) = 3248660424278399 / 4398046511104 := by
    have := of_decodes (w := wQInv) (q := 3248660424278399 / 4398046511104) (by decide +kernel)
    push_cast at this; exact this
  obtain ⟨f2, v2, f3, v3⟩ := wNL_red
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at l1; unfold Mathri.Real.ln2Hi at l2
  push_cast at l1 l2
  have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hinv : |3248660424278399 / 4398046511104 - 1 / (Real.log 2 / 512)| ≤ 1 / 2 ^ 42 := by
    rw [one_div_div, abs_le]
    constructor
    · have : 512 / Real.log 2 ≤ 3248660424278399 / 4398046511104 + 1 / 2 ^ 42 := by
        rw [div_le_iff₀ hL0]; norm_num at l1 ⊢; linarith only [l1]
      linarith only [this]
    · have : 3248660424278399 / 4398046511104 - 1 / 2 ^ 42 ≤ 512 / Real.log 2 := by
        rw [le_div_iff₀ hL0]; norm_num at l2 ⊢; linarith only [l2]
      linarith only [this]
  have hC : |val (d64 wQInv)| ≤ 73867 / 100 := by rw [v1]; norm_num [abs_le]
  obtain ⟨n, hn, ⟨fk, vk⟩, fr, hrz, hz, hmod⟩ := stepRedNk (Λ := Real.log 2 / 512) (N := 458001) (g := 10)
    hx f1 fS f2 f3 vS v2 v3 (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (by norm_num at l1 ⊢; linarith only [l1]) (by norm_num at l2 ⊢; linarith only [l2])
    ((pm hxa.le hC).trans (by norm_num)) (by norm_num)
    (by
      rw [show val x * val (d64 wQInv) - val x / (Real.log 2 / 512) =
        val x * (3248660424278399 / 4398046511104 - 1 / (Real.log 2 / 512)) by rw [v1]; ring]
      exact (pm hxa.le hinv).trans (by norm_num))
    (by rw [abs_div, abs_neg]; norm_num [abs_of_pos])
    (by
      have : |((372130559 : ℕ) : ℝ) / 2 ^ 38 +
          -3250300606318355 / 39614081257132168796771975168 - Real.log 2 / 512| ≤ 1 / 2 ^ 118 + 26 / 10 ^ 31 := by
        rw [abs_le]; norm_num at l1 l2 ⊢; constructor <;> linarith only [l1, l2]
      refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num))
  have hz' : |val x - n * (Real.log 2 / 512)| ≤ 67691 / 10 ^ 8 := by
    refine hz.trans ?_
    norm_num at l2 ⊢; linarith only [l2]
  have hnZ : |n| ≤ 458002 := by
    have : |(n : ℝ)| ≤ 458002 := hn.trans (by norm_num)
    rw [← Int.cast_abs] at this; exact_mod_cast this
  refine ⟨n, hnZ, ⟨fk, vk⟩, fun hn0 => ?_, fr, hrz, hz', fun hn0 => ?_, hmod⟩
  · exact redN_zero hx fk (by rw [vk, hn0]; simp) f2 f3 (hxa.le.trans
      ((by norm_num : (512 : ℝ) ≤ 2 ^ (10 : ℤ)).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    have h1 := abs_sub_abs_le_abs_sub (n * (Real.log 2 / 512)) (val x)
    rw [abs_sub_comm, abs_mul, abs_of_pos (by positivity : 0 < Real.log 2 / 512)] at h1
    have h2 := mul_le_mul_of_nonneg_right hn1 (by positivity : 0 ≤ Real.log 2 / 512)
    norm_num at l1 hz' h1 h2 ⊢; linarith only [h1, h2, hz', l1]

/-- **The kernel** is within `2^9` ulp on `2^-54 ≤ |x| < 512`. -/
theorem ker9NE_ok {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {x : Binary64} (hx : Fin64 x) (hxl : 1 / 2 ^ 54 ≤ |val x|)
    (hxa : |val x| < 512) :
    Fin64 (((ker9NE T).T x - d64 wOne64) + (ker9NE T).T x * (ker9NE T).Q x) ∧
      |val (((ker9NE T).T x - d64 wOne64) + (ker9NE T).T x * (ker9NE T).Q x) - (Real.exp (val x) - 1)| ≤
        2 ^ (9 : ℤ) * ulp (Real.exp (val x) - 1) := by
  obtain ⟨n, hnZ, -, hr0, fr, hrz, hz', hx1, hmod⟩ := redNE hx hxa
  obtain ⟨n1, n2⟩ := abs_le.1 hnZ
  obtain ⟨k, j, hj, hnk, ft, -, vt, -⟩ := quickT_entry hT _ n (by omega) (by omega) hmod
  have hr := abs_le_of_sub hrz
  obtain ⟨fq, hq⟩ := ker9NQ (ρ := val ((x - (x * d64 wQInv + d64 wSH52 - d64 wSH52) * d64 wPnL2H) -
    (x * d64 wQInv + d64 wSH52 - d64 wSH52) * d64 wPnL2L)) fr
    (hr.trans (by norm_num at hz' ⊢; linarith only [hz'])) (by rw [sub_self, abs_zero]; positivity)
  refine (rough_fin (κ := 397 / 10 ^ 19) hT hl hj (by omega) ft fq vt (quickExp rfl hnk) hz' ?_
    (le_trans (by norm_num) hxl) (by norm_num) (by norm_num) (by linarith only [hxa]) hq).2
  by_cases hn0 : n = 0
  · exact .inl ⟨by rw [hn0]; simp, by rw [hr0 hn0, hn0]; simp⟩
  · refine .inr ⟨hx1 hn0, hrz.trans ?_⟩
    have := mul_le_mul_of_nonneg_left (hx1 hn0) (by norm_num : (0 : ℝ) ≤ 397 / 10 ^ 19)
    linarith only [this]

/-! ## The program -/

/-- The word of `512`. -/
def quickMNHiP9 : BitVec 64 := 0x4080000000000000#64

private theorem rngP9 : M1Rng quickMLoP9 quickMNHiP9 (1 / 2 ^ 54) 512 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3c90000000000000 = 1 / 2 ^ 54; unfold wordAbs; norm_num
  · change wordAbs 0x4080000000000000 = 512; unfold wordAbs; norm_num

/-- **`expm1_p9`** without FMA, given a faithful slow path. -/
theorem quickMNP9_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {slow : Fn1D} (hS : Expm1Spec64 slow.run 0) (name : String) :
    Expm1Spec64 (m1PnFn (ker9NE T) quickMLoP9 quickMNHiP9 slow name).run 9 := by
  rw [funext (m1PnFn_run (ker9NE T) quickMLoP9 quickMNHiP9 name · slow)]
  obtain ⟨hin, hhi, hnan, hinf, hninf, h0⟩ := hS
  have h : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 2 ^ 54 ∨ 512 ≤ |val x|) →
      m1PFN (ker9NE T) quickMLoP9 quickMNHiP9 slow.run x = slow.run x := fun x hx =>
    m1Shell_out rngP9 _ _ hx
  refine ⟨fun x hx h1024 => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h1 => ?_⟩
  · unfold m1PFN
    rcases m1Shell rngP9 (fun x => ((ker9NE T).T x - d64 wOne64) + (ker9NE T).T x * (ker9NE T).Q x) slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]; exact ker9NE_ok hT hl hx hxl hxa
    · rw [he]; exact close_mono (hin x hx h1024) (by norm_num)
  · rw [h x (fun _ => .inr (le_abs.2 (.inl (by
      have := Real.log_two_gt_d9; linarith only [this, h1]))))]
    exact hhi x hx h1
  · rw [h x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [h inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [h ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [h x (fun _ => .inl (by rw [h1, abs_zero]; norm_num))]; exact h0 x hx h1


end Mathri.Expm1
