/-
The errors of `k0`, `k1` (`kDM`) and `k0e`, `k1e` (`keDM`) outside round-to-nearest, in the caller's mode: NaN, undecided, or within an
ulp (`kDM_near`, `keDM_near`).
-/
module

public import Mathri.Special.BesselK.F64.AnyMode.Fn
public import Mathri.Special.BesselK.F64.Main
import Mathri.Special.BesselK.F64.AnyMode.Low
import Mathri.Special.BesselK.F64.Range
import Mathri.Special.BesselI.F64.RowM
import Mathri.Special.BesselI.F64.FarM
import Mathri.Special.BesselIn.F64.EndM
import Mathri.Special.BesselIn.F64.Range
import Mathri.Special.BesselIn.F64.AnyMode.Spec
import Mathri.F64.Word
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.BesselK.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp Mathri.Exp2 Mathri.Log2 Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.BesselI
  Mathri.Special.BesselI.F64 Mathri.Special.BesselK Mathri.Special.BesselK.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (bw ofW wInf wOne)
open Mathri.Special.BesselIn.F64 (w58 w500 wm500 kO k0 km500 mul_two val_lt_top fin_lt wNaN nanOfW ofW_bw expEndM endM_spec)
open Mathri.Special.BesselIn.F64.AnyMode (sumM sumM_spec invM_near invM_err zero_ok c0)
open Mathri.Asinh (lnAddM)

set_option exponentiation.threshold 2000

/-- What the programs of the directed modes need of a table. -/
structure TabM (T : List (BitVec 64)) (n : ℕ) : Prop where
  ok : TabOK T n
  rows : rowsMOK T 16336 48 0 112 = true
  far : farMOK T 112 = true

variable {T E : List (BitVec 64)} {n : ℕ} {x : Binary64}

/-! ## The pairs -/

/-- Below 32. -/
theorem rowP_spec (m : Mode) (hn : n ≤ 1) (hT : TabM T n) (fx : Fin64 x) (h0 : 1 / 4 ≤ val x) (h1 : val x < 32) :
    Pr (rowP m T x).1 (rowP m T x).2 (2 ^ 3 * lapK n 0 (val x)) (182 / 2 ^ 62) (1 / 2 ^ 8) ∧ 1 / 2 ^ 10 ≤ 2 ^ 3 * lapK n 0 (val x) ∧
      2 ^ 3 * lapK n 0 (val x) ≤ 2 ^ 16 := by
  have n2 : n ≠ 2 := by omega
  have hn2 : n ≤ 2 := by omega
  have eb : bs n = 16336 := ite_eq_right n2
  have er : nr n = 112 := ite_eq_right n2
  have el : lo n = 1 / 4 := ite_eq_right n2
  have x0 : 0 < val x := by linarith only [h0]
  have hb := base_ok hn2
  have hl := base_lo hn2
  have hh := base_hi hn2
  have hR := hT.ok.rows
  rw [eb, er] at hb hR hh
  rw [eb, el] at hl
  have h := rowsXM m hb hR hT.rows (fun x _ => kF_pos hn2 x) fx x0 (by rw [hl]; exact h0) (by rw [hh]; exact h1)
  rw [kF_of_pos x0] at h
  exact ⟨h, (row_spec true hn2 hT.ok fx (by rw [el]; exact h0) h1).2⟩

/-- From 32 on, at `A = x·4^(-k)`, `u ≈ 1/x`. -/
theorem farP_specM (m : Mode) (hn : n ≤ 1) (hT : TabM T n) {A u : Binary64} (fA : Fin64 A) (h0 : 1 ≤ val A) (h1 : val A ≤ 2 ^ 540)
    (fu : Fin64 u) (us : ExecFloat.Binary.toNatBits u < 2 ^ 63) (u0 : val u = 0 ∨ 1 / 2 ^ 59 ≤ val u) (u1 : val u ≤ 1 / 30) {a : ℝ} (ha : 32 ≤ a)
    (hu : |val u - 1 / a| ≤ 67 / 64 / 2 ^ 57) :
    Pr (farVM m T 112 A (ExecFloat.Binary.div (d64 wOne) A m) u).1 (farVM m T 112 A (ExecFloat.Binary.div (d64 wOne) A m) u).2
        (2 ^ 3 * (√a * lapK n 0 a) / √(val A)) (180 / 2 ^ 62) (1 / 2 ^ 8 + 1 / 2 ^ 43) ∧
      1 / 2 ^ 81 ≤ 2 ^ 3 * (√a * lapK n 0 a) ∧ 2 ^ 3 * (√a * lapK n 0 a) ≤ 33 / 32 * 2 ^ 20 := by
  have a0 : 0 < a := by linarith only [ha]
  have hn2 : n ≤ 2 := by omega
  obtain ⟨fr, vr⟩ := invM_err m fA h0
  have hF := hT.ok.far
  rw [show nr n = 112 from ite_eq_right (by omega)] at hF
  exact farVM_spec m hF hT.far κK_ok κK_pos fA h0 h1 fr vr fu us u0 u1 (by positivity)
    ((one_div_le_one_div_of_le (by norm_num) ha).trans (by norm_num)) hu (serKF (by linarith only [ha]) hn2)
    (mul_pos (by positivity) (mul_pos (Real.sqrt_pos.2 a0) (lapK_pos hn2 a0)))

/-! ## Times `e^(-x)` -/

private theorem exp600 {y : ℝ} (h : y ≤ 600) : (2 : ℝ) ^ (-870 : ℤ) ≤ Real.exp (-y) := by
  rw [← Real.exp_log (two_zpow_pos (-870)), Real.log_zpow]
  refine Real.exp_le_exp.2 ?_
  have := Mathri.Real.log2_gt
  push_cast; linarith only [this, h]

private theorem end_ok (hE : anyTabOK E = true) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {p l : Binary64} {ε ν : ℝ}
    (fx : Fin64 x) (x0 : 1 / 4 ≤ val x) (x1 : val x ≤ 600) (hP : Pr p l (2 ^ 3 * lapK n 0 (val x)) ε ν) (e0 : ε ≤ 206 / 2 ^ 62)
    (n1 : ν ≤ 5 / 4 / 2 ^ 8) (h0 : 1 / 2 ^ 12 ≤ 2 ^ 3 * lapK n 0 (val x)) (h1 : 2 ^ 3 * lapK n 0 (val x) ≤ 2 ^ 21) :
    Close64 (expEndM E m (d64 w8th) p l (-x)) (kR n (val x)) 0 := by
  have vx := val_neg fx
  have e8 : (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 := by norm_num
  have l := exp600 x1
  have E1 : Real.exp (-val x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [x0])
  have E0 := Real.exp_pos (-val x)
  have eR : 2 ^ 3 * lapK n 0 (val x) * (Real.exp (-val x) * 2 ^ (-3 : ℤ)) = kR n (val x) := by rw [kR_eq_lap, e8]; ring
  have t1 : (2 : ℝ) ^ (-874 : ℤ) = 2 ^ (-870 : ℤ) * (1 / 16) := by
    rw [show (-874 : ℤ) = -870 + -4 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have g := endM_spec hE hm hP e0 n1 k8th.1 k8th.2 (by norm_num) (neg_fin fx)
    (by rw [vx, abs_neg, abs_of_pos (by linarith only [x0])]; linarith only [x1]) (Ea := -13) (Eb := -874)
    (by norm_num at h0 ⊢; linarith only [h0]) (by
      rw [vx, t1, e8]
      exact (mul_le_mul_of_nonneg_right l (by norm_num)).trans (le_of_eq (by ring))) (by norm_num) (by norm_num) (by
      rw [vx, e8]
      have a := mul_le_mul h1 (show Real.exp (-val x) * (1 / 8) ≤ 1 by linarith only [E1]) (by positivity) (by positivity)
      refine a.trans ?_
      rw [mul_one]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [vx, eR] at g
  exact c0 g

theorem mainK_spec (hE : anyTabOK E = true) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (hn : n ≤ 1) (hT : TabM T n) (fx : Fin64 x)
    (h0 : 1 / 4 ≤ val x) (h1 : val x ≤ 600) {u : BitVec 64} (hu : U32 u (val x)) : Close64 (mainK m T E u x) (kR n (val x)) 0 := by
  have x0 : 0 < val x := by linarith only [h0]
  unfold mainK
  by_cases h : u.toNat < w32.toNat
  · rw [ite_eq_left h]
    obtain ⟨r, r0, r1⟩ := rowP_spec m hn hT fx h0 (hu.1 h)
    exact end_ok hE hm fx h0 h1 r (by norm_num) (by norm_num) (le_trans (by norm_num) r0) (r1.trans (by norm_num))
  · rw [ite_eq_right h]
    dsimp only
    have h2 := hu.2 h
    obtain ⟨fr, rs, r0, r1, r2⟩ := invM_near m fx (by linarith only [h2]) (h1.trans (by norm_num))
    obtain ⟨r, w0, w1⟩ := farP_specM m hn hT fx (by linarith only [h2]) (h1.trans (by norm_num)) fr rs (.inr r0) r1 h2 r2
    have s0 : 0 < √(val x) := Real.sqrt_pos.2 x0
    have s1 : 1 ≤ √(val x) := Real.one_le_sqrt.2 (by linarith only [h2])
    have e : 2 ^ 3 * (√(val x) * lapK n 0 (val x)) / √(val x) = 2 ^ 3 * lapK n 0 (val x) := by field_simp
    have u1 := (div_le_self (le_trans (by positivity) w0) s1).trans w1
    rw [e] at r u1
    refine end_ok hE hm fx h0 h1 r (by norm_num) (by norm_num) ?_ (u1.trans (by norm_num))
    have g := lapK_ge (show n ≤ 2 by omega) (by linarith only [h2] : 1 ≤ val x)
    have g2 : 1 / (2 * 600) ≤ 1 / (2 * val x) := one_div_le_one_div_of_le (by linarith only [x0]) (by linarith only [h1])
    norm_num at g g2 ⊢; linarith only [g, g2]

/-! ## `e^x·K_n(x)` -/

theorem rowKE_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (hn : n ≤ 1) (hT : TabM T n) (fx : Fin64 x)
    (h0 : 1 / 4 ≤ val x) (h1 : val x < 32) : Close64 (sumM m (rowP m T x).1 (rowP m T x).2 (d64 w8th)) (lapK n 0 (val x)) 0 := by
  obtain ⟨r, r0, r1⟩ := rowP_spec m hn hT fx h0 h1
  have g := sumM_spec hm r (by norm_num) (by norm_num) (le_trans (by norm_num) r0) (r1.trans (by norm_num)) k8th.1 k8th.2 (by norm_num) (by norm_num)
  rwa [show 2 ^ 3 * lapK n 0 (val x) * 2 ^ (-3 : ℤ) = lapK n 0 (val x) by norm_num; ring] at g

theorem farKM_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (hn : n ≤ 1) (hT : TabM T n) {a : Binary64} (fa : Fin64 a)
    (h0 : 32 ≤ val a) {u : BitVec 64} (hu : WordOK u (val a)) : Close64 (farKM m T u a) (lapK n 0 (val a)) 0 := by
  obtain ⟨u1, u2, u3, u4⟩ := hu
  have a0 : 0 < val a := by linarith only [h0]
  have hc : w58.toNat < w500.toNat := by decide
  unfold farKM
  dsimp only
  have fin : ∀ {A t C : Binary64} {k : ℤ} {j : ℕ}, Fin64 A → 1 ≤ val A → val A ≤ 2 ^ 540 → val a = val A * (2 ^ j) ^ 2 →
      Fin64 t → ExecFloat.Binary.toNatBits t < 2 ^ 63 → (val t = 0 ∨ 1 / 2 ^ 59 ≤ val t) → val t ≤ 1 / 30 → |val t - 1 / val a| ≤ 67 / 64 / 2 ^ 57 →
      Fin64 C → val C = 2 ^ k → -600 ≤ k → k ≤ -1 → 2 ^ 3 * (2 : ℝ) ^ j * 2 ^ k = 1 →
      Close64 (sumM m (farVM m T 112 A (ExecFloat.Binary.div (d64 wOne) A m) t).1 (farVM m T 112 A (ExecFloat.Binary.div (d64 wOne) A m) t).2 C)
        (lapK n 0 (val a)) 0 := by
    intro A t C k j fA A0 A1 hA ft ts t0 t1 t2 fC vC k1 k2 hk
    obtain ⟨h, w0, w1⟩ := farP_specM m hn hT fA A0 A1 ft ts t0 t1 h0 t2
    have s0 : 0 < √(val A) := Real.sqrt_pos.2 (by linarith only [A0])
    have s1 : 1 ≤ √(val A) := Real.one_le_sqrt.2 A0
    have s2 : √(val A) ≤ 2 ^ 270 := Real.sqrt_le_iff.2 ⟨by positivity, A1.trans (le_of_eq (by rw [← pow_mul]))⟩
    have e : √(val a) = √(val A) * 2 ^ j := by rw [hA, Real.sqrt_mul (by linarith only [A0]), Real.sqrt_sq (by positivity)]
    have r := sumM_spec hm h (by norm_num) (by norm_num) (by
      rw [le_div_iff₀ s0]
      exact (mul_le_mul_of_nonneg_left s2 (by positivity)).trans (le_trans (by norm_num) w0))
      ((div_le_self (le_trans (by positivity) w0) s1).trans (w1.trans (by norm_num))) fC vC k1 k2
    have e2 : 2 ^ 3 * (√(val a) * lapK n 0 (val a)) / √(val A) * 2 ^ k = lapK n 0 (val a) := by
      rw [e]
      calc _ = 2 ^ 3 * 2 ^ j * 2 ^ k * lapK n 0 (val a) * (√(val A) / √(val A)) := by ring
        _ = _ := by rw [hk, div_self s0.ne', one_mul, mul_one]
    rwa [e2] at r
  have i0 : 0 < 1 / val a := by positivity
  have zb : ExecFloat.Binary.toNatBits (d64 0) < 2 ^ 63 := by decide +kernel
  have zero : ¬ u.toNat < w58.toNat → |val (d64 0) - 1 / val a| ≤ 67 / 64 / 2 ^ 57 := fun h => by
    rw [k0.2, zero_sub, abs_neg, abs_of_pos i0]
    exact (one_div_le_one_div_of_le (by positivity) (u2 h)).trans (by norm_num)
  by_cases h5 : u.toNat < w500.toNat
  · rw [ite_eq_left h5, ite_eq_left h5]
    have ha5 : val a ≤ 2 ^ 540 := (u3 h5).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    by_cases h58 : u.toNat < w58.toNat
    · rw [ite_eq_left h58]
      obtain ⟨f, fs, r0, r1, r2⟩ := invM_near m fa (by linarith only [h0]) (u1 h58)
      exact fin (j := 0) fa (by linarith only [h0]) ha5 (by rw [pow_zero, one_pow, mul_one]) f fs (.inr r0) r1 r2 k8th.1 k8th.2
        (by norm_num) (by norm_num) (by norm_num)
    · rw [ite_eq_right h58]
      exact fin (j := 0) fa (by linarith only [h0]) ha5 (by rw [pow_zero, one_pow, mul_one]) k0.1 zb (.inl k0.2) (by rw [k0.2]; norm_num)
        (zero h58) k8th.1 k8th.2 (by norm_num) (by norm_num) (by norm_num)
  · have h58 : ¬ u.toNat < w58.toNat := fun h => h5 (h.trans hc)
    rw [ite_eq_right h5, ite_eq_right h5, ite_eq_right h58]
    have hb := u4 h5
    have hm' := val_lt_top fa
    rw [abs_of_pos a0] at hm'
    have p5 : (0 : ℝ) < 2 ^ 500 := by positivity
    have ez : (2 : ℝ) ^ (-500 : ℤ) = 1 / 2 ^ 500 := by rw [zpow_neg, one_div]; norm_cast
    have l1 : 1 ≤ val a * 2 ^ (-500 : ℤ) := by rw [ez, mul_one_div, le_div_iff₀ p5, one_mul]; exact hb
    have one : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    obtain ⟨fA', vA'⟩ := mul_two fa km500.1 km500.2 (by rw [abs_of_pos a0]; exact one.trans (by linarith only [h0]))
      (by rw [abs_of_pos (mul_pos a0 (two_zpow_pos _))]; exact one.trans l1) (by norm_num)
    have up : val a * 2 ^ (-500 : ℤ) ≤ 2 ^ 524 := by
      rw [ez, mul_one_div, div_le_iff₀ p5, ← pow_add]
      refine hm'.le.trans ?_
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    obtain ⟨fA, vA⟩ := mulM_exact m fa km500.1 (by
      rw [km500.2, abs_of_pos (mul_pos a0 (two_zpow_pos _))]
      refine up.trans ?_
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (by rw [km500.2, ← vA']; exact onGrid_val fA')
    rw [km500.2] at vA
    refine fin (j := 250) fA (by rw [vA]; exact l1) ?_ ?_ k0.1 zb (.inl k0.2) (by rw [k0.2]; norm_num) (zero h58) km253.1 km253.2 (by norm_num) (by norm_num) ?_
    · rw [vA]; exact up.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    · rw [vA, ez, ← pow_mul]; field_simp
    · rw [show (-253 : ℤ) = -((3 + 250 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, pow_add]; field_simp

/-! ## Next to 0 -/

section
variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

private theorem kNG : Fin64 (d64 wNG) ∧ |val (d64 wNG) + gK| ≤ 1 / 2 ^ 58 := by
  have e : d64 wNG = -(d64 wGH) := by decide +kernel
  obtain ⟨-, -, g, f, -, gl, -, -⟩ := gK_near
  rw [e, val_neg f]
  refine ⟨neg_fin f, ?_⟩
  have a := abs_sub (val (d64 wGL)) (val (d64 wGH) + val (d64 wGL) - gK)
  rw [show val (d64 wGL) - (val (d64 wGH) + val (d64 wGL) - gK) = -val (d64 wGH) + gK by ring] at a
  norm_num at a g gl ⊢; linarith only [a, g, gl]

/-- `K₀(x) = log 2 - γ - log x` for small `x`. -/
private theorem k0_log {y : ℝ} (h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ y) (h1 : y ≤ 1 / 2 ^ 34) :
    |kR 0 y - (gK - Real.log y)| ≤ 1 / 2 ^ 58 ∧ kR 0 y ≤ 801 := by
  have g0 := Mathri.Real.log2_gt
  have g1 := Mathri.Real.log2_lt
  have y0 : 0 < y := (two_zpow_pos _).trans_le h0
  have L0 := Real.log_le_log (two_zpow_pos _) h0
  have L1 := Real.log_le_log y0 h1
  rw [Real.log_zpow] at L0
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow] at L1
  push_cast at L0 L1
  obtain ⟨gk0, gk1, -⟩ := gK_near
  have s1 : y ^ 2 ≤ 1 / 2 ^ 68 := (pow_le_pow_left₀ y0.le h1 2).trans (by norm_num)
  have ks := k0_ser (N := 1) y0 one_pos (by norm_num at s1 ⊢; linarith only [s1])
  rw [show sm a0 1 (y ^ 2) = 1 by simp [sm, a0, icQ], show sm b0 1 (y ^ 2) = 0 by simp [sm, b0, hQ]] at ks
  obtain ⟨t0, t1⟩ := tl_le (N := 1) (t := 1 / 2 ^ 70) (sq_nonneg y) s1 (by norm_num [Nat.factorial])
  have mb : |Real.log y - gK| ≤ 800 := by rw [abs_le]; constructor <;> linarith only [L0, L1, g0, g1, gk0, gk1]
  have ks' : |kR 0 y - (gK - Real.log y)| ≤ 1 / 2 ^ 58 := by
    rw [show gK - Real.log y = -(Real.log y - gK) * 1 + 0 by ring]
    refine ks.trans ((mul_le_mul (add_le_add_left mb _) (mul_le_mul_of_nonneg_left t1 (by norm_num)) (by positivity) (by positivity)).trans ?_)
    norm_num
  refine ⟨ks', ?_⟩
  have a := (abs_le.1 ks').2
  have b := (abs_le.1 mb).1
  have c : (1 : ℝ) / 2 ^ 58 ≤ 1 := by norm_num
  linarith only [a, b, c]

/-- `-(log x - gK)` in the mode, for a value near `K₀(x)`. -/
private theorem log_near (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) (htab2 : l2mLhOK W.R W.Lh W.Ll = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (fx : Fin64 x) (h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≤ 1 / 2 ^ 34) {r : ℝ}
    (hr : |r - kR 0 (val x)| ≤ 1 / 2 ^ 57) : Close64 (-(lnAddM m W x (d64 wNG))) r 0 := by
  obtain ⟨fc, vc⟩ := kNG
  obtain ⟨k1, -⟩ := k0_log h0 h1
  obtain ⟨gk0, gk1, -⟩ := gK_near
  have a1 := abs_le.1 vc
  have a2 := abs_le.1 k1
  have a3 := abs_le.1 hr
  obtain ⟨f, e⟩ := lnG_spec hI hP htab2 hm fx h0 (h1.trans (by norm_num)) fc (T := -r)
    (by rw [abs_le]; norm_num at a1 ⊢; constructor <;> linarith only [a1.1, a1.2, gk0, gk1])
    (by rw [abs_le]; norm_num at a1 a2 a3 ⊢; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2])
  refine c0 ⟨neg_fin f, ?_⟩
  rw [val_neg f, ← abs_neg, show -(-val (lnAddM m W x (d64 wNG)) - r) = val (lnAddM m W x (d64 wNG)) - -r by ring, ← ulp_neg r]
  exact e

/-- `e^x·K₀(x)` is `K₀(x)` for tiny `x`. -/
private theorem k0e_near {y : ℝ} (h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ y) (h1 : y ≤ 1 / 2 ^ 68) : |lapK 0 0 y - kR 0 y| ≤ 1 / 2 ^ 57 := by
  have y0 : 0 < y := (two_zpow_pos _).trans_le h0
  have hb := (k0_log h0 (h1.trans (by norm_num))).2
  have e : lapK 0 0 y = Real.exp y * kR 0 y := by rw [kR_eq_lap, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have E0 := Real.add_one_le_exp y
  have E1 := Real.exp_bound_div_one_sub_of_interval y0.le (by norm_num at h1 ⊢; linarith only [h1] : y < 1)
  have E2 : 1 / (1 - y) ≤ 1 + 2 * y := by
    have x2 : y ≤ 1 / 2 := h1.trans (by norm_num)
    rw [div_le_iff₀ (by linarith only [x2])]
    have := mul_nonneg y0.le (by linarith only [x2] : 0 ≤ 1 - 2 * y)
    linarith only [this]
  have k := kR_zero_nonneg y
  rw [e, show Real.exp y * kR 0 y - kR 0 y = (Real.exp y - 1) * kR 0 y by ring, abs_mul, abs_of_nonneg (by linarith only [E0, y0]), abs_of_nonneg k]
  refine (mul_le_mul (by linarith only [E1, E2, h1] : Real.exp y - 1 ≤ 2 * (1 / 2 ^ 68)) hb k (by positivity)).trans ?_
  norm_num

private theorem e14 : wordAbs wQ.toNat = 1 / 4 := by unfold wordAbs wQ; norm_num
private theorem e600 : wordAbs w600.toNat = 600 := by unfold wordAbs w600; norm_num
private theorem eMn : wordAbs wMn.toNat = 2 ^ (-1022 : ℤ) := by unfold wordAbs wMn; norm_num
private theorem e34 : wordAbs w34.toNat = 1 / 2 ^ 34 := by unfold wordAbs w34; norm_num
private theorem e68 : wordAbs w68.toNat = 1 / 2 ^ 68 := by unfold wordAbs w68; norm_num
private theorem e980 : wordAbs w980.toNat = 2 ^ (-980 : ℤ) := by unfold wordAbs w980; norm_num

private theorem infS : wInf - wMx + 1#64 = (wInf + 1#64) - wMx := by decide

/-- **`k0`, `k1` in a directed mode**: NaN, or within an ulp. -/
theorem kDM_near (hE : anyTabOK E = true) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) (htab2 : l2mLhOK W.R W.Lh W.Ll = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (hn : n ≤ 1) (hT : TabM T n) (fx : Fin64 x) (h0 : 0 < val x) :
    ExecFloat.Binary.isNaN (kDM m T E W n x) = true ∨ Close64 (kDM m T E W n x) (kR n (val x)) 0 := by
  obtain ⟨a1, a2⟩ := cmpP fx h0 (c := wQ) (by decide) e14
  obtain ⟨b1, b2⟩ := cmpP fx h0 (c := w600) (by decide) e600
  obtain ⟨c1, c2⟩ := cmpP fx h0 (c := wMn) (by decide) eMn
  obtain ⟨d1, d2⟩ := cmpP fx h0 (c := wMx) (by decide) eMx
  have top : Close64 (ofW (if (bw x - wMx).toNat < (wInf - wMx + 1#64).toNat then 0#64 else wNaN)) (kR n (val x)) 0 ∨
      ExecFloat.Binary.isNaN (ofW (if (bw x - wMx).toNat < (wInf - wMx + 1#64).toNat then 0#64 else wNaN)) = true := by
    rw [infS]
    by_cases h : (bw x - wMx).toNat < (wInf + 1#64 - wMx).toNat
    · rw [ite_eq_left h]
      left
      obtain ⟨g, -⟩ := (in_range (by decide)).1 h
      obtain ⟨t0, t1⟩ := kR_tiny (show n ≤ 2 by omega) (d2 (not_lt.2 g))
      refine c0 ⟨zero_ok.1, ?_⟩
      rw [zero_ok.2, zero_sub, abs_neg, abs_of_nonneg t0]
      exact t1.trans (ulp64_ge_min _)
    · rw [ite_eq_right h]; exact .inr nanOfW
  unfold kDM
  dsimp only
  by_cases h : (bw x - wQ).toNat < (w600 - wQ).toNat
  · rw [ite_eq_left h]
    obtain ⟨g1, g2⟩ := (in_range (by decide)).1 h
    exact .inr (mainK_spec hE hm hn hT fx (a2 (not_lt.2 g1)) (b1 g2) (u32 fx h0))
  rw [ite_eq_right h]
  unfold edgeK
  by_cases n0 : n = 0
  · subst n0
    rw [ite_eq_left rfl]
    by_cases hl : (bw x - wMn).toNat < (w34 - wMn).toNat
    · rw [ite_eq_left hl]
      obtain ⟨g1, g2⟩ := (in_range (by decide)).1 hl
      exact .inr (log_near hI hP htab2 hm fx (c2 (not_lt.2 g1)) ((cmpP fx h0 (c := w34) (by decide) e34).1 g2) (by rw [sub_self, abs_zero]; positivity))
    · rw [ite_eq_right hl]; exact top.symm
  · obtain rfl : n = 1 := by omega
    rw [ite_eq_right one_ne_zero]
    by_cases hl : (bw x - wMn).toNat < (w60 - wMn).toNat
    · rw [ite_eq_left hl]
      obtain ⟨g1, g2⟩ := (in_range (by decide)).1 hl
      rw [ite_eq_left g2]
      obtain ⟨i0, i1⟩ := k1_inv h0
      exact .inr (c0 (rcpM_spec hm fx (c2 (not_lt.2 g1)) ((cmpP fx h0 (c := w60) (by decide) e60).1 g2) i0 i1))
    · rw [ite_eq_right hl]; exact top.symm

/-- **`k0e`, `k1e` in a directed mode**: NaN, or within an ulp. -/
theorem keDM_near (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) (htab2 : l2mLhOK W.R W.Lh W.Ll = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (hn : n ≤ 1) (hT : TabM T n) (fx : Fin64 x) (h0 : 0 < val x) :
    ExecFloat.Binary.isNaN (keDM m T W n x) = true ∨ Close64 (keDM m T W n x) (keR n (val x)) 0 := by
  have eR : keR n (val x) = lapK n 0 (val x) := by
    rw [keR, kR_eq_lap, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have fl := fin_lt fx
  rw [posU fx h0] at fl
  have ni : bw x ≠ wInf := fun h => by rw [h] at fl; omega
  rw [eR]
  unfold keDM
  dsimp only
  by_cases h : (bw x - wQ).toNat < (wInf - wQ).toNat
  · rw [ite_eq_left h]
    obtain ⟨g1, g2⟩ := (in_range (by decide)).1 h
    have q := (cmpP fx h0 (c := wQ) (by decide) e14).2 (not_lt.2 g1)
    obtain ⟨a1, a2⟩ := u32 fx h0
    right
    by_cases h3 : (bw x).toNat < w32.toNat
    · rw [ite_eq_left h3]; exact rowKE_spec hm hn hT fx q (a1 h3)
    · rw [ite_eq_right h3]
      obtain ⟨h5, h5'⟩ := cmpP fx h0 (c := w58) (by decide) e58
      obtain ⟨h6, h6'⟩ := cmpP fx h0 (c := w500) (by decide) e500
      exact farKM_spec hm hn hT fx (a2 h3) ⟨h5, h5', h6, h6'⟩
  rw [ite_eq_right h]
  unfold edgeKE
  by_cases n0 : n = 0
  · subst n0
    rw [ite_eq_left rfl]
    by_cases hl : (bw x - wMn).toNat < (w68 - wMn).toNat
    · rw [ite_eq_left hl]
      obtain ⟨g1, g2⟩ := (in_range (by decide)).1 hl
      have l0 := (cmpP fx h0 (c := wMn) (by decide) eMn).2 (not_lt.2 g1)
      have l1 := (cmpP fx h0 (c := w68) (by decide) e68).1 g2
      exact .inr (log_near hI hP htab2 hm fx l0 (l1.trans (by norm_num)) (k0e_near l0 l1))
    · rw [ite_eq_right hl, ite_eq_right ni]; exact .inl nanOfW
  · obtain rfl : n = 1 := by omega
    rw [ite_eq_right one_ne_zero]
    by_cases hl : (bw x - w980).toNat < (w60 - w980).toNat
    · rw [ite_eq_left hl, ite_eq_left hl, ofW_bw, ofW_bw]
      obtain ⟨g1, g2⟩ := (in_range (by decide)).1 hl
      obtain ⟨i0, i1⟩ := k1e_inv h0
      exact .inr (c0 (rcpF_spec hm fx ((cmpP fx h0 (c := w980) (by decide) e980).2 (not_lt.2 g1)) ((cmpP fx h0 (c := w60) (by decide) e60).1 g2)
        (by rw [abs_le]; constructor <;> linarith only [i0, i1])))
    · rw [ite_eq_right hl, ite_eq_right ni]; exact .inl nanOfW

end

end Mathri.Special.BesselK.F64.AnyMode
