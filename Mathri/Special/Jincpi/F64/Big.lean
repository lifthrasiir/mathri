/-
The binary64 `jincpi` from `2^55` on: there `x` is a multiple of 8, so that `πx` is one of `2π`, and the phase of the asymptotic form is
below `2^-57`: `jincpi x = -2/π²·x^(-3/2)` to `2^-56` (`asyB`). The value is the pair of `BigK.lean` for `x = B·4^k`, summed and
scaled by `2^-3k`: `bigR` in round-to-nearest, down to the subnormal results, and `bigD` in the directed modes below `2^678`, with
`Mathri.F64.fixDD`.
-/
module

public import Mathri.Special.Jincpi.F64.BigK
public import Mathri.Special.Jincpi.F64.FarJ
public import Mathri.F64.ModeDD
public import Mathri.F64.Mode
import Mathri.Special.F64.UlpRel
import Mathri.Special.F64.PairSum
import Mathri.F64.Word
import Mathri.Real.PolyBound
import Mathri.Special.BesselJ.F64.Row
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Jincpi.F64

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 Mathri.Sin Mathri.NoFma Mathri.Special.F64 Mathri.Special.BesselI.F64 Mathri.Special.BesselJ Mathri.Special.BesselJ.F64
open Mathri.Special.RiemannZeta Mathri.Poly

set_option exponentiation.threshold 3000

/-! ## The asymptotic form -/

private theorem e1F : ((1 / 2 ^ 67 : ℚ) : ℝ) ≤ 1 / 2 ^ 67 := by push_cast; exact le_rfl

private theorem ev_abs {P : List ℤ} {h : ℝ} (hh : |h| ≤ 1) {n : ℕ} (hn : l1 P ≤ n) : |ev P h| ≤ n :=
  (ev_le_l1 P hh).trans (by exact_mod_cast hn)

/-- `sin(7π/4)`. -/
private theorem sin74 : Real.sin (224 * Real.pi / 128) = -(√2 / 2) := by
  rw [show 224 * Real.pi / 128 = -(Real.pi / 4) + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_four]

/-- **`jincpi` of a multiple of 8 from `2^55` on.** -/
theorem asyB {x : ℝ} (hx : 2 ^ 55 ≤ x) {n : ℤ} (hn : x = n * 8) :
    |jincpiR x - -(2 / Real.pi ^ 2 / (x * √x))| ≤ 1 / 2 ^ 56 * (2 / Real.pi ^ 2 / (x * √x)) := by
  have hx1 : 255 / 16 ≤ x := le_trans (by norm_num) hx
  have x0 : 0 < x := by linarith only [hx1]
  obtain ⟨X0, X1⟩ := pi_ge hx1
  have hG := (asyD_spec Cert.Asy.okF le_rfl X0 X1).1
  have hc := conv_ph Cert.Asy.cF hx1 114
  have hG := formJ hx1 hc e1F (by norm_num) hG rfl
  rw [betaJ_eq] at hG
  have t0 : 0 < 8 / x := by positivity
  have t1 : 8 / x ≤ 1 / 2 ^ 52 := by rw [div_le_div_iff₀ x0 (by norm_num)]; norm_num at hx ⊢; linarith only [hx]
  have T1 : |8 / x * (8 / x)| ≤ 1 / 2 ^ 104 := by
    rw [abs_of_pos (mul_pos t0 t0)]; exact (mul_le_mul t1 t1 t0.le (by norm_num)).trans (by norm_num)
  have T2 : |8 / x * (8 / x)| ≤ 1 := T1.trans (by norm_num)
  have c1 := ev_abs T2 (P := Cert.Asy.qF) (n := 2 ^ 108) (by decide +kernel)
  have c2 := ev_abs T2 (P := Cert.Asy.qB.tail) (n := 2 ^ 86) (by decide +kernel)
  have c3 : ev Cert.Asy.qB (8 / x * (8 / x)) = 2 ^ 97 + 8 / x * (8 / x) * ev Cert.Asy.qB.tail (8 / x * (8 / x)) := by
    rw [ev_head Cert.Asy.qB, show Cert.Asy.qB.headD 0 = 2 ^ 97 by decide +kernel]; push_cast; ring
  rw [c3] at hG
  -- the phase
  generalize ev Cert.Asy.qF (8 / x * (8 / x)) = P at *
  generalize ev Cert.Asy.qB.tail (8 / x * (8 / x)) = Q at *
  have p1 : |8 / x * (P / 2 ^ 114)| ≤ 1 / 2 ^ 58 := by
    rw [abs_mul, abs_of_pos t0, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 114)]
    push_cast at c1
    exact (mul_le_mul t1 (div_le_div_of_nonneg_right c1 (by positivity)) (by positivity) (by norm_num)).trans (by norm_num)
  have hS : Real.sin (Real.pi * x + 8 / x * (P / 2 ^ 114) + 224 * Real.pi / 128) = Real.sin (8 / x * (P / 2 ^ 114) + 224 * Real.pi / 128) := by
    rw [show Real.pi * x + 8 / x * (P / 2 ^ 114) + 224 * Real.pi / 128 = 8 / x * (P / 2 ^ 114) + 224 * Real.pi / 128 + ((4 * n : ℤ) : ℝ) * (2 * Real.pi) by
      rw [hn]; push_cast; ring, Real.sin_add_int_mul_two_pi]
  have dS : |Real.sin (8 / x * (P / 2 ^ 114) + 224 * Real.pi / 128) - -(√2 / 2)| ≤ 1 / 2 ^ 58 := by
    rw [← sin74]
    refine (Real.abs_sin_sub_sin_le _ _).trans (le_trans (le_of_eq ?_) p1)
    congr 1; ring
  rw [hS] at hG
  generalize Real.sin (8 / x * (P / 2 ^ 114) + 224 * Real.pi / 128) = S at *
  have S1 : |S| ≤ 1 := by
    have s2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have := abs_le.1 dS
    have s0 := Real.sqrt_nonneg 2
    have n58 : (1 : ℝ) / 2 ^ 58 ≤ 1 / 8 := by norm_num
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, s0, s2, n58]
  have b1 : |(2 ^ 97 + 8 / x * (8 / x) * Q) / 2 ^ 97 - 1| ≤ 1 / 2 ^ 100 := by
    rw [show (2 ^ 97 + 8 / x * (8 / x) * Q) / 2 ^ 97 - 1 = 8 / x * (8 / x) * Q / 2 ^ 97 by field_simp; ring, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 97)]
    push_cast at c2
    exact (div_le_div_of_nonneg_right (mul_le_mul T1 c2 (abs_nonneg _) (by norm_num)) (by positivity)).trans (by norm_num)
  generalize (2 ^ 97 + 8 / x * (8 / x) * Q) / 2 ^ 97 = β at *
  have s2 : 7 / 5 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have s22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have q0 : 0 < CJ / (x * √x) := div_pos (by linarith only [CJ_mem.1]) (mul_pos x0 (Real.sqrt_pos.2 x0))
  have eq : 2 / Real.pi ^ 2 / (x * √x) = CJ / (x * √x) * (√2 / 2) := by
    unfold CJ
    rw [show 2 * √2 / Real.pi ^ 2 / (x * √x) * (√2 / 2) = √2 * √2 / Real.pi ^ 2 / (x * √x) by ring, s22]
  rw [eq]
  generalize CJ / (x * √x) = q at *
  have m1 : |(β - 1) * S| ≤ 1 / 2 ^ 100 * 1 := by rw [abs_mul]; exact mul_le_mul b1 S1 (abs_nonneg _) (by norm_num)
  have t := abs_add_le (jincpiR x - q * β * S) (q * ((β - 1) * S + (S - -(√2 / 2))))
  rw [show jincpiR x - q * β * S + q * ((β - 1) * S + (S - -(√2 / 2))) = jincpiR x - -(q * (√2 / 2)) by ring, abs_mul q, abs_of_pos q0] at t
  have t2 := mul_le_mul_of_nonneg_left ((abs_add_le ((β - 1) * S) (S - -(√2 / 2))).trans (add_le_add m1 dS)) q0.le
  refine t.trans ((add_le_add hG t2).trans ?_)
  rw [← mul_add, show 1 / 2 ^ 56 * (q * (√2 / 2)) = q * (1 / 2 ^ 56 * (√2 / 2)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ q0.le
  push_cast
  norm_num
  linarith only [S1, s2]

/-! ## The value -/

/-- `v·2^(-3k)` in the mode `m`, as `dnJ`. -/
def dnM (m : Mode) (v : Binary64) (K : BitVec 64) : Binary64 :=
  mul64M m (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) - K >>> 1).toNat) (pF 0 K)

/-- `jincpi x` from `2^55` on, in round-to-nearest. -/
def bigR (x : Binary64) : Binary64 :=
  let p := bigK .nearest (bF (wd x))
  dnJ (-p.1 + -p.2) (kW (wd x))

/-- `jincpi x` from `2^55` to `2^678`, in the directed modes. -/
noncomputable def bigD (m : Mode) (x : Binary64) : Binary64 :=
  let p := bigK m (bF (wd x))
  dnM m (fixDD m (-p.1) (-p.2)) (kW (wd x))

/-- The pair of the kernel against `jincpi x`, scaled. -/
private theorem big_pair (m : Mode) {x : Binary64} (fx : Fin64 x) (hx : 2 ^ 55 ≤ val x) :
    ∃ k : ℕ, k ≤ 511 ∧ kW (wd x) = BitVec.ofNat 64 (k * 2 ^ 53) ∧ (4 : ℝ) ^ k ≤ val x ∧ Fin64 (-(bigK m (bF (wd x))).1) ∧ Fin64 (-(bigK m (bF (wd x))).2) ∧
      ∃ P : ℝ, P * 2 ^ (-(3 * k : ℕ) : ℤ) = jincpiR (val x) ∧ 1 / 50 ≤ |P| ∧ |P| ≤ 1 / 4 ∧
        |val (-(bigK m (bF (wd x))).1) + val (-(bigK m (bF (wd x))).2) - P| ≤ 1 / 2 ^ 55 * |P| ∧ |val (-(bigK m (bF (wd x))).2)| ≤ 1 / 2 ^ 38 := by
  obtain ⟨k, hk5, eK, fB, vB, B1, B4, -⟩ := baseJ true fx (le_trans (by norm_num) hx)
  obtain ⟨f1, f2, c2, e⟩ := bigK_spec m fB B1 B4.le
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) 55 (by rw [abs_of_nonneg (le_trans (by positivity) hx)]; norm_num; norm_num at hx; exact hx)
  have A := asyB hx (n := n) (by rw [hn]; norm_num)
  refine ⟨k, hk5, eK, ?_, neg_fin f1, neg_fin f2, jincpiR (val x) * 2 ^ (3 * k), ?_, ?_⟩
  · rw [← vB, show (4 : ℝ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num]
    exact le_mul_of_one_le_left (by positivity) B1
  · rw [zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  rw [val_neg f1, val_neg f2]
  generalize bF (wd x) = B at *
  generalize bigK m B = p at *
  have B0 : 0 < val B := by linarith only [B1]
  have s1 : 1 ≤ √(val B) := Real.one_le_sqrt.2 B1
  have s2 : √(val B) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [B4]⟩
  have pk : (0 : ℝ) < 2 ^ k := by positivity
  have p3 : (0 : ℝ) < 2 ^ (3 * k) := by positivity
  have sx : √(val x) = √(val B) * 2 ^ k := by
    rw [← vB, Real.sqrt_mul B0.le, show (2 : ℝ) ^ (2 * k) = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm], Real.sqrt_sq pk.le]
  have eU : 2 / Real.pi ^ 2 / (val x * √(val x)) * 2 ^ (3 * k) = 2 / Real.pi ^ 2 / (val B * √(val B)) := by
    have s0 : √(val B) ≠ 0 := by linarith only [s1]
    have hπ := Real.pi_ne_zero
    rw [sx, ← vB, show (2 : ℝ) ^ (3 * k) = 2 ^ (2 * k) * 2 ^ k by rw [← pow_add]; congr 1; ring]; field_simp
  have A' := mul_le_mul_of_nonneg_right A p3.le
  rw [← abs_of_pos p3, ← abs_mul, abs_of_pos p3, sub_mul, neg_mul, mul_assoc (1 / 2 ^ 56 : ℝ), eU] at A'
  generalize jincpiR (val x) * 2 ^ (3 * k) = P at *
  -- the size
  obtain ⟨-, -, -, vCh, bCl, -, eC⟩ := kC_ok
  have D1 : 1 ≤ val B * √(val B) := one_le_mul_of_one_le_of_one_le B1 s1
  have D8 : val B * √(val B) ≤ 8 := (mul_le_mul B4.le s2 (by linarith only [s1]) (by norm_num)).trans (by norm_num)
  have C0 : 20 / 100 ≤ 2 / Real.pi ^ 2 ∧ 2 / Real.pi ^ 2 ≤ 21 / 100 := by
    have a := abs_le.1 eC; have b := abs_le.1 bCl
    rw [vCh] at a
    norm_num at a b ⊢
    constructor <;> linarith only [a.1, a.2, b.1, b.2]
  have V0 : 25 / 1000 ≤ 2 / Real.pi ^ 2 / (val B * √(val B)) := by rw [le_div_iff₀ (by linarith only [D1])]; linarith only [C0.1, D8]
  have V1 : 2 / Real.pi ^ 2 / (val B * √(val B)) ≤ 21 / 100 := (div_le_self (by linarith only [C0.1]) D1).trans C0.2
  generalize 2 / Real.pi ^ 2 / (val B * √(val B)) = V at *
  have a := abs_le.1 A'
  have b := abs_le.1 e
  have P0 : P < 0 := by norm_num at a; linarith only [a.2, V0]
  rw [abs_of_neg P0]
  norm_num at a b
  refine ⟨by linarith only [a.1, a.2, V0], by linarith only [a.1, V1, V0], ?_, by rw [abs_neg]; exact c2⟩
  rw [abs_le]; constructor <;> norm_num <;> linarith only [a.1, a.2, b.1, b.2, V0, V1]

/-- **From `2^55` on, in round-to-nearest.** -/
theorem bigR_spec {x : Binary64} (fx : Fin64 x) (hx : 2 ^ 55 ≤ val x) : Fin64 (bigR x) ∧ |val (bigR x) - jincpiR (val x)| ≤ ulp (jincpiR (val x)) := by
  obtain ⟨k, hk, eK, -, f1, f2, P, eP, P0, P1, e, c⟩ := big_pair .nearest fx hx
  unfold bigR
  dsimp only
  rw [eK, ← eP]
  have a := abs_le_of_sub e
  obtain ⟨fv, vv, -⟩ := op_add f1 f2 (a.trans (by
    have T : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
    norm_num at T ⊢; linarith only [T, P1]))
  exact dnJ_spec fv hk vv (e.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) (le_trans (by norm_num) P0) (P1.trans (by norm_num))

/-- The scaling where nothing is lost. -/
theorem dnM_spec (m : Mode) {v : Binary64} (fv : Fin64 v) {k : ℕ} (hk : k ≤ 338) {P : ℝ} (h : |val v - P| ≤ ulp P) (h0 : 1 / 50 ≤ |P|) (h1 : |P| ≤ 1 / 4) :
    Fin64 (dnM m v (BitVec.ofNat 64 (k * 2 ^ 53))) ∧ |val (dnM m v (BitVec.ofNat 64 (k * 2 ^ 53))) - P * 2 ^ (-(3 * k : ℕ) : ℤ)| ≤ ulp (P * 2 ^ (-(3 * k : ℕ) : ℤ)) := by
  have zl : ∀ {a b : ℤ}, a ≤ b → (2 : ℝ) ^ a ≤ 2 ^ b := fun h => zpow_le_zpow_right₀ (by norm_num) h
  have P6 : (2 : ℝ) ^ (-6 : ℤ) ≤ |P| := le_trans (by norm_num) h0
  have rel := ulp_le_rel_mul (v := P) ((zl (by norm_num : (-1000 : ℤ) ≤ -6)).trans P6)
  have a0 : (2 : ℝ) ^ (-7 : ℤ) ≤ |val v| := by
    have a := abs_sub_abs_le_abs_sub P (val v)
    rw [abs_sub_comm] at a
    norm_num at rel ⊢; linarith only [a, h, rel, h0, h1]
  have a1 : |val v| ≤ 1 := by
    have a := abs_le_of_sub (h.trans rel)
    norm_num at a ⊢; linarith only [a, h1]
  have w : BitVec.ofNat 64 (k * 2 ^ 53) >>> 1 = BitVec.ofNat 64 (k * 2 ^ 52) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨f, e⟩ := dn_spec fv (k := k) (by omega) ((zl (by omega)).trans a0)
  obtain ⟨fP, vP⟩ := pF_spec (s := 0) (by norm_num) (show k ≤ 511 by omega)
  have e3 : val v * 2 ^ (-(k : ℤ)) * (2 ^ ((0 : ℕ) : ℤ) * 2 ^ (-(2 * k : ℕ) : ℤ)) = val v * 2 ^ (-(3 * k : ℕ) : ℤ) := by
    rw [Nat.cast_zero, zpow_zero, one_mul, mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; push_cast; ring
  have p3 := two_zpow_pos (-(3 * k : ℕ) : ℤ)
  have lo : ∀ {y : ℝ}, (2 : ℝ) ^ (-7 : ℤ) ≤ |y| → (2 : ℝ) ^ (-1022 : ℤ) ≤ |y * 2 ^ (-(3 * k : ℕ) : ℤ)| := by
    intro y hy
    rw [abs_mul, abs_of_pos p3]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hy p3.le)
    rw [← zpow_add₀ (by norm_num)]; exact zl (by omega)
  have g : OnGrid (val v * 2 ^ (-(3 * k : ℕ) : ℤ)) := by
    have := roundAt_mul_two_zpow (-(3 * k : ℕ) : ℤ) ((zl (by norm_num)).trans a0) (lo a0)
    rw [roundAt_of_onGrid (onGrid_val fv)] at this
    rw [← this]; exact onGrid_roundAtM .nearest _
  unfold dnM
  rw [w]
  obtain ⟨fR, vR⟩ := mulM_exact m f fP (by
    rw [e, vP, e3, abs_mul, abs_of_pos p3]
    exact (mul_le_mul a1 (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)) p3.le zero_le_one).trans (by norm_num)) (by rw [e, vP, e3]; exact g)
  refine ⟨fR, ?_⟩
  rw [vR, e, vP, e3, ← sub_mul, abs_mul, abs_of_pos p3, ulp_mul_two_zpow _ ((zl (by norm_num)).trans P6) (lo ((zl (by norm_num)).trans P6))]
  exact mul_le_mul_of_nonneg_right h p3.le

/-- **From `2^55` to `2^678`, in the directed modes.** -/
theorem bigD_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (fx : Fin64 x) (hx : 2 ^ 55 ≤ val x) (h2 : val x < 2 ^ 678) :
    Fin64 (bigD m x) ∧ |val (bigD m x) - jincpiR (val x)| ≤ ulp (jincpiR (val x)) := by
  obtain ⟨k, -, eK, k4, f1, f2, P, eP, P0, P1, e, c⟩ := big_pair m fx hx
  have hk : k ≤ 338 := by
    by_contra h
    have : (4 : ℝ) ^ 339 ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show (4 : ℝ) ^ 339 = 2 ^ 678 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]] at this
    linarith only [this, k4, h2]
  unfold bigD
  dsimp only
  rw [eK, ← eP]
  generalize -(bigK m (bF (wd x))).1 = h at *
  generalize -(bigK m (bF (wd x))).2 = l at *
  have a := abs_sub_abs_le_abs_sub P (val h + val l)
  rw [abs_sub_comm] at a
  have b := abs_add_le (val h) (val l)
  have a2 := abs_le_of_sub e
  have b2 := abs_sub_abs_le_abs_sub (val h) (-val l)
  rw [abs_neg, sub_neg_eq_add] at b2
  have n1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 100 := by norm_num
  have n2 : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := by norm_num
  have n3 : (1 : ℝ) / 2 ^ 38 ≤ 1 / 1000 := by norm_num
  have n4 : (1 : ℝ) / 2 ^ 55 ≤ 1 / 1000 := by norm_num
  have n5 := mul_le_mul_of_nonneg_right n4 (abs_nonneg P)
  have hh : 1 / 100 ≤ |val h| := by linarith only [a, b, e, c, n3, n5, P0, P1]
  obtain ⟨fv, ev⟩ := fixDD_faithful hm f1 f2 (v := P) (n1.trans hh) (by linarith only [b2, a2, c, n2, n3, n5, P1]) (by linarith only [hh, c, n3])
    (n1.trans (by linarith only [P0])) (e.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
  exact dnM_spec m fv hk ev P0 P1

/-- From `2^715` on 0 is next to the value. -/
theorem zero_spec {x : Binary64} (fx : Fin64 x) (hx : 2 ^ 715 ≤ val x) : |0 - jincpiR (val x)| ≤ ulp (jincpiR (val x)) := by
  have h55 : (2 : ℝ) ^ 55 ≤ val x := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hx
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) 55 (by rw [abs_of_nonneg (le_trans (by positivity) h55)]; norm_num; norm_num at h55; exact h55)
  have A := asyB h55 (n := n) (by rw [hn]; norm_num)
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) hx
  have s : (2 : ℝ) ^ 357 ≤ √(val x) := Real.le_sqrt_of_sq_le ((by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num) : ((2 : ℝ) ^ 357) ^ 2 ≤ 2 ^ 715).trans hx)
  have d : (2 : ℝ) ^ 1072 ≤ val x * √(val x) := by
    rw [show (2 : ℝ) ^ 1072 = 2 ^ 715 * 2 ^ 357 by rw [← pow_add]]
    exact mul_le_mul hx s (by positivity) x0.le
  have c : 2 / Real.pi ^ 2 ≤ 23 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 2
    linarith only [this]
  have q : 2 / Real.pi ^ 2 / (val x * √(val x)) ≤ 23 / 100 / 2 ^ 1072 := div_le_div₀ (by norm_num) c (by positivity) d
  have q0 : 0 ≤ 2 / Real.pi ^ 2 / (val x * √(val x)) := by positivity
  have u := ulp64_ge_min (jincpiR (val x))
  have e : 23 / 100 / (2 : ℝ) ^ 1072 * (101 / 100) ≤ 2 ^ (-1074 : ℤ) := by
    rw [show (2 : ℝ) ^ (-1074 : ℤ) = 1 / 4 / 2 ^ 1072 by rw [zpow_neg, show (1074 : ℤ) = ((1074 : ℕ) : ℤ) by norm_num, zpow_natCast, show (2 : ℝ) ^ 1074 = 2 ^ 1072 * 4 by rw [show 1074 = 1072 + 2 by norm_num, pow_add]; norm_num]; field_simp,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [zero_sub, abs_neg]
  refine le_trans ?_ (e.trans u)
  have a := abs_le_of_sub A
  rw [abs_neg, abs_of_nonneg q0] at a
  have n : (1 : ℝ) / 2 ^ 56 ≤ 1 / 100 := by norm_num
  have n' := mul_le_mul_of_nonneg_right n q0
  linarith only [a, q, n']

end Mathri.Special.Jincpi.F64
