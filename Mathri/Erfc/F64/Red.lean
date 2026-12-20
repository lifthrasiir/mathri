/-
The reduction of `e^(-x²)` in the binary64 `erfc` kernel, in every rounding mode, without FMA
(`Mathri.Erfc.c64Sh`, `Mathri.Erfc.c64Z`): `N ≈ 256·x²/log 2` (`N < 2^19`) from the low 51 bits of
the word of `sh = Xh·(1/(2 log 2)) + 1.5·2^43` (`Mathri.Exp2.grid_red`), `kf = N/512`, and
`z ≈ N·log 2/256 - x²` within `2^-59`, `|z| ≤ 0.00292` (`c64Red_spec`).
-/
module

public import Mathri.Erfc.F64.Fn
public import Mathri.Exp2.F64.AnyMode.Red
import Mathri.Erfc.F64.Sq
import Mathri.Exp.F64.AnyMode.Red
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)
open Mathri.NoFma (IsMul onGrid_isMul)

set_option exponentiation.threshold 2000

private theorem wInv_spec : Fin64 (f64w wInv) ∧ val (f64w wInv) = 3248660424278399 / 2 ^ 52 := by
  obtain ⟨f, v⟩ := of_decodes (w := wInv) (q := 3248660424278399 / 2 ^ 52) (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [v]; push_cast; ring

private theorem wL1_spec : Fin64 (f64w wL1) ∧ val (f64w wL1) = 11908177887 / 2 ^ 33 := by
  obtain ⟨f, v⟩ := of_decodes (w := wL1) (q := 11908177887 / 2 ^ 33) (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [v]; push_cast; ring

private theorem wL2_spec : Fin64 (f64w wL2) ∧ val (f64w wL2) = 1253299021052141 / 2 ^ 85 := by
  obtain ⟨f, v⟩ := of_decodes (w := wL2) (q := 1253299021052141 / 2 ^ 85) (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [v]; push_cast; ring

/-- The low 51 bits of a word whose low 52 bits are `2^51 + n`. -/
private theorem low51 {b : ℕ} {n : ℤ} (h : (b : ℤ) % 4503599627370496 = 2251799813685248 + n)
    (h0 : 0 ≤ n) :
    ((BitVec.ofNat 64 b) &&& 0x7ffffffffffff#64).toNat = n.toNat := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have e : (0x7ffffffffffff#64).toNat = 2 ^ 51 - 1 := by decide
  rw [e, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `|kf·L1 - Xh| ≤ 0.00272`, from `X ≈ Xh/(2 log 2)` and `|X - N/512| ≤ 1/512`. -/
private theorem red_D {lg Xh X N : ℝ} (hl1 : 6931 / 10000 ≤ lg) (hl2 : lg ≤ 6932 / 10000)
    (hinv : |(3248660424278399 / 2 ^ 51 : ℝ) * lg - 1| ≤ 1 / 2 ^ 55)
    (hL : |11908177887 / 2 ^ 34 + 1253299021052141 / 2 ^ 86 - lg| ≤ 1 / 2 ^ 88)
    (hXh0 : 0 ≤ Xh) (hXh : Xh ≤ 784)
    (hX : |X - Xh * (3248660424278399 / 2 ^ 52)| ≤ 1 / 2 ^ 42) (hXN : |X - N / 512| ≤ 1 / 512)
    (hN0 : 0 ≤ N) (hN1 : N ≤ 512000) :
    |N * lg / 256 - Xh| ≤ 2711 / 1000000 ∧
      |N / 512 * (11908177887 / 2 ^ 33) + N / 512 * (1253299021052141 / 2 ^ 85) - N * lg / 256| ≤
        1 / 2 ^ 68 ∧
      |N / 512 * (1253299021052141 / 2 ^ 85)| ≤ 1 / 2 ^ 24 ∧
      |N / 512 * (11908177887 / 2 ^ 33) - Xh| ≤ 272 / 100000 := by
  have e1 : N * lg / 256 - Xh =
      2 * lg * (N / 512 - X) + 2 * lg * (X - Xh * (3248660424278399 / 2 ^ 52)) +
        Xh * ((3248660424278399 / 2 ^ 51 : ℝ) * lg - 1) := by ring
  have t1 : |2 * lg * (N / 512 - X)| ≤ 2 * (6932 / 10000) * (1 / 512) := by
    rw [abs_mul, abs_of_pos (by linarith only [hl1] : (0 : ℝ) < 2 * lg), abs_sub_comm]
    exact mul_le_mul (by linarith only [hl2]) hXN (abs_nonneg _) (by norm_num)
  have t2 : |2 * lg * (X - Xh * (3248660424278399 / 2 ^ 52))| ≤
      2 * (6932 / 10000) * (1 / 2 ^ 42) := by
    rw [abs_mul, abs_of_pos (by linarith only [hl1] : (0 : ℝ) < 2 * lg)]
    exact mul_le_mul (by linarith only [hl2]) hX (abs_nonneg _) (by norm_num)
  have t3 : |Xh * ((3248660424278399 / 2 ^ 51 : ℝ) * lg - 1)| ≤ 784 * (1 / 2 ^ 55) := by
    rw [abs_mul, abs_of_nonneg hXh0]; exact mul_le_mul hXh hinv (abs_nonneg _) (by norm_num)
  have hR : |N * lg / 256 - Xh| ≤ 2711 / 1000000 := by
    rw [e1]
    have a1 := abs_add_le (2 * lg * (N / 512 - X) + 2 * lg * (X - Xh * (3248660424278399 / 2 ^ 52)))
      (Xh * ((3248660424278399 / 2 ^ 51 : ℝ) * lg - 1))
    have a2 := abs_add_le (2 * lg * (N / 512 - X)) (2 * lg * (X - Xh * (3248660424278399 / 2 ^ 52)))
    linarith only [a1, a2, t1, t2, t3]
  have hNL : |N / 512 * (11908177887 / 2 ^ 33) + N / 512 * (1253299021052141 / 2 ^ 85) -
      N * lg / 256| ≤ 1 / 2 ^ 68 := by
    have e : N / 512 * (11908177887 / 2 ^ 33) + N / 512 * (1253299021052141 / 2 ^ 85) -
        N * lg / 256 = N / 256 * (11908177887 / 2 ^ 34 + 1253299021052141 / 2 ^ 86 - lg) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N / 256)]
    exact (mul_le_mul (by linarith only [hN1] : N / 256 ≤ 2000) hL (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hNB : |N / 512 * (1253299021052141 / 2 ^ 85)| ≤ 1 / 2 ^ 24 := by
    rw [abs_of_nonneg (by positivity)]
    have : N / 512 * (1253299021052141 / 2 ^ 85 : ℝ) ≤ 1000 * (1253299021052141 / 2 ^ 85) :=
      mul_le_mul_of_nonneg_right (by linarith only [hN1]) (by norm_num)
    linarith only [this]
  refine ⟨hR, hNL, hNB, ?_⟩
  have a1 := abs_le.1 hR; have a2 := abs_le.1 hNL; have a3 := abs_le.1 hNB
  rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- The roundings of `z`, on reals. -/
private theorem red_z {lg Xh Xl x2 N D B C z : ℝ} (hx2 : x2 ≤ 784)
    (hR : |N * lg / 256 - Xh| ≤ 2711 / 1000000)
    (hNL : |D + Xh + N / 512 * (1253299021052141 / 2 ^ 85) - N * lg / 256| ≤ 1 / 2 ^ 68)
    (hNB : |N / 512 * (1253299021052141 / 2 ^ 85)| ≤ 1 / 2 ^ 24)
    (hD : |D| ≤ 272 / 100000)
    (hsq : |Xh + Xl - x2| ≤ x2 / 2 ^ 72) (hXl : |Xl| ≤ x2 / 2 ^ 22)
    (hB : |B - N / 512 * (1253299021052141 / 2 ^ 85)| ≤ 1 / 2 ^ 70)
    (hC : |C - (D + B)| ≤ 2 * (1 / 9007199254740992) * |D + B| + 2 * (1 / 2 ^ 200))
    (hz : |z - (C - Xl)| ≤ 2 * (1 / 9007199254740992) * |C - Xl| + 2 * (1 / 2 ^ 200)) :
    |z| ≤ 292 / 100000 ∧ |z - (N * lg / 256 - x2)| ≤ 1 / 2 ^ 59 := by
  have hDB : |D + B| ≤ 2721 / 1000000 := by
    have a1 := abs_le.1 hD; have a2 := abs_le.1 hB; have a3 := abs_le.1 hNB
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have hXl' : |Xl| ≤ 784 / 2 ^ 22 := hXl.trans (by linarith only [hx2])
  have hC' : |C - Xl| ≤ 2911 / 1000000 := by
    have a1 := abs_le.1 hC; have a2 := abs_le.1 hDB; have a3 := abs_le.1 hXl'
    have a4 := abs_nonneg (D + B)
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, hDB]
  have hsq' : |Xh + Xl - x2| ≤ 784 / 2 ^ 72 := hsq.trans (by linarith only [hx2])
  have k : z - (N * lg / 256 - x2) = (z - (C - Xl)) + (C - (D + B)) +
      (B - N / 512 * (1253299021052141 / 2 ^ 85)) +
      (D + Xh + N / 512 * (1253299021052141 / 2 ^ 85) - N * lg / 256) - (Xh + Xl - x2) := by ring
  have hzz : |z - (N * lg / 256 - x2)| ≤ 1 / 2 ^ 59 := by
    rw [k]
    have a1 := abs_le.1 hz; have a2 := abs_le.1 hC; have a3 := abs_le.1 hB; have a4 := abs_le.1 hNL
    have a5 := abs_le.1 hsq'
    rw [abs_le]; constructor <;>
      linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, hC', hDB]
  refine ⟨?_, hzz⟩
  have a1 := abs_le.1 hzz; have a2 := abs_le.1 hR; have a3 := abs_le.1 hXl'; have a4 := abs_le.1 hsq'
  rw [abs_le]; constructor <;>
    linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-- **The reduction.** -/
theorem c64Red_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (h1 : 7 / 16 ≤ |val x|)
    (h2 : |val x| ≤ 28) :
    ∃ N : ℕ, N ≤ 512000 ∧
      (bits64 (c64Sh m (c64Sq m x).1) &&& 0x7ffffffffffff#64).toNat = N ∧
      Fin64 (c64Z m (sub64M m (c64Sh m (c64Sq m x).1) (f64w wSH)) (c64Sq m x).1 (c64Sq m x).2) ∧
      |val (c64Z m (sub64M m (c64Sh m (c64Sq m x).1) (f64w wSH)) (c64Sq m x).1 (c64Sq m x).2)| ≤
        292 / 100000 ∧
      |val (c64Z m (sub64M m (c64Sh m (c64Sq m x).1) (f64w wSH)) (c64Sq m x).1 (c64Sq m x).2) -
        (N * Real.log 2 / 256 - val x ^ 2)| ≤ 1 / 2 ^ 59 := by
  obtain ⟨fXh, fXl, hXh1, hXh2, hXm, hsq, hXl⟩ := c64Sq_spec m fx h1 h2
  set Xh := (c64Sq m x).1
  set Xl := (c64Sq m x).2
  obtain ⟨fI, vI⟩ := wInv_spec
  obtain ⟨fS, vS⟩ := Mathri.Exp2.wSH43_spec
  obtain ⟨f1, v1⟩ := wL1_spec
  obtain ⟨f2, v2⟩ := wL2_spec
  obtain ⟨hl1, hl2, hinv, -, hL⟩ := Mathri.Exp.lg_bounds
  have hx2 : val x ^ 2 ≤ 784 := by
    rw [← sq_abs]; nlinarith only [h2, abs_nonneg (val x)]
  have hx20 : 0 ≤ val x ^ 2 := sq_nonneg _
  -- `X = Xh·INV`
  have hXI : |val Xh * (3248660424278399 / 2 ^ 52)| ≤ 566 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith only [hXh1]) (by norm_num))]
    have := mul_le_mul_of_nonneg_right hXh2 (by norm_num : (0 : ℝ) ≤ 3248660424278399 / 2 ^ 52)
    linarith only [this]
  obtain ⟨fX, eX, -⟩ := rm_mul (m := m) (A := 784) (B := 1) fXh fI
    (by rw [abs_of_nonneg (by linarith only [hXh1])]; exact hXh2) (by rw [vI]; norm_num)
    (by norm_num)
  rw [vI] at eX
  set X := ExecFloat.Binary.mul Xh (f64w wInv) m
  have hη := η_le
  have hX : |val X - val Xh * (3248660424278399 / 2 ^ 52)| ≤ 1 / 2 ^ 42 := by
    rw [u_eq] at eX; linarith only [eX, hXI, hη]
  have hXa : |val X| < 1000 := by
    have := abs_sub_abs_le_abs_sub (val X) (val Xh * (3248660424278399 / 2 ^ 52))
    linarith only [this, hX, hXI]
  -- `sh = X + SH`, `kf = N/512`
  obtain ⟨fsh, vsh⟩ := addM_spec m fX fS (by
    rw [vS]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 13194139533312)]
    have : (1000 : ℝ) + 13194139533312 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hXa, this])
  rw [vS] at vsh
  obtain ⟨n, hn1, hn2, hXn, fk, vk, hbits⟩ := Mathri.Exp2.grid_red (s := c64Sh m Xh) m hXa fsh vsh
  have hk : sub64M m (c64Sh m Xh) (f64w wSH) = ExecFloat.Binary.sub (c64Sh m Xh) (d64 Mathri.Exp2.wSH43) m :=
    rfl
  -- `n ≥ 0`: `X ≥ 1/10`
  have hXpos : (1 / 10 : ℝ) ≤ val X := by
    have h1 := (abs_le.1 hX).1
    have h2 : (3 / 16 : ℝ) * (3248660424278399 / 2 ^ 52) ≤ val Xh * (3248660424278399 / 2 ^ 52) :=
      mul_le_mul_of_nonneg_right hXh1 (by norm_num)
    linarith only [h1, h2]
  have hn0 : 0 ≤ n := by
    have := (abs_le.1 hXn).2
    have : (0 : ℝ) ≤ n := by linarith only [hXpos, this]
    exact_mod_cast this
  have hN : ((n.toNat : ℕ) : ℝ) = n := by
    rw [show ((n.toNat : ℕ) : ℝ) = ((n.toNat : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg hn0]
  refine ⟨n.toNat, by omega, low51 hbits hn0, ?_⟩
  rw [hk]
  set kf := ExecFloat.Binary.sub (c64Sh m Xh) (d64 Mathri.Exp2.wSH43) m
  have hN0 : (0 : ℝ) ≤ n := by exact_mod_cast hn0
  have hN1 : (n : ℝ) ≤ 512000 := by exact_mod_cast hn2
  -- `A = kf·L1`, exactly
  obtain ⟨fA, vA⟩ := mulM_exact (m := m) fk f1 (by
    rw [vk, v1, abs_of_nonneg (by positivity)]
    have : (n : ℝ) / 512 * (11908177887 / 2 ^ 33) ≤ 1000 * 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith only [hN1] : (n : ℝ) / 512 ≤ 1000)
        (by norm_num : (0 : ℝ) ≤ 11908177887 / 2 ^ 33)
      linarith only [this]
    exact this.trans (by norm_num)) (by
    rw [vk, v1]
    refine ⟨n * 11908177887, -42, ?_, ?_, by norm_num⟩
    · rw [show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num]; push_cast; ring
    · rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith only [hn2])
  set A := ExecFloat.Binary.mul kf (f64w wL1) m
  rw [vk, v1] at vA
  -- `D = A - Xh`, exactly: both multiples of `2^-54`
  have hAm : IsMul (-54) (val A) := by
    rw [vA]; refine ⟨n * 11908177887 * 2 ^ 12, ?_⟩
    rw [show (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 by norm_num]; push_cast; ring
  obtain ⟨hR, hNL, hNB, hD⟩ := red_D hl1 hl2 hinv hL (by linarith only [hXh1]) hXh2 hX hXn hN0 hN1
  rw [← vA] at hD hNL
  obtain ⟨fD, vD⟩ := subM_exact (m := m) fA fXh (hD.trans (by norm_num))
    (onGrid_isMul (by norm_num) (hAm.sub hXm) hD (by norm_num))
  set D := ExecFloat.Binary.sub A Xh m
  rw [← vD] at hD
  have hNL' : |val D + val Xh + (n : ℝ) / 512 * (1253299021052141 / 2 ^ 85) - n * Real.log 2 / 256| ≤
      1 / 2 ^ 68 := by rw [vD]; ring_nf; ring_nf at hNL; exact hNL
  -- `B = kf·L2`, `C = D + B`, `z = C - Xl`
  obtain ⟨fB, eB, -⟩ := rm_mul (m := m) fk f2 (A := 1000) (B := 1 / 2 ^ 34)
    (by rw [vk, abs_of_nonneg (by positivity)]; linarith only [hN1]) (by rw [v2]; norm_num)
    (by norm_num)
  rw [vk, v2, u_eq] at eB
  set B := ExecFloat.Binary.mul kf (f64w wL2) m
  have hB : |val B - (n : ℝ) / 512 * (1253299021052141 / 2 ^ 85)| ≤ 1 / 2 ^ 70 := by
    linarith only [eB, hNB, hη]
  obtain ⟨fC, eC⟩ := addM_err (m := m) fD fB (by
    have h1 := abs_add_le (val D) (val B)
    have h2 := abs_sub_abs_le_abs_sub (val B) ((n : ℝ) / 512 * (1253299021052141 / 2 ^ 85))
    have h3 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    linarith only [h1, h2, h3, hD, hB, hNB])
  set C := ExecFloat.Binary.add D B m
  obtain ⟨fz, ez⟩ := subM_err (m := m) fC fXl (by
    have h1 := abs_sub (val C) (val Xl)
    have h2 := abs_sub_abs_le_abs_sub (val C) (val D + val B)
    have h3 := abs_add_le (val D) (val B)
    have h4 := abs_sub_abs_le_abs_sub (val B) ((n : ℝ) / 512 * (1253299021052141 / 2 ^ 85))
    have h5 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    rw [u_eq] at eC
    have h6 : val x ^ 2 / 2 ^ 22 ≤ 1 := by linarith only [hx2]
    linarith only [h1, h2, h3, h4, h5, h6, eC, hη, hD, hB, hNB, hXl])
  rw [u_eq] at eC ez
  have eC' : |val C - (val D + val B)| ≤ 2 * (1 / 9007199254740992) * |val D + val B| + 2 * (1 / 2 ^ 200) := by
    linarith only [eC, hη]
  have ez' : |val (ExecFloat.Binary.sub C Xl m) - (val C - val Xl)| ≤
      2 * (1 / 9007199254740992) * |val C - val Xl| + 2 * (1 / 2 ^ 200) := by
    linarith only [ez, hη]
  obtain ⟨hz1, hz2⟩ := red_z hx2 hR hNL' hNB hD hsq hXl hB eC' ez'
  rw [hN]
  exact ⟨fz, hz1, hz2⟩

end Mathri.Erfc
