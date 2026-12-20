/-
The reduction and `e^ζ` of the fast path of the binary64 `erfc_cr`, in every rounding mode, without
FMA, for `7/16 ≤ x ≤ 26.5`:

    xh, xl, Xh = xh², Xl = (xh + xh)·xl + xl²     (`Mathri.Erfc.c64Sq`)   |Xh + Xl - x²| ≤ x²/2^75
    sh = Xh·(1/(2 log 2)) + 1.5·2^43,  kf = sh - 1.5·2^43 = N/512   (`Mathri.Erfc.c64Sh`)
    t1 = kf·L1 - Xh (exact),  a = kf·L2 - Xl,  zh = t1 + a
    wl = a + zh²·(1/2 + zh·(1/6 + zh·(1/24 + zh·(1/120 + zh/720))))

`t1 + a` is within `2^-64` of `ζ = N·log 2/256 - x²` (`cfRed_spec`), and `t1 + wl` within `2^-63`
of `e^ζ - 1` (`cfExp_spec`): `w = t1 + wl` is kept as an unevaluated sum, `t1` exact.
-/
module

public import Mathri.Erfc.F64.Fn
public import Mathri.Exp2.F64.AnyMode.Red
import Mathri.Exp.F64.AnyMode.Red
import Mathri.Erfc.F64.Sq
import Mathri.F64.Err
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)
open Mathri.NoFma (IsMul onGrid_isMul onGrid_mul_split)
open Mathri.Exp10m1 (hornerM hornerR hornerE hornerB hornerM_err hU hH)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `1/720`. -/
def wC6 : Nat := 0x3f56c16c16c16c17

/-- The coefficients of `e^z - 1 - z` over `z²`, to degree 4. -/
def expCs6 : List Nat := [wHalf, wC3, wC4, wC5, wC6]

/-- `kf = N/512`. -/
noncomputable def cfKf (m : Mode) (x : Binary64) : Binary64 :=
  sub64M m (c64Sh m (c64Sq m x).1) (f64w wSH)

/-- `t1 = kf·L1 - Xh`, exact. -/
noncomputable def cfT1 (m : Mode) (x : Binary64) : Binary64 :=
  sub64M m (mul64M m (cfKf m x) (f64w wL1)) (c64Sq m x).1

/-- `a = kf·L2 - Xl`. -/
noncomputable def cfA (m : Mode) (x : Binary64) : Binary64 :=
  sub64M m (mul64M m (cfKf m x) (f64w wL2)) (c64Sq m x).2

/-- `wl = a + zh²·P(zh)`, `zh = t1 + a`. -/
noncomputable def cfWl (m : Mode) (t1 a : Binary64) : Binary64 :=
  let zh := add64M m t1 a
  add64M m a (mul64M m (mul64M m zh zh) (hornerM m zh expCs6))

/-! ## `x²` -/

/-- The error of `Xl`, on reals, with `a = 2h` exactly. -/
private theorem sq_err2 {t h d p q X : ℝ} (ht : 1 / 4 ≤ t) (hh : |h| ≤ t) (hd : |d| ≤ t / 2 ^ 25)
    (hp : |p - (h + h) * d| ≤ 2 * u * |(h + h) * d| + 2 * η)
    (hq : |q - d * d| ≤ 2 * u * |d * d| + 2 * η) (hX : |X - (p + q)| ≤ 2 * u * |p + q| + 2 * η) :
    |X - (2 * h * d + d * d)| ≤ t * t * (1 / 2 ^ 75 + 1 / 2 ^ 99) ∧
      |X| ≤ t * t * (1 / 2 ^ 24 + 1 / 2 ^ 45) := by
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have he : 2 * η ≤ 1 / 2 ^ 199 := by have := η_le; linarith only [this]
  rw [hu] at hp hq hX
  have t0 : 0 ≤ t := by linarith only [ht]
  have tt : 1 / 16 ≤ t * t := by nlinarith only [ht]
  have hd0 := abs_nonneg d
  have hhh : |h + h| ≤ 2 * t := by rw [← two_mul, abs_mul]; norm_num; exact hh
  have ad : |(h + h) * d| ≤ t * t / 2 ^ 24 := by
    rw [abs_mul]
    calc _ ≤ 2 * t * (t / 2 ^ 25) := mul_le_mul hhh hd hd0 (by positivity)
      _ = t * t / 2 ^ 24 := by ring
  have dd : |d * d| ≤ t * t / 2 ^ 50 := by
    rw [abs_mul]
    calc _ ≤ t / 2 ^ 25 * (t / 2 ^ 25) := mul_le_mul hd hd hd0 (by positivity)
      _ = t * t / 2 ^ 50 := by ring
  have ep : |p - (h + h) * d| ≤ t * t / 2 ^ 76 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left ad (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hp, this, he]
  have eq : |q - d * d| ≤ t * t / 2 ^ 102 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left dd (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hq, this, he]
  have pq : |p + q| ≤ t * t * (1 / 2 ^ 24 + 1 / 2 ^ 49) := by
    have a1 := abs_add_le p q
    have a2 := abs_sub_abs_le_abs_sub p ((h + h) * d)
    have a3 := abs_sub_abs_le_abs_sub q (d * d)
    linarith only [a1, a2, a3, ep, eq, ad, dd, tt]
  have eX : |X - (p + q)| ≤ t * t / 2 ^ 76 + t * t / 2 ^ 101 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left pq (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hX, this, he]
  have k : X - (2 * h * d + d * d) = (X - (p + q)) + (p - (h + h) * d) + (q - d * d) := by ring
  constructor
  · rw [k]
    have b1 := abs_add_le ((X - (p + q)) + (p - (h + h) * d)) (q - d * d)
    have b2 := abs_add_le (X - (p + q)) (p - (h + h) * d)
    linarith only [b1, b2, eX, ep, eq, tt]
  · have := abs_sub_abs_le_abs_sub X (p + q)
    linarith only [this, eX, pq, tt]

/-- **`x²` as `Xh + Xl`**, for `7/16 ≤ |x| ≤ 28`, to `2^-75`. -/
theorem c64Sq_spec2 (m : Mode) {x : Binary64} (fx : Fin64 x) (h1 : 7 / 16 ≤ |val x|)
    (h2 : |val x| ≤ 28) :
    Fin64 (c64Sq m x).1 ∧ Fin64 (c64Sq m x).2 ∧
      |val (c64Sq m x).1 + val (c64Sq m x).2 - val x ^ 2| ≤ val x ^ 2 * (1 / 2 ^ 75 + 1 / 2 ^ 99) ∧
      |val (c64Sq m x).2| ≤ val x ^ 2 * (1 / 2 ^ 24 + 1 / 2 ^ 45) := by
  have hx0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x| :=
    le_trans (by norm_num) h1
  obtain ⟨fh, ⟨M, e, hv, hM, he⟩, hg, hd, hle⟩ := NoFma.hi_spec fx (Or.inr hx0) 27 ⟨by norm_num, by norm_num⟩
  set xh := NoFma.hi x 27 with hxh
  norm_num at hd
  obtain ⟨fl, vl⟩ := subM_exact (m := m) fx fh
    ((abs_sub _ _).trans (by
      have : (28 : ℝ) + 28 ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith only [h2, hle, this])) hg
  obtain ⟨fX, -⟩ := mulM_exact (m := m) fh fh
    (by rw [abs_mul]; nlinarith only [hle, h2, abs_nonneg (val xh),
      (by norm_num : (28 : ℝ) * 28 ≤ 2 ^ (1023 : ℤ))])
    (onGrid_mul_split hv hv (hM.trans (by norm_num)) hM
      (le_trans (by norm_num) (show (1 / 4 : ℝ) ≤ |val xh| by
        have := abs_sub_abs_le_abs_sub (val x) (val xh)
        have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 33554432)
        linarith only [this, hd, h1, abs_sub_abs_le_abs_sub (val x) (val xh)]))
      (le_trans (by norm_num) (show (1 / 4 : ℝ) ≤ |val xh| by
        have := abs_sub_abs_le_abs_sub (val x) (val xh)
        have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 33554432)
        linarith only [this, hd, h1, abs_sub_abs_le_abs_sub (val x) (val xh)])))
  have vX : val (ExecFloat.Binary.mul xh xh m) = val xh * val xh := by
    obtain ⟨-, v⟩ := mulM_exact (m := m) fh fh
      (by rw [abs_mul]; nlinarith only [hle, h2, abs_nonneg (val xh),
        (by norm_num : (28 : ℝ) * 28 ≤ 2 ^ (1023 : ℤ))])
      (onGrid_mul_split hv hv (hM.trans (by norm_num)) hM
        (le_trans (by norm_num) (show (1 / 4 : ℝ) ≤ |val xh| by
          have := abs_sub_abs_le_abs_sub (val x) (val xh)
          have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 33554432)
          linarith only [this, hd, h1, abs_sub_abs_le_abs_sub (val x) (val xh)]))
        (le_trans (by norm_num) (show (1 / 4 : ℝ) ≤ |val xh| by
          have := abs_sub_abs_le_abs_sub (val x) (val xh)
          have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 33554432)
          linarith only [this, hd, h1, abs_sub_abs_le_abs_sub (val x) (val xh)])))
    exact v
  unfold c64Sq
  dsimp only [add64M, sub64M, mul64M]
  rw [← hxh]
  set xl := ExecFloat.Binary.sub x xh m
  have hxl : |val xl| ≤ 1 := by
    rw [vl]; have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 33554432)
    linarith only [hd, this]
  -- `a = xh + xh`, exactly
  obtain ⟨fa, va⟩ := addM_exact (m := m) fh fh
    ((abs_add_le _ _).trans (by
      have : (28 : ℝ) + 28 ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith only [h2, hle, this]))
    (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fh))
  set a := ExecFloat.Binary.add xh xh m
  have ba : |val a| ≤ 56 := by
    rw [va]; have := abs_add_le (val xh) (val xh); linarith only [this, hle, h2]
  obtain ⟨fp, ep, bp⟩ := rm_mul (m := m) fa fl ba hxl (by norm_num)
  set p := ExecFloat.Binary.mul a xl m
  obtain ⟨fq, eq, bq⟩ := rm_mul (m := m) fl fl hxl hxl (by norm_num)
  set q := ExecFloat.Binary.mul xl xl m
  obtain ⟨fXl, eXl, -⟩ := rm_add (m := m) fp fq bp bq (by norm_num)
  have hdt : |val x - val xh| ≤ |val x| / 2 ^ 25 := by
    have : (1 : ℝ) / 33554432 * |val x| = |val x| / 2 ^ 25 := by ring
    linarith only [hd, this]
  rw [va] at ep
  obtain ⟨E1, E2⟩ := sq_err2 (t := |val x|) (h := val xh) (d := val xl) (by linarith only [h1]) hle
    (by rw [vl]; exact hdt) ep eq eXl
  have hsq : |val x| * |val x| = val x ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
  have hxx : val x ^ 2 = val xh * val xh + (2 * val xh * val xl + val xl * val xl) := by
    rw [vl]; ring
  refine ⟨fX, fXl, ?_, ?_⟩
  · have k := abs_le.1 E1
    rw [← hsq]
    exact abs_le.2 ⟨by linarith only [k.1, hsq, hxx, vX], by linarith only [k.2, hsq, hxx, vX]⟩
  · rw [← hsq]; exact E2

/-! ## The reduction -/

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
  refine ⟨hNL, hNB, ?_⟩
  have a1 := abs_le.1 hR; have a2 := abs_le.1 hNL; have a3 := abs_le.1 hNB
  rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- The roundings of `a`, on reals. -/
private theorem red_a {lg Xh Xl x2 N D B a : ℝ} (hx2 : x2 ≤ 703)
    (hNL : |D + Xh + N / 512 * (1253299021052141 / 2 ^ 85) - N * lg / 256| ≤ 1 / 2 ^ 68)
    (hNB : |N / 512 * (1253299021052141 / 2 ^ 85)| ≤ 1 / 2 ^ 24)
    (hsq : |Xh + Xl - x2| ≤ x2 * (1 / 2 ^ 75 + 1 / 2 ^ 99)) (hXl : |Xl| ≤ x2 * (1 / 2 ^ 24 + 1 / 2 ^ 45))
    (hB : |B - N / 512 * (1253299021052141 / 2 ^ 85)| ≤ 1 / 2 ^ 70)
    (ha : |a - (B - Xl)| ≤ 1 / 2 ^ 52 * |B - Xl| + 1 / 2 ^ 199) :
    |a| ≤ 45 / 2 ^ 20 ∧ |D + a - (N * lg / 256 - x2)| ≤ 1 / 2 ^ 64 := by
  have hXl' : |Xl| ≤ 703 * (1 / 2 ^ 24 + 1 / 2 ^ 45) := hXl.trans (by nlinarith only [hx2])
  have hsq' : |Xh + Xl - x2| ≤ 703 * (1 / 2 ^ 75 + 1 / 2 ^ 99) := hsq.trans (by nlinarith only [hx2])
  have hBX : |B - Xl| ≤ 703 * (1 / 2 ^ 24 + 1 / 2 ^ 45) + 1 / 2 ^ 24 + 1 / 2 ^ 70 := by
    have a1 := abs_sub B Xl
    have a2 := abs_sub_abs_le_abs_sub B (N / 512 * (1253299021052141 / 2 ^ 85))
    linarith only [a1, a2, hXl', hNB, hB]
  have k : D + a - (N * lg / 256 - x2) = (a - (B - Xl)) + (B - N / 512 * (1253299021052141 / 2 ^ 85)) +
      (D + Xh + N / 512 * (1253299021052141 / 2 ^ 85) - N * lg / 256) - (Xh + Xl - x2) := by ring
  constructor
  · have := abs_sub_abs_le_abs_sub a (B - Xl); linarith only [this, ha, hBX]
  · rw [k]
    have a1 := abs_le.1 ha; have a3 := abs_le.1 hB; have a4 := abs_le.1 hNL
    have a5 := abs_le.1 hsq'
    rw [abs_le]; constructor <;>
      linarith only [a1.1, a1.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, hBX]

/-- **The reduction**: `N ≈ 256·x²/log 2` from the word of `sh`, `kf = N/512`, `t1` exact and
`t1 + a` within `2^-64` of `N·log 2/256 - x²`. -/
theorem cfRed_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (h1 : 7 / 16 ≤ val x)
    (h2 : val x ≤ 53 / 2) :
    ∃ N : ℕ, N ≤ 512000 ∧
      (bits64 (c64Sh m (c64Sq m x).1) &&& 0x7ffffffffffff#64).toNat = N ∧
      Fin64 (cfT1 m x) ∧ |val (cfT1 m x)| ≤ 272 / 100000 ∧
      (val (cfT1 m x) = 0 ∨ (2 : ℝ) ^ (-54 : ℤ) ≤ |val (cfT1 m x)|) ∧ Fin64 (cfA m x) ∧ |val (cfA m x)| ≤ 45 / 2 ^ 20 ∧
      |val (cfT1 m x) + val (cfA m x) - (N * Real.log 2 / 256 - val x ^ 2)| ≤ 1 / 2 ^ 64 := by
  have hx1 : 7 / 16 ≤ |val x| := by rw [abs_of_pos (by linarith only [h1])]; exact h1
  have hx2' : |val x| ≤ 28 := by rw [abs_of_pos (by linarith only [h1])]; linarith only [h2]
  obtain ⟨fXh, fXl, hXh1, hXh2, hXm, -, -⟩ := c64Sq_spec m fx hx1 hx2'
  obtain ⟨-, -, hsq, hXl⟩ := c64Sq_spec2 m fx hx1 hx2'
  set Xh := (c64Sq m x).1
  set Xl := (c64Sq m x).2
  obtain ⟨fI, vI⟩ := wInv_spec
  obtain ⟨fS, vS⟩ := Mathri.Exp2.wSH43_spec
  obtain ⟨f1, v1⟩ := wL1_spec
  obtain ⟨f2, v2⟩ := wL2_spec
  obtain ⟨hl1, hl2, hinv, -, hL⟩ := Mathri.Exp.lg_bounds
  have hx2 : val x ^ 2 ≤ 703 := by nlinarith only [h1, h2]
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
  obtain ⟨fsh, vsh⟩ := addM_spec m fX fS (by
    rw [vS]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 13194139533312)]
    have : (1000 : ℝ) + 13194139533312 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hXa, this])
  rw [vS] at vsh
  obtain ⟨n, hn1, hn2, hXn, fk, vk, hbits⟩ := Mathri.Exp2.grid_red (s := c64Sh m Xh) m hXa fsh vsh
  have hk : cfKf m x = ExecFloat.Binary.sub (c64Sh m Xh) (d64 Mathri.Exp2.wSH43) m := rfl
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
  have hT1 : cfT1 m x = ExecFloat.Binary.sub (ExecFloat.Binary.mul (cfKf m x) (f64w wL1) m) Xh m := rfl
  have hA : cfA m x = ExecFloat.Binary.sub (ExecFloat.Binary.mul (cfKf m x) (f64w wL2) m) Xl m := rfl
  rw [hT1, hA, hk]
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
  have hAm : IsMul (-54) (val A) := by
    rw [vA]; refine ⟨n * 11908177887 * 2 ^ 12, ?_⟩
    rw [show (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 by norm_num]; push_cast; ring
  obtain ⟨hNL, hNB, hD⟩ := red_D hl1 hl2 hinv hL (by linarith only [hXh1]) hXh2 hX hXn hN0 hN1
  rw [← vA] at hD hNL
  obtain ⟨fD, vD⟩ := subM_exact (m := m) fA fXh (hD.trans (by norm_num))
    (onGrid_isMul (by norm_num) (hAm.sub hXm) hD (by norm_num))
  set D := ExecFloat.Binary.sub A Xh m
  have hDm : IsMul (-54) (val D) := by rw [vD]; exact hAm.sub hXm
  rw [← vD] at hD
  have hNL' : |val D + val Xh + (n : ℝ) / 512 * (1253299021052141 / 2 ^ 85) - n * Real.log 2 / 256| ≤
      1 / 2 ^ 68 := by rw [vD]; ring_nf; ring_nf at hNL; exact hNL
  -- `B = kf·L2`, `a = B - Xl`
  obtain ⟨fB, eB, -⟩ := rm_mul (m := m) fk f2 (A := 1000) (B := 1 / 2 ^ 34)
    (by rw [vk, abs_of_nonneg (by positivity)]; linarith only [hN1]) (by rw [v2]; norm_num)
    (by norm_num)
  rw [vk, v2, u_eq] at eB
  set B := ExecFloat.Binary.mul kf (f64w wL2) m
  have hB : |val B - (n : ℝ) / 512 * (1253299021052141 / 2 ^ 85)| ≤ 1 / 2 ^ 70 := by
    linarith only [eB, hNB, hη]
  have hXl1 : |val Xl| ≤ 1 := hXl.trans (by nlinarith only [hx2])
  obtain ⟨fa, ea⟩ := subM_err (m := m) fB fXl (by
    have h1 := abs_sub (val B) (val Xl)
    have h2 := abs_sub_abs_le_abs_sub (val B) ((n : ℝ) / 512 * (1253299021052141 / 2 ^ 85))
    have h3 : (3 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [h1, h2, h3, hB, hNB, hXl1])
  rw [u_eq] at ea
  have ea' : |val (ExecFloat.Binary.sub B Xl m) - (val B - val Xl)| ≤
      1 / 2 ^ 52 * |val B - val Xl| + 1 / 2 ^ 199 := by linarith only [ea, hη]
  obtain ⟨ha1, ha2⟩ := red_a hx2 hNL' hNB hsq hXl hB ea'
  rw [hN]
  exact ⟨fD, hD, hDm.ge, fa, ha1, ha2⟩

/-! ## `e^ζ` -/

/-- The Taylor polynomial of degree 6 of `e^z - 1`, with the coefficients of the program. -/
private theorem expT6 {z : ℝ} (hz : |z| ≤ 3 / 1000) :
    |z + z * z * (1 / 2 + z * ((6004799503160661 / 2 ^ 55) + z * ((6004799503160661 / 2 ^ 57) +
      z * ((4803839602528529 / 2 ^ 59) + z * (6405119470038039 / 2 ^ 62))))) - (Real.exp z - 1)| ≤
      1 / 2 ^ 70 := by
  have hb := Real.exp_bound (x := z) (hz.trans (by norm_num)) (n := 7) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num at hb
  have z0 := abs_nonneg z
  have hz7 : |z| ^ 7 ≤ (3 / 1000) ^ 7 := pow_le_pow_left₀ z0 hz 7
  have hz3 : |z| ^ 3 ≤ (3 / 1000) ^ 3 := pow_le_pow_left₀ z0 hz 3
  have hz4 : |z| ^ 4 ≤ (3 / 1000) ^ 4 := pow_le_pow_left₀ z0 hz 4
  have hz5 : |z| ^ 5 ≤ (3 / 1000) ^ 5 := pow_le_pow_left₀ z0 hz 5
  have hz6 : |z| ^ 6 ≤ (3 / 1000) ^ 6 := pow_le_pow_left₀ z0 hz 6
  have e : z + z * z * (1 / 2 + z * ((6004799503160661 / 2 ^ 55) + z * ((6004799503160661 / 2 ^ 57) +
      z * ((4803839602528529 / 2 ^ 59) + z * (6405119470038039 / 2 ^ 62))))) - (Real.exp z - 1) =
      -(Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 + z ^ 6 / 720)) +
        ((6004799503160661 / 2 ^ 55 - 1 / 6) * z ^ 3 + (6004799503160661 / 2 ^ 57 - 1 / 24) * z ^ 4) +
        ((4803839602528529 / 2 ^ 59 - 1 / 120) * z ^ 5 + (6405119470038039 / 2 ^ 62 - 1 / 720) * z ^ 6) := by
    ring
  rw [e]
  have hb' : |Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 + z ^ 6 / 720)| ≤
      |z| ^ 7 * (1 / 4410) := by
    convert hb using 2
  have c3 : |(6004799503160661 / 2 ^ 55 - 1 / 6 : ℝ) * z ^ 3| ≤ 1 / 2 ^ 80 := by
    rw [abs_mul, abs_pow]
    exact (mul_le_mul (by norm_num [abs_le]) hz3 (by positivity) (by norm_num) :
      _ ≤ (1 / 2 ^ 55 : ℝ) * (3 / 1000) ^ 3).trans (by norm_num)
  have c4 : |(6004799503160661 / 2 ^ 57 - 1 / 24 : ℝ) * z ^ 4| ≤ 1 / 2 ^ 80 := by
    rw [abs_mul, abs_pow]
    exact (mul_le_mul (by norm_num [abs_le]) hz4 (by positivity) (by norm_num) :
      _ ≤ (1 / 2 ^ 57 : ℝ) * (3 / 1000) ^ 4).trans (by norm_num)
  have c5 : |(4803839602528529 / 2 ^ 59 - 1 / 120 : ℝ) * z ^ 5| ≤ 1 / 2 ^ 80 := by
    rw [abs_mul, abs_pow]
    exact (mul_le_mul (by norm_num [abs_le]) hz5 (by positivity) (by norm_num) :
      _ ≤ (1 / 2 ^ 59 : ℝ) * (3 / 1000) ^ 5).trans (by norm_num)
  have c6 : |(6405119470038039 / 2 ^ 62 - 1 / 720 : ℝ) * z ^ 6| ≤ 1 / 2 ^ 80 := by
    rw [abs_mul, abs_pow]
    exact (mul_le_mul (by norm_num [abs_le]) hz6 (by positivity) (by norm_num) :
      _ ≤ (1 / 2 ^ 62 : ℝ) * (3 / 1000) ^ 6).trans (by norm_num)
  have r7 : |z| ^ 7 * (1 / 4410) ≤ 1 / 2 ^ 70 - 4 / 2 ^ 80 :=
    (mul_le_mul_of_nonneg_right hz7 (by norm_num)).trans (by norm_num)
  have a1 := abs_add_le (-(Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 +
      z ^ 6 / 720)) + ((6004799503160661 / 2 ^ 55 - 1 / 6) * z ^ 3 +
      (6004799503160661 / 2 ^ 57 - 1 / 24) * z ^ 4))
    ((4803839602528529 / 2 ^ 59 - 1 / 120) * z ^ 5 + (6405119470038039 / 2 ^ 62 - 1 / 720) * z ^ 6)
  have a2 := abs_add_le (-(Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 +
      z ^ 6 / 720))) ((6004799503160661 / 2 ^ 55 - 1 / 6) * z ^ 3 +
      (6004799503160661 / 2 ^ 57 - 1 / 24) * z ^ 4)
  have a3 := abs_add_le ((6004799503160661 / 2 ^ 55 - 1 / 6 : ℝ) * z ^ 3)
    ((6004799503160661 / 2 ^ 57 - 1 / 24) * z ^ 4)
  have a4 := abs_add_le ((4803839602528529 / 2 ^ 59 - 1 / 120 : ℝ) * z ^ 5)
    ((6405119470038039 / 2 ^ 62 - 1 / 720) * z ^ 6)
  rw [abs_neg] at a2
  linarith only [a1, a2, a3, a4, hb', c3, c4, c5, c6, r7]

/-- `(e^a - a) - (e^b - b)` is small next to `a - b`, for small `a` and `a - b`. -/
private theorem exp_sub_id {a b : ℝ} (ha : |a| ≤ 1 / 100) (hab : |a - b| ≤ 1 / 2 ^ 50) :
    |(Real.exp a - a) - (Real.exp b - b)| ≤ |a - b| / 32 := by
  have hd : |b - a| ≤ 1 := by rw [abs_sub_comm]; exact hab.trans (by norm_num)
  have h1 := Real.abs_exp_sub_one_sub_id_le hd
  have h2 := Real.abs_exp_sub_one_le (ha.trans (by norm_num) : |a| ≤ 1)
  have hea : Real.exp a ≤ 2 := by
    have := (abs_le.1 h2).2; linarith only [this, ha, le_abs_self a]
  have ea0 := (Real.exp_pos a).le
  have e : (Real.exp a - a) - (Real.exp b - b) =
      -((Real.exp a - 1) * (b - a)) - Real.exp a * (Real.exp (b - a) - 1 - (b - a)) := by
    rw [show Real.exp b = Real.exp a * Real.exp (b - a) by rw [← Real.exp_add]; ring_nf]; ring
  rw [e]
  have hba : |b - a| = |a - b| := abs_sub_comm _ _
  have t1 : |(Real.exp a - 1) * (b - a)| ≤ 2 * (1 / 100) * |a - b| := by
    rw [abs_mul, hba]
    exact mul_le_mul_of_nonneg_right (h2.trans (by linarith only [ha])) (abs_nonneg _)
  have t2 : |Real.exp a * (Real.exp (b - a) - 1 - (b - a))| ≤ 2 * (|a - b| * (1 / 2 ^ 50)) := by
    rw [abs_mul, abs_of_nonneg ea0]
    have : (b - a) ^ 2 ≤ |a - b| * (1 / 2 ^ 50) := by
      rw [← sq_abs, hba, sq]; exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)
    exact mul_le_mul hea (h1.trans this) (abs_nonneg _) (by norm_num)
  have := abs_sub (-((Real.exp a - 1) * (b - a))) (Real.exp a * (Real.exp (b - a) - 1 - (b - a)))
  rw [abs_neg] at this
  have h0 := abs_nonneg (a - b)
  linarith only [this, t1, t2, h0]

/-- The roundings of `zh`, `zh²·P` and `wl`, on reals. -/
private theorem exp_real {t1 a ζ zh P q s p wl : ℝ} (ht1 : |t1| ≤ 272 / 100000)
    (ha : |a| ≤ 45 / 2 ^ 20) (hd : |t1 + a - ζ| ≤ 1 / 2 ^ 64)
    (hzh : |zh - (t1 + a)| ≤ 1 / 2 ^ 52 * |t1 + a| + 1 / 2 ^ 199)
    (hT : |zh + zh * zh * P - (Real.exp zh - 1)| ≤ 1 / 2 ^ 70) (hP : |P| ≤ 501 / 1000)
    (hq : |q - P| ≤ 1 / 2 ^ 52)
    (hs : |s - zh * zh| ≤ 1 / 2 ^ 52 * |zh * zh| + 1 / 2 ^ 199)
    (hp : |p - s * q| ≤ 1 / 2 ^ 52 * |s * q| + 1 / 2 ^ 199)
    (hw : |wl - (a + p)| ≤ 1 / 2 ^ 52 * |a + p| + 1 / 2 ^ 199) :
    |t1 + wl - (Real.exp ζ - 1)| ≤ 1 / 2 ^ 63 ∧ |wl| ≤ 50 / 2 ^ 20 ∧ |zh| ≤ 3 / 1000 := by
  have hy : |t1 + a| ≤ 2765 / 1000000 := by
    have := abs_add_le t1 a; linarith only [this, ht1, ha]
  have hr : |zh - (t1 + a)| ≤ 1 / 2 ^ 60 := by linarith only [hzh, hy]
  have hz : |zh| ≤ 2766 / 1000000 := by
    have := abs_sub_abs_le_abs_sub zh (t1 + a); linarith only [this, hr, hy]
  have zz : |zh * zh| ≤ 77 / 10 ^ 7 := by
    rw [abs_mul]; have := mul_le_mul hz hz (abs_nonneg _) (by norm_num); linarith only [this]
  have ss : |s| ≤ 78 / 10 ^ 7 := by
    have := abs_sub_abs_le_abs_sub s (zh * zh); linarith only [this, hs, zz]
  have qq : |q| ≤ 502 / 1000 := by
    have := abs_sub_abs_le_abs_sub q P; linarith only [this, hq, hP]
  have sq : |s * q| ≤ 78 / 10 ^ 7 * (502 / 1000) := by
    rw [abs_mul]; exact mul_le_mul ss qq (abs_nonneg _) (by norm_num)
  have e1 : s * q - zh * zh * P = s * (q - P) + (s - zh * zh) * P := by ring
  have t1' : |s * (q - P)| ≤ 78 / 10 ^ 7 * (1 / 2 ^ 52) := by
    rw [abs_mul]; exact mul_le_mul ss hq (abs_nonneg _) (by norm_num)
  have hs' : |s - zh * zh| ≤ 77 / 10 ^ 7 * (1 / 2 ^ 52) + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left zz (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hs, this]
  have t2 : |(s - zh * zh) * P| ≤ (77 / 10 ^ 7 * (1 / 2 ^ 52) + 1 / 2 ^ 199) * (501 / 1000) := by
    rw [abs_mul]; exact mul_le_mul hs' hP (abs_nonneg _) (by positivity)
  have hp' : |p - zh * zh * P| ≤ 1 / 2 ^ 67 := by
    have a1 := abs_sub_le p (s * q) (zh * zh * P)
    have a2 : |s * q - zh * zh * P| ≤ |s * (q - P)| + |(s - zh * zh) * P| := by
      rw [e1]; exact abs_add_le _ _
    have a3 := mul_le_mul_of_nonneg_left sq (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [a1, a2, a3, hp, t1', t2]
  have pp : |p| ≤ 4 / 10 ^ 6 := by
    have := abs_sub_abs_le_abs_sub p (s * q)
    have a3 := mul_le_mul_of_nonneg_left sq (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [this, hp, sq, a3]
  have ap : |a + p| ≤ 45 / 2 ^ 20 + 4 / 10 ^ 6 := by
    have := abs_add_le a p; linarith only [this, ha, pp]
  have hw' : |wl - (a + p)| ≤ 1 / 2 ^ 52 * (45 / 2 ^ 20 + 4 / 10 ^ 6) + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left ap (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hw, this]
  -- `t1 + wl - (e^ζ - 1) = ((e^zh - zh) - (e^ζ - ζ)) + (t1 + a - ζ) + (p - zh²P) + (wl - (a + p))
  --   - (zh + zh²P - (e^zh - 1))`
  have hzd : |zh - ζ| ≤ 1 / 2 ^ 60 + 1 / 2 ^ 64 := by
    have := abs_sub_le zh (t1 + a) ζ; linarith only [this, hr, hd]
  have hE := exp_sub_id (a := zh) (b := ζ) (hz.trans (by norm_num)) (hzd.trans (by norm_num))
  have k : t1 + wl - (Real.exp ζ - 1) = ((Real.exp zh - zh) - (Real.exp ζ - ζ)) + (t1 + a - ζ) +
      (p - zh * zh * P) + (wl - (a + p)) + (zh + zh * zh * P - (Real.exp zh - 1)) := by ring
  refine ⟨?_, ?_, hz.trans (by norm_num)⟩
  · rw [k]
    have b1 := abs_add_le (((Real.exp zh - zh) - (Real.exp ζ - ζ)) + (t1 + a - ζ) + (p - zh * zh * P) +
      (wl - (a + p))) (zh + zh * zh * P - (Real.exp zh - 1))
    have b2 := abs_add_le (((Real.exp zh - zh) - (Real.exp ζ - ζ)) + (t1 + a - ζ) + (p - zh * zh * P))
      (wl - (a + p))
    have b3 := abs_add_le (((Real.exp zh - zh) - (Real.exp ζ - ζ)) + (t1 + a - ζ)) (p - zh * zh * P)
    have b4 := abs_add_le ((Real.exp zh - zh) - (Real.exp ζ - ζ)) (t1 + a - ζ)
    linarith only [b1, b2, b3, b4, hE, hzd, hd, hp', hw', hT]
  · have := abs_sub_abs_le_abs_sub wl (a + p); linarith only [this, hw', ap]

private theorem expCs6_decodes : List.Forall₂ (fun w c => decodes w c = true) expCs6
    [1 / 2, 6004799503160661 / 2 ^ 55, 6004799503160661 / 2 ^ 57, 4803839602528529 / 2 ^ 59,
      6405119470038039 / 2 ^ 62] := by
  unfold expCs6 wHalf wC3 wC4 wC5 wC6
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))) <;> decide +kernel

/-- **`1 + t1 + wl ≈ e^ζ`**: for `t1` and `a` within `2^-64` of `ζ`. -/
theorem cfExp_spec (m : Mode) {t1 a : Binary64} {ζ : ℝ} (ft1 : Fin64 t1) (fa : Fin64 a)
    (ht1 : |val t1| ≤ 272 / 100000) (ha : |val a| ≤ 45 / 2 ^ 20)
    (hd : |val t1 + val a - ζ| ≤ 1 / 2 ^ 64) :
    Fin64 (cfWl m t1 a) ∧ |val (cfWl m t1 a)| ≤ 50 / 2 ^ 20 ∧
      |val t1 + val (cfWl m t1 a) - (Real.exp ζ - 1)| ≤ 1 / 2 ^ 63 := by
  have hη := η_le
  have ht1b : |val t1| ≤ 1 := ht1.trans (by norm_num)
  have hab : |val a| ≤ 1 := ha.trans (by norm_num)
  obtain ⟨fz, ez, bz⟩ := rm_add (m := m) ft1 fa ht1b hab (by norm_num)
  set zh := ExecFloat.Binary.add t1 a m
  rw [u_eq] at ez
  have ez' : |val zh - (val t1 + val a)| ≤ 1 / 2 ^ 52 * |val t1 + val a| + 1 / 2 ^ 199 := by
    linarith only [ez, hη]
  -- `|zh| ≤ 0.003`
  have hy : |val t1 + val a| ≤ 2765 / 1000000 := by
    have := abs_add_le (val t1) (val a); linarith only [this, ht1, ha]
  have hz : |val zh| ≤ 3 / 1000 := by
    have := abs_sub_abs_le_abs_sub (val zh) (val t1 + val a)
    have h2 := mul_le_mul_of_nonneg_left hy (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [this, ez', hy, h2]
  have h8 : ∀ c ∈ [(1 / 2 : ℚ), 6004799503160661 / 2 ^ 55, 6004799503160661 / 2 ^ 57,
      4803839602528529 / 2 ^ 59, 6405119470038039 / 2 ^ 62], |c| ≤ 8 := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h <;> subst h <;> norm_num
  have hzR : |val zh| ≤ ((3 / 1000 : ℚ) : ℝ) := by push_cast; exact hz
  obtain ⟨fq, eq⟩ := hornerM_err m (R := 3 / 1000) (by norm_num) (by norm_num) fz hzR
    expCs6_decodes h8 (by simp)
  have hE : (hornerE (3 / 1000) [1 / 2, 6004799503160661 / 2 ^ 55, 6004799503160661 / 2 ^ 57,
      4803839602528529 / 2 ^ 59, 6405119470038039 / 2 ^ 62] : ℝ) ≤ 1 / 2 ^ 52 := by
    have : hornerE (3 / 1000) [1 / 2, 6004799503160661 / 2 ^ 55, 6004799503160661 / 2 ^ 57,
        4803839602528529 / 2 ^ 59, 6405119470038039 / 2 ^ 62] ≤ 1 / 2 ^ 52 := by
      simp only [hornerE, hornerB, hU, hH]; norm_num
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this ⊢; exact this
  set q := hornerM m zh expCs6
  set P := hornerR (val zh) [1 / 2, 6004799503160661 / 2 ^ 55, 6004799503160661 / 2 ^ 57,
    4803839602528529 / 2 ^ 59, 6405119470038039 / 2 ^ 62]
  have hPe : P = 1 / 2 + val zh * ((6004799503160661 / 2 ^ 55) + val zh * ((6004799503160661 / 2 ^ 57) +
      val zh * ((4803839602528529 / 2 ^ 59) + val zh * (6405119470038039 / 2 ^ 62)))) := by
    simp only [P, hornerR]; push_cast; ring
  have hP : |P| ≤ 501 / 1000 := by
    have hzh := abs_le.1 hz
    have i3 : |(4803839602528529 / 2 ^ 59 : ℝ) + val zh * (6405119470038039 / 2 ^ 62)| ≤ 1 / 100 := by
      rw [abs_le]; constructor <;> nlinarith only [hzh.1, hzh.2]
    have m3 : |val zh * ((4803839602528529 / 2 ^ 59) + val zh * (6405119470038039 / 2 ^ 62))| ≤
        3 / 1000 * (1 / 100) := by rw [abs_mul]; exact mul_le_mul hz i3 (abs_nonneg _) (by norm_num)
    have i2 : |(6004799503160661 / 2 ^ 57 : ℝ) + val zh * ((4803839602528529 / 2 ^ 59) +
        val zh * (6405119470038039 / 2 ^ 62))| ≤ 1 / 20 := by
      have a1 := abs_add_le (6004799503160661 / 2 ^ 57 : ℝ) (val zh * ((4803839602528529 / 2 ^ 59) +
        val zh * (6405119470038039 / 2 ^ 62)))
      have c : |(6004799503160661 / 2 ^ 57 : ℝ)| ≤ 1 / 23 := by norm_num [abs_le]
      linarith only [a1, m3, c]
    have m2 : |val zh * ((6004799503160661 / 2 ^ 57) + val zh * ((4803839602528529 / 2 ^ 59) +
        val zh * (6405119470038039 / 2 ^ 62)))| ≤ 3 / 1000 * (1 / 20) := by
      rw [abs_mul]; exact mul_le_mul hz i2 (abs_nonneg _) (by norm_num)
    have hc : |(6004799503160661 / 2 ^ 55 : ℝ) + val zh * ((6004799503160661 / 2 ^ 57) +
        val zh * ((4803839602528529 / 2 ^ 59) + val zh * (6405119470038039 / 2 ^ 62)))| ≤ 1 / 5 := by
      have a1 := abs_add_le (6004799503160661 / 2 ^ 55 : ℝ) (val zh * ((6004799503160661 / 2 ^ 57) +
        val zh * ((4803839602528529 / 2 ^ 59) + val zh * (6405119470038039 / 2 ^ 62))))
      have c : |(6004799503160661 / 2 ^ 55 : ℝ)| ≤ 1 / 6 + 1 / 1000 := by norm_num [abs_le]
      linarith only [a1, m2, c]
    have m1 : |val zh * ((6004799503160661 / 2 ^ 55) + val zh * ((6004799503160661 / 2 ^ 57) +
        val zh * ((4803839602528529 / 2 ^ 59) + val zh * (6405119470038039 / 2 ^ 62))))| ≤
        3 / 1000 * (1 / 5) := by rw [abs_mul]; exact mul_le_mul hz hc (abs_nonneg _) (by norm_num)
    rw [hPe]
    have a1 := abs_add_le (1 / 2 : ℝ) (val zh * ((6004799503160661 / 2 ^ 55) + val zh *
      ((6004799503160661 / 2 ^ 57) + val zh * ((4803839602528529 / 2 ^ 59) +
        val zh * (6405119470038039 / 2 ^ 62)))))
    have c : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    linarith only [a1, m1, c]
  have hq : |val q - P| ≤ 1 / 2 ^ 52 := eq.trans hE
  have hzb : |val zh| ≤ 1 := hz.trans (by norm_num)
  obtain ⟨fs, es, bs⟩ := rm_mul (m := m) fz fz hzb hzb (by norm_num)
  set s := ExecFloat.Binary.mul zh zh m
  have hqb : |val q| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val q) P; linarith only [this, hq, hP]
  obtain ⟨fp, ep, bp⟩ := rm_mul (m := m) fs fq bs hqb (by norm_num)
  set p := ExecFloat.Binary.mul s q m
  obtain ⟨fw, ew, -⟩ := rm_add (m := m) fa fp hab bp (by norm_num)
  rw [u_eq] at es ep ew
  have es' : |val s - val zh * val zh| ≤ 1 / 2 ^ 52 * |val zh * val zh| + 1 / 2 ^ 199 := by
    linarith only [es, hη]
  have ep' : |val p - val s * val q| ≤ 1 / 2 ^ 52 * |val s * val q| + 1 / 2 ^ 199 := by
    linarith only [ep, hη]
  have ew' : |val (ExecFloat.Binary.add a p m) - (val a + val p)| ≤
      1 / 2 ^ 52 * |val a + val p| + 1 / 2 ^ 199 := by
    linarith only [ew, hη]
  have hT := expT6 hz
  rw [← hPe] at hT
  obtain ⟨r1, r2, -⟩ := exp_real ht1 ha hd ez' hT hP hq es' ep' ew'
  have hw : cfWl m t1 a = ExecFloat.Binary.add a p m := rfl
  rw [hw]
  exact ⟨fw, r2, r1⟩

end Mathri.Erfc
