/-
The kernels of `Mathri.Atan.F32.CR.Lane.Fn` are within `2^-49` of `κ·arcsin x` and `κ·arccos x`, relatively, in every
rounding mode (`asinL_acc`, `acosA_acc`), for constants as `Coef.OK` asks: Horner's scheme (`horner_acc`), `G`
(`gF_acc`), then the two ranges of `|x|`. All bounds are in units of `κ·2^-52`.
-/
module

public import Mathri.Atan.F32.CR.Lane.Fn
public import Mathri.Atan.F64.P0.SqPoly
import Mathri.Atan.F32.CR.ArcRow.Red
import Mathri.Atan.F32.CR.CellPoly.SqAcc
import Mathri.Atan.F32.CR.CellPoly.SqErr
import Mathri.Atan.F32.CR.Row.Spec
import Mathri.Atan.F64.P0.SqApprox
import Mathri.Atan.F64.P0.SqCore
import Mathri.F32.Bits
import Mathri.F32.InMin
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.ModeDD
import Mathri.F64.ModeSqrt
import Mathri.F64.Sign
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan.Lane

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats _root_.Real
open Mathri.Sinh (hb)
open Mathri.Atan.F64.P0.SqData (sqP)

set_option exponentiation.threshold 2000

/-- `horner` in exact arithmetic. -/
noncomputable def hr (W : ℝ) : List Nat → ℝ → ℝ
  | [], A => A
  | c :: cs, A => hr W cs (W * A + val (f64w c))

/-- The constants are those of `κ·arcsin` and `κ·arccos`. -/
structure Coef.OK (C : Coef) (κ : ℝ) : Prop where
  lo : 1 / 4 ≤ κ
  hi : κ ≤ 1
  K : Fin64 (f64w C.K) ∧ |val (f64w C.K) - κ| ≤ κ * (3 / 10 / 2 ^ 52)
  H : Fin64 (f64w C.H) ∧ |val (f64w C.H) - κ * (π / 2)| ≤ κ * (3 / 4 / 2 ^ 52)
  H2 : Fin64 (f64w C.H2) ∧ |val (f64w C.H2) - κ * π| ≤ κ * (3 / 4 / 2 ^ 52)
  ce : ∀ c ∈ C.e0 :: C.e, Fin64 (f64w c) ∧ |val (f64w c)| ≤ 17 / 100 * κ
  co : ∀ c ∈ C.o0 :: C.o, Fin64 (f64w c) ∧ |val (f64w c)| ≤ 17 / 100 * κ
  poly : ∀ S : ℝ, 0 ≤ S → S ≤ 1 / 4 →
    |S * (S * hr (S * S) C.e (val (f64w C.e0)) + hr (S * S) C.o (val (f64w C.o0))) - κ * (S * hb sqP S)| ≤
      κ * (1 / 32 / 2 ^ 52)

/-- A rounding error, its absolute part small beside every binary32. -/
private theorem wk {y z : ℝ} (h : |y - z| ≤ 2 * u * |z| + 2 * η) :
    |y - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 299 := by
  have h1 : η ≤ 1 / 2 ^ 300 := by
    unfold η
    rw [one_div, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [u_eq] at h; linarith only [h, h1]

private theorem pm' {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private theorem absle {a b d : ℝ} (h : |a - b| ≤ d) : |a| ≤ |b| + d := by
  have := abs_sub_abs_le_abs_sub a b; linarith only [this, h]

private theorem tiny299 : (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 100 := by norm_num

/-- One step of Horner's scheme, on real numbers. -/
private theorem step_real {B W A c w a y : ℝ} (hB : 1 / 100 ≤ B) (hW0 : 0 ≤ W) (hW : W ≤ 1 / 16)
    (hw : |w - W| ≤ 1 / 4503599627370496 * W + 1 / 2 ^ 299) (hc : |c| ≤ B) (hA : |A| ≤ 9 / 8 * B)
    (ha : |a - A| ≤ B * (2 / 2 ^ 52)) (hy : |y - (w * a + c)| ≤ 1 / 4503599627370496 * |w * a + c| + 1 / 2 ^ 299) :
    |y - (W * A + c)| ≤ B * (2 / 2 ^ 52) ∧ |W * A + c| ≤ 9 / 8 * B := by
  have t := tiny299
  have hw' : |w - W| ≤ 1 / 16 * (1001 / 1000 / 2 ^ 52) := by linarith only [hw, hW, t]
  have hwa : |w| ≤ 1 / 15 := by
    have := absle hw'; rw [abs_of_nonneg hW0] at this; linarith only [this, hW]
  have p1 := pm' (show |W| ≤ 1 / 16 by rw [abs_of_nonneg hW0]; exact hW) hA
  have p2 := pm' hwa ha
  have p3 := pm' hw' hA
  have s0 := abs_add_le (W * A) c
  have d : |w * a + c - (W * A + c)| ≤ 1 / 15 * (B * (2 / 2 ^ 52)) + 1 / 16 * (1001 / 1000 / 2 ^ 52) * (9 / 8 * B) := by
    rw [show w * a + c - (W * A + c) = w * (a - A) + (w - W) * A by ring]
    exact (abs_add_le _ _).trans (add_le_add p2 p3)
  have m := absle d
  have t2 := abs_sub_le y (w * a + c) (W * A + c)
  refine ⟨?_, by linarith only [s0, p1, hc, hB]⟩
  linarith only [t2, d, m, s0, p1, hc, hy, t, hB]

/-- **Horner's scheme**: coefficients below `B`, `w` near `W ≤ 1/16`. -/
theorem horner_acc (m : Mode) {B W : ℝ} (hB : 1 / 100 ≤ B) (hB1 : B ≤ 1) (hW0 : 0 ≤ W) (hW : W ≤ 1 / 16)
    {w : Binary64} (fw : Fin64 w) (hw : |val w - W| ≤ 1 / 4503599627370496 * W + 1 / 2 ^ 299) :
    ∀ (cs : List Nat), (∀ c ∈ cs, Fin64 (f64w c) ∧ |val (f64w c)| ≤ B) → ∀ (a : Binary64) (A : ℝ), Fin64 a →
      |A| ≤ 9 / 8 * B → |val a - A| ≤ B * (2 / 2 ^ 52) →
        Fin64 (horner m w cs a) ∧ |val (horner m w cs a) - hr W cs A| ≤ B * (2 / 2 ^ 52) ∧ |hr W cs A| ≤ 9 / 8 * B
  | [], _, a, A, fa, hA, ha => ⟨fa, ha, hA⟩
  | c :: cs, hc, a, A, fa, hA, ha => by
    obtain ⟨fc, bc⟩ := hc c List.mem_cons_self
    have t := tiny299
    have b1 : |val w| ≤ 1 := by
      have := absle hw; rw [abs_of_nonneg hW0] at this; linarith only [this, hW, t]
    have b2 : |val a| ≤ 2 := by have := absle ha; linarith only [this, hA, hB1]
    obtain ⟨fy, ey, -⟩ := rm_fma m fw fa fc b1 b2 bc (by linarith only [hB1])
    obtain ⟨e1, e2⟩ := step_real hB hW0 hW hw bc hA ha (wk ey)
    exact horner_acc m hB hB1 hW0 hW fw hw cs (fun c h => hc c (List.mem_cons_of_mem _ h)) _ _ fy e2 e1

/-- `G`, on real numbers. -/
private theorem g_real {κ S s2 E O e o q G K P : ℝ} (h0 : 1 / 4 ≤ κ) (hS0 : 0 ≤ S) (hS : S ≤ 1 / 4)
    (hE : |E| ≤ 9 / 8 * (17 / 100 * κ)) (hO : |O| ≤ 9 / 8 * (17 / 100 * κ))
    (he : |e - E| ≤ 17 / 100 * κ * (2 / 2 ^ 52)) (ho : |o - O| ≤ 17 / 100 * κ * (2 / 2 ^ 52))
    (hq : |q - (S * e + o)| ≤ 1 / 4503599627370496 * |S * e + o| + 1 / 2 ^ 299)
    (hG : |G - (S * q + K)| ≤ 1 / 4503599627370496 * |S * q + K| + 1 / 2 ^ 299)
    (hK : |K - κ| ≤ κ * (3 / 10 / 2 ^ 52)) (hs2 : s2 = S * (S * E + O))
    (hP : |s2 - κ * P| ≤ κ * (1 / 32 / 2 ^ 52)) : |G - κ * (1 + P)| ≤ κ * (8 / 5 / 2 ^ 52) := by
  have t := tiny299
  have aS : |S| ≤ 1 / 4 := by rw [abs_of_nonneg hS0]; exact hS
  have p1 := pm' aS hE
  have p2 := pm' aS he
  have d1 : |S * e + o - (S * E + O)| ≤ 1 / 4 * (17 / 100 * κ * (2 / 2 ^ 52)) + 17 / 100 * κ * (2 / 2 ^ 52) := by
    rw [show S * e + o - (S * E + O) = S * (e - E) + (o - O) by ring]
    exact (abs_add_le _ _).trans (add_le_add p2 ho)
  have b1 := (abs_add_le (S * E) O).trans (add_le_add p1 hO)
  have b2 := absle d1
  have e1 := (abs_sub_le q (S * e + o) (S * E + O)).trans (add_le_add hq d1)
  have e2 : |q - (S * E + O)| ≤ κ * (67 / 100 / 2 ^ 52) := by linarith only [e1, b1, b2, t, h0]
  have p3 := pm' aS e2
  have p4 := pm' aS b1
  have d2 : |S * q + K - κ * (1 + P)| ≤
      1 / 4 * (κ * (67 / 100 / 2 ^ 52)) + κ * (1 / 32 / 2 ^ 52) + κ * (3 / 10 / 2 ^ 52) := by
    rw [show S * q + K - κ * (1 + P) = S * (q - (S * E + O)) + (S * (S * E + O) - κ * P) + (K - κ) by ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add p3 ?_)) hK)
    rw [← hs2]; exact hP
  have b3 : |S * q + K| ≤ κ * (106 / 100) := by
    rw [show S * q + K = S * (q - (S * E + O)) + S * (S * E + O) + (K - κ) + κ by ring]
    have a1 := abs_add_le (S * (q - (S * E + O)) + S * (S * E + O) + (K - κ)) κ
    have a2 := abs_add_le (S * (q - (S * E + O)) + S * (S * E + O)) (K - κ)
    have a3 := abs_add_le (S * (q - (S * E + O))) (S * (S * E + O))
    rw [abs_of_nonneg (by linarith only [h0] : 0 ≤ κ)] at a1
    linarith only [a1, a2, a3, p3, p4, hK, h0]
  have e3 := (abs_sub_le G (S * q + K) (κ * (1 + P))).trans (add_le_add hG d2)
  linarith only [e3, b3, t, h0]

/-- **`G`** is within `κ·(8/5)·2^-52` of `κ·(1 + S·P(S))`. -/
theorem gF_acc (m : Mode) {C : Coef} {κ : ℝ} (hC : C.OK κ) {s : Binary64} (fs : Fin64 s) (h0 : 0 ≤ val s)
    (h1 : val s ≤ 1 / 4) :
    Fin64 (gF m C s) ∧ |val (gF m C s) - κ * (1 + val s * hb sqP (val s))| ≤ κ * (8 / 5 / 2 ^ 52) := by
  obtain ⟨k0, k1, ⟨fK, hK⟩, -, -, ce, co, hP⟩ := hC
  have as : |val s| ≤ 1 / 4 := by rw [abs_of_nonneg h0]; exact h1
  obtain ⟨fw, ew, -⟩ := rm_mul m fs fs as as (by norm_num)
  have ew' := wk ew
  have hW0 := mul_nonneg h0 h0
  have hW : val s * val s ≤ 1 / 16 := by
    have := mul_le_mul h1 h1 h0 (by norm_num); linarith only [this]
  rw [abs_of_nonneg hW0] at ew'
  have B0 : 1 / 100 ≤ 17 / 100 * κ := by linarith only [k0]
  have B1 : 17 / 100 * κ ≤ 1 := by linarith only [k1]
  have H : ∀ (c0 : Nat) (cs : List Nat), (∀ c ∈ c0 :: cs, Fin64 (f64w c) ∧ |val (f64w c)| ≤ 17 / 100 * κ) →
      Fin64 (horner m (mul64M m s s) cs (f64w c0)) ∧
        |val (horner m (mul64M m s s) cs (f64w c0)) - hr (val s * val s) cs (val (f64w c0))| ≤
          17 / 100 * κ * (2 / 2 ^ 52) ∧ |hr (val s * val s) cs (val (f64w c0))| ≤ 9 / 8 * (17 / 100 * κ) := by
    intro c0 cs hc
    obtain ⟨f0, b0⟩ := hc c0 List.mem_cons_self
    exact horner_acc m B0 B1 hW0 hW fw ew' cs (fun c h => hc c (List.mem_cons_of_mem _ h)) _ _ f0
      (by linarith only [b0, k0]) (by rw [sub_self, abs_zero]; positivity)
  obtain ⟨fe, he, bE⟩ := H _ _ ce
  obtain ⟨fo, ho, bO⟩ := H _ _ co
  have l : ∀ {y Y : ℝ}, |y - Y| ≤ 17 / 100 * κ * (2 / 2 ^ 52) → |Y| ≤ 9 / 8 * (17 / 100 * κ) → |y| ≤ 1 := by
    intro y Y h h'; have := absle h; linarith only [this, h', k1]
  obtain ⟨fq, eq, bq⟩ := rm_fma m fs fe fo as (l he bE) (l ho bO) (by norm_num)
  have bK : |val (f64w C.K)| ≤ 2 := by
    have := absle hK; rw [abs_of_nonneg (by linarith only [k0] : 0 ≤ κ)] at this; linarith only [this, k1]
  obtain ⟨fG, eG, -⟩ := rm_fma m fs fq fK as bq bK (by norm_num)
  exact ⟨fG, g_real k0 h0 h1 bE bO he ho (wk eq) (wk eG) hK rfl (hP _ h0 h1)⟩

/-! ## The two ranges -/

/-- `T·G` near `κ·σA`, for `T` near `σR` and `G` near `κ·g`, `R·g` near `A`. -/
private theorem tg_real {κ R g A T G c : ℝ} (h0 : 1 / 4 ≤ κ) (hR0 : 0 ≤ R)
    (hg0 : 0 ≤ g) (hg : g ≤ 106 / 100) (hT : |T - R| ≤ c * R)
    (hG : |G - κ * g| ≤ κ * (8 / 5 / 2 ^ 52)) (hA : |R * g - A| ≤ 1 / 20 / 2 ^ 52 * R) :
    |T * G - κ * A| ≤ κ * (R * (c * (1061 / 1000) + 166 / 100 / 2 ^ 52)) := by
  have k0 : 0 ≤ κ := by linarith only [h0]
  have gk : |κ * g| ≤ κ * (106 / 100) := by
    rw [abs_of_nonneg (mul_nonneg k0 hg0)]; exact mul_le_mul_of_nonneg_left hg k0
  have bG : |G| ≤ κ * (1061 / 1000) := by have := absle hG; linarith only [this, gk, h0]
  have p1 := pm' hT bG
  have p2 := pm' (le_of_eq (abs_of_nonneg hR0)) hG
  have p3 := pm' (le_of_eq (abs_of_nonneg k0)) hA
  rw [show T * G - κ * A = (T - R) * G + R * (G - κ * g) + κ * (R * g - A) by ring]
  have a1 := abs_add_le ((T - R) * G + R * (G - κ * g)) (κ * (R * g - A))
  have a2 := abs_add_le ((T - R) * G) (R * (G - κ * g))
  have n : 0 ≤ κ * R := mul_nonneg k0 hR0
  have e : κ * (R * (c * (1061 / 1000) + 166 / 100 / 2 ^ 52)) =
      c * R * (κ * (1061 / 1000)) + κ * R * (166 / 100 / 2 ^ 52) := by ring
  rw [e]
  linarith only [a1, a2, p1, p2, p3, n]

/-- The last operation. -/
private theorem last_real {κ F D y Y : ℝ} (h0 : 1 / 4 ≤ κ) (hF : 0 ≤ F) (hD : D ≤ F * (699 / 100 / 2 ^ 52))
    (hY : |Y - κ * F| ≤ κ * D) (hF' : 1 / 2 ^ 150 ≤ F)
    (hy : |y - Y| ≤ 1 / 4503599627370496 * |Y| + 1 / 2 ^ 299) : |y - κ * F| ≤ 1 / 2 ^ 49 * (κ * F) := by
  have k0 : 0 ≤ κ := by linarith only [h0]
  have n := mul_nonneg k0 hF
  have m := absle hY
  rw [abs_of_nonneg n] at m
  have hD' := mul_le_mul_of_nonneg_left hD k0
  have f := mul_le_mul h0 hF' (by norm_num) k0
  have t : (1 : ℝ) / 2 ^ 299 ≤ 1 / 4 * (1 / 2 ^ 150) * (1 / 2 ^ 100) := by norm_num
  have := abs_sub_le y Y (κ * F)
  linarith only [this, hy, hY, m, hD', f, t, n]

/-- What the polynomial stands for at `Z = √S`: `g(S)` and `arcsin Z`. -/
private theorem g_spec {Z : ℝ} (h0 : 0 ≤ Z) (h1 : Z ≤ 1 / 2) :
    ((0 ≤ 1 + Z * Z * hb sqP (Z * Z) ∧ 1 + Z * Z * hb sqP (Z * Z) ≤ 106 / 100) ∧
      |1 + Z * Z * hb sqP (Z * Z) - 1| ≤ 1 / 10 * Z) ∧
      |Z * (1 + Z * Z * hb sqP (Z * Z)) - arcsin Z| ≤ 1 / 20 / 2 ^ 52 * Z := by
  have hZ : Z * Z ≤ 1 / 4 := by have := mul_le_mul h1 h1 h0 (by norm_num); linarith only [this]
  have hZ0 := mul_nonneg h0 h0
  have hP := sqP_le hZ0 hZ
  have p := pm' (show |Z * Z| ≤ 1 / 4 by rw [abs_of_nonneg hZ0]; exact hZ) hP
  obtain ⟨p1, p2⟩ := abs_le.1 p
  have a := sq_approx (z := Z) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_sub_comm, abs_of_nonneg h0, show Z + Z ^ 3 * hb sqP (Z ^ 2) = Z * (1 + Z * Z * hb sqP (Z * Z)) by
    rw [show Z ^ 2 = Z * Z by ring]; ring] at a
  have q := pm' (show |Z * Z| ≤ 1 / 2 * Z by
    rw [abs_of_nonneg hZ0]; exact mul_le_mul_of_nonneg_right h1 h0) hP
  exact ⟨⟨⟨by linarith only [p1], by linarith only [p2]⟩, by rw [add_sub_cancel_left]; linarith only [q, h0]⟩,
    by linarith only [a, h0]⟩

private theorem consts : (Fin64 (f64w wHalf) ∧ val (f64w wHalf) = 1 / 2) ∧
    (Fin64 (f64w wMHalf) ∧ val (f64w wMHalf) = -1 / 2) ∧ (Fin64 (f64w wTwo) ∧ val (f64w wTwo) = 2) ∧
    (Fin64 (f64w wMTwo) ∧ val (f64w wMTwo) = -2) ∧ (Fin64 (f64w 0) ∧ val (f64w 0) = 0) := by
  have a := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  have b := of_decodes (w := wMHalf) (q := -1 / 2) (by decide +kernel)
  have c := of_decodes (w := wTwo) (q := 2) (by decide +kernel)
  have d := of_decodes (w := wMTwo) (q := -2) (by decide +kernel)
  have e := of_decodes (w := 0) (q := 0) (by decide +kernel)
  refine ⟨⟨a.1, ?_⟩, ⟨b.1, ?_⟩, ⟨c.1, ?_⟩, ⟨d.1, ?_⟩, ⟨e.1, ?_⟩⟩
  · rw [show val (f64w wHalf) = _ from a.2]; norm_num
  · rw [show val (f64w wMHalf) = _ from b.2]; norm_num
  · rw [show val (f64w wTwo) = _ from c.2]; norm_num
  · rw [show val (f64w wMTwo) = _ from d.2]; norm_num
  · rw [show val (f64w 0) = _ from e.2]; norm_num

private theorem big1023 : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
  (show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num).trans_le (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- `mag` is the absolute value. -/
theorem mag_spec {y : Binary64} (fy : Fin64 y) : Fin64 (mag y) ∧ val (mag y) = |val y| := by
  have e : mag y = ExecFloat.Binary.abs y := by
    unfold mag
    rw [Row.magn_word, Row.word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _), ← toNatBits_abs64,
      ExecFloat.Binary.ofNatBits_toNatBits]
  rw [e]; exact ⟨abs_fin fy, val_abs fy⟩

/-- `s`, `G` and `r` for an `a` of `(0, 1)` on the binary32 grid: `G` is that of `Z`, `a` or `√((1 - a)/2)`. -/
private theorem parts (m : Mode) {C : Coef} {κ : ℝ} (hC : C.OK κ) {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a)
    (h1 : val a < 1) (hg : F32.OnGrid (val a)) :
    (big a = true ↔ 1 / 2 < val a) ∧ Fin64 (gF m C (sF m a)) ∧ |val (gF m C (sF m a))| ≤ 2 ∧
    (val a ≤ 1 / 2 → ∃ g, ((0 ≤ g ∧ g ≤ 106 / 100) ∧ |g - 1| ≤ 1 / 10 * val a) ∧ |val (gF m C (sF m a)) - κ * g| ≤ κ * (8 / 5 / 2 ^ 52) ∧
      |val a * g - arcsin (val a)| ≤ 1 / 20 / 2 ^ 52 * val a) ∧
    (1 / 2 < val a → ∃ R g A, (0 ≤ g ∧ g ≤ 106 / 100) ∧ |val (gF m C (sF m a)) - κ * g| ≤ κ * (8 / 5 / 2 ^ 52) ∧
      |R * g - A| ≤ 1 / 20 / 2 ^ 52 * R ∧ Fin64 (rF m a) ∧ |val (rF m a) - R| ≤ 1001 / 1000 / 2 ^ 52 * R ∧
      1 / 2 ^ 12 ≤ R ∧ R ≤ 1 ∧ R ≤ A ∧ A ≤ 21 / 20 * R ∧ arcsin (val a) = π / 2 - A) := by
  obtain ⟨⟨fh, vh⟩, ⟨fn, vn⟩, ⟨f2, v2⟩, ⟨fm, vm⟩, -⟩ := consts
  have hbig : big a = true ↔ 1 / 2 < val a := by
    unfold big; rw [decide_eq_true_iff, lt_iff fh fa, vh]
  have L := big1023
  have bG : ∀ {G g : ℝ}, |G - κ * g| ≤ κ * (8 / 5 / 2 ^ 52) → 0 ≤ g → g ≤ 106 / 100 → |G| ≤ 2 := by
    intro G g h g0 g1
    have k0 := hC.lo; have k1 := hC.hi
    have := absle h
    have p := mul_le_mul k1 g1 g0 (by norm_num)
    rw [abs_of_nonneg (mul_nonneg (by linarith only [k0]) g0)] at this
    linarith only [this, p, k1]
  by_cases hl : 1 / 2 < val a
  · obtain ⟨g1, g2⟩ := asq_half_grid hg hl.le h1
    have hS0 : 0 ≤ (1 - val a) / 2 := by linarith only [h1]
    have hS1 : (1 - val a) / 2 ≤ 1 / 4 := by linarith only [hl]
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = √((1 - val a) / 2) := ⟨_, rfl⟩
    have hZ0 : 0 ≤ Z := hZ ▸ Real.sqrt_nonneg _
    have hZZ : Z * Z = (1 - val a) / 2 := by rw [hZ]; exact Real.mul_self_sqrt hS0
    have hZ1 : Z ≤ 1 / 2 := by
      rw [hZ]; exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [hS1]⟩
    have hZl : 1 / 2 ^ 13 ≤ Z := by
      rw [hZ]; refine Real.le_sqrt_of_sq_le ?_; norm_num at g2 ⊢; linarith only [g2]
    have es : sF m a = fma64M m a (f64w wMHalf) (f64w wHalf) := by
      unfold sF; rw [hbig.2 hl]; rfl
    obtain ⟨fs, vs⟩ := fmaM_val m fa fn fh (by
      rw [vn, vh, show val a * (-1 / 2) + 1 / 2 = (1 - val a) / 2 by ring, abs_of_nonneg hS0]
      linarith only [hS1, L])
    rw [vn, vh, roundAtM_of_onGrid m g1, show val a * (-1 / 2) + 1 / 2 = Z * Z by rw [hZZ]; ring] at vs
    obtain ⟨fG, hG⟩ := gF_acc m hC (s := sF m a) (by rw [es]; exact fs) (by rw [es]; exact vs ▸ mul_nonneg hZ0 hZ0)
      (by rw [es]; refine vs.le.trans ?_; rw [hZZ]; exact hS1)
    rw [show val (sF m a) = Z * Z by rw [es]; exact vs] at hG
    obtain ⟨⟨⟨p0, p1⟩, -⟩, p2⟩ := g_spec hZ0 hZ1
    have g3 : OnGrid (val a * -2 + 2) := by
      have := onGrid_two_mul (onGrid_two_mul g1)
      rwa [show 2 * (2 * (val a * (-1 / 2) + 1 / 2)) = val a * -2 + 2 by ring] at this
    have hq : val a * -2 + 2 = (2 * Z) * (2 * Z) := by
      rw [show (2 * Z) * (2 * Z) = 4 * (Z * Z) by ring, hZZ]; ring
    obtain ⟨fq, vq⟩ := fmaM_val m fa fm f2 (by
      rw [vm, v2, abs_of_nonneg (by linarith only [h1])]; linarith only [hl, L])
    rw [vm, v2, roundAtM_of_onGrid m g3, hq] at vq
    obtain ⟨fr, er⟩ := sqrtM_err m fq (by rw [vq]; positivity)
    have hr0 : 0 ≤ 2 * Z := by linarith only [hZ0]
    rw [vq, Real.sqrt_mul_self hr0] at er
    have er' := wk er
    rw [abs_of_nonneg hr0] at er'
    obtain ⟨A1, A2⟩ := asq_arcsin_bounds hZ0 hZ1
    have t : (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 12 * (1 / 1000 / 2 ^ 52) := by norm_num
    refine ⟨hbig, fG, bG hG p0 p1, fun h => absurd hl (not_lt.2 h), fun _ => ⟨2 * Z, _, 2 * arcsin Z, ⟨p0, p1⟩, hG, ?_,
      fr, ?_, by linarith only [hZl], by linarith only [hZ1], by linarith only [A1], by linarith only [A2], ?_⟩⟩
    · rw [show 2 * Z * (1 + Z * Z * hb sqP (Z * Z)) - 2 * arcsin Z =
        2 * (Z * (1 + Z * Z * hb sqP (Z * Z)) - arcsin Z) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [p2]
    · change |val (ExecFloat.Binary.sqrt _ m) - 2 * Z| ≤ _
      refine er'.trans ?_
      linarith only [t, hZl]
    · rw [hZ]; exact sq_halve hl.le h1.le
  · have hl' := not_lt.1 hl
    have es : sF m a = mul64M m a a := by
      unfold sF; rw [Bool.eq_false_iff.2 (mt hbig.1 hl)]; rfl
    have hZ : val a * val a ≤ 1 / 4 := by have := mul_le_mul hl' hl' h0 (by norm_num); linarith only [this]
    obtain ⟨fs, vs⟩ := mulM_spec m fa fa (by rw [abs_of_nonneg (mul_nonneg h0 h0)]; linarith only [hZ, L])
    rw [roundAtM_of_onGrid m (asq_sq_grid hg)] at vs
    obtain ⟨fG, hG⟩ := gF_acc m hC (s := sF m a) (by rw [es]; exact fs) (by rw [es]; exact vs ▸ mul_nonneg h0 h0)
      (by rw [es]; exact vs.le.trans hZ)
    rw [show val (sF m a) = val a * val a by rw [es]; exact vs] at hG
    obtain ⟨⟨⟨p0, p1⟩, p3⟩, p2⟩ := g_spec h0 hl'
    exact ⟨hbig, fG, bG hG p0 p1, fun _ => ⟨_, ⟨⟨p0, p1⟩, p3⟩, hG, p2⟩, fun h => absurd h hl⟩

private theorem mM : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 200 := by
  rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- The input: `z`, its sign and its magnitude. -/
private theorem input (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    (Fin64 (extM m x) ∧ val (extM m x) = F32.val x) ∧
      (Fin64 (mag (extM m x)) ∧ val (mag (extM m x)) = |F32.val x| ∧ F32.OnGrid |F32.val x|) ∧
      (F32.val x ≠ 0 → ((Row.word64 (extM m x)).toNat < 2 ^ 63 ↔ 0 < F32.val x)) := by
  obtain ⟨fz, vz⟩ := extM_spec m hx
  obtain ⟨fa, va⟩ := mag_spec fz
  obtain ⟨fX, vX⟩ := arcAbs hx
  refine ⟨⟨fz, vz⟩, ⟨fa, by rw [va, vz], vX ▸ F32.onGrid_val fX⟩, fun h0 => ?_⟩
  rw [Row.word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
  obtain ⟨s1, s2, -⟩ := val_word_sign _ fz
  rw [vz] at s1 s2
  exact ⟨fun h => lt_of_le_of_ne (s1 h) (Ne.symm h0), fun h => by
    by_contra hc; exact absurd (s2 (not_lt.1 hc)) (not_le.2 h)⟩

section
variable (m : Mode) {C : Coef} {κ : ℝ} (hC : C.OK κ) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
  (h1 : |F32.val x| < 1)
include hC hx h0 h1

/-- **The arcsine**: within `2^-49`, off the exception. -/
theorem asinL_acc (hex : exF C (Row.word64 (mag (extM m x))) (asinA m C (mag (extM m x))) =
    asinA m C (mag (extM m x))) : Fin64 (asinL m C x) ∧
    |val (asinL m C x) - κ * arcsin (F32.val x)| ≤ 1 / 2 ^ 49 * |κ * arcsin (F32.val x)| := by
  obtain ⟨-, ⟨fa, va, hg⟩, hs⟩ := input m hx
  have ha0 := abs_nonneg (F32.val x)
  have k0 := hC.lo
  have k1 := hC.hi
  have hl : 1 / 2 ^ 149 ≤ |F32.val x| := by
    have := F32.min_le_abs_val hx h0
    rwa [zpow_neg, ← one_div, show (149 : ℤ) = ((149 : ℕ) : ℤ) from rfl, zpow_natCast] at this
  have hA := asq_le_arcsin ha0 h1.le
  have L := big1023
  obtain ⟨hb, fG, bG, hsm, hbg⟩ := parts m hC fa (by rw [va]; exact ha0) (by rw [va]; exact h1) (by rw [va]; exact hg)
  rw [va] at hb hsm hbg
  -- the arcsine of `|x|`
  have key : Fin64 (asinA m C (mag (extM m x))) ∧
      abs (val (asinA m C (mag (extM m x))) - κ * arcsin |F32.val x|) ≤ 1 / 2 ^ 49 * (κ * arcsin |F32.val x|) := by
    unfold asinA
    by_cases hc : 1 / 2 < |F32.val x|
    · obtain ⟨R, g, A, ⟨g0, g1⟩, hG, hRA, fr, hr, R0, R1, A1, A2, e⟩ := hbg hc
      rw [hb.2 hc]
      simp only [ite_true]
      obtain ⟨fH, hH⟩ := hC.H
      have t := tg_real (c := 1001 / 1000 / 2 ^ 52) k0 (by linarith only [R0]) g0 g1 hr hG hRA
      have hY : abs (val (-(rF m (mag (extM m x)))) * val (gF m C (sF m (mag (extM m x)))) + val (f64w C.H) -
          κ * arcsin |F32.val x|) ≤ κ * (348 / 100 / 2 ^ 52) := by
        rw [val_neg fr, e, show ∀ r G H : ℝ, -r * G + H - κ * (π / 2 - A) = -(r * G - κ * A) + (H - κ * (π / 2)) from
          fun _ _ _ => by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
        have := mul_le_mul_of_nonneg_left R1 (by linarith only [k0] : 0 ≤ κ)
        linarith only [t, hH, this, k0]
      have hF : 1 / 2 ≤ arcsin |F32.val x| := hc.le.trans hA
      have hY2 := absle hY
      have hF2 : arcsin |F32.val x| ≤ 2 := by
        have := Real.arcsin_le_pi_div_two |F32.val x|; linarith only [this, Real.pi_le_four]
      have n := mul_nonneg (by linarith only [k0] : 0 ≤ κ) (by linarith only [hF] : 0 ≤ arcsin |F32.val x|)
      rw [abs_of_nonneg n] at hY2
      have p := mul_le_mul k1 hF2 (by linarith only [hF]) (by norm_num)
      obtain ⟨fy, vy⟩ := fmaM_val m (neg_fin fr) fG fH (by linarith only [hY2, p, L, k1])
      refine ⟨fy, last_real k0 (by linarith only [hF]) ?_ hY (le_trans (by norm_num) hF) ?_⟩
      · linarith only [hF]
      · have := wk (roundAtM_err m (val (-(rF m (mag (extM m x)))) * val (gF m C (sF m (mag (extM m x)))) +
          val (f64w C.H)))
        rw [← vy] at this; exact this
    · obtain ⟨g, ⟨⟨g0, g1⟩, -⟩, hG, hRA⟩ := hsm (not_lt.1 hc)
      rw [Bool.eq_false_iff.2 (mt hb.1 hc)]
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨-, -, -, -, f0, v0⟩ := consts
      have t := tg_real (T := |F32.val x|) (c := 0) k0 ha0 g0 g1 (by rw [sub_self, abs_zero, zero_mul]) hG hRA
      have hY : abs (val (mag (extM m x)) * val (gF m C (sF m (mag (extM m x)))) + val (f64w 0) -
          κ * arcsin |F32.val x|) ≤ κ * (|F32.val x| * (166 / 100 / 2 ^ 52)) := by
        rw [v0, add_zero, va]; refine t.trans (le_of_eq ?_); ring
      obtain ⟨fy, vy⟩ := fmaM_val m fa fG f0 (by
        rw [v0, add_zero, va]
        have := pm' (show abs |F32.val x| ≤ 1 by rw [abs_abs]; exact h1.le) bG
        linarith only [this, L])
      refine ⟨fy, last_real k0 (ha0.trans hA) ?_ hY ((by norm_num : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 149).trans
        (hl.trans hA)) ?_⟩
      · linarith only [hA, ha0]
      · have := wk (roundAtM_err m (val (mag (extM m x)) * val (gF m C (sF m (mag (extM m x)))) + val (f64w 0)))
        rw [← vy] at this; exact this
  obtain ⟨fy, hy⟩ := key
  have hp : 1 / 2 ^ 151 ≤ κ * arcsin |F32.val x| := by
    have := mul_le_mul k0 (hl.trans hA) (by norm_num) (by linarith only [k0])
    exact le_trans (by norm_num) this
  have hy0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (asinA m C (mag (extM m x))) := by
    have := (abs_le.1 hy).1
    have t : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 * (1 / 2 ^ 151) := by norm_num
    refine mM.trans ?_
    linarith only [this, hp, t]
  obtain ⟨fw, vw⟩ := Row.withSign_val fy hy0 (Row.word64 (extM m x))
  unfold asinL
  rw [hex]
  refine ⟨fw, ?_⟩
  have hpos : 0 < κ * arcsin |F32.val x| := lt_of_lt_of_le (by positivity) hp
  rw [vw]
  by_cases h : 0 < F32.val x
  · rw [ite_eq_left ((hs h0).2 h)]
    rw [abs_of_pos h] at hy hpos
    rw [abs_of_pos hpos]; exact hy
  · rw [ite_eq_right (mt (hs h0).1 h)]
    have hn := lt_of_le_of_ne (not_lt.1 h) h0
    rw [abs_of_neg hn, Real.arcsin_neg] at hy hpos
    rw [abs_of_neg (by linarith only [hpos] : κ * arcsin (F32.val x) < 0),
      show -val (asinA m C (mag (extM m x))) - κ * arcsin (F32.val x) =
        -(val (asinA m C (mag (extM m x))) - κ * -arcsin (F32.val x)) by ring, abs_neg]
    refine hy.trans (le_of_eq ?_); ring

/-- **The arccosine**: within `2^-49`. -/
theorem acosA_acc : Fin64 (acosA m C x) ∧
    |val (acosA m C x) - κ * arccos (F32.val x)| ≤ 1 / 2 ^ 49 * |κ * arccos (F32.val x)| := by
  obtain ⟨⟨fz, vz⟩, ⟨fa, va, hg⟩, hs⟩ := input m hx
  have ha0 := abs_nonneg (F32.val x)
  have k0 := hC.lo
  have k1 := hC.hi
  have kn : 0 ≤ κ := by linarith only [k0]
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_le_four
  have L := big1023
  obtain ⟨hb, fG, bG, hsm, hbg⟩ := parts m hC fa (by rw [va]; exact ha0) (by rw [va]; exact h1) (by rw [va]; exact hg)
  rw [va] at hb hsm hbg
  have hF0 := Real.arccos_nonneg (F32.val x)
  rw [abs_of_nonneg (mul_nonneg kn hF0)]
  have bF : κ * arccos (F32.val x) ≤ 4 := by
    have := mul_le_mul k1 ((Real.arccos_le_pi (F32.val x)).trans p2) hF0 (by norm_num); linarith only [this]
  unfold acosA
  -- the last operation, for what it multiplies and adds
  have fin : ∀ {t h : Binary64} {D : ℝ}, Fin64 t → Fin64 h →
      |val t * val (gF m C (sF m (mag (extM m x)))) + val h - κ * arccos (F32.val x)| ≤ κ * D →
      D ≤ arccos (F32.val x) * (699 / 100 / 2 ^ 52) → 1 / 2 ^ 150 ≤ arccos (F32.val x) →
      Fin64 (fma64M m t (gF m C (sF m (mag (extM m x)))) h) ∧
        |val (fma64M m t (gF m C (sF m (mag (extM m x)))) h) - κ * arccos (F32.val x)| ≤
          1 / 2 ^ 49 * (κ * arccos (F32.val x)) := by
    intro t h D ft fh hY hD hF
    have hY2 := absle hY
    rw [abs_of_nonneg (mul_nonneg kn hF0)] at hY2
    have hD' := mul_le_mul_of_nonneg_left hD kn
    obtain ⟨fy, vy⟩ := fmaM_val m ft fG fh (by linarith only [hY2, hD', bF, L])
    refine ⟨fy, last_real k0 hF0 hD hY hF ?_⟩
    have := wk (roundAtM_err m (val t * val (gF m C (sF m (mag (extM m x)))) + val h))
    rw [← vy] at this; exact this
  by_cases hc : 1 / 2 < |F32.val x|
  · obtain ⟨R, g, A, ⟨g0, g1⟩, hG, hRA, fr, hr, R0, R1, A1, A2, e⟩ := hbg hc
    rw [hb.2 hc]
    simp only [ite_true]
    obtain ⟨fr', vr'⟩ := mag_spec fr
    have rp : 1 / 2 ^ 13 ≤ val (rF m (mag (extM m x))) := by
      have := (abs_le.1 hr).1; norm_num at this R0 ⊢; linarith only [this, R0]
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) rp)] at vr'
    obtain ⟨ft, vt⟩ := Row.withSign_val fr' (by
      rw [vr']; exact mM.trans ((by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 13).trans rp)) (Row.word64 (extM m x))
    have t := tg_real (c := 1001 / 1000 / 2 ^ 52) k0 (by linarith only [R0]) g0 g1 hr hG hRA
    obtain ⟨-, -, -, -, f0, v0⟩ := consts
    have hlt : (extM m x < f64w 0) ↔ F32.val x < 0 := by rw [lt_iff fz f0, vz, v0]
    by_cases h : 0 < F32.val x
    · rw [ite_eq_right (fun h' => absurd (hlt.1 h') (not_lt.2 h.le))]
      rw [ite_eq_left ((hs h0).2 h), vr'] at vt
      rw [abs_of_pos h] at e
      have eF : arccos (F32.val x) = A := by rw [Real.arccos_eq_pi_div_two_sub_arcsin, e]; ring
      refine fin (D := R * (273 / 100 / 2 ^ 52)) ft f0 ?_ (by rw [eF]; linarith only [A1, R0])
        (by rw [eF]; exact le_trans (by norm_num) (R0.trans A1))
      rw [vt, v0, add_zero, eF]
      refine t.trans (mul_le_mul_of_nonneg_left ?_ kn)
      linarith only [R0]
    · have hn := lt_of_le_of_ne (not_lt.1 h) h0
      rw [ite_eq_left (hlt.2 hn)]
      rw [ite_eq_right (mt (hs h0).1 h), vr'] at vt
      rw [abs_of_neg hn, Real.arcsin_neg] at e
      have eF : arccos (F32.val x) = π - A := by
        rw [Real.arccos_eq_pi_div_two_sub_arcsin]; linarith only [e]
      obtain ⟨fH, hH⟩ := hC.H2
      refine fin (D := 348 / 100 / 2 ^ 52) ft fH ?_ (by rw [eF]; linarith only [A2, R1, p1])
        (by rw [eF]; norm_num; linarith only [A2, R1, p1])
      rw [vt, eF, show ∀ r G H : ℝ, -r * G + H - κ * (π - A) = -(r * G - κ * A) + (H - κ * π) from
        fun _ _ _ => by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      have := mul_le_mul_of_nonneg_left R1 kn
      linarith only [t, hH, this, k0]
  · obtain ⟨g, ⟨⟨g0, g1⟩, -⟩, hG, hRA⟩ := hsm (not_lt.1 hc)
    rw [Bool.eq_false_iff.2 (mt hb.1 hc)]
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨fH, hH⟩ := hC.H
    have t := tg_real (T := |F32.val x|) (c := 0) k0 ha0 g0 g1 (by rw [sub_self, abs_zero, zero_mul]) hG hRA
    obtain ⟨-, A2⟩ := asq_arcsin_bounds ha0 (not_lt.1 hc)
    have hAa : |arcsin (F32.val x)| ≤ 21 / 40 := by rw [abs_arcsin]; linarith only [A2, hc]
    have eF : arccos (F32.val x) = π / 2 - arcsin (F32.val x) := Real.arccos_eq_pi_div_two_sub_arcsin _
    have hF : 1 ≤ arccos (F32.val x) := by rw [eF]; linarith only [(abs_le.1 hAa).2, p1]
    refine fin (D := 158 / 100 / 2 ^ 52) (neg_fin fz) fH ?_ (by linarith only [hF]) (le_trans (by norm_num) hF)
    have t' : |F32.val x * val (gF m C (sF m (mag (extM m x)))) - κ * arcsin (F32.val x)| ≤
        κ * (83 / 100 / 2 ^ 52) := by
      have q : |F32.val x * val (gF m C (sF m (mag (extM m x)))) - κ * arcsin (F32.val x)| =
          abs (|F32.val x| * val (gF m C (sF m (mag (extM m x)))) - κ * arcsin |F32.val x|) := by
        rcases le_or_gt 0 (F32.val x) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, Real.arcsin_neg, show ∀ v G A : ℝ, -v * G - κ * -A = -(v * G - κ * A) from
            fun _ _ _ => by ring, abs_neg]
      rw [q]
      refine t.trans (mul_le_mul_of_nonneg_left ?_ kn)
      linarith only [hc]
    rw [val_neg fz, vz, eF, show ∀ v G H A : ℝ, -v * G + H - κ * (π / 2 - A) = -(v * G - κ * A) + (H - κ * (π / 2)) from
      fun _ _ _ _ => by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith only [t', hH]

end

/-- The arccosine up to `1/2`: one rounding of `H - x·G`, `G` near `κ`. -/
theorem acosA_small (m : Mode) {C : Coef} {κ : ℝ} (hC : C.OK κ) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : |F32.val x| ≤ 1 / 2) : Fin64 (acosA m C x) ∧ ∃ G : ℝ,
      val (acosA m C x) = Formats.BinaryInterchange.Model.roundAt fmt (val (f64w C.H) - F32.val x * G) m ∧
        |G - κ| ≤ κ * (1 / 10 * |F32.val x| + 1 / 2 ^ 50) := by
  obtain ⟨⟨fz, vz⟩, ⟨fa, va, hg⟩, -⟩ := input m hx
  have ha0 := abs_nonneg (F32.val x)
  have k0 := hC.lo
  have k1 := hC.hi
  have kn : 0 ≤ κ := by linarith only [k0]
  have L := big1023
  obtain ⟨hb, fG, bG, hsm, -⟩ := parts m hC fa (by rw [va]; exact ha0) (by rw [va]; linarith only [h1])
    (by rw [va]; exact hg)
  rw [va] at hb hsm
  obtain ⟨g, ⟨-, g3⟩, hG, -⟩ := hsm h1
  obtain ⟨fH, hH⟩ := hC.H
  have bH : |val (f64w C.H)| ≤ 3 := by
    have := absle hH
    rw [abs_of_nonneg (mul_nonneg kn (by positivity))] at this
    have q := mul_le_mul k1 (show π / 2 ≤ 2 by linarith only [Real.pi_le_four]) (by positivity) (by norm_num)
    linarith only [this, q, k1]
  unfold acosA
  rw [Bool.eq_false_iff.2 (mt hb.1 (not_lt.2 h1))]
  simp only [Bool.false_eq_true, ite_false]
  obtain ⟨fy, vy⟩ := fmaM_val m (neg_fin fz) fG fH (by
    rw [val_neg fz, vz]
    have p := pm' (show |-F32.val x| ≤ 1 / 2 by rw [abs_neg]; exact h1) bG
    have := abs_add_le (-F32.val x * val (gF m C (sF m (mag (extM m x))))) (val (f64w C.H))
    linarith only [p, this, bH, L])
  refine ⟨fy, val (gF m C (sF m (mag (extM m x)))), ?_, ?_⟩
  · refine vy.trans ?_
    rw [val_neg fz, vz]; congr 1; ring
  · have p := pm' (le_of_eq (abs_of_nonneg kn)) g3
    have := abs_sub_le (val (gF m C (sF m (mag (extM m x))))) (κ * g) κ
    rw [show κ * g - κ = κ * (g - 1) by ring] at this
    linarith only [this, hG, p, k0]

end Mathri.Atan.Lane
