/-
The paths of the binary32 Fresnel integrals in round-to-nearest, before the last rounding:

* `red_spec`, `trig_spec`: the exact reduction of `z` and `sin(πz/2)`, `cos(πz/2)` within `2^-38`;
* `comb_spec`: the auxiliary functions' path within `2^-34` of `1/2 - (F·c + G·s)`, `1/2 + (F·s - G·c)`;
* `mid_spec`: for `3/4 ≤ a < 2^24` within `2^-27` of the integral, which is above `1/8`;
* `small_spec`: for `a < 3/4` within `2^-40` of it, relatively.
-/
module

public import Mathri.Special.Fresnel.F32.Fn
public import Mathri.Special.Fresnel.F32.Data
public import Mathri.Pi.F32.Inst
import Mathri.Special.Fresnel.F32.Cert
import Mathri.Special.Fresnel.F32.Check
import Mathri.Pi.F32.P0.KerSpec
import Mathri.Erf.F32.Kernel
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.Bits
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Fresnel

open Mathri.F64 Mathri.Real Mathri.Sin Mathri.Pi FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (dq isFinW erfTab erfIdx erfIdx_toNat div_bracket val16)
open Mathri.Exp10m1 (hornerM)
open Mathri.Special.Erfi (pder pv_lip)
open Mathri.Special.Fresnel.F32.Data

set_option exponentiation.threshold 2000

/-- The program's data. -/
def words (c : Bool) : Words := ⟨wC, wF, wG, tFw, tGw, if c then qC else qS⟩

private theorem le_big {r : ℝ} (h : |r| ≤ 2 ^ 60) : |r| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem cst {w : ℕ} {q : ℚ} (h : decodes w q = true) : Fin64 (f64w w) ∧ val (f64w w) = q :=
  of_decodes h

/-! ## The reduction -/

/-- The nearest integer by the shifter, and its index. -/
private theorem shift {y : Binary64} (hy : Fin64 y) (hb : |val y| ≤ 2 ^ 50) :
    ∃ K : ℤ, Fin64 (sub64M .nearest (add64M .nearest y (f64w wS)) (f64w wS)) ∧
      val (sub64M .nearest (add64M .nearest y (f64w wS)) (f64w wS)) = K ∧ |val y - K| ≤ 1 / 2 ∧
      (pfIdx (add64M .nearest y (f64w wS))).toNat % 256 = (K % 256).toNat ∧ |K| ≤ 2 ^ 51 := by
  obtain ⟨sf, sv⟩ := cst (w := wS) (q := 6755399441055744) (by decide +kernel)
  push_cast at sv
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  obtain ⟨kf, kv⟩ := addM_spec (m := .nearest) hy sf (le_big (by
    rw [sv, abs_le]; constructor <;> linarith only [b1, b2]))
  rw [sv] at kv
  set k := ExecFloat.Binary.add y (f64w wS) .nearest with hk
  set z := val y + 6755399441055744 with hz
  have hkn : |val k - z| ≤ 1 / 2 := by
    rw [kv]
    have h1 := abs_sub_round z
    have h2 : |round z| < 2 ^ 53 := by
      have : |(round z : ℝ)| < 2 ^ 53 := by
        rw [abs_le] at h1; rw [abs_lt]
        constructor <;> linarith only [h1.1, h1.2, b1, b2, hz]
      exact_mod_cast this
    refine (round_nearest (onGrid_int (round z) h2) z).trans ?_
    rw [abs_sub_comm]; exact h1
  obtain ⟨k1, k2⟩ := abs_le.1 hkn
  have hr : 4503599627370496 ≤ val k ∧ val k < 9007199254740992 := by
    constructor <;> linarith only [k1, k2, b1, b2, hz]
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val k = N := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val kf) 52 (by
      rw [abs_of_pos (by linarith only [hr.1])]; norm_num; linarith only [hr.1])
    exact ⟨n, by rw [hn]; norm_num⟩
  have hN1 : 4503599627370496 ≤ N := by rw [hN] at hr; exact_mod_cast hr.1
  have hN2 : N < 9007199254740992 := by rw [hN] at hr; exact_mod_cast hr.2
  have hKr : ((N - 6755399441055744 : ℤ) : ℝ) = val k - 6755399441055744 := by rw [hN]; push_cast; ring
  have hKy : |val y - ((N - 6755399441055744 : ℤ) : ℝ)| ≤ 1 / 2 := by
    rw [hKr, abs_le]; constructor <;> linarith only [k1, k2, hz]
  have hKb : |N - 6755399441055744| ≤ 2 ^ 51 := by rw [abs_le]; constructor <;> omega
  obtain ⟨df, dv⟩ := subM_exact (m := .nearest) kf sf (le_big (by
      rw [sv, ← hKr, abs_le]; rw [abs_le] at hKy
      constructor <;> linarith only [hKy.1, hKy.2, b1, b2])) (by
    rw [sv, ← hKr]; exact onGrid_int _ (lt_of_le_of_lt hKb (by norm_num)))
  refine ⟨N - 6755399441055744, df, by rw [hKr, ← sv]; exact dv, hKy, ?_, hKb⟩
  have hw := toNatBits_int k kf N hN hN1 hN2
  unfold pfIdx
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change ExecFloat.Binary.toNatBits k % 2 ^ 64 % 2 ^ 32 % 256 = _
  omega

/-- **The reduction is exact**, for `z` a multiple of `2^-48` below `2^48`. -/
private theorem red_spec {z : Binary64} (hz : Fin64 z) {n : ℤ} (hn : val z = n * 2 ^ (-48 : ℤ))
    (h0 : 1 / 2 ≤ val z) (h1 : val z < 2 ^ 48) :
    ∃ K : ℤ, Fin64 (redM .nearest z).1 ∧ val (redM .nearest z).1 = 64 * val z - K ∧
      |64 * val z - K| ≤ 1 / 2 ∧ (pfIdx (redM .nearest z).2).toNat % 256 = (K % 256).toNat := by
  obtain ⟨qf, qv⟩ := cst (w := wQ) (q := 1 / 4) (by decide +kernel)
  obtain ⟨ff, fv⟩ := cst (w := w4) (q := 4) (by decide +kernel)
  obtain ⟨sf, sv⟩ := cst (w := w64) (q := 64) (by decide +kernel)
  push_cast at qv fv sv
  have e48 : (2 : ℝ) ^ (-48 : ℤ) = 1 / 2 ^ 48 := by norm_num
  unfold redM
  dsimp only
  -- z/4
  obtain ⟨m0, e0, he0, hm0, -⟩ := onGrid_val hz
  have g1 : OnGrid (val z * (1 / 4)) := by
    by_cases h : e0 - 2 ≥ -1074
    · refine ⟨m0, e0 - 2, ?_, hm0, h⟩
      rw [he0, zpow_sub₀ (by norm_num)]; norm_num; ring
    · exfalso
      have a : (2 : ℝ) ^ e0 ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have b : |(m0 : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hm0.le
      have c : val z ≤ 2 ^ 53 * 2 ^ (-1000 : ℤ) := by
        rw [he0]
        exact mul_le_mul ((le_abs_self _).trans b) a (by positivity) (by positivity)
      have d : (2 : ℝ) ^ 53 * 2 ^ (-1000 : ℤ) < 1 / 2 := by norm_num
      exact absurd (c.trans_lt d) (not_lt.2 h0)
  obtain ⟨af, av⟩ := mulM_exact (m := .nearest) hz qf (le_big (by
    rw [qv, abs_of_pos (by linarith only [h0])]; linarith only [h1])) (by rw [qv]; exact g1)
  rw [qv] at av
  obtain ⟨K1, k1f, k1v, k1e, -, -⟩ := shift af (by
    rw [av, abs_of_pos (by linarith only [h0])]; linarith only [h1])
  rw [av] at k1e
  obtain ⟨e1, e2⟩ := abs_le.1 k1e
  have hK1 : |K1 * 4| < 2 ^ 53 := by
    have : |((K1 * 4 : ℤ) : ℝ)| < 2 ^ 53 := by
      push_cast; rw [abs_lt]; constructor <;> linarith only [e1, e2, h0, h1]
    exact_mod_cast this
  obtain ⟨bf, bv⟩ := mulM_exact (m := .nearest) k1f ff (le_big (by
    rw [k1v, fv, abs_le]; constructor <;> linarith only [e1, e2, h0, h1])) (by
      rw [k1v, fv]; have := onGrid_int (K1 * 4) hK1; push_cast at this; exact this)
  rw [k1v, fv] at bv
  have grid : ∀ (M : ℤ) (e : ℤ), -1074 ≤ e → |(M : ℝ)| < 2 ^ 53 → OnGrid ((M : ℝ) * 2 ^ e) :=
    fun M e he hM => onGrid_of_int M e (by exact_mod_cast hM) he
  have h4 : |val z - K1 * 4| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [e1, e2]
  have r1 : val z - K1 * 4 = ((n - K1 * 4 * 2 ^ 48 : ℤ) : ℝ) * 2 ^ (-48 : ℤ) := by
    rw [hn, e48]; push_cast; ring
  have r1' : ((n - K1 * 4 * 2 ^ 48 : ℤ) : ℝ) = (val z - K1 * 4) * 2 ^ 48 := by
    rw [hn, e48]; push_cast; ring
  obtain ⟨cf, cv⟩ := subM_exact (m := .nearest) hz bf (le_big (by
    rw [bv]; exact h4.trans (by norm_num))) (by
      rw [bv, r1]; refine grid _ _ (by norm_num) ?_
      rw [r1', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 48)]
      linarith only [h4])
  rw [bv] at cv
  obtain ⟨u1, u2⟩ := abs_le.1 h4
  have r2 : (val z - K1 * 4) * 64 = ((n - K1 * 4 * 2 ^ 48 : ℤ) : ℝ) * 2 ^ (-42 : ℤ) := by
    rw [r1', show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num]; ring
  obtain ⟨yf, yv⟩ := mulM_exact (m := .nearest) cf sf (le_big (by
    rw [cv, sv, abs_le]; constructor <;> linarith only [u1, u2])) (by
      rw [cv, sv, r2]; refine grid _ _ (by norm_num) ?_
      rw [r1', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 48)]
      linarith only [h4])
  rw [cv, sv] at yv
  obtain ⟨K2, k2f, k2v, k2e, k2i, -⟩ := shift yf (by
    rw [yv, abs_le]; constructor <;> linarith only [u1, u2])
  rw [yv] at k2e
  have r3 : (val z - K1 * 4) * 64 - K2 =
      ((n - K1 * 4 * 2 ^ 48 - K2 * 2 ^ 42 : ℤ) : ℝ) * 2 ^ (-42 : ℤ) := by
    rw [r2, show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num]; push_cast; ring
  have r3' : ((n - K1 * 4 * 2 ^ 48 - K2 * 2 ^ 42 : ℤ) : ℝ) = ((val z - K1 * 4) * 64 - K2) * 2 ^ 42 := by
    rw [r3, show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num]; ring
  obtain ⟨tf, tv⟩ := subM_exact (m := .nearest) yf k2f (le_big (by
    rw [yv, k2v]; exact k2e.trans (by norm_num))) (by
      rw [yv, k2v, r3]; refine grid _ _ (by norm_num) ?_
      rw [r3', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 42)]
      linarith only [k2e])
  rw [yv, k2v] at tv
  have e : 64 * val z - ((K2 + 256 * K1 : ℤ) : ℝ) = (val z - K1 * 4) * 64 - K2 := by push_cast; ring
  refine ⟨K2 + 256 * K1, tf, by rw [e]; exact tv, by rw [e]; exact k2e, ?_⟩
  refine k2i.trans ?_
  congr 1; omega

/-- **`sin(πz/2)` and `cos(πz/2)`** within `2^-38`. -/
private theorem trig_spec {z : Binary64} (hz : Fin64 z) {n : ℤ} (hn : val z = n * 2 ^ (-48 : ℤ))
    (h0 : 1 / 2 ≤ val z) (h1 : val z < 2 ^ 48) :
    (Fin64 (pfKerM .nearest Mathri.Sin.F32.CR.Gen.W (redM .nearest z).1 (pfIdx (redM .nearest z).2)) ∧
      |val (pfKerM .nearest Mathri.Sin.F32.CR.Gen.W (redM .nearest z).1 (pfIdx (redM .nearest z).2)) -
        Real.sin (Real.pi / 2 * val z)| ≤ 1 / 2 ^ 38) ∧
    (Fin64 (pfKerM .nearest Mathri.Sin.F32.CR.Gen.W (redM .nearest z).1
        (pfIdx (redM .nearest z).2 + 64#32)) ∧
      |val (pfKerM .nearest Mathri.Sin.F32.CR.Gen.W (redM .nearest z).1
        (pfIdx (redM .nearest z).2 + 64#32)) - Real.cos (Real.pi / 2 * val z)| ≤ 1 / 2 ^ 38) := by
  obtain ⟨K, tf, tv, te, ti⟩ := red_spec hz hn h0 h1
  have hb : ∀ s : ℝ, |s| ≤ 1 → 1 / 2 ^ 39 * |s| + 1 / 2 ^ 189 ≤ 1 / 2 ^ 38 := fun s hs => by
    have : (1 : ℝ) / 2 ^ 189 ≤ 1 / 2 ^ 39 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [this, hs]
  constructor
  · obtain ⟨f, e⟩ := pfKerGM_spec (pfKerOK_plain .nearest) Mathri.Pi.F32.Inst.inst (A := val z / 2) ti tf
      (by rw [tv]; ring) (by rw [show 128 * (val z / 2) = 64 * val z by ring]; exact te)
    refine ⟨f, ?_⟩
    rw [show Real.pi / 2 * val z = Real.pi * (val z / 2) by ring]
    exact e.trans (hb _ (Real.abs_sin_le_one _))
  · have ti' : (pfIdx (redM .nearest z).2 + 64#32).toNat % 256 = ((K + 64) % 256).toNat := by
      rw [BitVec.toNat_add, show (64#32).toNat = 64 from rfl]; omega
    obtain ⟨f, e⟩ := pfKerGM_spec (pfKerOK_plain .nearest) Mathri.Pi.F32.Inst.inst (K := K + 64)
      (A := val z / 2 + 1 / 2) ti' tf (by rw [tv]; push_cast; ring) (by
        push_cast
        rw [show 128 * (val z / 2 + 1 / 2) - (K + 64) = 64 * val z - K by ring]; exact te)
    refine ⟨f, ?_⟩
    rw [show Real.pi * (val z / 2 + 1 / 2) = Real.pi / 2 * val z + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two] at e
    exact e.trans (hb _ (Real.abs_cos_le_one _))

/-! ## The combination -/

private theorem mul_near {a b : Binary64} {A B : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (h1 : |val a - A| ≤ 1 / 2 ^ 38) (h2 : |val b - B| ≤ 1 / 2 ^ 38) (hA : |A| ≤ 1) (hB : |B| ≤ 1) :
    Fin64 (mul64M .nearest a b) ∧ |val (mul64M .nearest a b) - A * B| ≤ 1 / 2 ^ 36 := by
  have ha : |val a| ≤ 1 + 1 / 2 ^ 38 := by
    have := abs_sub_abs_le_abs_sub (val a) A; linarith only [this, h1, hA]
  have hb : |val b| ≤ 1 + 1 / 2 ^ 38 := by
    have := abs_sub_abs_le_abs_sub (val b) B; linarith only [this, h2, hB]
  have hab : |val a * val b| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨yf, ye⟩ := mulM_err (m := .nearest) fa fb (le_big (hab.trans (by norm_num)))
  refine ⟨yf, ?_⟩
  have t1 : |(val a - A) * val b| ≤ 1 / 2 ^ 38 * (1 + 1 / 2 ^ 38) := by
    rw [abs_mul]; exact mul_le_mul h1 hb (abs_nonneg _) (by positivity)
  have t2 : |A * (val b - B)| ≤ 1 * (1 / 2 ^ 38) := by
    rw [abs_mul]; exact mul_le_mul hA h2 (abs_nonneg _) (by norm_num)
  have t3 := abs_add_le ((val a - A) * val b) (A * (val b - B))
  rw [show (val a - A) * val b + A * (val b - B) = val a * val b - A * B by ring] at t3
  have t4 := abs_sub_le (val (ExecFloat.Binary.mul a b .nearest)) (val a * val b) (A * B)
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 70 := by norm_num [η]
  rw [hu] at ye
  linarith only [t1, t2, t3, t4, ye, hη, hab]

/-- The two integrals from the auxiliary functions. -/
noncomputable def comb (c : Bool) (F G θ : ℝ) : ℝ :=
  if c then 1 / 2 + (F * Real.sin θ - G * Real.cos θ) else 1 / 2 - (F * Real.cos θ + G * Real.sin θ)

private theorem comb_spec (c : Bool) {F G sn cs : Binary64} {F0 G0 θ : ℝ} (fF : Fin64 F) (fG : Fin64 G)
    (fs : Fin64 sn) (fc : Fin64 cs) (h1 : |val F - F0| ≤ 1 / 2 ^ 38) (h2 : |val G - G0| ≤ 1 / 2 ^ 38)
    (h3 : |val sn - Real.sin θ| ≤ 1 / 2 ^ 38) (h4 : |val cs - Real.cos θ| ≤ 1 / 2 ^ 38)
    (hF : |F0| ≤ 1) (hG : |G0| ≤ 1) :
    Fin64 (combM .nearest c F G sn cs) ∧
      |val (combM .nearest c F G sn cs) - comb c F0 G0 θ| ≤ 1 / 2 ^ 34 := by
  obtain ⟨onf, ov⟩ := cst (w := wH) (q := 1 / 2) (by decide +kernel)
  push_cast at ov
  have hs := Real.abs_sin_le_one θ
  have hc := Real.abs_cos_le_one θ
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 70 := by norm_num [η]
  have pb : ∀ {A B : ℝ}, |A| ≤ 1 → |B| ≤ 1 → |A * B| ≤ 1 := fun a b => by
    rw [abs_mul]; exact (mul_le_mul a b (abs_nonneg _) (by norm_num)).trans (by norm_num)
  cases c
  · obtain ⟨f1, e1⟩ := mul_near fF fc h1 h4 hF hc
    obtain ⟨f2, e2⟩ := mul_near fG fs h2 h3 hG hs
    obtain ⟨a1, a2⟩ := abs_le.1 (pb hF hc)
    obtain ⟨b1, b2⟩ := abs_le.1 (pb hG hs)
    obtain ⟨c1, c2⟩ := abs_le.1 e1
    obtain ⟨d1, d2⟩ := abs_le.1 e2
    have hB : |val (mul64M .nearest F cs) + val (mul64M .nearest G sn)| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, c1, c2, d1, d2]
    obtain ⟨f3, e3⟩ := addM_err (m := .nearest) f1 f2 (le_big (hB.trans (by norm_num)))
    rw [hu] at e3
    obtain ⟨g1, g2⟩ := abs_le.1 e3
    obtain ⟨i1, i2⟩ := abs_le.1 hB
    have hB' : |val (f64w wH) - val (add64M .nearest (mul64M .nearest F cs) (mul64M .nearest G sn))| ≤ 5 := by
      rw [ov, abs_le]; constructor <;> linarith only [g1, g2, i1, i2, hB, hη]
    obtain ⟨f4, e4⟩ := subM_err (m := .nearest) onf f3 (le_big (hB'.trans (by norm_num)))
    rw [hu] at e4
    refine ⟨f4, ?_⟩
    obtain ⟨j1, j2⟩ := abs_le.1 e4
    simp only [comb, combM, Bool.false_eq_true, ite_false]
    rw [ov] at j1 j2 hB'
    rw [abs_le]
    constructor <;> linarith only [c1, c2, d1, d2, g1, g2, hB, hη, j1, j2, hB']
  · obtain ⟨f1, e1⟩ := mul_near fF fs h1 h3 hF hs
    obtain ⟨f2, e2⟩ := mul_near fG fc h2 h4 hG hc
    obtain ⟨a1, a2⟩ := abs_le.1 (pb hF hs)
    obtain ⟨b1, b2⟩ := abs_le.1 (pb hG hc)
    obtain ⟨c1, c2⟩ := abs_le.1 e1
    obtain ⟨d1, d2⟩ := abs_le.1 e2
    have hB : |val (mul64M .nearest F sn) - val (mul64M .nearest G cs)| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, c1, c2, d1, d2]
    obtain ⟨f3, e3⟩ := subM_err (m := .nearest) f1 f2 (le_big (hB.trans (by norm_num)))
    rw [hu] at e3
    obtain ⟨g1, g2⟩ := abs_le.1 e3
    obtain ⟨i1, i2⟩ := abs_le.1 hB
    have hB' : |val (f64w wH) + val (sub64M .nearest (mul64M .nearest F sn) (mul64M .nearest G cs))| ≤ 5 := by
      rw [ov, abs_le]; constructor <;> linarith only [g1, g2, i1, i2, hB, hη]
    obtain ⟨f4, e4⟩ := addM_err (m := .nearest) onf f3 (le_big (hB'.trans (by norm_num)))
    rw [hu] at e4
    refine ⟨f4, ?_⟩
    obtain ⟨j1, j2⟩ := abs_le.1 e4
    simp only [comb, combM, ite_true]
    rw [ov] at j1 j2 hB'
    rw [abs_le]
    constructor <;> linarith only [c1, c2, d1, d2, g1, g2, hB, hη, j1, j2, hB']

/-- `Near` as an approximation of the integral, and its distance from `1/2`. -/
theorem Near.fresnel {F G : ℝ → ℝ} {E x : ℝ} (h : Near F G E x) (c : Bool) :
    |comb c (F x) (G x) (Real.pi / 2 * x ^ 2) - fresnel c x| ≤ E := by
  cases c
  · have := h.1
    unfold US at this
    rw [abs_sub_comm]
    simp only [comb, Mathri.Special.Fresnel.fresnel, Bool.false_eq_true, ite_false]
    refine (le_of_eq (congrArg abs ?_)).trans this; ring
  · have := h.2
    unfold UC at this
    rw [abs_sub_comm]
    simp only [comb, Mathri.Special.Fresnel.fresnel, ite_true]
    refine (le_of_eq (congrArg abs ?_)).trans this; ring

/-- The asymptotic series are at most `1/x·(1/3 + 1/100)` and `1/x·1/300`, so below `1/x`. -/
theorem tail_abs {x : ℝ} (hx : 8 ≤ x) : |tF x| ≤ 9 / 25 * (1 / x) ∧ |tG x| ≤ 1 / 100 * (1 / x) := by
  have hx0 : 0 < x := by linarith only [hx]
  set t := 1 / x with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hx
  set p := 1 / Real.pi with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) Real.pi_gt_three.le
  have eF : tF x = p * t - 3 * (p ^ 3 * t ^ 4) * t + 105 * (p ^ 5 * t ^ 8) * t := by
    unfold tF; rw [ht, hp]; have := Real.pi_pos.ne'; field_simp
  have eG : tG x = p ^ 2 * t ^ 2 * t - 15 * (p ^ 4 * t ^ 6) * t := by
    unfold tG; rw [ht, hp]; have := Real.pi_pos.ne'; field_simp
  have b : ∀ i j : ℕ, 0 ≤ p ^ i * t ^ j ∧ p ^ i * t ^ j ≤ (1 / 3) ^ i * (1 / 8) ^ j := fun i j =>
    ⟨by positivity, mul_le_mul (pow_le_pow_left₀ hp0.le hp1 i) (pow_le_pow_left₀ ht0.le ht1 j)
      (by positivity) (by positivity)⟩
  have mt : ∀ {y B : ℝ}, 0 ≤ y → y ≤ B → 0 ≤ y * t ∧ y * t ≤ B * t := fun h1 h2 =>
    ⟨mul_nonneg h1 ht0.le, mul_le_mul_of_nonneg_right h2 ht0.le⟩
  have a1 := mt hp0.le hp1
  have a2 := mt (b 3 4).1 (b 3 4).2
  have a3 := mt (b 5 8).1 (b 5 8).2
  have a4 := mt (b 2 2).1 (b 2 2).2
  have a5 := mt (b 4 6).1 (b 4 6).2
  norm_num at a2 a3 a4 a5
  rw [eF, eG]
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, ht0]

/-- By Cauchy and Schwarz. -/
theorem comb_half (c : Bool) {F G θ r : ℝ} (hr : 0 ≤ r) (h : F ^ 2 + G ^ 2 ≤ r ^ 2) :
    |comb c F G θ - 1 / 2| ≤ r := by
  have hsc := Real.sin_sq_add_cos_sq θ
  refine abs_le_of_sq_le_sq ?_ hr
  cases c
  · simp only [comb, Bool.false_eq_true, ite_false]
    have e : (1 / 2 - (F * Real.cos θ + G * Real.sin θ) - 1 / 2) ^ 2 +
        (F * Real.sin θ - G * Real.cos θ) ^ 2 = (F ^ 2 + G ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
      ring
    rw [hsc, mul_one] at e
    linarith only [e, h, sq_nonneg (F * Real.sin θ - G * Real.cos θ)]
  · simp only [comb, ite_true]
    have e : (1 / 2 + (F * Real.sin θ - G * Real.cos θ) - 1 / 2) ^ 2 +
        (F * Real.cos θ + G * Real.sin θ) ^ 2 = (F ^ 2 + G ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
      ring
    rw [hsc, mul_one] at e
    linarith only [e, h, sq_nonneg (F * Real.cos θ + G * Real.sin θ)]

/-! ## The paths -/

/-- `|S(x)|, |C(x)| ≤ x`. -/
theorem abs_le_self (c : Bool) {x : ℝ} (hx : 0 ≤ x) : |fresnel c x| ≤ x := by
  have h : ∃ d : ℝ → ℝ, (∀ t, HasDerivAt (fresnel c) (d t) t) ∧ ∀ t, |d t| ≤ 1 := by
    cases c
    · exact ⟨_, hasDerivAt_S, fun t => Real.abs_sin_le_one _⟩
    · exact ⟨_, hasDerivAt_C, fun t => Real.abs_cos_le_one _⟩
  obtain ⟨d, h1, h2⟩ := h
  have := (convex_Icc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun t _ => (h1 t).hasDerivWithinAt) (fun t _ => by rw [Real.norm_eq_abs]; exact h2 t)
    (Set.left_mem_Icc.2 hx) (Set.right_mem_Icc.2 hx)
  rwa [fresnel_zero, sub_zero, sub_zero, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hx] at this

/-- Everything the last rounding needs from `3/4` on. -/
private theorem finish (c : Bool) {F G : Binary64} {f g : ℝ → ℝ} {a E r : ℝ} {z : Binary64}
    (hz : Fin64 z) (hza : val z = a ^ 2) {n : ℤ} (hn : val z = n * 2 ^ (-48 : ℤ))
    (h0 : 1 / 2 ≤ val z) (h1 : val z < 2 ^ 48) (hN : Near f g E a) (hE : E ≤ 1 / 2 ^ 28 + 1 / 2 ^ 29)
    (fF : Fin64 F) (fG : Fin64 G) (eF : |val F - f a| ≤ 1 / 2 ^ 38) (eG : |val G - g a| ≤ 1 / 2 ^ 38)
    (hr0 : 0 ≤ r) (hr : r ≤ 36 / 100) (hfg : f a ^ 2 + g a ^ 2 ≤ r ^ 2) :
    (Fin64 (combM .nearest c F G
        (pfKerM .nearest Mathri.Sin.F32.CR.Gen.W (redM .nearest z).1 (pfIdx (redM .nearest z).2))
        (pfKerM .nearest Mathri.Sin.F32.CR.Gen.W (redM .nearest z).1
          (pfIdx (redM .nearest z).2 + 64#32)))) ∧
      |val (combM .nearest c F G
        (pfKerM .nearest Mathri.Sin.F32.CR.Gen.W (redM .nearest z).1 (pfIdx (redM .nearest z).2))
        (pfKerM .nearest Mathri.Sin.F32.CR.Gen.W (redM .nearest z).1
          (pfIdx (redM .nearest z).2 + 64#32))) - fresnel c a| ≤ 1 / 2 ^ 27 ∧
      1 / 8 ≤ fresnel c a ∧ fresnel c a ≤ 2 := by
  obtain ⟨⟨sf, se⟩, ⟨cf, ce⟩⟩ := trig_spec hz hn h0 h1
  rw [hza] at se ce
  have b1 : |f a| ≤ 1 := abs_le_of_sq_le_sq (by
    have := pow_le_pow_left₀ hr0 hr 2
    rw [one_pow]; linarith only [this, hfg, sq_nonneg (g a)]) (by norm_num)
  have b2 : |g a| ≤ 1 := abs_le_of_sq_le_sq (by
    have := pow_le_pow_left₀ hr0 hr 2
    rw [one_pow]; linarith only [this, hfg, sq_nonneg (f a)]) (by norm_num)
  obtain ⟨yf, ye⟩ := comb_spec c fF fG sf cf eF eG se ce b1 b2
  have t := hN.fresnel c
  have h := comb_half c (θ := Real.pi / 2 * a ^ 2) hr0 hfg
  refine ⟨yf, ?_, ?_, by linarith only [(abs_le.1 t).1, (abs_le.1 h).2, hE, hr]⟩
  · have t1 := abs_sub_le (val (combM .nearest c F G
        (pfKerM .nearest Mathri.Sin.F32.CR.Gen.W (redM .nearest z).1 (pfIdx (redM .nearest z).2))
        (pfKerM .nearest Mathri.Sin.F32.CR.Gen.W (redM .nearest z).1
          (pfIdx (redM .nearest z).2 + 64#32)))) (comb c (f a) (g a) (Real.pi / 2 * a ^ 2)) (fresnel c a)
    linarith only [t1, t, ye, hE]
  · linarith only [(abs_le.1 t).2, (abs_le.1 h).1, hE, hr]

private theorem prog_at {q : ℕ} (h1 : 12 ≤ q) (h2 : q < 128) : progOK cells wC wF wG q = true := by
  have o := List.all_eq_true.1 F32.Cert.progAll q (List.mem_range.2 h2)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at o
  exact o.resolve_left (by omega)

/-- `|p| ≤ pabs`, squared and added. -/
private theorem sq_le {F G : List ℚ} {R : ℚ} {t : ℝ} (ht : |t| ≤ R) {q : ℚ}
    (h : pabs F R ^ 2 + pabs G R ^ 2 ≤ q ^ 2) : pv F t ^ 2 + pv G t ^ 2 ≤ (q : ℝ) ^ 2 := by
  have h' := (Rat.cast_le (K := ℝ)).2 h
  push_cast at h'
  have a := pow_le_pow_left₀ (abs_nonneg _) (abs_pv_le ht F) 2
  have b := pow_le_pow_left₀ (abs_nonneg _) (abs_pv_le ht G) 2
  rw [sq_abs] at a b
  linarith only [a, b, h']

set_option maxHeartbeats 1000000 in
/-- **From `3/4` to `2^24`**: within `2^-27` of the integral, which is above `1/8`. -/
theorem mid_spec (c : Bool) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : w34 ≤ ExecFloat.Binary.toNatBits x) (hhi : ExecFloat.Binary.toNatBits x < w24)
    (h1 : 3 / 4 ≤ F32.val x) (h2 : F32.val x < 2 ^ 24)
    (h8 : ExecFloat.Binary.toNatBits x < w8 → F32.val x < 8)
    (h8' : w8 ≤ ExecFloat.Binary.toNatBits x → 8 ≤ F32.val x) :
    Fin64 (valM .nearest Mathri.Sin.F32.CR.Gen.W (words c) c
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (valM .nearest Mathri.Sin.F32.CR.Gen.W (words c) c
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - fresnel c (F32.val x)| ≤ 1 / 2 ^ 27 ∧
      1 / 8 ≤ fresnel c (F32.val x) ∧ fresnel c (F32.val x) ≤ 2 := by
  have hw := F32.bits32_lt x
  have hA : (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat : Binary32) = x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, ExecFloat.Binary.ofNatBits_toNatBits]
  have hp : 0 < F32.val x := by linarith only [h1]
  obtain ⟨zf, zv⟩ := extM_spec .nearest hx
  have k1 : (BitVec.ofNat 32 w34).toNat = w34 := by decide
  have k2 : (BitVec.ofNat 32 w24).toNat = w24 := by decide
  have k3 : (BitVec.ofNat 32 w8).toNat = w8 := by decide
  unfold valM words
  dsimp only
  rw [hA, k1, k2, k3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, ite_eq_right (not_lt.2 hlo),
    ite_eq_left hhi]
  unfold w34 at hlo; unfold w24 at hhi; unfold w8 at h8 h8' ⊢
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-1) (by
    rw [abs_of_pos hp]; norm_num; linarith only [h1])
  have hn' : F32.val x = n * 2 ^ (-24 : ℤ) := by rw [hn]; norm_num
  have e48 : (2 : ℝ) ^ (-24 : ℤ) * 2 ^ (-24 : ℤ) = 2 ^ (-48 : ℤ) := by norm_num
  have hsq : F32.val x * F32.val x = ((n * n : ℤ) : ℝ) * 2 ^ (-48 : ℤ) := by
    rw [hn', ← e48]; push_cast; ring
  have hnb : |n| < 2 ^ 48 := by
    have : |(n : ℝ)| < 2 ^ 48 := by
      have e : (n : ℝ) = F32.val x * 2 ^ 24 := by
        rw [hn', show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; ring
      rw [e, abs_of_pos (by positivity)]; linarith only [h2]
    exact_mod_cast this
  have hz2 : F32.val x * F32.val x < 2 ^ 48 := by
    have := mul_lt_mul'' h2 h2 hp.le hp.le
    refine this.trans_le (by norm_num)
  have hz0 : 1 / 2 ≤ F32.val x * F32.val x := by
    have := mul_self_le_mul_self (by norm_num) h1; linarith only [this]
  obtain ⟨af, av⟩ := mulM_exact (m := .nearest) zf zf (le_big (by
    rw [zv, abs_of_pos (by linarith only [hz0])]; linarith only [hz2])) (by
      rw [zv]
      obtain ⟨mm, ee, he, hm, hee⟩ := F32.onGrid_val hx
      rw [he]
      have e : (mm : ℝ) * 2 ^ ee * (mm * 2 ^ ee) = ((mm * mm : ℤ) : ℝ) * 2 ^ (ee + ee) := by
        rw [zpow_add₀ (by norm_num)]; push_cast; ring
      rw [e]
      refine onGrid_of_int _ _ ?_ (by omega)
      rw [abs_mul]
      have h0 : 0 ≤ |mm| := abs_nonneg _
      have : |mm| * |mm| < 2 ^ 24 * 2 ^ 24 := by nlinarith only [hm, h0]
      omega)
  rw [zv] at av
  set a := F32.val x with had
  set w := ExecFloat.Binary.toNatBits x with hwd
  have fine := fun {F G : Binary64} {f g : ℝ → ℝ} {E r : ℝ} (hN : Near f g E a) hE fF fG eF eG hr0 hr hfg =>
    finish c (F := F) (G := G) (r := r) af (av.trans (sq a).symm) (av.trans hsq) (by rw [av]; exact hz0)
      (by rw [av]; exact hz2) hN hE fF fG eF eG hr0 hr hfg
  by_cases hs : w < 0x41000000
  · simp only [ite_eq_left hs]
    have ha8 := h8 hs
    have hw31 : w < 2 ^ 31 := by omega
    have h16 := val16 hx hw31 (by omega) (by omega)
    rw [← hwd, ← had] at h16
    obtain ⟨b1, b2⟩ := div_bracket (w % 2 ^ 23 + 2 ^ 23) (146 - w / 2 ^ 23)
    rw [← h16] at b1 b2
    have hix := erfIdx_toNat w hw31 (by omega) (by omega)
    set q := (w % 2 ^ 23 + 2 ^ 23) / 2 ^ (146 - w / 2 ^ 23) with hqd
    have hq12 : 12 ≤ q := by
      have : (11 : ℝ) < q := by linarith only [b2, h1]
      exact_mod_cast this
    have hq128 : q < 128 := by
      have : (q : ℝ) < 128 := by linarith only [b1, ha8]
      exact_mod_cast this
    have hidx : erfIdx (BitVec.ofNat 32 w) = BitVec.ofNat 32 (q - 7) := by
      apply BitVec.eq_of_toNat_eq
      rw [hix (by omega), BitVec.toNat_ofNat]
      clear * - hq128
      omega
    rw [hidx]
    have ho := prog_at hq12 hq128
    simp only [progOK, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩ := ho
    obtain ⟨cf, cv⟩ := of_decodes (Erf.decodes_dq o5)
    have hcq : ((ctr q : ℚ) : ℝ) = (2 * q + 1) / 32 := by unfold ctr; push_cast; ring
    have cv' : val (f64w (erfTab wC (BitVec.ofNat 32 (q - 7)))) = (2 * q + 1) / 32 := by
      unfold f64w; rw [cv, o6, hcq]
    have hh : |a - (2 * q + 1) / 32| ≤ 1 / 32 := by
      rw [abs_le]; constructor <;> linarith only [b1, b2]
    have hk : a - (2 * q + 1) / 32 = ((n - (2 * q + 1) * 2 ^ 19 : ℤ) : ℝ) * 2 ^ (-24 : ℤ) := by
      rw [hn']; push_cast; norm_num; ring
    have hkb : |n - (2 * (q : ℤ) + 1) * 2 ^ 19| < 2 ^ 53 := by
      rw [abs_lt]; rw [abs_lt] at hnb; constructor <;> omega
    obtain ⟨hf, hv⟩ := subM_exact (m := .nearest) zf cf
      (le_big (by rw [zv, cv']; exact hh.trans (by norm_num)))
      (by rw [zv, cv', hk]; exact onGrid_of_int _ _ hkb (by norm_num))
    rw [zv, cv', ← hcq] at hv
    rw [← hcq] at hh
    have hhR : |val (ExecFloat.Binary.sub (extM .nearest x)
        (f64w (erfTab wC (BitVec.ofNat 32 (q - 7)))) .nearest)| ≤ ((1 / 32 : ℚ) : ℝ) := by
      rw [hv]; push_cast; exact hh
    obtain ⟨Ff, Fe⟩ := horOK_spec o3 (by norm_num) (by norm_num) .nearest hf hhR
    obtain ⟨Gf, Ge⟩ := horOK_spec o4 (by norm_num) (by norm_num) .nearest hf hhR
    rw [o1, hv] at Fe; rw [o2, hv] at Ge
    have hN := near F32.Cert.chainAll q hq128 a (by linarith only [b1]) (by linarith only [b2])
    refine fine hN ?_ Ff Gf (Fe.trans (by norm_num)) (Ge.trans (by norm_num)) (r := 36 / 100)
      (by norm_num) le_rfl ?_
    · have : (q : ℝ) ≤ 127 := by exact_mod_cast (by omega : q ≤ 127)
      linarith only [this]
    · have := sq_le (t := a - ctr q) (by push_cast; exact hh) o7
      push_cast at this; exact this
  · simp only [ite_eq_right hs]
    have ha8 := h8' (not_lt.1 hs)
    obtain ⟨onf, ov⟩ := cst (w := wO) (q := 1) (by decide +kernel)
    push_cast at ov
    have hr1 : 1 / a ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) ha8
    have hr0 : 0 ≤ 1 / a := by positivity
    have hb : |val (f64w wO) / val (extM .nearest x)| ≤ 2 ^ (1023 : ℤ) := by
      rw [ov, zv, abs_of_nonneg hr0]; exact (le_big (r := 1) (by norm_num)).trans' (by
        rw [abs_one]; linarith only [hr1])
    obtain ⟨rf, rv⟩ := divM_spec .nearest onf zf (by rw [zv]; exact hp.ne') hb
    obtain ⟨-, re⟩ := divM_err (m := .nearest) onf zf (by rw [zv]; exact hp.ne') hb
    rw [ov, zv] at rv re
    have hu : u = 1 / 2 ^ 53 := by norm_num [u]
    have hη : 2 * η ≤ 1 / 2 ^ 70 := by norm_num [η]
    rw [hu, abs_of_nonneg hr0] at re
    have hg : OnGrid (1 / 8 : ℝ) := by
      have := onGrid_of_int 1 (-3) (by norm_num) (by norm_num); convert this using 1; norm_num
    have hm := Model.roundAt_mono fmt hr1 .nearest
    rw [roundAtM_of_onGrid .nearest hg, ← rv] at hm
    set ρ := ExecFloat.Binary.div (f64w wO) (extM .nearest x) .nearest with hρ
    have hρR : |val ρ| ≤ ((1 / 8 : ℚ) : ℝ) := by
      push_cast; rw [abs_le]
      exact ⟨by linarith only [(abs_le.1 re).1, hr0, hr1, hη], hm⟩
    have ht := F32.Cert.tail
    have hs1 := tailOK_spec ht ha8
    have hN := near_tail ht F32.Cert.chainAll ha8
    simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, -⟩, -⟩, p5⟩, p6⟩, -⟩, -⟩ := ht
    have hrR : |1 / a| ≤ ((1 / 8 : ℚ) : ℝ) := by push_cast; rw [abs_of_nonneg hr0]; exact hr1
    obtain ⟨Ff, Fe⟩ := horOK_spec p1 (by norm_num) (by norm_num) .nearest rf hρR
    obtain ⟨Gf, Ge⟩ := horOK_spec p2 (by norm_num) (by norm_num) .nearest rf hρR
    have lip : ∀ {P : List ℚ}, pabs (pder P) (1 / 8) ≤ 1 → |pv P (val ρ) - pv P (1 / a)| ≤ 1 / 2 ^ 50 := by
      intro P hP
      have a1 := pv_lip P hρR hrR
      have a2 := (Rat.cast_le (K := ℝ)).2 hP
      have a3 := mul_le_mul_of_nonneg_right a2 (abs_nonneg (val ρ - 1 / a))
      rw [Rat.cast_one, one_mul] at a3
      linarith only [a1, a3, re, hr1, hη]
    have eF : |val (hornerM .nearest ρ tFw) - tF a| ≤ 1 / 2 ^ 38 := by
      have t1 := abs_sub_le (val (hornerM .nearest ρ tFw)) (pv (tFw.map dq) (val ρ)) (tF a)
      have t2 := abs_sub_le (pv (tFw.map dq) (val ρ)) (pv (tFw.map dq) (1 / a)) (tF a)
      linarith only [t1, t2, Fe, lip p5, hs1.1]
    have eG : |val (hornerM .nearest ρ tGw) - tG a| ≤ 1 / 2 ^ 38 := by
      have t1 := abs_sub_le (val (hornerM .nearest ρ tGw)) (pv (tGw.map dq) (val ρ)) (tG a)
      have t2 := abs_sub_le (pv (tGw.map dq) (val ρ)) (pv (tGw.map dq) (1 / a)) (tG a)
      linarith only [t1, t2, Ge, lip p6, hs1.2]
    refine fine hN le_rfl Ff Gf eF eG (r := 36 / 100) (by norm_num) le_rfl ?_
    have hb := tail_abs ha8
    have c1 : tF a ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith only [(abs_le.1 hb.1).1, hr1])
      (by linarith only [(abs_le.1 hb.1).2, hr1])
    have c2 : tG a ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith only [(abs_le.1 hb.2).1, hr1])
      (by linarith only [(abs_le.1 hb.2).2, hr1])
    linarith only [c1, c2]

end Mathri.Special.Fresnel
