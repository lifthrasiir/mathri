/-
The binary32 `erfcx` for large `x`, in any rounding mode: on a binary32 `x ≥ 10.0625` (`za` its
binary64),

    v = 32/(za·za),  S = Q(v),  y = (C/za)·S,

with `C` the binary64 nearest `1/√π` and `Q` the first 13 terms of the asymptotic expansion
`√π·x·erfcx x ~ Σ_k (-1)^k (2k-1)!!/(2x²)^k` as a polynomial in `v = 32/x²`, whose coefficients are
exact in binary64. `asym_spec`: `y` is within `2^-49·erfcx x` of `erfcx x`:

* the expansion errs by less than its next term (`FloatLib.Numerics.sum_erfcxTerm_le`,
  `le_sum_erfcxTerm`), below `2^-56` for `v ≤ 0.317`;
* `za·za` is exact, and the rounding of `v` moves `Q` by at most `|v' - v|·pvL` (`abs_pv_sub_le`);
* the roundings of Horner's scheme are those of `Mathri.Exp10m1.hornerM_err`.
-/
module

public import Mathri.Erf.F32.Poly
public import Mathri.Real.Erf
public import FloatLib.Numerics.SpecialFunctions.Erfcx
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F32.Grid
import Mathri.F32.Directed

@[expose] public section

namespace Mathri.Special.Erfcx

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM hornerR hornerE)
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv)

/-- `1/√π` rounded to binary64. -/
def wISP : Nat := 0x3fe20dd750429b6d

/-- `32`. -/
def w32 : Nat := 0x4040000000000000

/-- The coefficients `(-1)^k (2k-1)!!/64^k`, exact. -/
def asymQ : List Nat :=
  [0x3ff0000000000000, 0xbf90000000000000, 0x3f48000000000000, 0xbf0e000000000000,
   0x3eda400000000000, 0xbead880000000000, 0x3e844d8000000000, 0xbe607ef800000000,
   0x3e3eee1100000000, 0xbe206e7908000000, 0x3e03832fb9800000, 0xbde99c2ea3780000,
   0x3dd26841857e4000]

/-- The model, on `za`. -/
def asymM (m : Mode) (za : Binary64) : Binary64 :=
  mul64M m (div64M m (f64w wISP) za) (hornerM m (div64M m (f64w w32) (mul64M m za za)) asymQ)

/-- The program, on `za` in `v# 0`. -/
def asymIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "" (.div64 (.f64 w32) (.mul64 (v# 0) (v# 0))) <|
  .mul64 (.div64 (.f64 wISP) (v# 1)) (hornerIR (v# 0) asymQ)

theorem asymIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (za : Binary64) (ρ : Env Γ) :
    (asymIR (Γ := Γ)).evalM m pool (.cons za ρ) = asymM m za := by
  simp only [asymIR, asymM, Exp.evalM, Env.get, hornerIR_evalM, f64w]

/-! ## The expansion -/

/-- The coefficient `k` of the expansion in `32/x²`. -/
def asymC (k : ℕ) : ℚ := ∏ j ∈ Finset.range k, (-((j : ℚ) + 1 / 2) / 32)

theorem erfcxTerm_eq_asymC {x : ℝ} (hx : x ≠ 0) (k : ℕ) :
    erfcxTerm x k = asymC k * (32 / x ^ 2) ^ k := by
  unfold erfcxTerm asymC
  push_cast
  induction k with
  | zero => simp
  | succ k ih =>
    have e : -((k : ℝ) + 1 / 2) / x ^ 2 = -((k : ℝ) + 1 / 2) / 32 * (32 / x ^ 2) := by
      field_simp
    rw [Finset.prod_range_succ, ih, Finset.prod_range_succ, pow_succ (32 / x ^ 2) k, e]
    ring

theorem asymQ_eq : asymQ.map dq = (List.range 13).map asymC := by decide +kernel

theorem asymQ_fin : asymQ.all isFinW = true := by decide +kernel

/-- **The expansion**: `|Q(v) - √π·x·erfcx x| ≤ 2^-56` for `32/x² ≤ 317/1000`. -/
theorem asym_series {x : ℝ} (hx : 0 < x) (hv : 32 / x ^ 2 ≤ 317 / 1000) :
    |pv (asymQ.map dq) (32 / x ^ 2) - √Real.pi * x * erfcx x| ≤ 1 / 2 ^ 56 := by
  have h1 := le_sum_erfcxTerm hx 6
  have h2 := sum_erfcxTerm_le hx 7
  rw [show 2 * 6 + 1 = 13 by norm_num] at h1
  rw [show 2 * 7 = 13 + 1 by norm_num, Finset.sum_range_succ] at h2
  have e : pv (asymQ.map dq) (32 / x ^ 2) = ∑ k ∈ Finset.range 13, erfcxTerm x k := by
    rw [asymQ_eq, pv_map_range]
    exact Finset.sum_congr rfl fun k _ => (erfcxTerm_eq_asymC hx.ne' k).symm
  have hv0 : 0 ≤ 32 / x ^ 2 := by positivity
  have ht : |erfcxTerm x 13| ≤ 1 / 2 ^ 56 := by
    rw [erfcxTerm_eq_asymC hx.ne', abs_mul, abs_of_nonneg (pow_nonneg hv0 13)]
    have hp := pow_le_pow_left₀ hv0 hv 13
    have hc : |asymC 13| * (317 / 1000) ^ 13 ≤ 1 / 2 ^ 56 := by decide +kernel
    have hc' := (Rat.cast_le (K := ℝ)).2 hc
    push_cast at hc'
    exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans hc'
  rw [e, abs_le]
  have := neg_abs_le (erfcxTerm x 13)
  constructor <;> linarith only [h1, h2, ht, this, abs_nonneg (erfcxTerm x 13)]

/-! ## A polynomial at two points -/

/-- A Lipschitz constant of a polynomial on `[-R, R]`. -/
def pvL (R : ℚ) : List ℚ → ℚ
  | [] => 0
  | _ :: cs => pabs cs R + R * pvL R cs

theorem abs_pv_sub_le {R : ℚ} {a b : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    ∀ cs : List ℚ, |pv cs a - pv cs b| ≤ |a - b| * pvL R cs
  | [] => by simp [pvL]
  | c :: cs => by
    have ih := abs_pv_sub_le ha hb cs
    have e : pv (c :: cs) a - pv (c :: cs) b = (a - b) * pv cs a + b * (pv cs a - pv cs b) := by
      simp only [pv_cons]; ring
    rw [e]
    have h1 : |(a - b) * pv cs a| ≤ |a - b| * pabs cs R := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_pv_le ha cs) (abs_nonneg _)
    have h2 : |b * (pv cs a - pv cs b)| ≤ R * (|a - b| * pvL R cs) := by
      rw [abs_mul]; exact mul_le_mul hb ih (abs_nonneg _) ((abs_nonneg _).trans hb)
    refine (abs_add_le _ _).trans ?_
    simp only [pvL]; push_cast
    linarith only [h1, h2]

/-! ## The kernel -/

/-- `C` against `1/√π`. -/
theorem isp_spec : Fin64 (f64w wISP) ∧ |val (f64w wISP) - 1 / √Real.pi| ≤ 1 / 2 ^ 55 := by
  have hf : isFinW wISP = true := by decide +kernel
  obtain ⟨f, v⟩ := of_decodes (Erf.decodes_dq hf)
  refine ⟨f, ?_⟩
  have hc := erfK0Encl_contains 80
  have h1 : (2 * (dq wISP - 1 / 2 ^ 55) ≤ (erfK0Encl 80).lo) := by decide +kernel
  have h2 : ((erfK0Encl 80).hi ≤ 2 * (dq wISP + 1 / 2 ^ 55)) := by decide +kernel
  have h1' := (Rat.cast_le (K := ℝ)).2 h1
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  push_cast at h1' h2'
  have e : val (f64w wISP) = dq wISP := v
  have e2 : 2 / √Real.pi = 2 * (1 / √Real.pi) := by ring
  rw [e2] at hc
  rw [e, abs_le]
  constructor <;> linarith only [h1', h2', hc.1, hc.2]

theorem c32_spec : Fin64 (f64w w32) ∧ val (f64w w32) = 32 := by
  obtain ⟨f, v⟩ := of_decodes (w := w32) (q := 32) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

/-- `a²` is exact in binary64 for a binary32 `a`. -/
theorem sq_onGrid {x : Binary32} (hx : F32.Fin32 x) : OnGrid (F32.val x * F32.val x) := by
  obtain ⟨mm, ee, he, hm, hee⟩ := F32.onGrid_val hx
  rw [he]
  have e : (mm : ℝ) * 2 ^ ee * (mm * 2 ^ ee) = ((mm * mm : ℤ) : ℝ) * 2 ^ (ee + ee) := by
    rw [zpow_add₀ (by norm_num)]; push_cast; ring
  rw [e]
  refine onGrid_of_int _ _ ?_ (by omega)
  rw [abs_mul]
  have h0 : 0 ≤ |mm| := abs_nonneg _
  have : |mm| * |mm| < 2 ^ 24 * 2 ^ 24 := by nlinarith only [hm, h0]
  omega

set_option exponentiation.threshold 2000 in
/-- The errors put together, on reals: `F = T·G`, `T = 1/(√π·x)`. -/
private theorem asym_real {T G t S y : ℝ} (hT : 1 / 2 ^ 200 ≤ T) (hG1 : 49 / 50 ≤ G)
    (ht : |t - T| ≤ 2 / 2 ^ 52 * T) (hS : |S - G| ≤ 2 / 2 ^ 52)
    (hy : |y - t * S| ≤ 2 * u * |t * S| + 2 * η) : |y - T * G| ≤ 1 / 2 ^ 49 * (T * G) := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 60 * T := by
    have : 2 * η ≤ 1 / 2 ^ 60 * (1 / 2 ^ 200) := by norm_num [η]
    linarith only [this, hT]
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  rw [hu] at hy
  have hSa : |S| ≤ G + 2 / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub S G
    rw [abs_of_pos (by linarith only [hG1] : 0 < G)] at this
    linarith only [this, hS]
  have h1 : |(t - T) * S| ≤ 2 / 2 ^ 52 * T * (G + 2 / 2 ^ 52) := by
    rw [abs_mul]; exact mul_le_mul ht hSa (abs_nonneg _) (by positivity)
  have h2 : |T * (S - G)| ≤ T * (2 / 2 ^ 52) := by
    rw [abs_mul, abs_of_pos hT0]; exact mul_le_mul_of_nonneg_left hS hT0.le
  have h3 : |t * S - T * G| ≤ 2 / 2 ^ 52 * T * (G + 2 / 2 ^ 52) + T * (2 / 2 ^ 52) := by
    have := abs_add_le ((t - T) * S) (T * (S - G))
    rw [show (t - T) * S + T * (S - G) = t * S - T * G by ring] at this
    linarith only [this, h1, h2]
  have hTG : 49 / 50 * T ≤ T * G := by
    rw [mul_comm T G]; exact mul_le_mul_of_nonneg_right hG1 hT0.le
  have h4 : |t * S| ≤ |t * S - T * G| + T * G := by
    have := abs_add_le (t * S - T * G) (T * G)
    rwa [sub_add_cancel, abs_of_pos (by linarith only [hTG, hT0] : 0 < T * G)] at this
  have h5 := abs_sub_le y (t * S) (T * G)
  have e : 2 / 2 ^ 52 * T * (G + 2 / 2 ^ 52) = 2 / 2 ^ 52 * (T * G) + 4 / 2 ^ 104 * T := by ring
  rw [e] at h3
  linarith only [h3, h4, h5, hy, hη, hTG, hT0]

set_option exponentiation.threshold 2000 in
/-- **Large `x`**: for a binary32 `x ≥ 10.0625`, `y` within `2^-49·erfcx x` of `erfcx x`. -/
theorem asym_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 161 / 16 ≤ F32.val x) :
    Fin64 (asymM m (extM m x)) ∧
      |val (asymM m (extM m x)) - erfcx (F32.val x)| ≤ 1 / 2 ^ 49 * erfcx (F32.val x) := by
  obtain ⟨zf, zv⟩ := extM_spec m hx
  set a := F32.val x with had
  set z := extM m x
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) hlo
  have hmax : a ≤ 2 ^ 128 := by
    have := (le_abs_self _).trans (F32.abs_val_le_max hx)
    rw [F32.maxR, F32.posMax_eq] at this
    exact this.trans (by norm_num)
  have h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
  have haa1 : 101 ≤ a * a := by nlinarith only [hlo]
  have haa2 : a * a ≤ 2 ^ 256 := by
    have := mul_le_mul hmax hmax ha0.le (by positivity)
    exact this.trans (by norm_num)
  -- s = a², exactly
  obtain ⟨sf, sv⟩ := mulM_exact (m := m) zf zf
    (by rw [zv, abs_of_pos (by positivity), h1023]; exact haa2.trans (by norm_num))
    (by rw [zv]; exact sq_onGrid hx)
  rw [zv] at sv
  obtain ⟨cf, cv⟩ := c32_spec
  have hs0 : val (ExecFloat.Binary.mul z z m) ≠ 0 := by rw [sv]; positivity
  -- v = 32/s
  have hv1 : 32 / (a * a) ≤ 317 / 1000 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hlo]
  have hv0 : 0 < 32 / (a * a) := by positivity
  obtain ⟨vf, ve⟩ := divM_relErr m cf sf hs0
    (by rw [cv, sv, abs_of_pos hv0]
        calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 32 / 2 ^ 256 := by
              rw [zpow_neg, show (2 : ℝ) ^ (1022 : ℤ) = 2 ^ 1022 by norm_cast]; norm_num
          _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) haa2)
    (by rw [cv, sv, abs_of_pos hv0, h1023]; exact hv1.trans (by norm_num))
  rw [cv, sv, abs_of_pos hv0] at ve
  set v := ExecFloat.Binary.div (f64w w32) (ExecFloat.Binary.mul z z m) m
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have ve' : |val v - 32 / (a * a)| ≤ 1 / 2 ^ 53 := by
    refine ve.trans ?_
    rw [hu]; linarith only [hv1]
  have hvR : |val v| ≤ ((318 / 1000 : ℚ) : ℝ) := by
    have := abs_sub_abs_le_abs_sub (val v) (32 / (a * a))
    rw [abs_of_pos hv0] at this
    push_cast; linarith only [this, ve', hv1]
  -- S
  obtain ⟨Sf, Se⟩ := Erf.hornerM_HornerErr m (R := 318 / 1000) (by norm_num) (by norm_num) vf hvR
    (forall₂_dq asymQ_fin) (by decide +kernel) (by decide)
  rw [hornerR_eq_pv] at Se
  have hSb : hornerE (318 / 1000) (asymQ.map dq) ≤ 11 / 10 / 2 ^ 52 := by decide +kernel
  have hSb' := (Rat.cast_le (K := ℝ)).2 hSb
  have hL := abs_pv_sub_le (R := 318 / 1000) hvR
    (b := 32 / (a * a)) (by rw [abs_of_pos hv0]; push_cast; linarith only [hv1]) (asymQ.map dq)
  have hLb : pvL (318 / 1000) (asymQ.map dq) ≤ 1 / 10 := by decide +kernel
  have hLb' := (Rat.cast_le (K := ℝ)).2 hLb
  have hser := asym_series ha0 (by rw [pow_two]; exact hv1)
  rw [pow_two] at hser
  have hSG : |val (hornerM m v asymQ) - √Real.pi * a * erfcx a| ≤ 2 / 2 ^ 52 := by
    have t1 := abs_sub_le (val (hornerM m v asymQ)) (pv (asymQ.map dq) (val v))
      (√Real.pi * a * erfcx a)
    have t2 := abs_sub_le (pv (asymQ.map dq) (val v)) (pv (asymQ.map dq) (32 / (a * a)))
      (√Real.pi * a * erfcx a)
    have t3 : |val v - 32 / (a * a)| * (pvL (318 / 1000) (asymQ.map dq) : ℚ) ≤
        1 / 2 ^ 53 * (1 / 10) := by
      push_cast at hLb'
      exact mul_le_mul ve' hLb' (by
        have : (0 : ℚ) ≤ pvL (318 / 1000) (asymQ.map dq) := by decide +kernel
        exact_mod_cast this) (by positivity)
    push_cast at hSb'
    linarith only [t1, t2, t3, Se, hSb', hL, hser]
  -- G
  have hP1 : |pv (asymQ.map dq) (32 / (a * a)) - 1| ≤ 1 / 100 := by
    have h := abs_pv_sub_le (R := 318 / 1000) (a := 32 / (a * a)) (b := 0)
      (by rw [abs_of_pos hv0]; push_cast; linarith only [hv1])
      (by rw [abs_zero]; push_cast; norm_num) (asymQ.map dq)
    have e0 : pv (asymQ.map dq) 0 = 1 := by
      have : (asymQ.map dq).headD 0 = 1 := by decide +kernel
      obtain ⟨c, l, hc⟩ : ∃ c l, asymQ.map dq = c :: l := ⟨_, _, rfl⟩
      rw [hc] at this ⊢
      simp only [List.headD_cons] at this
      simp [this]
    have hLc : pvL (318 / 1000) (asymQ.map dq) ≤ 1 / 50 := by decide +kernel
    have hLc' := (Rat.cast_le (K := ℝ)).2 hLc
    rw [e0, sub_zero, abs_of_pos hv0] at h
    refine h.trans ?_
    have h0 : (0 : ℝ) ≤ (pvL (318 / 1000) (asymQ.map dq) : ℚ) := by
      have : (0 : ℚ) ≤ pvL (318 / 1000) (asymQ.map dq) := by decide +kernel
      exact_mod_cast this
    have := mul_le_mul hv1 hLc' h0 (by norm_num)
    push_cast at this ⊢
    linarith only [this]
  have hG1 := (abs_le.1 hser).1
  have hG2 := (abs_le.1 hser).2
  have hG3 := (abs_le.1 hP1).1
  have hG4 := (abs_le.1 hP1).2
  -- t = C/a
  obtain ⟨pf, pe⟩ := isp_spec
  have hpi0 : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hpi2 : √Real.pi ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith only [Real.pi_le_four]
  have hI : 1 / 2 ≤ 1 / √Real.pi := one_div_le_one_div_of_le hpi0 hpi2
  have hI1 : 1 / √Real.pi ≤ 1 := by
    rw [div_le_one hpi0, Real.one_le_sqrt]; linarith only [Real.pi_gt_three]
  set I := 1 / √Real.pi with hId
  obtain ⟨p1, p2⟩ := abs_le.1 pe
  have hC0 : 1 / 4 ≤ val (f64w wISP) := by linarith only [p1, hI]
  have hC1 : val (f64w wISP) ≤ 2 := by linarith only [p2, hI1]
  have hCa : 0 < val (f64w wISP) / a := div_pos (by linarith only [hC0]) ha0
  have hCa1 : val (f64w wISP) / a ≤ 1 := by
    rw [div_le_one ha0]; linarith only [hC1, hlo]
  obtain ⟨tf, te⟩ := divM_relErr m pf zf (by rw [zv]; exact ha0.ne')
    (by rw [zv, abs_of_pos hCa]
        calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 4 / 2 ^ 128 := by
              rw [zpow_neg, show (2 : ℝ) ^ (1022 : ℤ) = 2 ^ 1022 by norm_cast]; norm_num
          _ ≤ _ := div_le_div₀ (by linarith only [hC0]) hC0 ha0 hmax)
    (by rw [zv, abs_of_pos hCa, h1023]; exact hCa1.trans (by norm_num))
  rw [zv, abs_of_pos hCa, hu] at te
  set t := ExecFloat.Binary.div (f64w wISP) z m
  have hT0 : 0 < I / a := div_pos (by linarith only [hI]) ha0
  have hCT : |val (f64w wISP) / a - I / a| ≤ 1 / 2 ^ 54 * (I / a) := by
    rw [← sub_div, abs_div, abs_of_pos ha0, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ ha0.le
    linarith only [pe, hI]
  have htT : |val t - I / a| ≤ 2 / 2 ^ 52 * (I / a) := by
    have h1 := abs_sub_le (val t) (val (f64w wISP) / a) (I / a)
    have h2 := le_abs_self (val (f64w wISP) / a - I / a)
    linarith only [h1, h2, te, hCT, hT0]
  have hTlo : 1 / 2 ^ 200 ≤ I / a := by
    calc (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 / 2 ^ 128 := by norm_num
      _ ≤ _ := div_le_div₀ (by linarith only [hI]) hI ha0 hmax
  have hT1 : I / a ≤ 1 := by rw [div_le_one ha0]; linarith only [hI1, hlo]
  -- y
  have htb : |val t| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val t) (I / a)
    rw [abs_of_pos hT0] at this
    linarith only [this, htT, hT1]
  have hSbd : |val (hornerM m v asymQ)| ≤ 2 := by
    obtain ⟨q1, q2⟩ := abs_le.1 hSG
    rw [abs_le]; constructor <;> linarith only [q1, q2, hG1, hG2, hG3, hG4]
  obtain ⟨yf, ye⟩ := mulM_err (m := m) tf Sf (by
    rw [abs_mul, h1023]
    exact (mul_le_mul htb hSbd (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have hr := asym_real hTlo (G := √Real.pi * a * erfcx a) (by linarith only [hG2, hG3])
    htT hSG ye
  have e : I / a * (√Real.pi * a * erfcx a) = erfcx a := by
    rw [hId]; field_simp
  rw [e] at hr
  exact ⟨yf, hr⟩

end Mathri.Special.Erfcx
