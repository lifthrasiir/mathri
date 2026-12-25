/-
The kernel of the binary32 `shi` (`Mathri.Special.Shi.valM`) against `Shi`, in every rounding mode:
`val_spec`: within `2^-26·Shi(a)` below `93.9479…`; `shiR_over`, `shiR_under`: the ends of the range.
-/
module

public import Mathri.Special.Shi.F32.P0.Cert
import Mathri.F64.Mode
import Mathri.F32.Grid
import Mathri.F32.Directed
import Mathri.F32.Cmp
import Mathri.F32.Dual

@[expose] public section

namespace Mathri.Special.Shi

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerM hornerE)
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv erfA)
open Mathri.Special.Erfcx (pvL)
open Mathri.Special.Dawson (pvQ pvQ_cast)
open Mathri.Special.Shi.F32.P0.Data (S P)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

/-! ## On the reals -/

private theorem exp12 : Real.exp 12 ≤ 3 ^ 12 := by
  have h : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith only [this]
  calc Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le h _

/-- The series in `w = x²/512`. -/
theorem series_le {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 12) :
    |2 ^ 18 * x * pv serW (x * x / 512) - shiR x| ≤ 1 / 2 ^ 40 * x := by
  have hε : (12 : ℝ) ^ (2 * 32 - 1) / (2 * 32).factorial * Real.exp 12 ≤ 1 / 2 ^ 40 := by
    refine (mul_le_mul_of_nonneg_left exp12 (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have h := abs_series_sub_le (n := 32) (by norm_num) (by norm_num) hε h0 hx
  have e : 2 ^ 18 * x * pv serW (x * x / 512) =
      ∑ k ∈ Finset.range 32, (serC k : ℝ) * x ^ (2 * k + 1) := by
    unfold serW
    rw [pv_map_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    have e : x ^ (2 * k + 1) = (x * x) ^ k * x := by rw [pow_succ, pow_mul, pow_two]
    have : (512 : ℝ) ^ k ≠ 0 := by positivity
    rw [div_pow, e]
    field_simp
  rw [e]; exact h

private theorem base12 :
    |Real.exp 12 * pv Pq (7 / 16) / 12 - shiR 12| ≤ ((1 / 2 ^ 28 : ℚ) : ℝ) * (Real.exp 12 / 12) := by
  have hε : (12 : ℝ) ^ (2 * 40 - 1) / (2 * 40).factorial * Real.exp 12 ≤ 1 / 2 ^ 40 := by
    refine (mul_le_mul_of_nonneg_left exp12 (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have h := abs_series_sub_le (n := 40) (by norm_num) (by norm_num) hε (by norm_num) le_rfl
  have e : ∑ k ∈ Finset.range 40, (serC k : ℝ) * 12 ^ (2 * k + 1) = (ser12 : ℝ) := by
    unfold ser12
    rw [pvQ_cast, pv_map_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [pow_succ, pow_mul]; norm_num; ring
  rw [e] at h
  obtain ⟨c1, c2⟩ := (Enclosure.converges_expNeg (by norm_num : (0 : ℚ) ≤ 12)).contains 80
  obtain ⟨b1, b2, b3⟩ := P_base
  have b1' := (Rat.cast_le (K := ℝ)).2 b1
  have b2' := (Rat.cast_le (K := ℝ)).2 b2
  have b3' := (Rat.cast_le (K := ℝ)).2 b3
  push_cast [pvQ_cast] at b1' b2' b3' c1 c2
  have hs0 : (0 : ℝ) ≤ ser12 := by
    have : (0 : ℚ) ≤ ser12 := by decide +kernel
    exact_mod_cast this
  have hE := Real.exp_pos 12
  have he := Real.exp_pos (-12)
  have hEe : Real.exp 12 * Real.exp (-12) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have d1 := mul_le_mul_of_nonneg_left c1 hs0
  have d2 := mul_le_mul_of_nonneg_left c2 hs0
  have hse : |(ser12 : ℝ) - shiR 12| * Real.exp (-12) ≤ 1 / 2 ^ 40 := by
    have := mul_le_mul_of_nonneg_right h he.le
    linarith only [this, b3', c2]
  have hse' : |(ser12 : ℝ) * Real.exp (-12) - shiR 12 * Real.exp (-12)| ≤ 1 / 2 ^ 40 := by
    rw [← sub_mul, abs_mul, abs_of_pos he]; exact hse
  obtain ⟨s1, s2⟩ := abs_le.1 hse'
  have key : |pv Pq (7 / 16) / 12 - shiR 12 * Real.exp (-12)| ≤ 1 / 2 ^ 28 / 12 := by
    rw [abs_le]; constructor <;> linarith only [s1, s2, d1, d2, b1', b2']
  have := mul_le_mul_of_nonneg_left key hE.le
  rw [show Real.exp 12 * pv Pq (7 / 16) / 12 - shiR 12 =
      Real.exp 12 * (pv Pq (7 / 16) / 12 - shiR 12 * Real.exp (-12)) by
    linear_combination (shiR 12) * hEe, abs_mul, abs_of_pos hE]
  push_cast
  linarith only [this]

/-- **`P` on `[12, 96]`.** -/
theorem P_spec {x : ℝ} (hx : 12 ≤ x) (hx2 : x ≤ 96) :
    |Real.exp x * pv Pq (12 / x - 9 / 16) / x - shiR x| ≤ 1 / 2 ^ 28 * (Real.exp x / x) := by
  have h := far_spec (p := Pq) (κ := 1 / 2 ^ 28) (by norm_num) (n := 64) P_res (by norm_num) base12
    hx hx2
  push_cast at h; exact h

/-- **Overflow.** -/
theorem shiR_over {x : ℝ} (hx : 12313941 / 131072 ≤ x) : 2 ^ 128 ≤ shiR x := by
  refine le_trans ?_ (shiR_mono (by norm_num) hx)
  have h := P_spec (x := 12313941 / 131072) (by norm_num) (by norm_num)
  have hc := ((Enclosure.converges_expNeg (by norm_num : (0 : ℚ) ≤ 12313941 / 131072)).contains 220).2
  have hb := (Rat.cast_le (K := ℝ)).2 P_over
  push_cast [pvQ_cast] at hb hc
  set b : ℝ := 12313941 / 131072 with hbd
  have hE := Real.exp_pos b
  have h1 := (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 ^ 128)).trans hb
  have h2 := mul_le_mul_of_nonneg_left h1 hE.le
  rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
  have h3 := (abs_le.1 h).2
  have e : Real.exp b * ((pv Pq (12 / b - 9 / 16) - 1 / 2 ^ 28) / b) =
      Real.exp b * pv Pq (12 / b - 9 / 16) / b - 1 / 2 ^ 28 * (Real.exp b / b) := by ring
  rw [e] at h2
  linarith only [h2, h3]

/-- **The last results in range.** -/
theorem shiR_under {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 12313940 / 131072) :
    (1 + 1 / 2 ^ 25) * shiR x ≤ F32.maxR := by
  have hmax : F32.maxR = 16777215 * 2 ^ 104 := by
    rw [F32.maxR, F32.posMax_eq]; norm_cast
  rw [hmax]
  refine le_trans (mul_le_mul_of_nonneg_left (shiR_mono h0 hx) (by positivity)) ?_
  have h := P_spec (x := 12313940 / 131072) (by norm_num) (by norm_num)
  have hc := ((Enclosure.converges_expNeg (by norm_num : (0 : ℚ) ≤ 12313940 / 131072)).contains 220).1
  have hb := (Rat.cast_le (K := ℝ)).2 P_under
  push_cast [pvQ_cast] at hb hc
  set b : ℝ := 12313940 / 131072 with hbd
  have hE := Real.exp_pos b
  have h1 := hb.trans (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 16777215 * 2 ^ 104))
  have h2 := mul_le_mul_of_nonneg_left h1 hE.le
  rw [mul_left_comm (Real.exp b) (16777215 * 2 ^ 104), ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, mul_one] at h2
  have h3 := mul_le_mul_of_nonneg_left (abs_le.1 h).1 (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 25)
  have e : Real.exp b * ((1 + 1 / 2 ^ 25) * ((pv Pq (12 / b - 9 / 16) + 1 / 2 ^ 28) / b)) =
      (1 + 1 / 2 ^ 25) *
        (Real.exp b * pv Pq (12 / b - 9 / 16) / b + 1 / 2 ^ 28 * (Real.exp b / b)) := by ring
  rw [e] at h2
  linarith only [h2, h3]

/-- `P ≥ 3/8`. -/
theorem P_ge {x : ℝ} (hx : 12 ≤ x) (hx2 : x ≤ 96) : 3 / 8 ≤ pv Pq (12 / x - 9 / 16) := by
  have ht0 : 0 < x := by linarith only [hx]
  have hw1 : 1 / 8 ≤ 12 / x := by rw [le_div_iff₀ ht0]; linarith only [hx2]
  have hw2 : 12 / x ≤ 1 := by rw [div_le_iff₀ ht0]; linarith only [hx]
  have hb := abs_pv_le_pbnd (padd Pq [-(1 / 2)]) (w := 7 / (8 * (8 : ℕ))) (by positivity) 8
    (-(7 / 16)) (s := 12 / x - 9 / 16) (by push_cast; linarith only [hw1])
    (by push_cast; linarith only [hw2])
  have hr := (Rat.cast_le (K := ℝ)).2 P_low
  have h := (abs_le.1 (hb.trans hr)).1
  rw [pv_padd] at h
  simp only [pv_cons, pv_nil] at h
  push_cast at h
  linarith only [h]

/-! ## The kernel -/

private theorem h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
private theorem hu : u = 1 / 2 ^ 53 := by norm_num [u]
private theorem hη : 2 * η ≤ 1 / 2 ^ 700 := by norm_num [η]

/-- The value on `a`. -/
noncomputable def kval (m : Mode) (a : Binary32) : Binary64 :=
  valM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a))

private theorem small_real {a A T S' p F y : ℝ} (ha : 1 / 2 ^ 149 ≤ a) (hA : A = 2 ^ 18 * a)
    (hF : a ≤ F) (hp : |A * p - F| ≤ 1 / 2 ^ 30 * a) (hT : |T - A| ≤ 1 / 2 ^ 50 * A)
    (hS : |S' - p| ≤ 1 / 2 ^ 48) (hS1 : |S'| ≤ 1)
    (hy : |y - T * S'| ≤ 2 * u * |T * S'| + 2 * η) : |y - F| ≤ 1 / 2 ^ 26 * F := by
  rw [hu] at hy
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hA0 : 0 < A := by rw [hA]; positivity
  have h1 : |(T - A) * S'| ≤ 1 / 2 ^ 50 * A * 1 := by
    rw [abs_mul]; exact mul_le_mul hT hS1 (abs_nonneg _) (by positivity)
  have h2 : |A * (S' - p)| ≤ A * (1 / 2 ^ 48) := by
    rw [abs_mul, abs_of_pos hA0]; exact mul_le_mul_of_nonneg_left hS hA0.le
  have h3 := abs_add_le ((T - A) * S') (A * (S' - p))
  rw [show (T - A) * S' + A * (S' - p) = T * S' - A * p by ring] at h3
  have h4 := abs_sub_le (T * S') (A * p) F
  have h5 := abs_sub_abs_le_abs_sub (T * S') F
  rw [abs_of_pos (ha0.trans_le hF)] at h5
  have h6 := abs_sub_le y (T * S') F
  have hη' : 2 * η ≤ 1 / 2 ^ 100 * a := by
    have : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 149) := by norm_num
    linarith only [this, ha, hη]
  linarith only [h1, h2, h3, h4, h5, h6, hp, hy, hη', hF, ha0, hA]

/-- **Small `a`.** -/
theorem small_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (hp : 0 < F32.val a)
    (h12 : F32.val a ≤ 12) :
    let y := mul64M m (mul64M m (extM m a) (f64w w18))
      (hornerM m (mul64M m (mul64M m (extM m a) (extM m a)) (f64w wm9)) S)
    Fin64 y ∧ |val y - shiR (F32.val a)| ≤ 1 / 2 ^ 26 * shiR (F32.val a) := by
  intro y
  obtain ⟨zf, zv⟩ := extM_spec m ha
  obtain ⟨cf, cv⟩ := of_decodes (w := w18) (q := 2 ^ 18) (by decide +kernel)
  obtain ⟨df, dv⟩ := of_decodes (w := wm9) (q := 1 / 512) (by decide +kernel)
  change Fin64 (f64w w18) at cf
  change val (f64w w18) = _ at cv
  change Fin64 (f64w wm9) at df
  change val (f64w wm9) = _ at dv
  push_cast at cv dv
  have hmin : 1 / 2 ^ 149 ≤ F32.val a := by
    have := F32.min_le_abs_val ha hp.ne'
    rw [abs_of_pos hp] at this
    refine le_trans (le_of_eq ?_) this
    rw [zpow_neg, one_div]; norm_cast
  have hFa := le_shiR hp.le
  have hgrid := Mathri.Special.Erfcx.sq_onGrid ha
  have hser := series_le hp.le h12
  set b := F32.val a
  have hbb : b * b ≤ 144 := by nlinarith only [hp, h12]
  have hbb0 : 0 < b * b := by positivity
  have hη' : 2 * η ≤ 1 / 2 ^ 60 := hη.trans (by norm_num)
  -- s = a², w = s/512
  obtain ⟨sf, sv⟩ := mulM_exact (m := m) zf zf
    (by rw [zv, abs_of_pos hbb0, h1023]; exact hbb.trans (by norm_num)) (by rw [zv]; exact hgrid)
  rw [zv] at sv
  have hW0 : 0 < b * b * (1 / 512) := by positivity
  obtain ⟨wf, we⟩ := mulM_err (m := m) sf df
    (by rw [sv, dv, abs_of_pos hW0, h1023]
        exact (by linarith only [hbb] : b * b * (1 / 512) ≤ 1).trans (by norm_num))
  rw [sv, dv, abs_of_pos hW0, hu] at we
  set w := ExecFloat.Binary.mul (ExecFloat.Binary.mul (extM m a) (extM m a) m) (f64w wm9) m
  have eW : b * b / 512 = b * b * (1 / 512) := by ring
  rw [eW] at hser
  set W := b * b * (1 / 512) with hWd
  have hW1 : W ≤ 9 / 32 := by rw [hWd]; linarith only [hbb]
  have we' : |val w - W| ≤ 1 / 2 ^ 51 := by linarith only [we, hW1, hη']
  have hWR : |W| ≤ ((19 / 64 : ℚ) : ℝ) := by rw [abs_of_pos hW0]; push_cast; linarith only [hW1]
  have hwR : |val w| ≤ ((19 / 64 : ℚ) : ℝ) := by
    have := abs_sub_abs_le_abs_sub (val w) W
    rw [abs_of_pos hW0] at this
    have hs : (1 : ℝ) / 2 ^ 51 ≤ 1 / 64 := by norm_num
    push_cast; linarith only [this, we', hW1, hs]
  obtain ⟨S1, S2, S3, S4, S5, S6⟩ := S_ok
  obtain ⟨Sf, Se⟩ := Erf.hornerM_HornerErr m (R := 19 / 64) (by norm_num) (by norm_num) wf hwR
    (forall₂_dq S1) (fun c hc => of_decide_eq_true (List.all_eq_true.1 S2 c hc)) (by decide)
  rw [hornerR_eq_pv] at Se
  have S3' := (Rat.cast_le (K := ℝ)).2 S3
  have S4' := (Rat.cast_le (K := ℝ)).2 S4
  have S5' := (Rat.cast_le (K := ℝ)).2 S5
  have S6' := (Rat.cast_le (K := ℝ)).2 S6
  push_cast at S3' S4' S5' S6'
  have hG := abs_pv_le hWR (S.map dq)
  have hD := abs_pv_le hWR (padd (S.map dq) (psmul (-1) serW))
  rw [pv_padd, pv_psmul, Rat.cast_neg, Rat.cast_one] at hD
  have hL := Mathri.Special.Erfcx.abs_pv_sub_le hwR hWR (S.map dq)
  have hL2 := mul_le_mul_of_nonneg_left S4' (abs_nonneg (val w - W))
  set p := pv (S.map dq) W
  have hS : |val (hornerM m w S) - p| ≤ 1 / 2 ^ 48 := by
    have := abs_sub_le (val (hornerM m w S)) (pv (S.map dq) (val w)) p
    linarith only [this, Se, S3', hL, hL2, we']
  have hSb : |val (hornerM m w S)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (hornerM m w S)) p
    have hs : (1 : ℝ) / 2 ^ 48 ≤ 1 / 2 := by norm_num
    linarith only [this, hS, hG, S5', hs]
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ 18 * b := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  rw [← hA] at hser
  have hpF : |A * p - shiR b| ≤ 1 / 2 ^ 30 * b := by
    have h1 : |A * (p + (-1 : ℝ) * pv serW W)| ≤ A * (1 / 2 ^ 50) := by
      rw [abs_mul, abs_of_pos hA0]
      exact mul_le_mul_of_nonneg_left (hD.trans S6') hA0.le
    have h2 := abs_add_le (A * (p + (-1 : ℝ) * pv serW W))
      (A * pv serW W - shiR b)
    rw [show A * (p + (-1 : ℝ) * pv serW W) + (A * pv serW W - shiR b) =
      A * p - shiR b by ring] at h2
    linarith only [h1, h2, hser, hp, hA]
  -- T = 2^18·a
  have eA : b * 2 ^ 18 = A := by rw [hA]; ring
  obtain ⟨Tf, Te⟩ := mulM_err (m := m) zf cf
    (by rw [zv, cv, eA, abs_of_pos hA0, h1023]
        exact (by linarith only [h12, hA] : A ≤ 12 * 2 ^ 18).trans (by norm_num))
  rw [zv, cv, eA, abs_of_pos hA0, hu] at Te
  set T := ExecFloat.Binary.mul (extM m a) (f64w w18) m
  have Te' : |val T - A| ≤ 1 / 2 ^ 50 * A := by
    have : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 149) := by norm_num
    linarith only [Te, this, hmin, hη, hp, hA]
  have hTb : |val T| ≤ 2 ^ 30 := by
    have := abs_sub_abs_le_abs_sub (val T) A
    rw [abs_of_pos hA0] at this
    linarith only [this, Te', h12, hp, hA]
  obtain ⟨yf, ye⟩ := mulM_err (m := m) Tf Sf (by
    rw [abs_mul, h1023]
    exact (mul_le_mul hTb hSb (abs_nonneg _) (by positivity)).trans (by norm_num))
  exact ⟨yf, small_real hmin hA hFa hpF Te' hS hSb ye⟩

private theorem qconst : dq w12 = 12 ∧ dq wC = 9 / 16 := by decide +kernel

/-- **Large `a`.** -/
theorem large_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (h12 : 12 ≤ F32.val a)
    (h96 : F32.val a ≤ 96) :
    let y := farM m w12 wC P (extM m a) (Mathri.Exp.expE T512 m (extM m a))
    Fin64 y ∧ |val y - shiR (F32.val a)| ≤ 1 / 2 ^ 26 * shiR (F32.val a) := by
  intro y
  obtain ⟨zf, zv⟩ := extM_spec m ha
  set b := F32.val a
  have hb0 : 0 < b := by linarith only [h12]
  obtain ⟨Ef, Ee, -⟩ := Mathri.Exp.expE_spec tab512OK m zf
    (by rw [zv, abs_of_pos hb0]; linarith only [h96])
  rw [zv] at Ee
  have hw1 : 1 / 8 ≤ 12 / b := by rw [le_div_iff₀ hb0]; linarith only [h96]
  have hw2 : 12 / b ≤ 1 := by rw [div_le_iff₀ hb0]; linarith only [h12]
  have hX1 : 1 / 2 ^ 500 ≤ Real.exp b := by
    refine le_trans (by norm_num) (Real.one_le_exp hb0.le)
  have hX2 : Real.exp b ≤ 2 ^ 500 := by
    have h : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith only [this]
    calc Real.exp b ≤ Real.exp ((96 : ℕ) * 1) := Real.exp_le_exp.2 (by push_cast; linarith only [h96])
      _ = Real.exp 1 ^ 96 := Real.exp_nat_mul _ _
      _ ≤ 3 ^ 96 := pow_le_pow_left₀ (Real.exp_pos 1).le h _
      _ ≤ _ := by norm_num
  obtain ⟨q1, q2⟩ := qconst
  have q1' : (dq w12 : ℝ) = 12 := by rw [q1]; norm_num
  have q2' : (dq wC : ℝ) = 9 / 16 := by rw [q2]; norm_num
  obtain ⟨yf, ye⟩ := far_err P_ok m ha (by linarith only [h12]) (by linarith only [h96]) Ef hX1 hX2 Ee
    (by rw [q1', q2', abs_le]; constructor <;> linarith only [hw1, hw2])
  rw [q1', q2'] at ye
  refine ⟨yf, ?_⟩
  have h1 := P_spec h12 h96
  have h2 := P_ge h12 h96
  change |_ - Real.exp b * pv Pq (12 / b - 9 / 16) / b| ≤ _ at ye
  have hXa : 0 < Real.exp b / b := div_pos (Real.exp_pos b) hb0
  have h3 := mul_le_mul_of_nonneg_left h2 hXa.le
  have e : Real.exp b * pv Pq (12 / b - 9 / 16) / b =
      Real.exp b / b * pv Pq (12 / b - 9 / 16) := by ring
  rw [e] at h1 ye
  have h4 := abs_sub_le (val y) (Real.exp b / b * pv Pq (12 / b - 9 / 16)) (shiR b)
  have h5 := (abs_le.1 h1).2
  have ye' : |val y - Real.exp b / b * pv Pq (12 / b - 9 / 16)| ≤ 1 / 2 ^ 44 * (Real.exp b / b) := ye
  linarith only [h1, h3, h4, h5, ye', hXa]

theorem wa_far : F32.wordAbs32 0x41400000 = 12 := by unfold F32.wordAbs32; norm_num
theorem wa_over : F32.wordAbs32 0x42bbe555 = 12313941 / 131072 := by
  unfold F32.wordAbs32; norm_num
theorem wa_last : F32.wordAbs32 0x42bbe554 = 12313940 / 131072 := by
  unfold F32.wordAbs32; norm_num

/-- **The kernel**, by the word of `a`: near `Shi(a)` and in range, or `2^200` where `Shi(a) ≥ 2^128`. -/
theorem val_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (hp : 0 < F32.val a)
    (h31 : ExecFloat.Binary.toNatBits a < 2 ^ 31) :
    (Fin64 (kval m a) ∧ |val (kval m a) - shiR (F32.val a)| ≤ 1 / 2 ^ 26 * shiR (F32.val a) ∧
      (1 + 1 / 2 ^ 25) * shiR (F32.val a) ≤ F32.maxR) ∨
    (kval m a = f64w wBig ∧ 2 ^ 128 ≤ shiR (F32.val a)) := by
  have hcmp : ∀ c : ℕ, 2 ^ 23 ≤ c → (ExecFloat.Binary.toNatBits a ≤ c → F32.val a ≤ F32.wordAbs32 c) ∧
      (c ≤ ExecFloat.Binary.toNatBits a → F32.wordAbs32 c ≤ F32.val a) := by
    intro c hc
    have h := F32.word_cmp32 ha hc
    rw [Nat.mod_eq_of_lt h31, abs_of_pos hp] at h
    constructor <;> intro h'
    · rcases h'.lt_or_eq with h' | h'
      · exact (h.1 h').le
      · exact (h.2.1 h').le
    · rcases h'.lt_or_eq with h' | h'
      · exact (h.2.2 h').le
      · exact (h.2.1 h'.symm).ge
  have hw : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)).toNat = ExecFloat.Binary.toNatBits a := by
    rw [BitVec.toNat_ofNat]; omega
  have hA : erfA (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) = a := by
    unfold erfA; rw [hw, ExecFloat.Binary.ofNatBits_toNatBits]
  unfold kval valM
  dsimp only
  rw [hw, hA]
  by_cases h1 : ExecFloat.Binary.toNatBits a < wOver
  · left
    unfold wOver at h1
    have hx := (hcmp 0x42bbe554 (by norm_num)).1 (by omega)
    rw [wa_last] at hx
    have hU := shiR_under hp.le hx
    by_cases h2 : ExecFloat.Binary.toNatBits a < wFar
    · rw [ite_eq_left h2]
      unfold wFar at h2
      have h3 := (hcmp 0x41400000 (by norm_num)).1 (by omega)
      rw [wa_far] at h3
      obtain ⟨f, e⟩ := small_spec m ha hp h3
      exact ⟨f, e, hU⟩
    · rw [ite_eq_right h2, ite_eq_left (by unfold wOver; exact h1)]
      unfold wFar at h2
      have h3 := (hcmp 0x41400000 (by norm_num)).2 (by omega)
      rw [wa_far] at h3
      obtain ⟨f, e⟩ := large_spec m ha h3 (hx.trans (by norm_num))
      exact ⟨f, e, hU⟩
  · right
    have h2 : ¬ ExecFloat.Binary.toNatBits a < wFar := by unfold wOver at h1; unfold wFar; omega
    rw [ite_eq_right h2, ite_eq_right h1]
    unfold wOver at h1
    have hx := (hcmp 0x42bbe555 (by norm_num)).2 (by omega)
    rw [wa_over] at hx
    exact ⟨rfl, shiR_over hx⟩

end Mathri.Special.Shi
