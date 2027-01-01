/-
The rows of `j1f` at `X = πa`, `2^-30 ≤ a < 31/4` a binary32 number (`Mathri.Special.Jincpi.F32.rowJ`): the program's
`z = (a·P₁ - c) + a·P₂` is within `2^-50·|z| + 3·2^-77` of `πa - c`, in any rounding mode (`z_err`), the row gives `J_1(c + z)`, and `rChk` checks that the
function is not small against the difference (`rowJ_ok`).
-/
module

public import Mathri.Special.Jincpi.F32.Fn
public import Mathri.Special.BesselJ.F32.Facts
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EndsZ
import Mathri.F32.Grid
import Mathri.Real.PiBounds
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Special.Jincpi.F32

open Mathri.IR (Mode)
open Mathri.F64 Mathri.Poly Mathri.Special.Ball Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselI Mathri.Special.BesselK
  Mathri.Special.BesselK.F32 Mathri.Special.BesselJ Mathri.Special.BesselJ.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The argument -/

/-- `P₁` and `P₂`. -/
def p1 : ℚ := 105414357 / 2 ^ 25
def p2 : ℚ := 4797470175798835 / 2 ^ 81

theorem p1_ok : Fin64 (ExecFloat.Binary.ofNatBits wP1 : Binary64) ∧ val (ExecFloat.Binary.ofNatBits wP1 : Binary64) = p1 :=
  of_decodes (by decide +kernel)
theorem p2_ok : Fin64 (ExecFloat.Binary.ofNatBits wP2 : Binary64) ∧ val (ExecFloat.Binary.ofNatBits wP2 : Binary64) = p2 :=
  of_decodes (by decide +kernel)

theorem pi_err : |Real.pi - p1 - p2| ≤ 1 / 2 ^ 82 := by
  have l := Mathri.Real.piLo_lt
  have u := Mathri.Real.lt_piHi
  have l' : (p1 + p2 - 1 / 2 ^ 82 : ℚ) ≤ Mathri.Real.piLo := by decide +kernel
  have u' : Mathri.Real.piHi ≤ (p1 + p2 + 1 / 2 ^ 82 : ℚ) := by decide +kernel
  have l2 := (Rat.cast_le (K := ℝ)).2 l'
  have u2 := (Rat.cast_le (K := ℝ)).2 u'
  push_cast at l2 u2
  rw [abs_le]; constructor <;> linarith only [l, u, l2, u2]

/-- `a·P₁` is exact, and `a·P₂` small. -/
theorem pt_ok (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {a : Binary64} (fa : Fin64 a) (va : val a = |F32.val x|) (h1 : val a ≤ 8) :
    Fin64 (mul64M m a (ExecFloat.Binary.ofNatBits wP1)) ∧ val (mul64M m a (ExecFloat.Binary.ofNatBits wP1)) = val a * p1 ∧
    Fin64 (mul64M m a (ExecFloat.Binary.ofNatBits wP2)) ∧
      |val (mul64M m a (ExecFloat.Binary.ofNatBits wP2)) - val a * p2| ≤ 1 / 2 ^ 77 ∧ |val a * (p2 : ℝ)| ≤ 1 / 2 ^ 25 := by
  obtain ⟨f1, v1⟩ := p1_ok
  obtain ⟨f2, v2⟩ := p2_ok
  have a0 : 0 ≤ val a := va ▸ abs_nonneg _
  have q1 : (p1 : ℝ) = 105414357 / 2 ^ 25 := by rw [p1]; push_cast; rfl
  have q2 : (p2 : ℝ) = 4797470175798835 / 2 ^ 81 := by rw [p2]; push_cast; rfl
  have b2 : |val a * (p2 : ℝ)| ≤ 9 / 10 / 2 ^ 25 := by
    rw [q2, abs_of_nonneg (by positivity)]; norm_num; linarith only [h1]
  obtain ⟨g1, w1⟩ := mulM_spec m fa f1 (by rw [v1, q1, abs_of_nonneg (by positivity)]; norm_num; linarith only [h1])
  obtain ⟨g2, w2⟩ := mulM_spec m fa f2 (by rw [v2]; exact b2.trans (by norm_num))
  refine ⟨g1, ?_, g2, ?_, b2.trans (by norm_num)⟩
  · rw [w1, v1]
    refine roundAtM_of_onGrid m ?_
    obtain ⟨k, e, hv, hm, he⟩ := F32.onGrid_val hx
    refine ⟨|k| * 105414357, e - 25, ?_, ?_, by omega⟩
    · rw [va, hv, q1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e), zpow_sub₀ two_ne_zero]; push_cast; ring
    · rw [abs_mul, abs_abs]; norm_num; omega
  · have := rnM_err m (val a * p2)
    rw [v2] at w2
    rw [w2]; linarith only [this, b2]

/-- `z`, and the sum that gives the index of the row. -/
theorem z_err (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {a c : Binary64} (fa : Fin64 a) (va : val a = |F32.val x|) (h1 : val a ≤ 8)
    (fc : Fin64 c) (hc : |val c| ≤ 100) :
    let p := mul64M m a (ExecFloat.Binary.ofNatBits wP1)
    let t := mul64M m a (ExecFloat.Binary.ofNatBits wP2)
    (Fin64 (add64M m (sub64M m p c) t) ∧ |Real.pi * val a - (val c + val (add64M m (sub64M m p c) t))| ≤ |val (add64M m (sub64M m p c) t)| / 2 ^ 50 + 3 / 2 ^ 77) ∧
      Fin64 (add64M m p t) ∧ |val (add64M m p t) - Real.pi * val a| ≤ 1 / 2 ^ 46 := by
  intro p t
  obtain ⟨fp, vp, ft, et, bt⟩ := pt_ok m hx fa va h1
  have a0 : 0 ≤ val a := va ▸ abs_nonneg _
  have epi : |Real.pi * val a - val a * p1 - val a * p2| ≤ 1 / 2 ^ 79 := by
    rw [show Real.pi * val a - val a * p1 - val a * p2 = val a * (Real.pi - p1 - p2) by ring, abs_mul, abs_of_nonneg a0]
    refine (mul_le_mul h1 pi_err (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have q1 : (p1 : ℝ) = 105414357 / 2 ^ 25 := by rw [p1]; push_cast; rfl
  have bp : |val p| ≤ 26 := by
    rw [vp, q1, abs_of_nonneg (by positivity)]; norm_num; linarith only [h1]
  have bt' : |val t| ≤ 17 / 16 / 2 ^ 25 := by
    have := abs_le_of_sub et; norm_num at this bt ⊢; linarith only [this, bt]
  obtain ⟨f1, v1⟩ := subM_spec m fp fc ((abs_sub _ _).trans (by norm_num; linarith only [bp, hc]))
  have e1 := rnM_err m (val p - val c)
  rw [← v1] at e1
  have b0 := abs_sub (val p) (val c)
  have b1 : |val (sub64M m p c)| ≤ 200 := by
    have := abs_le_of_sub e1; norm_num at this ⊢; linarith only [this, b0, bp, hc]
  obtain ⟨f2, v2⟩ := addM_spec m f1 ft ((abs_add_le _ _).trans (by norm_num at bt' ⊢; linarith only [b1, bt']))
  have e2 := rnM_err m (val (sub64M m p c) + val t)
  rw [← v2] at e2
  obtain ⟨f3, v3⟩ := addM_spec m fp ft ((abs_add_le _ _).trans (by norm_num at bt' ⊢; linarith only [bp, bt']))
  have e3 := rnM_err m (val p + val t)
  rw [← v3] at e3
  refine ⟨⟨f2, ?_⟩, f3, ?_⟩
  · set z := val (add64M m (sub64M m p c) t)
    have d1 : |val (sub64M m p c) + val t| ≤ 2 * |z| + 1 / 2 ^ 190 := by
      have := abs_sub_abs_le_abs_sub (val (sub64M m p c) + val t) z
      rw [abs_sub_comm _ z] at this
      linarith only [this, e2, abs_nonneg z]
    have d3 : |val (sub64M m p c) + val t| ≤ |z| + |z| / 2 ^ 49 + 1 / 2 ^ 190 := by
      have := abs_sub_abs_le_abs_sub (val (sub64M m p c) + val t) z
      rw [abs_sub_comm _ z] at this
      linarith only [this, e2, d1, abs_nonneg z]
    have d2 : |val p - val c| ≤ 2 * |z| + 9 / 8 / 2 ^ 25 := by
      have h := abs_sub_abs_le_abs_sub (val p - val c) (val (sub64M m p c))
      rw [abs_sub_comm (val p - val c)] at h
      have h' := abs_sub_abs_le_abs_sub (val (sub64M m p c)) (-val t)
      rw [abs_neg, sub_neg_eq_add] at h'
      linarith only [h, h', e1, d3, bt', abs_nonneg z]
    obtain ⟨x1, x2⟩ := abs_le.1 epi
    obtain ⟨y1, y2⟩ := abs_le.1 e1
    obtain ⟨z1, z2⟩ := abs_le.1 e2
    obtain ⟨t1, t2⟩ := abs_le.1 et
    have n := abs_nonneg z
    rw [← vp] at x1 x2
    rw [abs_le]
    constructor <;> linarith only [x1, x2, y1, y2, z1, z2, t1, t2, d2, d3, n]
  · obtain ⟨x1, x2⟩ := abs_le.1 epi
    obtain ⟨z1, z2⟩ := abs_le.1 e3
    obtain ⟨t1, t2⟩ := abs_le.1 et
    have b4 := abs_add_le (val p) (val t)
    rw [← vp] at x1 x2
    rw [abs_le]
    constructor <;> linarith only [x1, x2, z1, z2, t1, t2, b4, bp, bt']

/-! ## The function -/

theorem j1_lip {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : |jR 1 x - jR 1 y| ≤ 8 * |x - y| := by
  have d : ∀ t : ℝ, 0 < t → |jR 0 t - jR 1 t / t| ≤ 8 := fun t ht => by
    have b0 := jR_bnd (n := 0) (by norm_num) ht.le
    have b1 : |jR 1 t / t| ≤ 5 := by
      rcases le_total t (1 / 2) with h | h
      · have s1 : t ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ ht.le h 2).trans (by norm_num)
        obtain ⟨-, -, b2, -⟩ := ser_bnd (sq_nonneg t) s1
        have a2 := abs_le_of_sub (n1_ok (sq_nonneg t) s1)
        rw [show jR 1 t / t = BesselI.E (ic 1) (-(t ^ 2 / 4)) / 2 by rw [jR_one]; field_simp, abs_div, abs_two]
        norm_num at a2 ⊢; linarith only [a2, b2]
      · rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
        have := jR_bnd (n := 1) (by norm_num) ht.le
        linarith only [this, h]
    exact (abs_sub _ _).trans (by linarith only [b0, b1])
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := jR 1) (f' := fun t => jR 0 t - jR 1 t / t) (s := Set.Ioi 0)
    (C := 8) (fun t ht => (sol_j.d1 t ht).hasDerivWithinAt) (fun t ht => by rw [Real.norm_eq_abs]; exact d t ht) (convex_Ioi 0) hy hx
  simpa only [Real.norm_eq_abs] using h

/-- From `J_1(X')` to `J_1(X)`. -/
theorem to_X {v J J' l z : ℝ} (hv : |v - J'| ≤ 1 / 2 ^ 26 * |J'| + 1 / 2 ^ 190) (hJ : |J - J'| ≤ 8 * (|z| / 2 ^ 50 + 3 / 2 ^ 77))
    (hl : l / 2 ^ 14 ≤ |J'|) (hz : |z| / 2 ^ 47 + 3 / 2 ^ 74 ≤ 2 / 5 / 2 ^ 40 * l) :
    |v - J| ≤ 147 / 100 / 2 ^ 26 * |J| + 1 / 2 ^ 189 := by
  have h1 : |J - J'| ≤ 2 / 5 / 2 ^ 26 * |J'| := by
    norm_num at hJ hl hz ⊢; linarith only [hJ, hl, hz]
  have h2 := abs_sub_abs_le_abs_sub J' J
  rw [abs_sub_comm J' J] at h2
  have h3 := abs_sub_le v J' J
  rw [abs_sub_comm J' J] at h3
  have n := abs_nonneg J'
  norm_num at hv h1 h2 h3 ⊢; linarith only [hv, h1, h2, h3, n]

/-! ## The rows -/

/-- The check of the row `i`; `n` is, for a row with a zero of the function, `⌊2^23·c/π⌋`. -/
def rChk (T : List (BitVec 64)) (i : ℕ) (P : Cell × ℕ) : Bool :=
  let C := P.1
  let n := P.2
  cenOK 60 C.a C.j && decide (C.g = 40) && decide (C.lo = (2 * i - 1) * 2 ^ 39 - (if i = 1 then 0 else 1)) &&
  decide (C.hi = (2 * i + 1) * 2 ^ 39 + 1) && decide (1 ≤ i) && decide (C.a ≤ (i + 1) * 2 ^ C.j) && decide (i * 2 ^ C.j ≤ C.a + 2 ^ C.j) &&
  decide (2 ^ 100 ≤ C.E) && decide (2 ^ C.s ≤ 4 * (C.b.natAbs + C.w.natAbs)) &&
  (!C.z || decide (C.μ ≤ 31) && decide (4 ≤ i) &&
    decide ((n : ℚ) * Mathri.Real.piHi / 2 ^ 23 + 2 / 2 ^ C.μ ≤ mkRat C.a (2 ^ C.j)) &&
    decide (mkRat C.a (2 ^ C.j) + 2 / 2 ^ C.μ ≤ ((n : ℚ) + 1) * Mathri.Real.piLo / 2 ^ 23)) &&
  rowChk₀ 140 true T i (cenJ 140 60 C.j C.a) C

/-- No binary32 `a ≥ 1` has `πa` near `c`. -/
theorem away_c {c d : ℝ} {n : ℕ} (h1 : (n : ℝ) * Real.pi / 2 ^ 23 + d ≤ c) (h2 : c + d ≤ ((n : ℝ) + 1) * Real.pi / 2 ^ 23)
    {x : Binary32} (hx : F32.Fin32 x) (h : 1 ≤ |F32.val x|) : d ≤ |Real.pi * |F32.val x| - c| := by
  obtain ⟨j, hj⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 0 (by rw [zpow_zero]; exact h)
  have e : |F32.val x| = ((|j| : ℤ) : ℝ) / 2 ^ 23 := by
    rw [hj, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((0 : ℤ) - 23)), Int.cast_abs]; norm_num; ring
  have hp := Real.pi_pos
  rw [e]
  rcases le_or_gt |j| (n : ℤ) with hn | hn
  · have h' : ((|j| : ℤ) : ℝ) ≤ n := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_left h' hp.le
    refine le_trans ?_ (neg_le_abs _)
    linarith only [h1, this]
  · have h' : (n : ℝ) + 1 ≤ ((|j| : ℤ) : ℝ) := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_left h' hp.le
    refine le_trans ?_ (le_abs_self _)
    linarith only [h2, this]

/-- No binary32 `a` has `πa` near `1/2`. -/
theorem half_gap {x : Binary32} (hx : F32.Fin32 x) :
    Real.pi * |F32.val x| ≤ 1 / 2 - 1 / 2 ^ 27 ∨ 1 / 2 + 1 / 2 ^ 27 ≤ Real.pi * |F32.val x| := by
  have p4 := Real.pi_lt_d20
  have p3 := Real.pi_gt_d20
  rcases lt_or_ge |F32.val x| (2 ^ (-3 : ℤ)) with hc | h8
  · refine .inl ?_
    have := mul_le_mul p4.le hc.le (abs_nonneg _) (by norm_num)
    norm_num at this ⊢; linarith only [this]
  obtain ⟨j, hj⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-3) h8
  have e : |F32.val x| = ((|j| : ℤ) : ℝ) / 2 ^ 26 := by
    rw [hj, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((-3 : ℤ) - 23)), Int.cast_abs]; norm_num; ring
  rw [e]
  rcases le_or_gt |j| 10680707 with hj' | hj'
  · have h' : ((|j| : ℤ) : ℝ) ≤ 10680707 := by exact_mod_cast hj'
    have := mul_le_mul p4.le h' (by positivity) (by norm_num)
    refine .inl ?_
    norm_num at this ⊢; linarith only [this]
  · have h' : (10680708 : ℝ) ≤ ((|j| : ℤ) : ℝ) := by exact_mod_cast hj'
    have := mul_le_mul p3.le h' (by norm_num) Real.pi_pos.le
    refine .inr ?_
    norm_num at this ⊢; linarith only [this]

/-- What the table has to give at `πa`. -/
def RowsOK (T : List (BitVec 64)) : Prop :=
  13 * 25 ≤ T.length ∧ zeroOK 1 T = true ∧ ∀ i, 1 ≤ i → i < 25 → ∃ P, rChk T i P = true

/-- The row of zero, from `z`. -/
theorem zeroZ_ok (m : Mode) (fma : Bool) {T : List (BitVec 64)} (hT : 13 * 25 ≤ T.length) (h : zeroOK 1 T = true) {r : BitVec 32}
    (hr : r.toNat = 13 * 0) :
    (Fin64 (rwF T r 0) ∧ val (rwF T r 0) = 0) ∧ ∀ {z : Binary64}, Fin64 z → 0 ≤ val z → val z ≤ 1 / 2 → Fin64 (rowZV m fma T r z) ∧
      |val (rowZV m fma T r z) - jR 1 (val z)| ≤ 1 / 2 ^ 26 * |jR 1 (val z)| + 1 / 2 ^ 190 ∧ 7 / 16 * val z ≤ |jR 1 (val z)| := by
  simp only [zeroOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc, hf⟩, hw⟩, hl⟩, hp⟩ := h
  obtain ⟨fc, vc⟩ := of_decodes hc
  obtain ⟨ff, vf⟩ := of_decodes hf
  rw [Rat.cast_zero] at vc
  refine ⟨by rw [rwF_eq hT (by norm_num) (by norm_num) (by norm_num) hr]; exact ⟨fc, vc⟩, fun {z} fz h0 h1 => ?_⟩
  obtain ⟨w1, -, w3⟩ := wordsOK_spec hw
  have hA : absF (fls (rowC T 0)) ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 120)
    rw [w3, mul_one]; exact_mod_cast hl
  have vf' : val (ExecFloat.Binary.ofNatBits (rwW T 0 1) : Binary64) = 0 := by rw [vf]; norm_num
  have e := rowZ_err m fma ff fz w1 (by simp [fls, rowC]) (hA.trans (by norm_num)) (by rw [vf']; norm_num)
    (by rw [abs_of_nonneg h0]; linarith only [h1])
  rw [rowZV_eq m fma hT (by norm_num) (by norm_num) hr]
  refine ⟨e.1, ?_⟩
  have e2 := e.2
  rw [vf', abs_of_nonneg h0, ← rl_pv hw, abs_zero, zero_div, add_zero, zero_add] at e2
  have hA' : val z * ((absF (fls (rowC T 0)) + 1) / 2 ^ 44) ≤ val z * (1 / 2 ^ 43) := by
    refine mul_le_mul_of_nonneg_left ?_ h0
    norm_num; linarith only [hA]
  have k1 := jz_near hp h0 h1
  have k2 := jz_low (n := 1) le_rfl h0 h1
  simp only [one_ne_zero, ite_false, pow_one] at k1 k2
  generalize val (rowZ m fma (ExecFloat.Binary.ofNatBits (rwW T 0 1)) (fls (rowC T 0)) z) = V at e2 ⊢
  rw [show jR 1 (val z) = val z * (BesselI.E (ic 1) (-(val z ^ 2 / 4)) / 2) by rw [jR_one]; ring, abs_mul, abs_of_nonneg h0,
    abs_of_nonneg (a := BesselI.E (ic 1) (-(val z ^ 2 / 4)) / 2) (by linarith only [k2])]
  have t := abs_sub_le V (val z * Mathri.Real.pv (rl (rowC T 0)) (val z)) (val z * (BesselI.E (ic 1) (-(val z ^ 2 / 4)) / 2))
  rw [← mul_sub, abs_mul, abs_of_nonneg h0] at t
  have m1 := mul_le_mul_of_nonneg_left k1 h0
  have m2 := mul_le_mul_of_nonneg_left k2 h0
  constructor <;> linarith only [e2, m1, m2, t, hA', h0]

/-- `lowC` against the distance. -/
theorem low_ok {C : Cell} (hs : 2 ^ C.s ≤ 4 * (C.b.natAbs + C.w.natAbs)) (hμ : C.z = true → C.μ ≤ 31) {z : ℝ} (z4 : |z| ≤ 4)
    (hz : C.z = true → 1 ≤ |z| * 2 ^ C.μ) : |z| / 2 ^ 47 + 3 / 2 ^ 74 ≤ 2 / 5 / 2 ^ 40 * lowC C z := by
  unfold lowC
  split_ifs with h
  · have h1 := hz h
    have h2 : (2 : ℝ) ^ C.μ ≤ 2 ^ 31 := pow_le_pow_right₀ one_le_two (hμ h)
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg z))
    norm_num at h3 ⊢; linarith only [h3]
  · have h1 : (2 : ℝ) ^ C.s ≤ 4 * ((C.b.natAbs + C.w.natAbs : ℕ) : ℝ) := by exact_mod_cast hs
    have h2 : 1 / 4 ≤ ((C.b.natAbs + C.w.natAbs : ℕ) : ℝ) / 2 ^ C.s := by
      rw [le_div_iff₀ (by positivity)]; linarith only [h1]
    norm_num at h2 ⊢; linarith only [h2, z4]

/-- **`J_1(πa)` below `31/4`.** -/
theorem rowJ_ok (m : Mode) (fma : Bool) {D : Dt} (hD : RowsOK D.T) {x : Binary32} (hx : F32.Fin32 x) {a : Binary64} (fa : Fin64 a)
    (va : val a = |F32.val x|) (h0 : 1 / 2 ^ 30 ≤ val a) (h1 : val a < 31 / 4) {ix : Binary64 → BitVec 32}
    (hix : ∀ s : Binary64, Fin64 s → 0 ≤ val s → val s < 49 / 2 - 1 / 2 ^ 10 → ∃ i < 25, (ix s).toNat = 13 * i ∧
      (i : ℝ) - 1 / 2 - 1 / 2 ^ 41 ≤ val s ∧ val s ≤ i + 1 / 2 + 1 / 2 ^ 41) :
    Fin64 (rowJ m fma D ix a) ∧ |val (rowJ m fma D ix a) - jR 1 (Real.pi * val a)| ≤
      147 / 100 / 2 ^ 26 * |jR 1 (Real.pi * val a)| + 1 / 2 ^ 189 := by
  obtain ⟨hT, hZ, hR⟩ := hD
  have p4 := Real.pi_lt_d20
  have p3 := Real.pi_gt_three
  have X0 : 0 < Real.pi * val a := by positivity
  have Xb : Real.pi * val a ≤ 24.4 := by
    have := mul_le_mul p4.le h1.le (by linarith only [h0]) (by norm_num)
    norm_num at this ⊢; linarith only [this]
  have Xl : 3 / 2 ^ 30 ≤ Real.pi * val a := by
    have := mul_le_mul p3.le h0 (by norm_num) Real.pi_pos.le
    linarith only [this]
  have ze := fun (c : Binary64) (fc : Fin64 c) (hc : |val c| ≤ 100) => z_err m hx fa va (h1.le.trans (by norm_num)) fc hc
  unfold rowJ
  dsimp only at ze ⊢
  set p := mul64M m a (ExecFloat.Binary.ofNatBits wP1)
  set t := mul64M m a (ExecFloat.Binary.ofNatBits wP2)
  have o1 := p1_ok
  obtain ⟨-, fs, es⟩ := ze (ExecFloat.Binary.ofNatBits wP1) o1.1 (by rw [o1.2, p1]; push_cast; norm_num)
  obtain ⟨es1, es2⟩ := abs_le.1 es
  have s0 : 0 ≤ val (add64M m p t) := by norm_num at es1 Xl ⊢; linarith only [es1, Xl]
  obtain ⟨i, hi, hr, l, u⟩ := hix _ fs s0 (by norm_num at es2 Xb ⊢; linarith only [es2, Xb])
  set r := ix (add64M m p t)
  have gap := half_gap hx
  rw [← va] at gap
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · obtain ⟨⟨fc, vc⟩, key⟩ := zeroZ_ok m fma hT hZ hr
    obtain ⟨⟨fz, ez⟩, -⟩ := ze _ fc (by rw [vc]; norm_num)
    rw [vc, zero_add] at ez
    have X1 : Real.pi * val a ≤ 1 / 2 - 1 / 2 ^ 27 := by
      rcases gap with g | g
      · exact g
      · push_cast at u; norm_num at g es1 u; linarith only [g, es1, u]
    set z := add64M m (sub64M m p (rwF D.T r 0)) t
    have z2 : |val z| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub (val z) (Real.pi * val a)
      rw [abs_sub_comm (val z), abs_of_pos X0] at this
      linarith only [this, ez, X1]
    obtain ⟨ez1, ez2⟩ := abs_le.1 ez
    have z0 : 1 / 2 ^ 30 ≤ val z := by
      rcases abs_cases (val z) with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [c1] at ez2 <;> linarith only [ez2, Xl, c2]
    rw [abs_of_nonneg (le_trans (by positivity) z0)] at ez ez1 z2
    obtain ⟨f, k, low⟩ := key fz (le_trans (by positivity) z0) (by linarith only [ez1, X1, z2])
    refine ⟨f, to_X (z := val z) (l := 7 / 16 * val z * 2 ^ 14) k ((j1_lip X0 (lt_of_lt_of_le (by positivity) z0)).trans ?_)
      (by rw [mul_div_cancel_right₀ _ (by positivity)]; exact low) ?_⟩
    · rw [abs_of_nonneg (le_trans (by positivity) z0)]; linarith only [ez]
    · rw [abs_of_nonneg (le_trans (by positivity) z0)]; linarith only [z0]
  · obtain ⟨⟨C, n⟩, h⟩ := hR i i0 hi
    simp only [rChk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, -⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
    obtain ⟨fc, vc⟩ := row_c h11
    rw [← rwF_eq hT (by norm_num) hi (by norm_num) hr] at fc vc
    have j0 : (0 : ℝ) < 2 ^ C.j := by positivity
    have c1 : (C.a : ℝ) / 2 ^ C.j ≤ i + 1 := by rw [div_le_iff₀ j0]; exact_mod_cast h6
    have c2 : (i : ℝ) - 1 ≤ C.a / 2 ^ C.j := by
      rw [le_div_iff₀ j0, sub_mul, one_mul, sub_le_iff_le_add]; exact_mod_cast h7
    have i24 : (i : ℝ) ≤ 24 := by exact_mod_cast Nat.le_of_lt_succ hi
    have i1 : (1 : ℝ) ≤ i := by exact_mod_cast i0
    obtain ⟨⟨fz, ez⟩, -⟩ := ze _ fc (by rw [vc, abs_of_nonneg (by positivity)]; linarith only [c1, i24])
    rw [vc] at ez
    set z := add64M m (sub64M m p (rwF D.T r 0)) t
    set c : ℝ := C.a / 2 ^ C.j
    have d2 : |Real.pi * val a - c| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [es1, es2, l, u, c1, c2]
    have z4 : |val z| ≤ 4 := by
      have := abs_sub_abs_le_abs_sub (val z) (Real.pi * val a - c)
      rw [abs_sub_comm (val z), show Real.pi * val a - c - val z = Real.pi * val a - (c + val z) by ring] at this
      linarith only [this, ez, d2]
    have ez' : |Real.pi * val a - (c + val z)| ≤ 1 / 2 ^ 47 := ez.trans (by linarith only [z4])
    obtain ⟨g1, g2⟩ := abs_le.1 ez'
    have lo : (C.lo : ℝ) / 2 ^ C.g ≤ c + val z := by
      rw [h3, h4]
      by_cases i1' : i = 1
      · subst i1'
        have X1 : 1 / 2 + 1 / 2 ^ 27 ≤ Real.pi * val a := by
          rcases gap with g | g
          · push_cast at l; linarith only [g, es2, l]
          · exact g
        norm_num at X1 g2 ⊢; linarith only [X1, g2]
      · have j1 : 1 ≤ 2 * i - 1 := by omega
        have j2 : 1 ≤ (2 * i - 1) * 2 ^ 39 := by omega
        rw [ite_eq_right i1', Nat.cast_sub j2]
        push_cast [show 1 ≤ 2 * i by omega]
        rw [div_le_iff₀ (by positivity)]; linarith only [g2, es2, l]
    have hi' : c + val z ≤ (C.hi : ℝ) / 2 ^ C.g := by
      rw [h3, h5, le_div_iff₀ (by positivity)]; push_cast; linarith only [g1, es1, u]
    have hz : C.z = true → 1 ≤ |val z| * 2 ^ C.μ := fun hc => by
      rcases h10 with h | ⟨⟨⟨m1, m2⟩, m3⟩, m4⟩
      · rw [h] at hc; exact absurd hc (by decide)
      · have m2' : (4 : ℝ) ≤ i := by exact_mod_cast m2
        have a1 : 1 ≤ val a := by
          by_contra hh
          have := mul_le_mul p4.le (not_le.1 hh).le (by linarith only [h0]) (by norm_num)
          norm_num at this es2; linarith only [this, es2, l, m2']
        have n1 := (Rat.cast_le (K := ℝ)).2 m3
        have n2 := (Rat.cast_le (K := ℝ)).2 m4
        rw [Rat.cast_add, mkRat_real] at n1 n2
        push_cast at n1 n2
        have q1 := mul_le_mul_of_nonneg_left Mathri.Real.lt_piHi.le (Nat.cast_nonneg (α := ℝ) n)
        have q2 := mul_le_mul_of_nonneg_left Mathri.Real.piLo_lt.le (by positivity : (0 : ℝ) ≤ n + 1)
        have aw := away_c (c := c) (d := 2 / 2 ^ C.μ) (n := n) (by linarith only [n1, q1]) (by linarith only [n2, q2]) hx (va ▸ a1)
        rw [← va] at aw
        have m5 : 1 / 2 ^ 31 ≤ 1 / (2 : ℝ) ^ C.μ :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two m1)
        have t1 := abs_sub_abs_le_abs_sub (Real.pi * val a - c) (val z)
        rw [show Real.pi * val a - c - val z = Real.pi * val a - (c + val z) by ring] at t1
        have t2 : 1 / (2 : ℝ) ^ C.μ ≤ |val z| := by
          rw [show 2 / (2 : ℝ) ^ C.μ = 2 * (1 / 2 ^ C.μ) by ring] at aw
          linarith only [aw, t1, ez', m5]
        rwa [div_le_iff₀ (by positivity)] at t2
    obtain ⟨i0', i1'⟩ := cenJ_ok (P := 140) h2
    obtain ⟨f, k, low⟩ := rowZ_ok m fma hT (by norm_num) hi hr h11 sol_j i0' i1' fz rfl lo hi' hz
    have X' : 0 < c + val z := by linarith only [g2, X0, c2, i1, es2, l]
    have k' : |val (rowZV m fma D.T r z) - jR 1 (c + val z)| ≤ 1 / 2 ^ 26 * |jR 1 (c + val z)| + 1 / 2 ^ 190 :=
      k.trans (le_add_of_nonneg_right (by positivity))
    refine ⟨f, to_X (z := val z) (l := lowC C (val z)) k' ((j1_lip X0 X').trans (by linarith only [ez])) ?_
      (low_ok h9 (fun hc => ?_) z4 hz)⟩
    · refine le_trans ?_ low
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by unfold lowC; split_ifs <;> positivity)
      have : (2 : ℝ) ^ 100 ≤ C.E := by exact_mod_cast h8
      rw [le_div_iff₀ (by positivity), show (1 : ℝ) / 2 ^ 14 * 2 ^ 140 = 2 ^ 100 * 2 ^ 26 by norm_num]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    · rcases h10 with h | h
      · rw [h] at hc; exact absurd hc (by decide)
      · exact h.1.1.1

end Mathri.Special.Jincpi.F32
