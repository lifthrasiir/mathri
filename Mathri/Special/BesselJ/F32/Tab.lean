/-
The table of the binary32 Bessel functions by rows of 13 words (`Mathri.Special.BesselJ.F32.rowV`): the check of a row against
balls of the functions at its center (`rowChk`, `row_ok`), the row of zero by the power series (`zeroOK`, `zero_ok`), and the
indices of the rows (`ixJ`, `ixY`).
-/
module

public import Mathri.Special.BesselJ.Row
public import Mathri.Special.BesselJ.F32.Row
public import Mathri.Special.BesselJ.Small
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EndsZ
import Mathri.F32.Word
import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Special.BesselJ.F32

open Mathri.IR Mathri.F64 Mathri.Poly Mathri.Real Mathri.Special.Ball Mathri.Special.RiemannZeta Mathri.Special.BesselI
  Mathri.Special.BesselK Mathri.Special.BesselK.F32
  Mathri.Special.BesselI.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The check of a row -/

/-- The word `k` of the row `i`, and the words of its coefficients. -/
def rwW (T : List (BitVec 64)) (i k : ℕ) : ℕ := (T.getD (13 * i + k) 0).toNat
def rowC (T : List (BitVec 64)) (i : ℕ) : List ℕ := (List.range 11).map fun k => rwW T i (k + 2)

/-- The row `i`, with the balls `F` of `f₀` and `f₁` at its center. -/
def rowChk₀ (K : ℕ) (o : Bool) (T : List (BitVec 64)) (i : ℕ) (F : B × B) (C : Cell) : Bool :=
  decodes (rwW T i 0) (mkRat C.a (2 ^ C.j)) && forceZ (wz K (rwW T i 1)) fun f => force ((rowC T i).map (wz K)) fun P =>
    wordsOK K [rwW T i 1] [f] && wordsOK K (rowC T i) P && decide (l1 P ≤ 2 ^ K * 2 ^ 20) && decide (f.natAbs ≤ 2 ^ K * 2 ^ 20) &&
    decide (K ≤ 190) && cellOK K o F.1 F.2 f P C

/-- The same, for arguments of the grid of `2^-24`. -/
def rowChk (K : ℕ) (o : Bool) (T : List (BitVec 64)) (i : ℕ) (F : B × B) (C : Cell) : Bool := rowChk₀ K o T i F C && gridOK C

theorem rwF_eq {T : List (BitVec 64)} {N i k : ℕ} (hT : 13 * N ≤ T.length) (hN : N ≤ 100) (hi : i < N) (hk : k < 13)
    {r : BitVec 32} (hr : r.toNat = 13 * i) : rwF T r k = ExecFloat.Binary.ofNatBits (rwW T i k) := by
  unfold rwF rwW
  rw [BitVec.toNat_add, hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 13 * i + k < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 13 * i + k < T.length)]

theorem rowV_eq (m : Mode) (fma : Bool) {T : List (BitVec 64)} {N i : ℕ} (hT : 13 * N ≤ T.length) (hN : N ≤ 100) (hi : i < N)
    {r : BitVec 32} (hr : r.toNat = 13 * i) (x : Binary64) : rowV m fma T r x =
      rowW m fma (ExecFloat.Binary.ofNatBits (rwW T i 0)) (ExecFloat.Binary.ofNatBits (rwW T i 1)) (fls (rowC T i)) x := by
  unfold rowV
  rw [rwF_eq hT hN hi (by norm_num) hr, rwF_eq hT hN hi (by norm_num) hr]
  congr 1
  rw [fls, rowC, List.map_map]
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  exact rwF_eq hT hN hi (by omega) hr

theorem rowZV_eq (m : Mode) (fma : Bool) {T : List (BitVec 64)} {N i : ℕ} (hT : 13 * N ≤ T.length) (hN : N ≤ 100) (hi : i < N)
    {r : BitVec 32} (hr : r.toNat = 13 * i) (z : Binary64) : rowZV m fma T r z =
      rowZ m fma (ExecFloat.Binary.ofNatBits (rwW T i 1)) (fls (rowC T i)) z := by
  unfold rowZV
  rw [rwF_eq hT hN hi (by norm_num) hr]
  congr 1
  rw [fls, rowC, List.map_map]
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  exact rwF_eq hT hN hi (by omega) hr

private theorem scale {K : ℕ} {u : ℝ} {n : ℕ} (h : 2 ^ K * u = n) (hn : n ≤ 2 ^ K * 2 ^ 20) : u ≤ 2 ^ 20 := by
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ K)
  rw [h]; exact_mod_cast hn

/-- The value of a word. -/
theorem word_val {K w : ℕ} {f : ℤ} (h : wordsOK K [w] [f] = true) :
    Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧ val (ExecFloat.Binary.ofNatBits w : Binary64) = f / 2 ^ K := by
  obtain ⟨w1, w2, -⟩ := wordsOK_spec h
  refine ⟨w1 _ (by simp [fls]), ?_⟩
  have := w2 0
  simp only [fls, pvF, ev, List.map_cons, List.map_nil, List.foldr_cons, zero_mul, add_zero] at this
  rw [eq_div_iff (by positivity)]; linarith only [this]

/-- A row from the distance `z` of its center, against the function at `X = c + z`; and a lower bound of the function there. -/
theorem rowZ_ok (m : Mode) (fma : Bool) {T : List (BitVec 64)} {N i K : ℕ} (hT : 13 * N ≤ T.length) (hN : N ≤ 100) (hi : i < N)
    {r : BitVec 32} (hr : r.toNat = 13 * i) {o : Bool} {F : B × B} {C : Cell} (h : rowChk₀ K o T i F C = true)
    {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) (i0 : In K F.1 (f₀ (C.a / 2 ^ C.j))) (i1 : In K F.2 (f₁ (C.a / 2 ^ C.j)))
    {z : Binary64} (fz : Fin64 z) {X : ℝ} (hX : X = C.a / 2 ^ C.j + val z) (h0 : (C.lo : ℝ) / 2 ^ C.g ≤ X)
    (h1 : X ≤ (C.hi : ℝ) / 2 ^ C.g) (hn : C.z = true → 1 ≤ |val z| * 2 ^ C.μ) :
    Fin64 (rowZV m fma T r z) ∧ |val (rowZV m fma T r z) - fnR o f₀ f₁ X| ≤ 1 / 2 ^ 26 * |fnR o f₀ f₁ X| ∧
      lowC C (val z) * (C.E * 2 ^ 26 / 2 ^ K) ≤ |fnR o f₀ f₁ X| := by
  simp only [rowChk₀, forceZ_eq, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, ⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  set f := wz K (rwW T i 1)
  set P := (rowC T i).map (wz K)
  obtain ⟨ff, vf⟩ := word_val h2
  obtain ⟨w1, w2, w3⟩ := wordsOK_spec h3
  have ez : X - C.a / 2 ^ C.j = val z := by rw [hX]; ring
  obtain ⟨z1, low, key⟩ := cell_spec h6 h7 hs i0 i1 h0 h1 (by rwa [ez]) (v := val (rowZV m fma T r z))
  rw [ez] at z1 key low
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  rw [rowZV_eq m fma hT hN hi hr] at key ⊢
  have e := rowZ_err m fma ff fz w1 (by simp [fls, rowC]) (scale w3 h4)
    (scale (n := f.natAbs) (by rw [vf, abs_div, abs_of_pos hK, Nat.cast_natAbs, Int.cast_abs]; field_simp) h5) z1
  refine ⟨e.1, key ?_, low⟩
  have ep : ∀ h, pvF (fls (rowC T i)) h = ev P h / 2 ^ K := fun h => by rw [eq_div_iff hK.ne', mul_comm]; exact w2 h
  have ea : absF (fls (rowC T i)) = l1 P / 2 ^ K := by rw [eq_div_iff hK.ne', mul_comm]; exact w3
  have := e.2
  rwa [vf, ep, ea] at this

/-- The center of a row. -/
theorem row_c {T : List (BitVec 64)} {i K : ℕ} {o : Bool} {F : B × B} {C : Cell} (h : rowChk₀ K o T i F C = true) :
    Fin64 (ExecFloat.Binary.ofNatBits (rwW T i 0) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (rwW T i 0) : Binary64) = C.a / 2 ^ C.j := by
  simp only [rowChk₀, Bool.and_eq_true] at h
  obtain ⟨fc, vc⟩ := of_decodes h.1
  rw [mkRat_real, Int.cast_natCast] at vc
  exact ⟨fc, by rw [vc]⟩

/-- **A row of the table.** -/
theorem row_ok (m : Mode) (fma : Bool) {T : List (BitVec 64)} {N i K : ℕ} (hT : 13 * N ≤ T.length) (hN : N ≤ 100) (hi : i < N)
    {r : BitVec 32} (hr : r.toNat = 13 * i) {o : Bool} {F : B × B} {C : Cell} (h : rowChk K o T i F C = true)
    {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) (i0 : In K F.1 (f₀ (C.a / 2 ^ C.j))) (i1 : In K F.2 (f₁ (C.a / 2 ^ C.j)))
    {x : Binary64} (fx : Fin64 x) (h0 : (C.lo : ℝ) / 2 ^ C.g ≤ val x) (h1 : val x ≤ (C.hi : ℝ) / 2 ^ C.g)
    (hn : ∃ n : ℤ, 2 ^ 24 * val x = n) :
    Fin64 (rowV m fma T r x) ∧ |val (rowV m fma T r x) - fnR o f₀ f₁ (val x)| ≤ 1 / 2 ^ 26 * |fnR o f₀ f₁ (val x)| := by
  simp only [rowChk, rowChk₀, forceZ_eq, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, ⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hg⟩ := h
  set f := wz K (rwW T i 1)
  set P := (rowC T i).map (wz K)
  obtain ⟨fc, vc⟩ := of_decodes hc
  rw [mkRat_real, Int.cast_natCast] at vc
  obtain ⟨ff, vf⟩ := word_val h2
  obtain ⟨w1, w2, w3⟩ := wordsOK_spec h3
  obtain ⟨z1, -, key⟩ := cell_spec h6 h7 hs i0 i1 h0 h1 (gridOK_spec hg hn) (v := val (rowV m fma T r x))
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  rw [rowV_eq m fma hT hN hi hr] at key ⊢
  have e := rowW_err m fma fc ff fx w1 (by simp [fls, rowC]) (scale w3 h4)
    (scale (n := f.natAbs) (by rw [vf, abs_div, abs_of_pos hK, Nat.cast_natAbs, Int.cast_abs]; field_simp) h5) (by rw [vc]; exact z1)
  refine ⟨e.1, key ?_⟩
  have ep : ∀ h, pvF (fls (rowC T i)) h = ev P h / 2 ^ K := fun h => by rw [eq_div_iff hK.ne', mul_comm]; exact w2 h
  have ea : absF (fls (rowC T i)) = l1 P / 2 ^ K := by rw [eq_div_iff hK.ne', mul_comm]; exact w3
  have := e.2
  rwa [vc, vf, ep, ea] at this

/-! ## The row of zero -/

/-- A polynomial in `z²` as one in `z`. -/
def inter : List ℚ → List ℚ
  | [] => []
  | c :: l => c :: 0 :: inter l

theorem pv_inter (z : ℝ) : ∀ l, pv (inter l) z = pv l (z ^ 2)
  | [] => by simp [inter]
  | c :: l => by simp only [inter, pv_cons, pv_inter z l]; push_cast; ring

/-- `J_n(x)/x^n` for `x ≤ 1`, by ten terms. -/
def jz (n : ℕ) : List ℚ := (List.range 10).map fun k => icQ n k * (-1 / 4) ^ k / 2 ^ n

theorem jz_ok {n : ℕ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : |E (ic n) (-(s / 4)) / 2 ^ n - pv (jz n) s| ≤ 1 / 2 ^ 50 := by
  have e : pv (jz n) s = (∑ k ∈ Finset.range 10, ic n k * (-(s / 4)) ^ k) / 2 ^ n := by
    rw [jz, pv_map_range, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [icQ, ic]; push_cast
    rw [show -(s / 4) = -1 / 4 * s by ring, mul_pow]; ring
  have t0 : 0 ≤ s / 4 := by positivity
  have t := E_tail (ic_small n) (-(s / 4)) (N := 10) (w := fun k => ic n k * (s / 4) ^ k)
    (fun k _ => by rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg t0, abs_of_pos (ic_pos n k)])
    (ic_half t0 (by push_cast; linarith only [h1]) n)
  have a : (s / 4) ^ 10 ≤ (1 / 4) ^ 10 := pow_le_pow_left₀ t0 (by linarith only [h1]) 10
  have b : ic n 10 ≤ 1 / 2 ^ 40 := by
    rw [ic, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    have h2 : (10 : ℕ).factorial * (10 : ℕ).factorial ≤ (10 : ℕ).factorial * (10 + n).factorial :=
      Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.le_add_right _ _))
    have h3 : 2 ^ 40 ≤ (10 : ℕ).factorial * (10 : ℕ).factorial := by decide +kernel
    exact_mod_cast h3.trans h2
  have c := mul_le_mul b a (by positivity) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 40)
  have p1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  rw [e, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n), div_le_iff₀ (by positivity)]
  refine t.trans ?_
  have : (1 : ℝ) / 2 ^ 50 * 1 ≤ 1 / 2 ^ 50 * 2 ^ n := mul_le_mul_of_nonneg_left p1 (by positivity)
  norm_num at c this ⊢; linarith only [c, this]

/-- The check of the row 0, `[0, 1/2]`, centered at 0. -/
def zeroOK (n : ℕ) (T : List (BitVec 64)) : Bool :=
  decodes (rwW T 0 0) 0 && decodes (rwW T 0 1) (1 - n : ℤ) && wordsOK 120 (rowC T 0) ((rowC T 0).map (wz 120)) &&
  decide (l1 ((rowC T 0).map (wz 120)) ≤ 2 ^ 120) &&
  decide (pabs (padd (if n = 0 then 1 :: rl (rowC T 0) else rl (rowC T 0)) (psmul (-1) (inter (jz n)))) (1 / 2) ≤ 1 / 2 ^ 30)

/-- `J_n(x) ≈ x^n·p(x)`. -/
theorem jz_near {n : ℕ} {p : List ℚ} (h : pabs (padd p (psmul (-1) (inter (jz n)))) (1 / 2) ≤ 1 / 2 ^ 30) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ 1 / 2) : |pv p x - E (ic n) (-(x ^ 2 / 4)) / 2 ^ n| ≤ 1 / 2 ^ 29 := by
  have a := (abs_pv_le (r := 1 / 2) (s := x) (by rw [abs_of_nonneg h0]; push_cast; exact h1) _).trans ((Rat.cast_le (K := ℝ)).2 h)
  rw [pv_padd, pv_psmul, pv_inter] at a
  have sq : x ^ 2 ≤ 1 := (pow_le_pow_left₀ h0 h1 2).trans (by norm_num)
  have b := jz_ok (n := n) (sq_nonneg x) sq
  have c := abs_sub (pv p x + ((-1 : ℚ) : ℝ) * pv (jz n) (x ^ 2)) (E (ic n) (-(x ^ 2 / 4)) / 2 ^ n - pv (jz n) (x ^ 2))
  rw [show pv p x + ((-1 : ℚ) : ℝ) * pv (jz n) (x ^ 2) - (E (ic n) (-(x ^ 2 / 4)) / 2 ^ n - pv (jz n) (x ^ 2)) =
    pv p x - E (ic n) (-(x ^ 2 / 4)) / 2 ^ n by push_cast; ring] at c
  push_cast at a
  refine c.trans ((add_le_add (by push_cast; exact a) b).trans ?_)
  norm_num

/-- `J_n(x)/x^n ≥ 7/16`. -/
theorem jz_low {n : ℕ} (hn : n ≤ 1) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : 7 / 16 ≤ E (ic n) (-(x ^ 2 / 4)) / 2 ^ n := by
  have sq0 : 0 ≤ x ^ 2 := sq_nonneg x
  have sq : x ^ 2 ≤ 1 / 4 := by have := pow_le_pow_left₀ h0 h1 2; norm_num at this ⊢; linarith only [this]
  obtain ⟨-, b1, -, b2, -, -⟩ := ser_bnd sq0 sq
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · have a := (abs_le.1 (n0_ok sq0 sq)).1; norm_num at a ⊢; linarith only [a, b1]
  · have a := (abs_le.1 (n1_ok sq0 sq)).1; norm_num at a ⊢; linarith only [a, b2]

/-- **The row of zero.** -/
theorem zero_ok (m : Mode) (fma : Bool) {n N : ℕ} (hn : n ≤ 1) {T : List (BitVec 64)} (hT : 13 * N ≤ T.length) (hN : N ≤ 100) (hi : 0 < N)
    {r : BitVec 32} (hr : r.toNat = 13 * 0) (h : zeroOK n T = true) {x : Binary64} (fx : Fin64 x) (h0 : 0 ≤ val x)
    (h1 : val x ≤ 1 / 2) : Fin64 (rowV m fma T r x) ∧
      |val (rowV m fma T r x) - jR n (val x)| ≤ 1 / 2 ^ 26 * |jR n (val x)| + 1 / 2 ^ 190 := by
  simp only [zeroOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc, hf⟩, hw⟩, hl⟩, hp⟩ := h
  obtain ⟨fc, vc⟩ := of_decodes hc
  obtain ⟨ff, vf⟩ := of_decodes hf
  rw [Rat.cast_zero] at vc
  obtain ⟨w1, -, w3⟩ := wordsOK_spec hw
  have hA : absF (fls (rowC T 0)) ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 120)
    rw [w3, mul_one]; exact_mod_cast hl
  have hn' : n = 0 ∨ n = 1 := by omega
  have f1 : |val (ExecFloat.Binary.ofNatBits (rwW T 0 1) : Binary64)| ≤ 1 := by
    rw [vf]; rcases hn' with rfl | rfl <;> norm_num
  have e := rowW_err m fma fc ff fx w1 (by simp [fls, rowC]) (hA.trans (by norm_num)) (f1.trans (by norm_num))
    (by rw [vc, sub_zero, abs_of_nonneg h0]; linarith only [h1])
  rw [rowV_eq m fma hT hN hi hr]
  refine ⟨e.1, ?_⟩
  have e2 := e.2
  rw [vc, sub_zero, vf, abs_of_nonneg h0, ← rl_pv hw] at e2
  have hA' : val x * ((absF (fls (rowC T 0)) + 1) / 2 ^ 44) ≤ val x * (1 / 2 ^ 43) := by
    refine mul_le_mul_of_nonneg_left ?_ h0
    norm_num; linarith only [hA]
  have k1 := jz_near hp h0 h1
  have k2 := jz_low hn h0 h1
  set V := val (rowW m fma (ExecFloat.Binary.ofNatBits (rwW T 0 0)) (ExecFloat.Binary.ofNatBits (rwW T 0 1)) (fls (rowC T 0)) x)
  rcases hn' with rfl | rfl
  · rw [jR_zero]
    simp only [ite_true, pv_cons, pow_zero, div_one] at k1 k2
    rw [abs_of_nonneg (a := E (ic 0) (-(val x ^ 2 / 4))) (by linarith only [k2])]
    have t := abs_sub_le V (((1 : ℚ) : ℝ) + val x * pv (rl (rowC T 0)) (val x)) (E (ic 0) (-(val x ^ 2 / 4)))
    norm_num at e2 k1 hA' t ⊢; linarith only [e2, k1, k2, t, hA', h1]
  · simp only [one_ne_zero, ite_false, pow_one] at k1 k2
    rw [show jR 1 (val x) = val x * (E (ic 1) (-(val x ^ 2 / 4)) / 2) by rw [jR_one]; ring, abs_mul, abs_of_nonneg h0,
      abs_of_nonneg (a := E (ic 1) (-(val x ^ 2 / 4)) / 2) (by linarith only [k2])]
    have t := abs_sub_le V (val x * pv (rl (rowC T 0)) (val x)) (val x * (E (ic 1) (-(val x ^ 2 / 4)) / 2))
    rw [← mul_sub, abs_mul, abs_of_nonneg h0] at t
    have m1 := mul_le_mul_of_nonneg_left k1 h0
    have m2 := mul_le_mul_of_nonneg_left k2 h0
    norm_num at e2 m1 hA' t ⊢; linarith only [e2, m1, m2, t, hA', h0]

end Mathri.Special.BesselJ.F32
