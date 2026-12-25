/-
The polynomials of the binary32 `dawson` kernel against `F`, as checks on rationals that a generated
certificate decides (`Mathri.Special.Dawson.F32.Cert`).

On the cell `i` of `7/16 ≤ x < 161/16`, of centre `c = (2i + 15)/32` and radius `1/32`, a Taylor
polynomial `T_i` of `F` at `c` (`dawT`, from a value `v_i ≈ F(c)` through the recurrence of
`F' = 1 - 2x·F`) links `F` to the polynomial `P_i` of the program:

* `linkOK`: the residual of `T_i` is below `2^-76` on the cell, and `T_i` meets `T_(i-1)` at their
  common end within `2^-76` (`T_0` the series of `F` at `7/16`). By `abs_poly_sub_le` cell after cell,
  `T_i` is within `(i + 1)·2^-75` of `F` (`tay_spec`);
* `polyOK`: `P_i`, evaluated by Horner's scheme in any mode, is within `2^-50·F` of `F`, and
  `F ≥ 1/64` (`poly_spec`).
-/
module

public import Mathri.Special.Dawson.Real
public import Mathri.Real.ErfK
public import Mathri.Erf.F32.Poly

@[expose] public section

namespace Mathri.Special.Dawson

open Mathri.Real Mathri.F64 FloatLib.Floats
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv)
open Mathri.Exp10m1 (hornerM hornerR hornerE)

/-- The value of a polynomial at a rational. -/
def pvQ : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, x => c + x * pvQ cs x

theorem pvQ_cast (x : ℚ) : ∀ p : List ℚ, ((pvQ p x : ℚ) : ℝ) = pv p x
  | [] => by simp [pvQ]
  | c :: cs => by simp only [pvQ, pv_cons]; push_cast; rw [pvQ_cast x cs]

/-- The Taylor coefficients `a_(j+1), …` (`m` of them) from `p = a_(j-1)`, `q = a_j`. -/
def dawTGo (c : ℚ) (k : ℕ) : ℕ → ℕ → ℚ → ℚ → List ℚ
  | 0, _, _, _ => []
  | m + 1, j, p, q =>
    let v := rdyK k ((-2 * c * q - 2 * p) / (j + 1))
    v :: dawTGo c k m (j + 1) q v

/-- The Taylor polynomial of degree 17 at `c`, from the value `v`, in multiples of `2^-110`. -/
def dawT (c v : ℚ) : List ℚ :=
  let a1 := rdyK 110 (1 - 2 * c * v)
  v :: a1 :: dawTGo c 110 16 1 v a1

/-- The centre of the cell `i`. -/
def ctr (i : ℕ) : ℚ := (2 * i + 15) / 32

/-- The Taylor polynomial of the cell `i`, from the values `V` in units of `2^-110`. -/
def tOf (V : List ℤ) (i : ℕ) : List ℚ := dawT (ctr i) (V.getD i 0 / 2 ^ 110)

/-- The value at the left end of the cell `i`, from the cell before it. -/
def leftV (V : List ℤ) : ℕ → ℚ
  | 0 => 7 / 16 * pvQ (smallL 25) (49 / 256)
  | i + 1 => pvQ (tOf V i) (1 / 32)

/-- The checks of `T_i`. -/
def linkOK (V : List ℤ) (i : ℕ) : Bool :=
  decide (pabs (dawResid (ctr i) (tOf V i)) (1 / 32) ≤ 1 / 2 ^ 76) &&
    decide (|pvQ (tOf V i) (-(1 / 32)) - leftV V i| ≤ 1 / 2 ^ 76)

private theorem small_end : 2 * |smallC 24| * (7 / 16 : ℚ) ^ (2 * 24 + 2) * (7 / 16) ≤ 1 / 2 ^ 77 := by
  decide +kernel

/-- **`T_i` against `F`.** -/
theorem tay_spec {V : List ℤ} : ∀ {i : ℕ}, (∀ j ≤ i, linkOK V j = true) → ∀ {h : ℝ}, |h| ≤ 1 / 32 →
    |pv (tOf V i) h - dawsonR (ctr i + h)| ≤ (i + 1) / 2 ^ 75 := by
  intro i
  induction i with
  | zero =>
    intro hok h hh
    have hk := hok 0 le_rfl
    simp only [linkOK, Bool.and_eq_true, decide_eq_true_eq] at hk
    have hs := abs_small_sub_le 24 (X := 7 / 16) (x := 7 / 16) (by norm_num) (by norm_num)
    have he := (Rat.cast_le (K := ℝ)).2 small_end
    have hl := (Rat.cast_le (K := ℝ)).2 hk.2
    simp only [leftV] at hl
    push_cast [pvQ_cast] at hl he hs
    rw [show ((7 : ℝ) / 16) ^ 2 = 49 / 256 by norm_num] at hs
    have h0 : |pv (tOf V 0) (-((1 / 32 : ℚ) : ℝ)) - dawsonR (ctr 0 - ((1 / 32 : ℚ) : ℝ))| ≤
        ((1 / 2 ^ 76 + 1 / 2 ^ 77 : ℚ) : ℝ) := by
      have e : (ctr 0 : ℝ) - ((1 / 32 : ℚ) : ℝ) = 7 / 16 := by unfold ctr; norm_num
      rw [e]
      have t := abs_sub_le (pv (tOf V 0) (-(1 / 32)))
        (7 / 16 * pv (smallL 25) (49 / 256)) (dawsonR (7 / 16))
      push_cast
      linarith only [t, hl, hs, he]
    have hb := abs_poly_sub_le (r := 1 / 32) (by unfold ctr; norm_num) hk.1 h0 (h := h)
      (by push_cast; exact hh)
    refine hb.trans ?_
    norm_num
  | succ i ih =>
    intro hok h hh
    have hk := hok (i + 1) le_rfl
    simp only [linkOK, Bool.and_eq_true, decide_eq_true_eq] at hk
    have hp := ih (fun j hj => hok j (by omega)) (h := 1 / 32) (by norm_num)
    have hl := (Rat.cast_le (K := ℝ)).2 hk.2
    simp only [leftV] at hl
    push_cast [pvQ_cast] at hl
    have h0 : |pv (tOf V (i + 1)) (-((1 / 32 : ℚ) : ℝ)) -
        dawsonR (ctr (i + 1) - ((1 / 32 : ℚ) : ℝ))| ≤
        (((i + 1) / 2 ^ 75 + 1 / 2 ^ 76 : ℚ) : ℝ) := by
      have e : (ctr (i + 1) : ℝ) - ((1 / 32 : ℚ) : ℝ) = ctr i + 1 / 32 := by
        unfold ctr; push_cast; ring
      rw [e]
      have t := abs_sub_le (pv (tOf V (i + 1)) (-(1 / 32))) (pv (tOf V i) (1 / 32))
        (dawsonR (ctr i + 1 / 32))
      push_cast
      linarith only [t, hl, hp]
    have hb := abs_poly_sub_le (r := 1 / 32) (by
      unfold ctr; push_cast
      have : (0 : ℚ) ≤ i := Nat.cast_nonneg i
      linarith only [this]) hk.1 h0 (h := h) (by push_cast; exact hh)
    refine hb.trans ?_
    push_cast
    have : (2 : ℝ) * (1 / 32) * (1 / 2 ^ 76) ≤ 1 / 2 ^ 76 := by norm_num
    have e2 : ((i : ℝ) + 1 + 1) / 2 ^ 75 = (i + 1) / 2 ^ 75 + 1 / 2 ^ 76 + 1 / 2 ^ 76 := by ring
    rw [e2]; linarith only [this]

/-- The bound of `|P_i(h) - F(c + h)|`, Horner's roundings included. -/
def polyErr (V : List ℤ) (ws : List ℕ) (i : ℕ) : ℚ :=
  hornerE (1 / 32) (ws.map dq) +
    pbnd (padd (ws.map dq) (psmul (-1) (tOf V i))) (-(1 / 32)) (2 * (1 / 32) / (4 : ℕ)) 4 + 1 / 2 ^ 67

/-- A lower bound of `F` on the cell. -/
def polyLo (V : List ℤ) (ws : List ℕ) (i : ℕ) : ℚ :=
  (ws.map dq).headD 0 - 1 / 32 * pabs (ws.map dq).tail (1 / 32) - polyErr V ws i

/-- The checks of `P_i`. -/
def polyOK (V : List ℤ) (ws : List ℕ) (i : ℕ) : Bool :=
  ws.all isFinW && decide (ws ≠ []) && (ws.map dq).all (fun q => decide (|q| ≤ 8)) &&
    decide (polyErr V ws i ≤ 1 / 2 ^ 50 * polyLo V ws i) && decide (1 / 64 ≤ polyLo V ws i)

/-- **A cell**, in any mode. -/
theorem poly_spec {V : List ℤ} {ws : List ℕ} {i : ℕ} (hi : i < 154)
    (hlink : ∀ j ≤ i, linkOK V j = true) (hok : polyOK V ws i = true) (m : IR.Mode) {h : Binary64}
    (hh : Fin64 h) (hr : |val h| ≤ 1 / 32) :
    Fin64 (hornerM m h ws) ∧
      |val (hornerM m h ws) - dawsonR (ctr i + val h)| ≤ 1 / 2 ^ 50 * dawsonR (ctr i + val h) ∧
      1 / 64 ≤ dawsonR (ctr i + val h) := by
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hfin, hne⟩, h8⟩, hb⟩, h64⟩ := hok
  have h8' : ∀ c ∈ ws.map dq, |c| ≤ 8 := fun c hc =>
    of_decide_eq_true (List.all_eq_true.1 h8 c hc)
  have hne' : ws.map dq ≠ [] := by simpa using hne
  have hr' : |val h| ≤ ((1 / 32 : ℚ) : ℝ) := by push_cast; exact hr
  obtain ⟨hf, he⟩ := Erf.hornerM_HornerErr m (R := 1 / 32) (by norm_num) (by norm_num) hh hr'
    (forall₂_dq hfin) h8' hne'
  rw [hornerR_eq_pv] at he
  have ht := tay_spec hlink hr
  have hi' : ((i : ℝ) + 1) / 2 ^ 75 ≤ 1 / 2 ^ 67 := by
    have : (i : ℝ) + 1 ≤ 154 := by exact_mod_cast hi
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (154 : ℝ) * 2 ^ 67 ≤ 1 * 2 ^ 75 := by norm_num
    have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 67)
    linarith only [this, h2]
  have hpb : |pv (padd (ws.map dq) (psmul (-1) (tOf V i))) (val h)| ≤
      pbnd (padd (ws.map dq) (psmul (-1) (tOf V i))) (-(1 / 32)) (2 * (1 / 32) / (4 : ℕ)) 4 := by
    obtain ⟨h1, h2⟩ := abs_le.1 hr
    refine abs_pv_le_pbnd _ (by norm_num) 4 (-(1 / 32)) ?_ ?_
    · push_cast; linarith only [h1]
    · push_cast; linarith only [h2]
  rw [pv_padd, pv_psmul] at hpb
  have hE : |val (hornerM m h ws) - dawsonR (ctr i + val h)| ≤ polyErr V ws i := by
    have t1 := abs_sub_le (val (hornerM m h ws)) (pv (ws.map dq) (val h)) (dawsonR (ctr i + val h))
    have t2 := abs_sub_le (pv (ws.map dq) (val h)) (pv (tOf V i) (val h)) (dawsonR (ctr i + val h))
    unfold polyErr
    push_cast at hpb he ⊢
    rw [neg_one_mul, ← sub_eq_add_neg] at hpb
    linarith only [t1, t2, he, hpb, ht, hi']
  have hlo : (polyLo V ws i : ℝ) ≤ dawsonR (ctr i + val h) := by
    obtain ⟨p0, tl, hpt⟩ : ∃ p0 tl, ws.map dq = p0 :: tl := by
      cases hw : ws.map dq with
      | nil => exact absurd hw hne'
      | cons a l => exact ⟨a, l, rfl⟩
    have hlo' : polyLo V ws i = p0 - 1 / 32 * pabs tl (1 / 32) - polyErr V ws i := by
      unfold polyLo; rw [hpt]; rfl
    have hP : |pv (ws.map dq) (val h) - dawsonR (ctr i + val h)| ≤ polyErr V ws i := by
      have t2 := abs_sub_le (pv (ws.map dq) (val h)) (pv (tOf V i) (val h))
        (dawsonR (ctr i + val h))
      have h0 : (0 : ℝ) ≤ hornerE (1 / 32) (ws.map dq) := (abs_nonneg _).trans he
      unfold polyErr
      push_cast at hpb h0 ⊢
      rw [neg_one_mul, ← sub_eq_add_neg] at hpb
      linarith only [t2, hpb, ht, hi', h0]
    have ht' := abs_pv_le hr' tl
    have hpv : pv (ws.map dq) (val h) = p0 + val h * pv tl (val h) := by rw [hpt]; rfl
    have hprod : |val h * pv tl (val h)| ≤ 1 / 32 * pabs tl (1 / 32) := by
      rw [abs_mul]; exact mul_le_mul hr ht' (abs_nonneg _) (by norm_num)
    rw [hlo']; push_cast
    rw [hpv] at hP
    have := neg_abs_le (val h * pv tl (val h))
    have := le_abs_self ((p0 : ℝ) + val h * pv tl (val h) - dawsonR (ctr i + val h))
    linarith
  have h64' := (Rat.cast_le (K := ℝ)).2 h64
  have hb' := (Rat.cast_le (K := ℝ)).2 hb
  push_cast at h64' hb'
  refine ⟨hf, hE.trans (hb'.trans ?_), h64'.trans hlo⟩
  exact mul_le_mul_of_nonneg_left hlo (by positivity)

end Mathri.Special.Dawson
