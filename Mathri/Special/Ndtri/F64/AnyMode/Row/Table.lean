/-
The rows of `Mathri.Special.Erfinv.F64.Row.Table` in every rounding mode, with FMA: the same checks hold there, with
`2·2^-53` for the last rounding instead of `2^-53`, and, with all they bound `σ` times larger, for an argument `σ` times
as far from the true one.
-/
module

public import Mathri.Special.Ndtri.F64.AnyMode.Row.Rel
public import Mathri.Special.Erfinv.F64.Row.Table
import all Mathri.Special.Erfinv.F64.Row.Table
public import Mathri.Special.Erfinv.F64.Row.Data
import Mathri.Special.Erfinv.F64.Row.Cert
import Mathri.F64.Near
import Mathri.F64.Err
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Ndtri.F64.AnyMode.Row

open Mathri.IR (Mode)
open Mathri.Real Mathri.F64 Mathri.Erf Mathri.Special.Erfinv Mathri.Special.Erfinv.F64.Row FloatLib.Floats
  FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- The polynomial of the row `i` in the mode `m`. -/
def rowFM (m : Mode) (T H : List (BitVec 64)) (i : BitVec 64) (t : Binary64) : Binary64 :=
  let r := i.setWidth 32 <<< 3
  let s := i.setWidth 32 <<< 1
  fma64M m t (q9M m t (coefW T r 1) (coefW T r 2) (coefW T r 3) (coefW T r 4) (coefW T r 5) (coefW T r 6)
    (coefW T r 7) (coefW H s 0) (coefW H s 1)) (coefW T r 0)

/-- The program's row `i` at an argument within `d` of `X` gives `Y`, in every mode. -/
def RowAtM (T H : List (BitVec 64)) (i : ℕ) (r : ℚ) (d k : ℝ) (X Y : ℝ) : Prop :=
  0 < Y ∧ ∀ (m : Mode) (t : Binary64), Fin64 t → |val t| ≤ r → |val t - X| ≤ d →
    Fin64 (rowFM m T H (BitVec.ofNat 64 i) t) ∧ |val (rowFM m T H (BitVec.ofNat 64 i) t) - Y| ≤ k * u * Y

/-- The last step, in numbers. -/
private theorem close_num {W W' lo Y k σ U : ℝ} (hσ : 1 ≤ σ) (hk : 1 ≤ k) (hkσ : (k - 1) * σ ≤ 100) (hU : U = 1 / 2 ^ 53)
    (hW : W * (1 + U) ≤ (k - 1) * U * lo) (hW' : W' ≤ σ * W) (hlo : 0 < lo) (hY : lo ≤ Y) :
    2 * U * Y + W' * (1 + 2 * U) ≤ ((k - 1) * σ + 2 + 1 / 1000) * U * Y := by
  have U0 : 0 < U := by rw [hU]; positivity
  have g0 : 0 ≤ (k - 1) * σ := mul_nonneg (by linarith only [hk]) (by linarith only [hσ])
  have h1 := mul_le_mul_of_nonneg_left hW (by linarith only [hσ] : (0 : ℝ) ≤ σ)
  have h2 : σ * ((k - 1) * U * lo) ≤ (k - 1) * σ * (U * Y) := by
    rw [show σ * ((k - 1) * U * lo) = (k - 1) * σ * (U * lo) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY U0.le) g0
  have h3 : W' * (1 + 2 * U) ≤ (1 + U) * ((k - 1) * σ * (U * Y)) := by
    have a : W' * (1 + U) ≤ (k - 1) * σ * (U * Y) :=
      ((mul_le_mul_of_nonneg_right hW' (by linarith only [U0])).trans (le_of_eq (by ring))).trans (h1.trans h2)
    have b := mul_le_mul_of_nonneg_left a (by linarith only [U0] : 0 ≤ 1 + U)
    rcases le_or_gt 0 W' with k0 | k0
    · have c : 0 ≤ W' * (U * U) := by positivity
      linarith only [b, c]
    · have c : 0 ≤ (1 + U) * ((k - 1) * σ * (U * Y)) :=
        mul_nonneg (by linarith only [U0]) (mul_nonneg g0 (mul_nonneg U0.le (by linarith only [hlo, hY])))
      have d : W' * (1 + 2 * U) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg k0.le (by linarith only [U0])
      exact d.trans c
  have uy : 0 ≤ U * Y := mul_nonneg U0.le (by linarith only [hlo, hY])
  have h4 : U * ((k - 1) * σ) ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left hkσ U0.le
    rw [hU] at this ⊢; linarith only [this]
  have h5 := mul_le_mul_of_nonneg_right h4 uy
  linarith only [h3, h5]

theorem rowChkM_spec {T H : List (BitVec 64)} (hT : T.length = 2048) (hH : H.length = 512) {i : ℕ} (hi : i < 256)
    {r d k ε : ℚ} {Q : List ℚ} (h : rowChk T H i r d k Q ε = true) {σ : ℝ} (hσ : 1 ≤ σ) (hkσ : ((k : ℝ) - 1) * σ ≤ 100)
    {X Y : ℝ} (hX : |X| ≤ r) (hY : |pv Q X - Y| ≤ ε) :
    RowAtM T H i r (σ * d) (((k : ℝ) - 1) * σ + 2 + 1 / 1000) X Y := by
  simp only [rowChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨hw, hr0⟩, hr1⟩, hlo⟩, hk⟩, hM⟩, hB⟩ := h
  have hlo' : (0 : ℝ) < plow Q r - ε := by exact_mod_cast hlo
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr1' : (r : ℝ) ≤ 64 := by exact_mod_cast hr1
  have hr0' : 1 / 2 ^ 40 ≤ (r : ℝ) := by have := (Rat.cast_le (K := ℝ)).2 hr0; push_cast at this; exact this
  have hr : (0 : ℝ) ≤ r := le_trans (by positivity) hr0'
  have hl := plow_le hX Q
  obtain ⟨y1, y2⟩ := abs_le.1 hY
  have hY0 : (plow Q r : ℝ) - ε ≤ Y := by linarith only [hl, y2]
  have hYp : 0 < Y := hlo'.trans_le hY0
  refine ⟨hYp, fun m t ft ht hd => ?_⟩
  obtain ⟨hc, hc'⟩ := coef_eq hT hH hi
  have hv : ∀ k < 10, Fin64 (f64w (cw T H i k)) ∧ val (f64w (cw T H i k)) = dq (cw T H i k) := fun k hk =>
    of_decodes (decodes_dq (hw k hk).1)
  have hq : ∀ k < 10, |((dq (cw T H i k) : ℚ) : ℝ)| ≤ 2 ^ 300 := fun k hk => by
    have := (Rat.cast_le (K := ℝ)).2 (hw k hk).2; push_cast at this; exact this
  have hQ := q9M_rel m ft ht hr0' hr1' (c := fun k => f64w (cw T H i k)) (q := fun k => dq (cw T H i k)) hv hq
  have hrow : rowFM m T H (BitVec.ofNat 64 i) t = fma64M m t (q9M m t (f64w (cw T H i 1)) (f64w (cw T H i 2))
      (f64w (cw T H i 3)) (f64w (cw T H i 4)) (f64w (cw T H i 5)) (f64w (cw T H i 6)) (f64w (cw T H i 7))
      (f64w (cw T H i 8)) (f64w (cw T H i 9))) (f64w (cw T H i 0)) := by
    unfold rowFM
    simp only [hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num), hc 3 (by norm_num),
      hc 4 (by norm_num), hc 5 (by norm_num), hc 6 (by norm_num), hc 7 (by norm_num), hc' 0 (by norm_num),
      hc' 1 (by norm_num)]
  rw [hrow]
  rw [← rowM_eq] at hQ
  have hD := abs_pv_le_chebB (padd (rowP T H i) (psmul (-1) Q)) (a := -r) (b := r)
    (by have : (0 : ℚ) < 1 / 2 ^ 40 := by norm_num
        linarith only [this, hr0])
    (by push_cast; exact (abs_le.1 hX).1) (abs_le.1 hX).2
  have hD0 := (abs_nonneg _).trans hD
  rw [pv_padd, pv_psmul] at hD
  push_cast at hD
  have hL := abs_pv_sub_le ht hX (rowP T H i)
  have hL0 : (0 : ℝ) ≤ plip (rowP T H i) r := by exact_mod_cast plip_nonneg (by exact_mod_cast hr) _
  have hL' := hL.trans (mul_le_mul_of_nonneg_left hd hL0)
  have hE : |pv (rowP T H i) (val t) - Y| ≤ plip (rowP T H i) r * (σ * d) +
      chebB (padd (rowP T H i) (psmul (-1) Q)) (-r) r + ε := by
    have a1 := abs_sub_le (pv (rowP T H i) (val t)) (pv (rowP T H i) X) Y
    have a2 := abs_add_le (pv (rowP T H i) X + -1 * pv Q X) (pv Q X - Y)
    rw [show pv (rowP T H i) X + -1 * pv Q X + (pv Q X - Y) = pv (rowP T H i) X - Y by ring] at a2
    linarith only [a1, a2, hD, hL', hY]
  rw [rowP_eq T H i (val t)] at hE
  obtain ⟨f, e⟩ := lastM_near m ft ht hr1' hr hQ (by have := (Rat.cast_le (K := ℝ)).2 hM; push_cast at this; exact this)
    (hv 0 (by norm_num)).1 (hv 0 (by norm_num)).2 (hq 0 (by norm_num)) hE
  refine ⟨f, e.trans ?_⟩
  have hB' := (Rat.cast_le (K := ℝ)).2 hB
  push_cast at hB'
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by rw [u_eq]; norm_num
  have hε : (0 : ℝ) ≤ ε := (abs_nonneg _).trans hY
  have hM0 : (0 : ℝ) ≤ r * pabs (rowM T H i) r := mul_nonneg hr ((abs_nonneg _).trans hQ.2.1)
  rw [abs_of_pos hYp]
  refine close_num (W := plip (rowP T H i) r * d + chebB (padd (rowP T H i) (psmul (-1) Q)) (-r) r + ε +
    19 / 2 ^ 53 * (r * pabs (rowM T H i) r) + 1 / 2 ^ 200) hσ hk' hkσ hu ?_ ?_ hlo' hY0
  · rw [hu]; refine hB'.trans (le_of_eq ?_); ring
  · rw [hu]
    have s0 : 0 ≤ σ - 1 := by linarith only [hσ]
    have c1 := mul_nonneg s0 hD0
    have c2 := mul_nonneg s0 hε
    have c3 := mul_nonneg s0 hM0
    have c4 : 0 ≤ (σ - 1) * (1 / 2 ^ 200) := mul_nonneg s0 (by positivity)
    linarith only [c1, c2, c3, c4]

/-- The rows of the table, in every mode; near zero for an argument `1.63` times as far from the true one. -/
theorem rowM_u {i : ℕ} (hi : i < 168) {X : ℝ} (hX : |X| ≤ rr (16 + i)) :
    RowAtM Data.T Data.H i (rr (16 + i)) (dU (16 + i)) (4251 / 1000) X (erfcInv (cq (16 + i) + X)) := by
  obtain ⟨e, he, h⟩ := Cert.u i hi
  simp only [uOK, Bool.and_eq_true] at h
  have := rowChkM_spec (by decide +kernel) (by decide +kernel) (by omega) h.2 (σ := 1) le_rfl (by norm_num) hX
    (UCell.near he h.1 hX)
  rwa [one_mul, show (((13 / 4 : ℚ) : ℝ) - 1) * 1 + 2 + 1 / 1000 = 4251 / 1000 by push_cast; norm_num] at this

theorem rowM_s {i : ℕ} (h0 : 207 ≤ i) (h1 : i < 252) {X : ℝ} (hX : |X| ≤ rr (16 + i)) :
    RowAtM Data.T Data.H i (rr (16 + i)) (dS (16 + i)) (4251 / 1000) X
      (erfcInv (Real.exp (-(cq (16 + i) + X)))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h0
  obtain ⟨e, hD, hA, h⟩ := Cert.s k (by omega)
  simp only [sOK, Bool.and_eq_true] at h
  have := rowChkM_spec (by decide +kernel) (by decide +kernel) (by omega) h.2 (σ := 1) le_rfl (by norm_num) hX
    (TCell.near hD hA h.1 hX)
  rwa [one_mul, show (((13 / 4 : ℚ) : ℝ) - 1) * 1 + 2 + 1 / 1000 = 4251 / 1000 by push_cast; norm_num] at this

theorem rowM_c {j : ℕ} (hj : j ≤ 32) {z : ℝ} (hz0 : z ≠ 0) (hz : |z| ≤ 1 / 2)
    (hX : |z ^ 2 - (j : ℝ) / 128| ≤ (rc : ℝ)) :
    RowAtM Data.T Data.H (168 + j) rc (163 / 10 / 2 ^ 58) (3224 / 1000) (z ^ 2 - (j : ℝ) / 128) (erfInv z / z) := by
  have := rowChkM_spec (by decide +kernel) (by decide +kernel) (by omega) (Cert.c j hj) (σ := 163 / 100) (by norm_num)
    (by norm_num) hX (CCell.near (okC_of_cen F64.Cert.cen_ok) rfl j hz0 hz)
  rw [show (163 / 100 : ℝ) * (dC : ℚ) = 163 / 10 / 2 ^ 58 by unfold dC; push_cast; ring] at this
  obtain ⟨a, b⟩ := this
  refine ⟨a, fun m t ft h1 h2 => ?_⟩
  obtain ⟨f, e⟩ := b m t ft h1 h2
  refine ⟨f, e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) a.le)⟩
  norm_num

end Mathri.Special.Ndtri.F64.AnyMode.Row
