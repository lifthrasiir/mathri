/-
A row of the binary64 `trigamma` (docs/trigamma.md), with FMA or without: the kernel `Mathri.Erf.rowKerF` on the words of
the row against `ψ₁(c + z)`, `c = a/2^t` its center, from a check by computation (`cellOK`), and the row of an argument
(`cell_spec`). The arguments are split as in `Mathri.Special.Digamma.F64.Cells`.
-/
module

public import Mathri.Special.Digamma.F64.Cells
public import Mathri.Special.Trigamma.Tay

@[expose] public section

namespace Mathri.Special.Trigamma.F64

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Atan Mathri.Erf Mathri.Special.F64 Mathri.Poly FloatLib.Floats
open Mathri.Special.Digamma.F64 (RowCert zAV zAV_good rngOK row_of rowR rowWs dW dK)

set_option exponentiation.threshold 2000

/-- The polynomial and the constant of a row: `C.y ≈ 2^120·ψ₁(c)`. -/
def polyOK (ws : List ℕ) (C : RowCert) : Bool :=
  tayOK C.t C.a 48 C.b C.s C.Z C.z && rowTayOK ws (coefs 2 (-1) C.Z) C.s C.u C.v C.E1 &&
    hzNear 120 C.t C.a 48 2 C.y (2 ^ 56) &&
    decide (ws.length = 12) && isFinW (ws.getD 10 0) && isFinW (ws.getD 11 0) &&
    decide (C.u + C.v ≤ C.b) && decide (C.v - C.u ≤ C.b) && decide (C.b ≤ 2 ^ C.s ∧ C.s ≤ 256)

/-- The error of the constant. -/
def errC (ws : List ℕ) (C : RowCert) : ℚ :=
  |dq (ws.getD 10 0) + dq (ws.getD 11 0) - C.y / 2 ^ 120| + 1 / 2 ^ 64

/-- The error of the polynomial, relative to `|z|`. -/
def errP (C : RowCert) : ℚ := C.E1 / 2 ^ 160 + 8 / 2 ^ 64

/-- The check of a row. -/
def rowOK (ws : List ℕ) (C : RowCert) : Bool :=
  polyOK ws C && rowKerOK2 rowCfg (zAV C.s C.b 112) (zAV C.s C.b 112) ws 0 C.Er C.Lm &&
    decide ((C.Er : ℚ) / 2 ^ 256 + errC ws C + C.b / 2 ^ C.s * errP C ≤ C.E / 2 ^ 100) &&
    decide (C.Lm ≤ 2 ^ 248) &&
    decide ((C.lo : ℚ) / 2 ^ 100 + 1 / 2 ^ 64 + pabs (rowPoly ws) (C.b / 2 ^ C.s) + C.b / 2 ^ C.s * errP C ≤ (C.y : ℚ) / 2 ^ 120)

theorem polyOK_spec {ws : List ℕ} {C : RowCert} (h : polyOK ws C = true) {z : Binary64}
    (h1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s) :
    ws.length = 12 ∧ |val z| ≤ (C.b : ℝ) / 2 ^ C.s ∧ |val z| ≤ 1 ∧
      |wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z) - psi1 ((C.a : ℝ) / 2 ^ C.t + val z)| ≤
        errC ws C + |val z| * errP C ∧
      |psi1 ((C.a : ℝ) / 2 ^ C.t) - C.y / 2 ^ 120| ≤ 1 / 2 ^ 64 ∧
      |psi1 ((C.a : ℝ) / 2 ^ C.t + val z) - psi1 ((C.a : ℝ) / 2 ^ C.t) - pv (rowPoly ws) (val z)| ≤ |val z| * errP C := by
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht, hr⟩, hy⟩, hl⟩, f0⟩, f1⟩, b1⟩, b2⟩, b3, -⟩ := h
  have hs : (0 : ℝ) < 2 ^ C.s := by positivity
  have b1' : (C.u : ℝ) + C.v ≤ C.b := by exact_mod_cast b1
  have b2' : (C.v : ℝ) - C.u ≤ C.b := by exact_mod_cast b2
  have b3' : (C.b : ℝ) ≤ 2 ^ C.s := by exact_mod_cast b3
  have hz : |val z| ≤ (C.b : ℝ) / 2 ^ C.s := by
    rw [abs_le, ← neg_div]
    exact ⟨(div_le_div_of_nonneg_right (by linarith only [b2']) hs.le).trans h1,
      h2.trans (div_le_div_of_nonneg_right b1' hs.le)⟩
  have hz1 : |val z| ≤ 1 := hz.trans (by rw [div_le_one hs]; exact b3')
  have k1 := tayOK_spec ht hz
  have k2 := rowTayOK_spec hr h1 h2
  have k3 := hzNear_spec hy
  have hfin : rowFin ws = true := by
    simp only [rowTayOK, Bool.and_eq_true] at hr; exact hr.1.1
  have eR : rowP ws (val z) (val z) = pv (rowPoly ws) (val z) := by
    have := rowP_eq hfin (z := val z) (σ := 1); rwa [one_mul, one_mul] at this
  rw [wv_dq f0, wv_dq f1, eR]
  have k3' : |psi1 ((C.a : ℝ) / 2 ^ C.t) - C.y / 2 ^ 120| ≤ 1 / 2 ^ 64 := k3.trans (by norm_num)
  have eC : ((errC ws C : ℚ) : ℝ) = |(dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) - C.y / 2 ^ 120| + 1 / 2 ^ 64 := by
    unfold errC; push_cast; ring
  have eP : ((errP C : ℚ) : ℝ) = (C.E1 : ℝ) / 2 ^ 160 + 8 / 2 ^ 64 := by unfold errP; push_cast; ring
  rw [eC, eP]
  set P := pv (rowPoly ws) (val z)
  set c := (C.a : ℝ) / 2 ^ C.t
  have k4 : |psi1 (c + val z) - psi1 c - P| ≤ |val z| * ((C.E1 : ℝ) / 2 ^ 160 + 8 / 2 ^ 64) := by
    rw [show psi1 (c + val z) - psi1 c - P = (psi1 (c + val z) - psi1 c - val z * (ev (coefs 2 (-1) C.Z) (val z) / 2 ^ 100)) -
      (P - val z * (ev (coefs 2 (-1) C.Z) (val z) / 2 ^ 100)) by ring, mul_add]
    refine (abs_sub _ _).trans ?_
    linarith only [k1, k2]
  refine ⟨hl, hz, hz1, ?_, k3', k4⟩
  rw [show (dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) + P - psi1 (c + val z) =
    (dq (ws.getD 10 0) + dq (ws.getD 11 0) - C.y / 2 ^ 120) - (psi1 c - C.y / 2 ^ 120) - (psi1 (c + val z) - psi1 c - P) by ring]
  refine (abs_sub _ _).trans ?_
  have := abs_sub ((dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) - C.y / 2 ^ 120) (psi1 c - C.y / 2 ^ 120)
  linarith only [this, k3', k4]

/-- **A row**: the pair `s + l` within `E/2^100` of `ψ₁(c + z)`. -/
theorem rowOK_spec (f : Bool) {ws : List ℕ} {C : RowCert} (h : rowOK ws C = true) {z : Binary64} (fz : Fin64 z)
    (hg : ∃ k : ℤ, val z * 2 ^ 112 = k)
    (h1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s) :
    Fin64 (rowKerF f ws z z).1 ∧ Fin64 (rowKerF f ws z z).2 ∧
      |val (rowKerF f ws z z).1 + val (rowKerF f ws z z).2 - psi1 ((C.a : ℝ) / 2 ^ C.t + val z)| ≤ C.E / 2 ^ 100 ∧
      |val (rowKerF f ws z z).2| ≤ 1 / 2 ^ 8 ∧ (C.lo : ℝ) / 2 ^ 100 ≤ psi1 ((C.a : ℝ) / 2 ^ C.t + val z) := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp, hk⟩, hE⟩, hL⟩, hlo⟩ := h
  have hs256 : C.s ≤ 256 := by
    simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2.2
  obtain ⟨hl, hz, hz1, k1, k2, k3⟩ := polyOK_spec hp h1 h2
  have g := zAV_good hs256 fz hz hg
  obtain ⟨fs, fl, r1, r2⟩ := kerF_close f rowCfg_ok (by norm_num) hl hk g g hz1
  rw [pow_zero, mul_one] at r1 r2
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at hE'
  have hP0 : (0 : ℝ) ≤ errP C := by unfold errP; push_cast; positivity
  have m1 := mul_le_mul_of_nonneg_right hz hP0
  have hPa := abs_pv_le (r := C.b / 2 ^ C.s) (s := val z) (by push_cast; exact hz) (rowPoly ws)
  have hL' : (C.Lm : ℝ) ≤ 2 ^ 248 := by exact_mod_cast hL
  refine ⟨fs, fl, ?_, r2.trans ?_, ?_⟩
  · rw [show ∀ a b p : ℝ, a + b - p = (a + b - (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z))) +
      (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z) - p) from fun a b p => by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [r1, k1, hE', m1]
  · refine (div_le_div_of_nonneg_right hL' (by positivity)).trans (by norm_num)
  · have hlo' := (Rat.cast_le (K := ℝ)).2 hlo
    push_cast at hlo'
    have t1 := (abs_le.1 k2).1
    have t2 := (abs_le.1 k3).1
    have t3 := (abs_le.1 hPa).1
    linarith only [t1, t2, t3, m1, hlo']

/-- The check of the row `j` of the table: `E` is below `2^-54` of the least value. -/
def cellOK (j : ℕ) (ws : List ℕ) (w12 w13 : ℕ) (C : RowCert) : Bool :=
  rowOK ws C && rngOK j w12 w13 C && decide (2 ^ 54 * C.E ≤ C.lo)

/-- The checks of all rows. -/
def RowsOK (T : List (BitVec 64)) : Prop := ∀ j < 64, ∃ C : RowCert,
  cellOK j (rowWs T j) (rwAt T (BitVec.ofNat 32 j <<< 4) 12) (rwAt T (BitVec.ofNat 32 j <<< 4) 13) C = true

/-- **The cell of `y`**: with its center `c`, `ψ₁(c + z)` for `c + z` near `y`. -/
theorem cell_spec (b : Bool) {T : List (BitVec 64)} (hT : RowsOK T) {y : Binary64} (fy : Fin64 y) (h1 : 1 ≤ val y)
    (h2 : val y < 16) : ∃ c : ℝ, Fin64 (dW T y 12) ∧ val (dW T y 12) = c ∧ Fin64 (dW T y 13) ∧ val (dW T y 13) = c - 1 ∧
      |val y - c| ≤ c / 20 ∧ 1 ≤ c ∧ c ≤ 17 ∧
      ∀ z : Binary64, Fin64 z → (∃ k : ℤ, val z * 2 ^ 112 = k) → |c + val z - val y| ≤ 1 / 2 ^ 41 →
        Fin64 (dK b T y z).1 ∧ Fin64 (dK b T y z).2 ∧ |val (dK b T y z).2| ≤ 1 / 2 ^ 8 ∧
          |val (dK b T y z).1 + val (dK b T y z).2 - psi1 (c + val z)| ≤ 1 / 2 ^ 54 * psi1 (c + val z) := by
  obtain ⟨j, hj, er, l1, l2, -⟩ := row_of fy h1 h2
  obtain ⟨C, hC⟩ := hT j hj
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨hr, hg⟩, hE⟩ := hC
  simp only [rngOK, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, f12⟩, f13⟩, v12⟩, v13⟩, u1⟩, u2⟩ := hg
  obtain ⟨g12, w12⟩ := of_decodes (decodes_dq f12)
  obtain ⟨g13, w13⟩ := of_decodes (decodes_dq f13)
  have hp : polyOK (rowWs T j) C = true := by
    simp only [rowOK, Bool.and_eq_true] at hr; exact hr.1.1.1.1
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨-, b1⟩, b2⟩, -, -⟩ := hp
  have hs : (0 : ℝ) < 2 ^ C.s := by positivity
  have ht : (0 : ℝ) < 2 ^ C.t := by positivity
  have a1' : 20 * ((C.b : ℝ) * 2 ^ C.t) ≤ C.a * 2 ^ C.s := by exact_mod_cast a1
  have a2' : (2 : ℝ) ^ C.t ≤ C.a := by exact_mod_cast a2
  have b1' : (C.u : ℝ) + C.v ≤ C.b := by exact_mod_cast b1
  have b2' : (C.v : ℝ) - C.u ≤ C.b := by exact_mod_cast b2
  have u1' := (Rat.cast_le (K := ℝ)).2 u1
  have u2' := (Rat.cast_le (K := ℝ)).2 u2
  rw [v12] at w12; rw [v13] at w13
  push_cast at u1' u2' w12 w13
  norm_num only at u1' u2' l1 l2
  have hbc : (C.b : ℝ) / 2 ^ C.s ≤ (C.a : ℝ) / 2 ^ C.t / 20 := by
    rw [div_div, div_le_div_iff₀ hs (by positivity)]; linarith only [a1']
  have q1 : -((C.b : ℝ) / 2 ^ C.s) ≤ ((C.u : ℝ) - C.v) / 2 ^ C.s := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith only [b2']) hs.le
  have q2 : ((C.u : ℝ) + C.v) / 2 ^ C.s ≤ (C.b : ℝ) / 2 ^ C.s := div_le_div_of_nonneg_right b1' hs.le
  set c := (C.a : ℝ) / 2 ^ C.t with hc
  have hyc : |val y - c| ≤ c / 20 := by
    rw [abs_le]; constructor <;> linarith only [u1', u2', q1, q2, l1, l2, hbc]
  have hyc' := abs_le.1 hyc
  refine ⟨c, ?_, ?_, ?_, ?_, hyc, ?_, by linarith only [hyc'.1, h2], fun z fz hz hn => ?_⟩
  · unfold dW; rw [er]; exact g12
  · unfold dW; rw [er]; exact w12
  · unfold dW; rw [er]; exact g13
  · unfold dW; rw [er]; exact w13
  · rw [hc, le_div_iff₀ ht]; linarith only [a2']
  · obtain ⟨n1, n2⟩ := abs_le.1 hn
    obtain ⟨k1, k2, k3, k4, k5⟩ := rowOK_spec b hr fz hz (by linarith only [n1, u1', l1])
      (by linarith only [n2, u2', l2])
    unfold dK; rw [er]
    refine ⟨k1, k2, k4, k3.trans ?_⟩
    have hE' : (2 : ℝ) ^ 54 * C.E ≤ C.lo := by exact_mod_cast hE
    refine le_trans ?_ (mul_le_mul_of_nonneg_left k5 (by norm_num))
    linarith only [hE']

end Mathri.Special.Trigamma.F64
