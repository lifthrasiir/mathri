/-
The rows of the binary64 `digamma` with the FMA-free kernel in any rounding mode (`Mathri.Erf.rowKerM`): `anyRowOK` bounds the
error of a row by computation, on the certificates of
`Mathri.Special.Digamma.F64.Cert` (`Mathri.Special.Digamma.F64.AnyMode.Cert`); `cellM_spec` is the row of an argument.
-/
module

public import Mathri.Special.Digamma.F64.AnyMode.Fn
public import Mathri.Special.Digamma.F64.Cert
public import Mathri.Erf.F64.AnyMode.NoFma.Check
import Mathri.Erf.F64.AnyMode.NoFma.Err

@[expose] public section

namespace Mathri.Special.Digamma.F64.AnyMode

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Atan Mathri.Erf FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The check of a row, whose center is not `3`: an error below `0.55/2^56`, and below `15/16/2^54` of the least value. Not for the row 7, of the zero of `ψ`. -/
def anyRowOK (ws : List ℕ) (C : RowCert) : Bool :=
  decide (32 * (C.b * 2 ^ C.t) ≤ C.a * 2 ^ C.s) && decide (C.a ≠ 3 * 2 ^ C.t) &&
  match nfKerB false rowCfg (zAV C.s C.b 112) (zAV C.s C.b 112) ws 0 with
  | none => false
  | some (Er, Lm) =>
    decide ((Er : ℚ) / 2 ^ 256 + errC ws C + C.b / 2 ^ C.s * errP C ≤ 11 / 20 / 2 ^ 56) &&
    decide (((Er : ℚ) / 2 ^ 256 + errC ws C + C.b / 2 ^ C.s * errP C ≤ 15 / 16 / 2 ^ 54 * (C.lo / 2 ^ 100) ∧ 2 ^ 88 ≤ C.lo)) &&
    decide (Lm ≤ 2 ^ 206)

/-- The checks of all rows. -/
def RowsAny (T : List (BitVec 64)) : Prop := ∀ j < 64, j ≠ 7 → ∃ C : RowCert, rowOK (rowWs T j) C = true ∧
  rngOK j (rwAt T (BitVec.ofNat 32 j <<< 4) 12) (rwAt T (BitVec.ofNat 32 j <<< 4) 13) C = true ∧ anyRowOK (rowWs T j) C = true

/-- The certificates. -/
def certs : List RowCert := [Cert.Rows0.C0, Cert.Rows0.C1, Cert.Rows0.C2, Cert.Rows0.C3, Cert.Rows0.C4, Cert.Rows0.C5, Cert.Rows0.C6, Cert.Rows0.C7, Cert.Rows1.C8, Cert.Rows1.C9, Cert.Rows1.C10, Cert.Rows1.C11, Cert.Rows1.C12, Cert.Rows1.C13, Cert.Rows1.C14, Cert.Rows1.C15, Cert.Rows2.C16, Cert.Rows2.C17, Cert.Rows2.C18, Cert.Rows2.C19, Cert.Rows2.C20, Cert.Rows2.C21, Cert.Rows2.C22, Cert.Rows2.C23, Cert.Rows3.C24, Cert.Rows3.C25, Cert.Rows3.C26, Cert.Rows3.C27, Cert.Rows3.C28, Cert.Rows3.C29, Cert.Rows3.C30, Cert.Rows3.C31, Cert.Rows4.C32, Cert.Rows4.C33, Cert.Rows4.C34, Cert.Rows4.C35, Cert.Rows4.C36, Cert.Rows4.C37, Cert.Rows4.C38, Cert.Rows4.C39, Cert.Rows5.C40, Cert.Rows5.C41, Cert.Rows5.C42, Cert.Rows5.C43, Cert.Rows5.C44, Cert.Rows5.C45, Cert.Rows5.C46, Cert.Rows5.C47, Cert.Rows6.C48, Cert.Rows6.C49, Cert.Rows6.C50, Cert.Rows6.C51, Cert.Rows6.C52, Cert.Rows6.C53, Cert.Rows6.C54, Cert.Rows6.C55, Cert.Rows7.C56, Cert.Rows7.C57, Cert.Rows7.C58, Cert.Rows7.C59, Cert.Rows7.C60, Cert.Rows7.C61, Cert.Rows7.C62, Cert.Rows7.C63]

/-- The checks of eight rows. -/
def chk (k : ℕ) : Bool := (List.range 8).all fun i => 8 * k + i == 7 || anyRowOK (rowWs Data.T (8 * k + i)) (certs.getD (8 * k + i) Cert.Rows0.C0)

/-- The kernel on the row of `y`, in the mode `m`. -/
abbrev dKM (m : Mode) (T : List (BitVec 64)) (y z : Binary64) : Binary64 × Binary64 := rowKerM false m (rowW T (rowR y) (rowR y)) z z

private theorem row_near (m : Mode) {ws : List ℕ} {C : RowCert} (h : rowOK ws C = true) (ha : anyRowOK ws C = true)
    {z : Binary64} (fz : Fin64 z) (hg : ∃ k : ℤ, val z * 2 ^ 112 = k)
    (h1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s) :
    Fin64 (rowKerM false m ws z z).1 ∧ Fin64 (rowKerM false m ws z z).2 ∧
      |val (rowKerM false m ws z z).1 + val (rowKerM false m ws z z).2 - psi ((C.a : ℝ) / 2 ^ C.t + val z)| ≤ 11 / 20 / 2 ^ 56 ∧
      |val (rowKerM false m ws z z).2| ≤ 1 / 2 ^ 50 ∧
      |val (rowKerM false m ws z z).1 + val (rowKerM false m ws z z).2 - psi ((C.a : ℝ) / 2 ^ C.t + val z)| ≤
          15 / 16 / 2 ^ 54 * |psi ((C.a : ℝ) / 2 ^ C.t + val z)| ∧ 1 / 2 ^ 12 ≤ |psi ((C.a : ℝ) / 2 ^ C.t + val z)| := by
  have low := (rowOK_spec true h fz hg h1 h2).2.2.2.2.2
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hp : polyOK ws C = true := h.1.1.1.1.1
  have hs256 : C.s ≤ 256 := by
    simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2.2
  obtain ⟨hl, hz, -, k1, -, -⟩ := polyOK_spec hp h1 h2
  have g := zAV_good hs256 fz hz hg
  unfold anyRowOK at ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨-, ha⟩ := ha
  split at ha
  · exact absurd ha Bool.false_ne_true
  rename_i Er Lm hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨hE, q1, q2⟩, hL⟩ := ha
  obtain ⟨fs, fl, r1, r2⟩ := kerM_close false m rowCfg_ok hl hk g g
  rw [pow_zero, mul_one] at r1 r2
  have hP0 : (0 : ℝ) ≤ errP C := by unfold errP; push_cast; positivity
  have m1 := mul_le_mul_of_nonneg_right hz hP0
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at hE'
  have tot : |val (rowKerM false m ws z z).1 + val (rowKerM false m ws z z).2 - psi ((C.a : ℝ) / 2 ^ C.t + val z)| ≤
      (Er : ℝ) / 2 ^ 256 + errC ws C + C.b / 2 ^ C.s * errP C := by
    rw [show ∀ a b p : ℝ, a + b - p = (a + b - (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z))) +
      (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z) - p) from fun a b p => by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [r1, k1, m1]
  have hL' : (Lm : ℝ) ≤ 2 ^ 206 := by exact_mod_cast hL
  refine ⟨fs, fl, tot.trans hE', r2.trans ((div_le_div_of_nonneg_right hL' (by positivity)).trans (by norm_num)), ?_⟩
  have q1' := (Rat.cast_le (K := ℝ)).2 q1
  push_cast at q1'
  have q2' : (2 : ℝ) ^ 88 ≤ C.lo := by exact_mod_cast q2
  refine ⟨tot.trans (q1'.trans (mul_le_mul_of_nonneg_left low (by positivity))), le_trans ?_ low⟩
  exact le_trans (by norm_num) (div_le_div_of_nonneg_right q2' (by positivity))

/-- **The row of `y` in the mode `m`**: with its center `c`, `ψ(c + z)` for `c + z` near `y`. -/
theorem cellM_spec (m : Mode) {T : List (BitVec 64)} (hT : RowsAny T) {y : Binary64} (fy : Fin64 y) (h1 : 1 ≤ val y)
    (h2 : val y < 16) (h7 : rowR y ≠ 0x70#32) : ∃ c : ℝ, Fin64 (dW T y 12) ∧ val (dW T y 12) = c ∧ |val y - c| ≤ c / 32 ∧ 1 ≤ c ∧ c ≠ 3 ∧
      ∀ z : Binary64, Fin64 z → (∃ k : ℤ, val z * 2 ^ 112 = k) → |c + val z - val y| ≤ 1 / 2 ^ 41 →
        Fin64 (dKM m T y z).1 ∧ Fin64 (dKM m T y z).2 ∧
          |val (dKM m T y z).1 + val (dKM m T y z).2 - psi (c + val z)| ≤ 11 / 20 / 2 ^ 56 ∧
          |val (dKM m T y z).2| ≤ 1 / 2 ^ 50 ∧
          |val (dKM m T y z).1 + val (dKM m T y z).2 - psi (c + val z)| ≤ 15 / 16 / 2 ^ 54 * |psi (c + val z)| ∧
            1 / 2 ^ 12 ≤ |psi (c + val z)| := by
  obtain ⟨j, hj, er, l1, l2, -⟩ := row_of fy h1 h2
  obtain ⟨C, hr, hg, hA⟩ := hT j hj (by rintro rfl; exact h7 er)
  have a13 : 32 * (C.b * 2 ^ C.t) ≤ C.a * 2 ^ C.s ∧ C.a ≠ 3 * 2 ^ C.t := by
    unfold anyRowOK at hA; simp only [Bool.and_eq_true, decide_eq_true_eq] at hA; exact hA.1
  simp only [rngOK, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨-, a2⟩, f12⟩, -⟩, v12⟩, -⟩, u1⟩, u2⟩ := hg
  obtain ⟨g12, w12⟩ := of_decodes (decodes_dq f12)
  have hp : polyOK (rowWs T j) C = true := by
    simp only [rowOK, Bool.and_eq_true] at hr; exact hr.1.1.1.1.1
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨-, b1⟩, b2⟩, -, -⟩ := hp
  have hs : (0 : ℝ) < 2 ^ C.s := by positivity
  have ht : (0 : ℝ) < 2 ^ C.t := by positivity
  have a1' : 32 * ((C.b : ℝ) * 2 ^ C.t) ≤ C.a * 2 ^ C.s := by exact_mod_cast a13.1
  have a2' : (2 : ℝ) ^ C.t ≤ C.a := by exact_mod_cast a2
  have b1' : (C.u : ℝ) + C.v ≤ C.b := by exact_mod_cast b1
  have b2' : (C.v : ℝ) - C.u ≤ C.b := by exact_mod_cast b2
  have u1' := (Rat.cast_le (K := ℝ)).2 u1
  have u2' := (Rat.cast_le (K := ℝ)).2 u2
  rw [v12] at w12
  push_cast at u1' u2' w12
  norm_num only at u1' u2' l1 l2
  have hbc : (C.b : ℝ) / 2 ^ C.s ≤ (C.a : ℝ) / 2 ^ C.t / 32 := by
    rw [div_div, div_le_div_iff₀ hs (by positivity)]; linarith only [a1']
  have q1 : -((C.b : ℝ) / 2 ^ C.s) ≤ ((C.u : ℝ) - C.v) / 2 ^ C.s := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith only [b2']) hs.le
  have q2 : ((C.u : ℝ) + C.v) / 2 ^ C.s ≤ (C.b : ℝ) / 2 ^ C.s := div_le_div_of_nonneg_right b1' hs.le
  set c := (C.a : ℝ) / 2 ^ C.t with hc
  have hyc : |val y - c| ≤ c / 32 := by
    rw [abs_le]; constructor <;> linarith only [u1', u2', q1, q2, l1, l2, hbc]
  have hyc' := abs_le.1 hyc
  refine ⟨c, ?_, ?_, hyc, ?_, fun h3 => a13.2 ?_, fun z fz hz hn => ?_⟩
  · unfold dW; rw [er]; exact g12
  · unfold dW; rw [er]; exact w12
  · rw [hc, le_div_iff₀ ht]; linarith only [a2']
  · rw [hc, div_eq_iff ht.ne'] at h3; exact_mod_cast h3
  · obtain ⟨n1, n2⟩ := abs_le.1 hn
    obtain ⟨k1, k2, k3, k4, k5⟩ := row_near m hr hA fz hz (by linarith only [n1, u1', l1]) (by linarith only [n2, u2', l2])
    unfold dKM; rw [er]
    exact ⟨k1, k2, k3, k4, k5⟩

end Mathri.Special.Digamma.F64.AnyMode
