/-
The checks of all rows of the binary64 `trigamma` in any rounding mode, together (`rowsAny`).
-/
module

public import Mathri.Special.Trigamma.F64.AnyMode.Row
import Mathri.Special.Trigamma.F64.AnyMode.Cert.Rows0
import Mathri.Special.Trigamma.F64.AnyMode.Cert.Rows1
import Mathri.Special.Trigamma.F64.AnyMode.Cert.Rows2
import Mathri.Special.Trigamma.F64.AnyMode.Cert.Rows3
import Mathri.Special.Trigamma.F64.AnyMode.Cert.Rows4
import Mathri.Special.Trigamma.F64.AnyMode.Cert.Rows5
import Mathri.Special.Trigamma.F64.AnyMode.Cert.Rows6
import Mathri.Special.Trigamma.F64.AnyMode.Cert.Rows7

@[expose] public section

namespace Mathri.Special.Trigamma.F64.AnyMode

open Mathri.Erf
open Mathri.Special.Digamma.F64 (RowCert rngOK rowWs)

private theorem chk_all : ∀ k < 8, chk k = true := by
  intro k hk
  match k, hk with
  | 0, _ => exact chk0
  | 1, _ => exact chk1
  | 2, _ => exact chk2
  | 3, _ => exact chk3
  | 4, _ => exact chk4
  | 5, _ => exact chk5
  | 6, _ => exact chk6
  | 7, _ => exact chk7

private theorem reg {j : ℕ} {ws : List ℕ} {a b : ℕ} {C : RowCert} (h : cellOK j ws a b C = true) :
    rowOK ws C = true ∧ rngOK j a b C = true := by
  simp only [cellOK, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2⟩

private theorem reg_all : ∀ j < 64, rowOK (rowWs Data.T j) (certs.getD j Cert.Rows0.C0) = true ∧
    rngOK j (rwAt Data.T (BitVec.ofNat 32 j <<< 4) 12) (rwAt Data.T (BitVec.ofNat 32 j <<< 4) 13) (certs.getD j Cert.Rows0.C0) = true := by
  intro j hj
  match j, hj with
  | 0, _ => exact reg Cert.Rows0.ok0
  | 1, _ => exact reg Cert.Rows0.ok1
  | 2, _ => exact reg Cert.Rows0.ok2
  | 3, _ => exact reg Cert.Rows0.ok3
  | 4, _ => exact reg Cert.Rows0.ok4
  | 5, _ => exact reg Cert.Rows0.ok5
  | 6, _ => exact reg Cert.Rows0.ok6
  | 7, _ => exact reg Cert.Rows0.ok7
  | 8, _ => exact reg Cert.Rows1.ok8
  | 9, _ => exact reg Cert.Rows1.ok9
  | 10, _ => exact reg Cert.Rows1.ok10
  | 11, _ => exact reg Cert.Rows1.ok11
  | 12, _ => exact reg Cert.Rows1.ok12
  | 13, _ => exact reg Cert.Rows1.ok13
  | 14, _ => exact reg Cert.Rows1.ok14
  | 15, _ => exact reg Cert.Rows1.ok15
  | 16, _ => exact reg Cert.Rows2.ok16
  | 17, _ => exact reg Cert.Rows2.ok17
  | 18, _ => exact reg Cert.Rows2.ok18
  | 19, _ => exact reg Cert.Rows2.ok19
  | 20, _ => exact reg Cert.Rows2.ok20
  | 21, _ => exact reg Cert.Rows2.ok21
  | 22, _ => exact reg Cert.Rows2.ok22
  | 23, _ => exact reg Cert.Rows2.ok23
  | 24, _ => exact reg Cert.Rows3.ok24
  | 25, _ => exact reg Cert.Rows3.ok25
  | 26, _ => exact reg Cert.Rows3.ok26
  | 27, _ => exact reg Cert.Rows3.ok27
  | 28, _ => exact reg Cert.Rows3.ok28
  | 29, _ => exact reg Cert.Rows3.ok29
  | 30, _ => exact reg Cert.Rows3.ok30
  | 31, _ => exact reg Cert.Rows3.ok31
  | 32, _ => exact reg Cert.Rows4.ok32
  | 33, _ => exact reg Cert.Rows4.ok33
  | 34, _ => exact reg Cert.Rows4.ok34
  | 35, _ => exact reg Cert.Rows4.ok35
  | 36, _ => exact reg Cert.Rows4.ok36
  | 37, _ => exact reg Cert.Rows4.ok37
  | 38, _ => exact reg Cert.Rows4.ok38
  | 39, _ => exact reg Cert.Rows4.ok39
  | 40, _ => exact reg Cert.Rows5.ok40
  | 41, _ => exact reg Cert.Rows5.ok41
  | 42, _ => exact reg Cert.Rows5.ok42
  | 43, _ => exact reg Cert.Rows5.ok43
  | 44, _ => exact reg Cert.Rows5.ok44
  | 45, _ => exact reg Cert.Rows5.ok45
  | 46, _ => exact reg Cert.Rows5.ok46
  | 47, _ => exact reg Cert.Rows5.ok47
  | 48, _ => exact reg Cert.Rows6.ok48
  | 49, _ => exact reg Cert.Rows6.ok49
  | 50, _ => exact reg Cert.Rows6.ok50
  | 51, _ => exact reg Cert.Rows6.ok51
  | 52, _ => exact reg Cert.Rows6.ok52
  | 53, _ => exact reg Cert.Rows6.ok53
  | 54, _ => exact reg Cert.Rows6.ok54
  | 55, _ => exact reg Cert.Rows6.ok55
  | 56, _ => exact reg Cert.Rows7.ok56
  | 57, _ => exact reg Cert.Rows7.ok57
  | 58, _ => exact reg Cert.Rows7.ok58
  | 59, _ => exact reg Cert.Rows7.ok59
  | 60, _ => exact reg Cert.Rows7.ok60
  | 61, _ => exact reg Cert.Rows7.ok61
  | 62, _ => exact reg Cert.Rows7.ok62
  | 63, _ => exact reg Cert.Rows7.ok63
  | n + 64, h => exact absurd h (by omega)

theorem rowsAny : RowsAny Data.T := by
  intro j hj
  have h := List.all_eq_true.1 (chk_all (j / 8) (by omega)) (j % 8) (List.mem_range.2 (by omega))
  rw [show 8 * (j / 8) + j % 8 = j by omega] at h
  exact ⟨_, (reg_all j hj).1, (reg_all j hj).2, h⟩

end Mathri.Special.Trigamma.F64.AnyMode
