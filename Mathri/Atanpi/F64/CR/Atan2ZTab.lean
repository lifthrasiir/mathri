/-
The check of the rows of the two-stage binary64 `atan2pi` against those of `atan2`
(`Mathri.Atan2.F64.CR.ZData`): the same `t`, and `Th + Tl` the angle times a rational near `1/π`
(`Mathri.Atanpi.piSlot`), for the kernel.
-/
module

public import Mathri.Atan2.F64.CR.ZData
public import Mathri.Atanpi.F64.CR.ZTab

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan2 FloatLib.Floats

/-- The check of a row, from its words and those of `atan2`. -/
def z2piSlot (t t' h l h' l' : BitVec 64) : Bool := decide (t' = t) && piSlot h l h' l'

/-- The check of row `j < 225`. -/
def z2piSlotAt (T : List (BitVec 64)) (j : ℕ) : Bool :=
  z2piSlot (Mathri.Atan2.F64.CR.ZData.T.getD (4 * j) 0) (T.getD (4 * j) 0)
    (Mathri.Atan2.F64.CR.ZData.T.getD (4 * j + 1) 0)
    (Mathri.Atan2.F64.CR.ZData.T.getD (4 * j + 2) 0) (T.getD (4 * j + 1) 0) (T.getD (4 * j + 2) 0)

/-- The checks of rows `s, …, s + n - 1`. -/
def z2piWin (T : List (BitVec 64)) (s n : ℕ) : Bool :=
  let V := (Mathri.Atan2.F64.CR.ZData.T.drop (4 * s)).take (4 * n)
  let W := (T.drop (4 * s)).take (4 * n)
  (List.range n).all fun i => z2piSlot (V.getD (4 * i) 0) (W.getD (4 * i) 0) (V.getD (4 * i + 1) 0)
    (V.getD (4 * i + 2) 0) (W.getD (4 * i + 1) 0) (W.getD (4 * i + 2) 0)

theorem z2piWin_slot {T : List (BitVec 64)} {s n j : ℕ} (h : z2piWin T s n = true) (h0 : s ≤ j)
    (h1 : j < s + n) : z2piSlotAt T j = true := by
  have := (List.all_eq_true.1 h) (j - s) (List.mem_range.2 (by omega))
  have e0 : ∀ L : List (BitVec 64), ((L.drop (4 * s)).take (4 * n)).getD (4 * (j - s)) 0 =
      L.getD (4 * (s + (j - s))) 0 := fun L => by
    have := z2_getD_win (T := L) (s := s) (n := n) (i := j - s) (k := 0) (by omega) (by omega)
    rwa [add_zero, add_zero] at this
  rw [e0, e0, z2_getD_win (by omega) (by omega), z2_getD_win (by omega) (by omega),
    z2_getD_win (by omega) (by omega), z2_getD_win (by omega) (by omega),
    show s + (j - s) = j by omega] at this
  exact this

/-- **A row** that passes the check. -/
theorem z2piRow_of {T : List (BitVec 64)} {j : ℕ} (hj : j < 225) (hS : z2piSlotAt T j = true) :
    Z2Row T (1 / Real.pi) j := by
  obtain ⟨ft, -, -, t, h, l, vt, vh, vl, hg, hr⟩ := Mathri.Atan2.F64.CR.ZData.rows (j := j) (by omega)
  unfold z2piSlotAt z2piSlot at hS
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨e, hS⟩ := hS
  rcases hr with ⟨-, t0, t1, h1, h2, -, -, hT⟩ | ⟨h, -⟩
  · rw [one_mul, ← vh, ← vl] at hT
    obtain ⟨fh, fl, p1, p2, p3⟩ := piSlot_real hT hS
    have h0 : 0 ≤ Real.arctan t := Real.arctan_nonneg.2 t0.le
    unfold Z2Row
    rw [e]
    exact ⟨ft, fh, fl, t, _, _, vt, rfl, rfl, hg, Or.inl ⟨hj, t0, t1, h1, h2, p1, p2, by
      rw [mul_comm (1 / Real.pi)]; linarith only [p3, h0]⟩⟩
  · exact absurd hj (by omega)

end Mathri.Atanpi
