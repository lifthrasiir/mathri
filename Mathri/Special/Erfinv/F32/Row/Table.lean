/-
The rows of the binary32 kernel of `erf⁻¹` (`Mathri.Special.Erfinv.F32.Row.Fn`) and the checks of a table of them,
which a generated certificate decides (`Mathri.Special.Erfinv.F32.Row.Cert`): each row against a certified
polynomial of higher degree, of `Mathri.Special.Erfinv.UCell` for the rows of `u`, of the binary64 kernel
(`TCell`, `CCell`) for those of `s = -ln u` and of `z²`. The rows keep their bounds in every rounding mode.
-/
module

public import Mathri.Special.Erfinv.Shift
public import Mathri.Special.Erfinv.F32.Row.Fn
public import Mathri.Erf.F32.Poly
public import Mathri.Erf.ChebBnd

@[expose] public section

namespace Mathri.Special.Erfinv.F32.Row

open Mathri.IR (Mode)
open Mathri.Real Mathri.F64 Mathri.Erf FloatLib.Floats FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- The radius of the rows of `z²`: in a directed mode `z²` is within `1/128` of its multiple of `1/128`. -/
def rz : ℚ := 1 / 2 ^ 7 * (1 + 1 / 2 ^ 20)

/-- The coefficient `k` of the row `i`. -/
def cw (T : List (BitVec 64)) (i k : ℕ) : ℕ := (T.getD (8 * i + k) 0).toNat

/-- The polynomial of the row `i`. -/
def rowP (T : List (BitVec 64)) (i : ℕ) : List ℚ := (List.range 8).map fun k => dq (cw T i k)

/-- The check of the row `i` on `|x| ≤ r` against `Q`, which is within `ε` of the function. -/
def rowChk (T : List (BitVec 64)) (i : ℕ) (r : ℚ) (Q : List ℚ) (ε : ℚ) : Bool :=
  let P := rowP T i
  let lo := plow Q r - ε
  ((List.range 8).all fun k => isFinW (cw T i k) && decide (|dq (cw T i k)| ≤ 2 ^ 300)) &&
  decide (1 / 2 ^ 40 ≤ r) && decide (r ≤ 8) && decide (0 < lo) &&
  decide (chebB (padd P (psmul (-1) Q)) (-r) r + ε + pabs (P.map fun c => |c| + 1 / 2 ^ 300) r / 2 ^ 41 ≤ lo / 2 ^ 40)

/-- The program's row `i` at an argument near `X` gives `Y`. -/
def RowAt (T : List (BitVec 64)) (i : ℕ) (r X Y : ℝ) : Prop :=
  0 < Y ∧ ∀ (m : Mode) (nf : Bool) (t : Binary64), Rel t X r (1 / 2 ^ 44) →
    Fin64 (rowF m nf T (BitVec.ofNat 64 i) t) ∧ |val (rowF m nf T (BitVec.ofNat 64 i) t) - Y| ≤ 1 / 2 ^ 40 * Y

theorem rowChk_spec {T : List (BitVec 64)} (hT : T.length = 2048) {i : ℕ} (hi : i < 256) {r ε : ℚ}
    {Q : List ℚ} (h : rowChk T i r Q ε = true) {X Y : ℝ} (hX : |X| ≤ r) (hY : |pv Q X - Y| ≤ ε) :
    RowAt T i r X Y := by
  simp only [rowChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hw, hr0⟩, hr8⟩, hlo⟩, hB⟩ := h
  have hlo' : (0 : ℝ) < plow Q r - ε := by exact_mod_cast hlo
  have hl := plow_le hX Q
  obtain ⟨y1, y2⟩ := abs_le.1 hY
  have hY0 : (plow Q r : ℝ) - ε ≤ Y := by linarith only [hl, y2]
  refine ⟨hlo'.trans_le hY0, fun m nf t ht => ?_⟩
  have hc : ∀ k < 8, coefW T ((BitVec.ofNat 64 i).setWidth 32 <<< 3) k = f64w (cw T i k) := by
    intro k hk
    have e : (((BitVec.ofNat 64 i).setWidth 32 <<< 3 + BitVec.ofNat 32 k : BitVec 32)).toNat = 8 * i + k := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    unfold coefW cw
    rw [e, hT, Nat.mod_eq_of_lt (by omega)]
  have hv : ∀ k < 8, Fin64 (f64w (cw T i k)) ∧ val (f64w (cw T i k)) = dq (cw T i k) := fun k hk =>
    of_decodes (decodes_dq (hw k hk).1)
  have hq : ∀ k < 8, |((dq (cw T i k) : ℚ) : ℝ)| ≤ 2 ^ 300 := fun k hk => by
    have := (Rat.cast_le (K := ℝ)).2 (hw k hk).2; push_cast at this; exact this
  obtain ⟨f, -, e⟩ := est_rel m nf ht (by have := (Rat.cast_le (K := ℝ)).2 hr0; push_cast at this; exact this)
    (by exact_mod_cast hr8) hv hq
  have hrow : rowF m nf T (BitVec.ofNat 64 i) t = est m nf t (f64w (cw T i 0)) (f64w (cw T i 1))
      (f64w (cw T i 2))
      (f64w (cw T i 3)) (f64w (cw T i 4)) (f64w (cw T i 5)) (f64w (cw T i 6)) (f64w (cw T i 7)) := by
    unfold rowF
    simp only [hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num), hc 3 (by norm_num),
      hc 4 (by norm_num), hc 5 (by norm_num), hc 6 (by norm_num), hc 7 (by norm_num)]
  rw [hrow]
  refine ⟨f, ?_⟩
  -- the program's polynomial and its magnitudes
  have hP : ∀ x : ℝ, pv (rowP T i) x = x * x * (x * x) * (x * x * (x * dq (cw T i 7) + dq (cw T i 6)) +
      (x * dq (cw T i 5) + dq (cw T i 4))) + (x * x * (x * dq (cw T i 3) + dq (cw T i 2)) +
        (x * dq (cw T i 1) + dq (cw T i 0))) := by
    intro x
    simp only [rowP, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append, pv_cons, pv_nil]
    ring
  have hS : ((pabs ((rowP T i).map fun c => |c| + 1 / 2 ^ 300) r : ℚ) : ℝ) =
      r * r * (r * r) * (r * r * (r * (|(dq (cw T i 7) : ℝ)| + 1 / 2 ^ 300) + (|(dq (cw T i 6) : ℝ)| + 1 / 2 ^ 300)) +
          (r * (|(dq (cw T i 5) : ℝ)| + 1 / 2 ^ 300) + (|(dq (cw T i 4) : ℝ)| + 1 / 2 ^ 300))) +
        (r * r * (r * (|(dq (cw T i 3) : ℝ)| + 1 / 2 ^ 300) + (|(dq (cw T i 2) : ℝ)| + 1 / 2 ^ 300)) +
          (r * (|(dq (cw T i 1) : ℝ)| + 1 / 2 ^ 300) + (|(dq (cw T i 0) : ℝ)| + 1 / 2 ^ 300))) := by
    have hp : ∀ c : ℚ, |(|c| + 1 / 2 ^ 300)| = |c| + 1 / 2 ^ 300 := fun c => abs_of_pos (by positivity)
    simp only [rowP, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append, pabs, hp]
    push_cast
    ring
  rw [← hP, ← hS] at e
  have hD := abs_pv_le_chebB (padd (rowP T i) (psmul (-1) Q)) (a := -r) (b := r)
    (by have : (0 : ℚ) < 1 / 2 ^ 40 := by norm_num
        linarith only [this, hr0])
    (by push_cast; exact (abs_le.1 hX).1) (abs_le.1 hX).2
  rw [pv_padd, pv_psmul] at hD
  push_cast at hD
  have hB' := (Rat.cast_le (K := ℝ)).2 hB
  push_cast at hB'
  generalize val (est m nf t _ _ _ _ _ _ _ _) = V at *
  have a1 := abs_add_le (V - pv (rowP T i) X + (pv (rowP T i) X + -1 * pv Q X)) (pv Q X - Y)
  have a2 := abs_add_le (V - pv (rowP T i) X) (pv (rowP T i) X + -1 * pv Q X)
  rw [show V - pv (rowP T i) X + (pv (rowP T i) X + -1 * pv Q X) + (pv Q X - Y) = V - Y by ring] at a1
  linarith only [a1, a2, e, hD, hB', hY, hY0]

/-- The check of a row of `u`. -/
def uOK (T : List (BitVec 64)) (i : ℕ) (e : UCell) : Bool := e.at i && rowChk T i (rr i) e.P e.err

theorem uOK_spec {T : List (BitVec 64)} (hT : T.length = 2048) {i : ℕ} (hi : i < 256) {e : UCell}
    (he : e.ok = true) (h : uOK T i e = true) {X : ℝ} (hX : |X| ≤ rr i) :
    RowAt T i (rr i) X (erfcInv (cq i + X)) := by
  simp only [uOK, Bool.and_eq_true] at h
  exact rowChk_spec hT hi h.2 hX (UCell.near he h.1 hX)

/-- The check of a row of `s = -ln u`. -/
def sOK (T : List (BitVec 64)) (i : ℕ) (e : TCell) : Bool := e.at i && rowChk T i (rr i) (e.PX i) e.err

theorem sOK_spec {T : List (BitVec 64)} (hT : T.length = 2048) {i : ℕ} (hi : i < 256) {e : TCell}
    (hD : e.okD = true) (hA : e.okA = true) (h : sOK T i e = true) {X : ℝ} (hX : |X| ≤ rr i) :
    RowAt T i (rr i) X (erfcInv (Real.exp (-(cq i + X)))) := by
  simp only [sOK, Bool.and_eq_true] at h
  exact rowChk_spec hT hi h.2 hX (TCell.near hD hA h.1 hX)

/-- The check of a row of `z²`, near `j/128`. -/
def cOK (T : List (BitVec 64)) (j : ℕ) (e : CCell) : Bool := rowChk T (184 + j) rz (e.PX j) e.err

theorem cOK_spec {T : List (BitVec 64)} (hT : T.length = 2048) {j : ℕ} (hj : j ≤ 32) {e : CCell}
    (he : e.ok = true) (hr : e.r = 1 / 2) (h : cOK T j e = true) {z : ℝ} (hz0 : z ≠ 0) (hz : |z| ≤ 1 / 2)
    (hX : |z ^ 2 - (j : ℝ) / 128| ≤ (rz : ℝ)) :
    RowAt T (184 + j) rz (z ^ 2 - (j : ℝ) / 128) (erfInv z / z) :=
  rowChk_spec hT (by omega) h hX (CCell.near he hr j hz0 hz)

/-- The rows of a checked table. -/
structure Rows (T : List (BitVec 64)) : Prop where
  u : ∀ i < 184, ∀ X : ℝ, |X| ≤ rr i → RowAt T i (rr i) X (erfcInv (cq i + X))
  s : ∀ i, 224 ≤ i → i < 246 → ∀ X : ℝ, |X| ≤ rr i → RowAt T i (rr i) X (erfcInv (Real.exp (-(cq i + X))))
  c : ∀ j : ℕ, j ≤ 32 → ∀ z : ℝ, z ≠ 0 → |z| ≤ 1 / 2 → |z ^ 2 - (j : ℝ) / 128| ≤ (rz : ℝ) →
    RowAt T (184 + j) rz (z ^ 2 - (j : ℝ) / 128) (erfInv z / z)

end Mathri.Special.Erfinv.F32.Row
