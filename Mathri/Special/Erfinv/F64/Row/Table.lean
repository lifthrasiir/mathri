/-
The rows of the binary64 kernel of `erf⁻¹` (`Mathri.Special.Erfinv.F64.Row.Fn`) and the checks of a table of
them, which a generated certificate decides (`Mathri.Special.Erfinv.F64.Row.Cert`): each row against a certified
polynomial of higher degree (`Mathri.Special.Erfinv.Shift`). The cell of the row `i` of a tail is `16 + i`.
-/
module

public import Mathri.Special.Erfinv.Shift
public import Mathri.Special.Erfinv.F64.Row.Fn
public import Mathri.Erf.F32.Poly
public import Mathri.Erf.ChebBnd
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Erfinv.F64.Row

open Mathri.Real Mathri.F64 Mathri.Erf FloatLib.Floats FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- The coefficient `k` of the row `i`. -/
def cw (T H : List (BitVec 64)) (i k : ℕ) : ℕ :=
  if k < 8 then (T.getD (8 * i + k) 0).toNat else (H.getD (2 * i + (k - 8)) 0).toNat

/-- The polynomial of the row `i`, and that of its terms but the first, by magnitude. -/
def rowP (T H : List (BitVec 64)) (i : ℕ) : List ℚ := (List.range 10).map fun k => dq (cw T H i k)
def rowM (T H : List (BitVec 64)) (i : ℕ) : List ℚ := (List.range 9).map fun k => |dq (cw T H i (k + 1))| + 1 / 2 ^ 300

/-- The check of the row `i` on `|x| ≤ r` against `Q`, which is within `ε` of the function, for an argument
within `d` of the true one: within `k·2^-53`, relatively. -/
def rowChk (T H : List (BitVec 64)) (i : ℕ) (r d k : ℚ) (Q : List ℚ) (ε : ℚ) : Bool :=
  let P := rowP T H i
  let M := pabs (rowM T H i) r
  let lo := plow Q r - ε
  ((List.range 10).all fun k => isFinW (cw T H i k) && decide (|dq (cw T H i k)| ≤ 2 ^ 300)) &&
  decide (1 / 2 ^ 40 ≤ r) && decide (r ≤ 64) && decide (0 < lo) && decide (1 ≤ k) && decide (M ≤ 2 ^ 400) &&
  decide ((plip P r * d + chebB (padd P (psmul (-1) Q)) (-r) r + ε + 19 / 2 ^ 53 * (r * M) + 1 / 2 ^ 200) *
    (1 + 1 / 2 ^ 53) ≤ (k - 1) / 2 ^ 53 * lo)

/-- The program's row `i` at an argument within `d` of `X` gives `Y`. -/
def RowAt (T H : List (BitVec 64)) (i : ℕ) (r d k : ℚ) (X Y : ℝ) : Prop :=
  0 < Y ∧ ∀ (nf : Bool) (t : Binary64), Fin64 t → |val t| ≤ r → |val t - X| ≤ d →
    Fin64 (rowF nf T H (BitVec.ofNat 64 i) t) ∧ |val (rowF nf T H (BitVec.ofNat 64 i) t) - Y| ≤ k * u * Y

/-- The program's words are the table's. -/
private theorem coef_eq {T H : List (BitVec 64)} (hT : T.length = 2048) (hH : H.length = 512) {i : ℕ} (hi : i < 256) :
    (∀ k < 8, coefW T ((BitVec.ofNat 64 i).setWidth 32 <<< 3) k = f64w (cw T H i k)) ∧
      ∀ k < 2, coefW H ((BitVec.ofNat 64 i).setWidth 32 <<< 1) k = f64w (cw T H i (8 + k)) := by
  constructor
  · intro k hk
    have e : (((BitVec.ofNat 64 i).setWidth 32 <<< 3 + BitVec.ofNat 32 k : BitVec 32)).toNat = 8 * i + k := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    unfold coefW cw
    rw [e, hT, Nat.mod_eq_of_lt (by omega), ite_eq_left hk]
  · intro k hk
    have e : (((BitVec.ofNat 64 i).setWidth 32 <<< 1 + BitVec.ofNat 32 k : BitVec 32)).toNat = 2 * i + k := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    unfold coefW cw
    rw [e, hH, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The polynomial of the row, as the program groups it. -/
private theorem rowP_eq (T H : List (BitVec 64)) (i : ℕ) (x : ℝ) : pv (rowP T H i) x = dq (cw T H i 0) + x *
    (x * x * (x * x) * (x * x * (x * x) * dq (cw T H i 9) +
      (x * x * (x * dq (cw T H i 8) + dq (cw T H i 7)) + (x * dq (cw T H i 6) + dq (cw T H i 5)))) +
        (x * x * (x * dq (cw T H i 4) + dq (cw T H i 3)) + (x * dq (cw T H i 2) + dq (cw T H i 1)))) := by
  simp only [rowP, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, pv_cons, pv_nil]
  ring

private theorem rowM_eq (T H : List (BitVec 64)) (i : ℕ) (r : ℚ) : ((pabs (rowM T H i) r : ℚ) : ℝ) =
    r * r * (r * r) * (r * r * (r * r) * mg (dq (cw T H i 9)) +
      (r * r * (r * mg (dq (cw T H i 8)) + mg (dq (cw T H i 7))) + (r * mg (dq (cw T H i 6)) + mg (dq (cw T H i 5))))) +
        (r * r * (r * mg (dq (cw T H i 4)) + mg (dq (cw T H i 3))) + (r * mg (dq (cw T H i 2)) + mg (dq (cw T H i 1)))) := by
  have hp : ∀ c : ℚ, |(|c| + 1 / 2 ^ 300)| = |c| + 1 / 2 ^ 300 := fun c => abs_of_pos (by positivity)
  simp only [rowM, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, pabs, hp, mg]
  push_cast
  ring

theorem rowChk_spec {T H : List (BitVec 64)} (hT : T.length = 2048) (hH : H.length = 512) {i : ℕ} (hi : i < 256)
    {r d k ε : ℚ} {Q : List ℚ} (h : rowChk T H i r d k Q ε = true) {X Y : ℝ} (hX : |X| ≤ r)
    (hY : |pv Q X - Y| ≤ ε) : RowAt T H i r d k X Y := by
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
  refine ⟨hYp, fun nf t ft ht hd => ?_⟩
  obtain ⟨hc, hc'⟩ := coef_eq hT hH hi
  have hv : ∀ k < 10, Fin64 (f64w (cw T H i k)) ∧ val (f64w (cw T H i k)) = dq (cw T H i k) := fun k hk =>
    of_decodes (decodes_dq (hw k hk).1)
  have hq : ∀ k < 10, |((dq (cw T H i k) : ℚ) : ℝ)| ≤ 2 ^ 300 := fun k hk => by
    have := (Rat.cast_le (K := ℝ)).2 (hw k hk).2; push_cast at this; exact this
  have hQ := q9_rel nf ft ht hr0' hr1' (c := fun k => f64w (cw T H i k)) (q := fun k => dq (cw T H i k)) hv hq
  have hrow : rowF nf T H (BitVec.ofNat 64 i) t = F64.fmaN nf t (q9 nf t (f64w (cw T H i 1)) (f64w (cw T H i 2))
      (f64w (cw T H i 3)) (f64w (cw T H i 4)) (f64w (cw T H i 5)) (f64w (cw T H i 6)) (f64w (cw T H i 7))
      (f64w (cw T H i 8)) (f64w (cw T H i 9))) (f64w (cw T H i 0)) := by
    unfold rowF
    simp only [hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num), hc 3 (by norm_num),
      hc 4 (by norm_num), hc 5 (by norm_num), hc 6 (by norm_num), hc 7 (by norm_num), hc' 0 (by norm_num),
      hc' 1 (by norm_num)]
  rw [hrow]
  rw [← rowM_eq] at hQ
  -- the exact value of the polynomial
  have hD := abs_pv_le_chebB (padd (rowP T H i) (psmul (-1) Q)) (a := -r) (b := r)
    (by have : (0 : ℚ) < 1 / 2 ^ 40 := by norm_num
        linarith only [this, hr0])
    (by push_cast; exact (abs_le.1 hX).1) (abs_le.1 hX).2
  rw [pv_padd, pv_psmul] at hD
  push_cast at hD
  have hL := abs_pv_sub_le ht hX (rowP T H i)
  have hL0 : (0 : ℝ) ≤ plip (rowP T H i) r := by exact_mod_cast plip_nonneg (by exact_mod_cast hr) _
  have hL' := hL.trans (mul_le_mul_of_nonneg_left hd hL0)
  have hE : |pv (rowP T H i) (val t) - Y| ≤ plip (rowP T H i) r * d +
      chebB (padd (rowP T H i) (psmul (-1) Q)) (-r) r + ε := by
    have a1 := abs_sub_le (pv (rowP T H i) (val t)) (pv (rowP T H i) X) Y
    have a2 := abs_add_le (pv (rowP T H i) X + -1 * pv Q X) (pv Q X - Y)
    rw [show pv (rowP T H i) X + -1 * pv Q X + (pv Q X - Y) = pv (rowP T H i) X - Y by ring] at a2
    linarith only [a1, a2, hD, hL', hY]
  rw [rowP_eq T H i (val t)] at hE
  obtain ⟨f, e⟩ := last_near nf ft ht hr1' hr hQ (by have := (Rat.cast_le (K := ℝ)).2 hM; push_cast at this; exact this)
    (hv 0 (by norm_num)).1 (hv 0 (by norm_num)).2 (hq 0 (by norm_num)) hE
  refine ⟨f, e.trans ?_⟩
  have hB' := (Rat.cast_le (K := ℝ)).2 hB
  push_cast at hB'
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by rw [u_eq]; norm_num
  rw [hu, abs_of_pos hYp]
  have h3 := mul_le_mul_of_nonneg_left hY0 (by linarith only [hk'] : (0 : ℝ) ≤ (k - 1) / 2 ^ 53)
  linarith only [hB', h3]

/-! ## The rows of a table -/

/-- The error of the argument, for `u` and for `-ln u`, whose cell is `i`, and near `j/128`. -/
def dU (i : ℕ) : ℚ := rr i / 2 ^ 53
def dS (i : ℕ) : ℚ := (cq i + rr i) / 2 ^ 54 + (2 * rr i + 3 / 2) / 2 ^ 53
def dC : ℚ := 10 / 2 ^ 58

/-- The check of a row of `u`. -/
def uOK (T H : List (BitVec 64)) (i : ℕ) (e : UCell) : Bool :=
  e.at (16 + i) && rowChk T H i (rr (16 + i)) (dU (16 + i)) (13 / 4) e.P e.err
/-- The check of a row of `s = -ln u`. -/
def sOK (T H : List (BitVec 64)) (i : ℕ) (e : TCell) : Bool :=
  e.at (16 + i) && rowChk T H i (rr (16 + i)) (dS (16 + i)) (13 / 4) (e.PX (16 + i)) e.err
/-- The check of a row of `z²`, near `j/128`. -/
def cOK (T H : List (BitVec 64)) (j : ℕ) (e : CCell) : Bool := rowChk T H (168 + j) rc dC (7 / 4) (e.PX j) e.err

/-- The rows of a checked table. -/
structure Rows (T H : List (BitVec 64)) : Prop where
  u : ∀ i < 168, ∀ X : ℝ, |X| ≤ rr (16 + i) →
    RowAt T H i (rr (16 + i)) (dU (16 + i)) (13 / 4) X (erfcInv (cq (16 + i) + X))
  s : ∀ i, 207 ≤ i → i < 252 → ∀ X : ℝ, |X| ≤ rr (16 + i) →
    RowAt T H i (rr (16 + i)) (dS (16 + i)) (13 / 4) X (erfcInv (Real.exp (-(cq (16 + i) + X))))
  c : ∀ j : ℕ, j ≤ 32 → ∀ z : ℝ, z ≠ 0 → |z| ≤ 1 / 2 → |z ^ 2 - (j : ℝ) / 128| ≤ (rc : ℝ) →
    RowAt T H (168 + j) rc dC (7 / 4) (z ^ 2 - (j : ℝ) / 128) (erfInv z / z)

theorem uOK_spec {T H : List (BitVec 64)} (hT : T.length = 2048) (hH : H.length = 512) {i : ℕ} (hi : i < 256)
    {e : UCell} (he : e.ok = true) (h : uOK T H i e = true) {X : ℝ} (hX : |X| ≤ rr (16 + i)) :
    RowAt T H i (rr (16 + i)) (dU (16 + i)) (13 / 4) X (erfcInv (cq (16 + i) + X)) := by
  simp only [uOK, Bool.and_eq_true] at h
  exact rowChk_spec hT hH hi h.2 hX (UCell.near he h.1 hX)

theorem sOK_spec {T H : List (BitVec 64)} (hT : T.length = 2048) (hH : H.length = 512) {i : ℕ} (hi : i < 256)
    {e : TCell} (hD : e.okD = true) (hA : e.okA = true) (h : sOK T H i e = true) {X : ℝ} (hX : |X| ≤ rr (16 + i)) :
    RowAt T H i (rr (16 + i)) (dS (16 + i)) (13 / 4) X (erfcInv (Real.exp (-(cq (16 + i) + X)))) := by
  simp only [sOK, Bool.and_eq_true] at h
  exact rowChk_spec hT hH hi h.2 hX (TCell.near hD hA h.1 hX)

theorem cOK_spec {T H : List (BitVec 64)} (hT : T.length = 2048) (hH : H.length = 512) {j : ℕ} (hj : j ≤ 32)
    {e : CCell} (he : e.ok = true) (hr : e.r = 1 / 2) (h : cOK T H j e = true) {z : ℝ} (hz0 : z ≠ 0)
    (hz : |z| ≤ 1 / 2) (hX : |z ^ 2 - (j : ℝ) / 128| ≤ (rc : ℝ)) :
    RowAt T H (168 + j) rc dC (7 / 4) (z ^ 2 - (j : ℝ) / 128) (erfInv z / z) :=
  rowChk_spec hT hH (by omega) h hX (CCell.near he hr j hz0 hz)

end Mathri.Special.Erfinv.F64.Row
